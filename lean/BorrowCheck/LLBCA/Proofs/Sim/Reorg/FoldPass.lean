module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldEvidence
public import BorrowCheck.LLBCA.Proofs.Typing.BotRegionPin
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.RetargetOne
public import BorrowCheck.BC.Proofs.StructPathInv
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.FoldedFieldsAtEmpty
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.PinCarry
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.KitRetype
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.OuterRevealedTransport
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.OutOffset
public import BorrowCheck.LLBCA.Proofs.ProtWP2
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.TrackedUncrossableDSame
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldPassForms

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
/-- The number of mutable borrows `MB(…)` of a value that lie neither below a `⊥` nor below a
    virtual mutable loan (R27.35 §3: a VML blocks like a `⊥`, so WRAP-V decreases it). -/
def Value.openMbCount : Value → Nat
  | .mutBorrow _ _ _ _ _ v => v.openMbCount + 1
  | .lit _ _ | .mutLoan .. | .deadMutBorrow _ _ _ _ _ _ | .cyclicMutLoan ..
  | .shrBorrow .. | .deadShrBorrow _ _ _ _ | .resBorrow .. | .cyclicResBorrow ..
  | .bot _ _ | .fnPtr .. | .virtualMutLoan .. => 0
  | .ifThenElse _ _ v _ _ | .var _ v | .pinnedMutBorrow _ _ _ _ _ _ v
  | .cyclicMutBorrow _ _ _ _ _ _ _ v
  | .fakeMutLoan _ v | .shrLoan _ _ _ v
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
  | virtualMutLoan hv hP hout hinner ih =>
      intro _ hpa
      subst hv hP
      obtain ⟨c, hc, -⟩ := Value.pinAlong_cons.mp hpa
      simp [Value.pinChildAt] at hc
  | var hv hP hout hinner ih | derefBox hv hP hout hinner ih
  | pinnedMutBorrow hv hP hout hinner ih | cyclicMutBorrow hv hP hout hinner ih
  | fakeMutLoan hv hP hout hinner ih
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

/-- Proof-only: **`P` crosses no virtual mutable loan of `v`** (R27.35 §3, refuter F6): no node
    read at a strict prefix of `P` is a VML. -/
def Value.NoVmlAlong (v : Value) (P : PathElems) : Prop :=
  ∀ (P₁ : PathElems) (e : PathElem) (P₂ : PathElems) (x : Value), P = P₁ ++ e :: P₂ →
    Read v P₁ x → ∀ a b c τ l, x ≠ .virtualMutLoan a b c τ l

theorem Value.NoVmlAlong.tail {v c : Value} {e : PathElem} {P : PathElems}
    (h : v.NoVmlAlong (e :: P)) (hc : v.childAt e = some c) : c.NoVmlAlong P := by
  intro P₁ e' P₂ x hP hr
  exact h (e :: P₁) e' P₂ x (by rw [hP]; rfl) (Read.cons_iff.mpr ⟨c, hc, hr⟩)

theorem Value.NoVmlAlong.not_vml {a b : Lifetime} {c : Value} {τ : BC.Ty}
    {l : List BC.Ty} {e : PathElem} {P : PathElems}
    (h : (Value.virtualMutLoan a b c τ l).NoVmlAlong (e :: P)) : False :=
  h [] e P _ rfl (.base rfl rfl) a b c τ l rfl

theorem Value.NoVmlAlong.nil {v : Value} : v.NoVmlAlong [] := fun _ _ _ _ hP => by
  simp at hP

theorem Value.NoVmlAlong.cons {v c : Value} {e : PathElem} {P : PathElems}
    (hv : ∀ a b c τ l, v ≠ .virtualMutLoan a b c τ l) (hc : v.childAt e = some c)
    (h : c.NoVmlAlong P) : v.NoVmlAlong (e :: P) := by
  intro P₁ e' P₂ x hP hr
  cases P₁ with
  | nil =>
      cases Read.det hr (.base rfl rfl)
      exact hv
  | cons e₁ P₁ =>
      simp only [List.cons_append, List.cons.injEq] at hP
      obtain ⟨rfl, hP⟩ := hP
      obtain ⟨d, hd, hdr⟩ := Read.cons_iff.mp hr
      rw [hc] at hd
      cases hd
      exact h P₁ e' P₂ x hP hdr

theorem Value.NoVmlAlong.drop {v K : Value} {Q P : PathElems} (h : v.NoVmlAlong (Q ++ P))
    (hr : Read v Q K) : K.NoVmlAlong P := by
  intro P₁ e P₂ x hP hx
  exact h (Q ++ P₁) e P₂ x (by rw [hP, List.append_assoc]) (hr.append hx)

theorem Value.NoVmlAlong.append {v K : Value} {Q P : PathElems} (h₁ : v.NoVmlAlong Q)
    (hr : Read v Q K) (h₂ : K.NoVmlAlong P) : v.NoVmlAlong (Q ++ P) := by
  intro P₁ e P₂ x hP hx
  rcases List.append_eq_append_iff.mp hP with ⟨a', rfl, hP'⟩ | ⟨c', rfl, hc'⟩
  · obtain ⟨m, hm, hmx⟩ := hx.split
    cases Read.det hm hr
    exact h₂ a' e P₂ x hP' hmx
  · cases c' with
    | nil =>
        simp only [List.nil_append] at hc'
        simp only [List.append_nil] at hr
        cases Read.det hx hr
        exact h₂ [] e P₂ K (by rw [hc']; rfl) (.base rfl rfl)
    | cons c₀ cs => exact h₁ P₁ c₀ cs x rfl hx

/-- A pin path crosses no virtual mutable loan (`Value.pinChildAt` has no VML child). -/
theorem Value.PinAlong.noVml : ∀ {v : Value} {P : PathElems}, v.PinAlong P → v.NoVmlAlong P
  | _, [], _ => fun P₁ e P₂ _ hP => by
      simp at hP
  | v, e :: P, h => by
      obtain ⟨c, hc, hP⟩ := Value.pinAlong_cons.mp h
      have ih := Value.PinAlong.noVml hP
      intro P₁ e' P₂ x hPe hr a b c' τ l hx
      cases P₁ with
      | nil =>
          cases Read.det hr (.base rfl rfl)
          subst hx
          simp [Value.pinChildAt] at hc
      | cons e₁ P₁ =>
          simp only [List.cons_append, List.cons.injEq] at hPe
          obtain ⟨rfl, hPe⟩ := hPe
          obtain ⟨d, hd, hdr⟩ := Read.cons_iff.mp hr
          rw [Value.pinChildAt_childAt hc] at hd
          cases hd
          exact ih P₁ e' P₂ x hPe hdr a b c' τ l hx

/-- A folded spine is a pin path (the two go through the same children). -/
theorem Value.FoldedSpineAlong.pinAlong : ∀ (P : PathElems) {v : Value},
    v.FoldedSpineAlong P → v.PinAlong P
  | [], _, _ => trivial
  | e :: P, v, h => by
      cases v with
      | box d =>
          cases e with
          | deref => exact ⟨d, rfl, Value.FoldedSpineAlong.pinAlong P h⟩
          | var | loan | cycle | bot | field | ifThenElse => exact (show False from h).elim
      | mutBorrow ℓ a₀ a p0 p d =>
          cases e with
          | deref => exact ⟨d, rfl, Value.FoldedSpineAlong.pinAlong P h⟩
          | var | loan | cycle | bot | field | ifThenElse => exact (show False from h).elim
      | tuple vs =>
          cases e with
          | field i =>
              obtain ⟨d, hd, h'⟩ := h
              exact ⟨d, hd, Value.FoldedSpineAlong.pinAlong P h'⟩
          | var | deref | loan | cycle | bot | ifThenElse => exact (show False from h).elim
      | adt T n cons αs τs vs ηs ζ φ =>
          cases e with
          | field i =>
              obtain ⟨d, hd, h'⟩ := h
              exact ⟨d, hd, Value.FoldedSpineAlong.pinAlong P h'⟩
          | var | deref | loan | cycle | bot | ifThenElse => exact (show False from h).elim
      | fakeMutLoan g d =>
          cases e with
          | loan => exact ⟨d, rfl, Value.FoldedSpineAlong.pinAlong P h⟩
          | var | deref | cycle | bot | field | ifThenElse => exact (show False from h).elim
      | shrLoan vis ℓ a d =>
          cases e with
          | loan => exact ⟨d, rfl, Value.FoldedSpineAlong.pinAlong P h⟩
          | var | deref | cycle | bot | field | ifThenElse => exact (show False from h).elim
      | resLoan res a b c d' d f g k l m =>
          cases res with
          | true =>
            cases e with
              | loan => exact ⟨d, rfl, Value.FoldedSpineAlong.pinAlong P h⟩
              | var | deref | cycle | bot | field | ifThenElse => exact (show False from h).elim
          | false => cases e with | var | deref | loan | cycle | bot | field | ifThenElse => exact (show False from h).elim
      | activatedResLoan a p c b f d =>
          cases e with
          | loan => exact ⟨d, rfl, Value.FoldedSpineAlong.pinAlong P h⟩
          | var | deref | cycle | bot | field | ifThenElse => exact (show False from h).elim
      | activatedResBorrow a p b f d =>
          cases e with
          | loan => exact ⟨d, rfl, Value.FoldedSpineAlong.pinAlong P h⟩
          | var | deref | cycle | bot | field | ifThenElse => exact (show False from h).elim
      | ifThenElse sy t d u τ =>
          cases e with
          | ifThenElse => exact ⟨d, rfl, Value.FoldedSpineAlong.pinAlong P h⟩
          | var | deref | loan | cycle | bot | field => exact (show False from h).elim
      | lit | var | mutLoan | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow | pinnedMutBorrow | virtualMutLoan | shrBorrow | deadShrBorrow | resBorrow | cyclicResBorrow | cyclicResLoan | bot | fnPtr =>
          cases e with | var | deref | loan | cycle | bot | field | ifThenElse => exact (show False from h).elim

/-- A folded spine crosses no virtual mutable loan. -/
theorem Value.FoldedSpineAlong.noVml {v : Value} {P : PathElems} (h : v.FoldedSpineAlong P) :
    v.NoVmlAlong P :=
  (Value.FoldedSpineAlong.pinAlong P h).noVml

/-- A structural path crosses no virtual mutable loan. -/
theorem Value.StructAlong.noVml {v : Value} {P : PathElems} (h : v.StructAlong P) :
    v.NoVmlAlong P :=
  (Value.StructAlong.foldedSpine P h).noVml

/-- A forget-recursion path is a pin path. -/
theorem Value.ForgetRecAlong.pinAlong : ∀ (P : PathElems) {v : Value},
    v.ForgetRecAlong P → v.PinAlong P
  | [], _, _ => trivial
  | e :: P, v, h => by
      cases v with
      | box d =>
          cases e with
          | deref => exact ⟨d, rfl, Value.ForgetRecAlong.pinAlong P h⟩
          | var | loan | cycle | bot | field | ifThenElse => exact (show False from h).elim
      | mutBorrow ℓ a₀ a p0 p d =>
          cases e with
          | deref => exact ⟨d, rfl, Value.ForgetRecAlong.pinAlong P h⟩
          | var | loan | cycle | bot | field | ifThenElse => exact (show False from h).elim
      | tuple vs =>
          cases e with
          | field i =>
              obtain ⟨d, hd, h'⟩ := h
              exact ⟨d, hd, Value.ForgetRecAlong.pinAlong P h'⟩
          | var | deref | loan | cycle | bot | ifThenElse => exact (show False from h).elim
      | adt T n cons αs τs vs ηs ζ φ =>
          cases cons with
          | true =>
            cases e with
              | field i =>
                  obtain ⟨d, hd, h'⟩ := h
                  exact ⟨d, hd, Value.ForgetRecAlong.pinAlong P h'⟩
              | var | deref | loan | cycle | bot | ifThenElse => exact (show False from h).elim
          | false => cases e with | var | deref | loan | cycle | bot | field | ifThenElse => exact (show False from h).elim
      | fakeMutLoan g d =>
          cases e with
          | loan => exact ⟨d, rfl, Value.ForgetRecAlong.pinAlong P h⟩
          | var | deref | cycle | bot | field | ifThenElse => exact (show False from h).elim
      | shrLoan vis ℓ a d =>
          cases e with
          | loan => exact ⟨d, rfl, Value.ForgetRecAlong.pinAlong P h⟩
          | var | deref | cycle | bot | field | ifThenElse => exact (show False from h).elim
      | lit | var | mutLoan | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow | pinnedMutBorrow | virtualMutLoan | shrBorrow | deadShrBorrow | resBorrow | activatedResBorrow | cyclicResBorrow | resLoan | activatedResLoan | cyclicResLoan | bot | fnPtr | ifThenElse =>
          cases e with | var | deref | loan | cycle | bot | field | ifThenElse => exact (show False from h).elim

/-- A node read off a `⊥` has at most the open mutable borrows of the value. -/
theorem Read.openMbCount_le {u x : Value} {R : PathElems} (hr : Read u R x)
    (hb : PathElem.bot ∉ R) (hnv : u.NoVmlAlong R) : x.openMbCount ≤ u.openMbCount := by
  induction hr with
  | base hP hv => subst hv; exact le_rfl
  | bot hv hP _ _ | deadMutBorrow hv hP _ _ | deadShrBorrow hv hP _ _ => subst hP; simp at hb
  | virtualMutLoan hv hP _ _ =>
      subst hv hP
      exact hnv.not_vml.elim
  | var hv hP _ ih | derefBox hv hP _ ih | derefMutBorrow hv hP _ ih
  | cyclicMutBorrow hv hP _ ih | pinnedMutBorrow hv hP _ ih
  | fakeMutLoan hv hP _ ih | shrLoan hv hP _ ih | activatedResBorrow hv hP _ ih
  | resLoan hv hP _ ih | activatedResLoan hv hP _ ih | cyclicResLoan hv hP _ ih
  | ifThenElse hv hP _ ih =>
      subst hv hP
      have h := ih (by simpa using hb) (hnv.tail rfl)
      simp only [Value.openMbCount]
      omega
  | fieldTuple hv hget hP _ ih | fieldAdt hv hget hP _ ih =>
      subst hv hP
      have h := ih (by simpa using hb) (hnv.tail hget)
      have hs := Values.openMbCount_le_of_getElem? hget
      simp only [Value.openMbCount]
      omega

/-- A write off a `⊥` replaces the open mutable borrows of the old node by those of the new one. -/
theorem Write.openMbCount_add {w w' nv old : Value} {P : PathElems} (hw : Write w P nv w')
    (hr : Read w P old) (hb : PathElem.bot ∉ P) (hnv : w.NoVmlAlong P) :
    w'.openMbCount + old.openMbCount = w.openMbCount + nv.openMbCount := by
  induction hw generalizing old with
  | base hP hout =>
      subst hP hout
      have h := hr.det (.base rfl rfl)
      subst h
      omega
  | bot hv hP _ _ _ | deadMutBorrow hv hP _ _ _ | deadShrBorrow hv hP _ _ _ =>
      subst hP; simp at hb
  | virtualMutLoan hv hP hout _ _ =>
      subst hv hP
      exact hnv.not_vml.elim
  | var hv hP hout _ ih | derefBox hv hP hout _ ih
  | pinnedMutBorrow hv hP hout _ ih | cyclicMutBorrow hv hP hout _ ih
  | fakeMutLoan hv hP hout _ ih
  | shrLoan hv hP hout _ ih
  | activatedResBorrow hv hP hout _ ih | resLoan hv hP hout _ ih
  | activatedResLoan hv hP hout _ ih | cyclicResLoan hv hP hout _ ih
  | ifThenElse hv hP hout _ ih | derefMutBorrow hv hP hout _ ih =>
      subst hv hP hout
      have h := ih (hr.after_child rfl) (by simpa using hb) (hnv.tail rfl)
      simp only [Value.openMbCount]
      omega
  | @fieldTuple v v_n out v_i v_i' vs i projs Pi hv hlookup hP hout _ ih =>
      subst hv hP hout
      have h := ih (hr.after_child hlookup) (by simpa using hb) (hnv.tail hlookup)
      have hs := Values.openMbCount_set (x := v_i') hlookup
      simp only [Value.openMbCount]
      omega
  | @fieldAdt v v_n out υ_f υ' T n cons αs τs υs ηs ζ φ f projs Pi hv hlookup hP hout _ ih =>
      subst hv hP hout
      have h := ih (hr.after_child hlookup) (by simpa using hb) (hnv.tail hlookup)
      have hs := Values.openMbCount_set (x := υ') hlookup
      simp only [Value.openMbCount]
      omega

/-- **WRAP decreases the measure**: wrapping, off a `⊥`, a node with a mutable borrow off a `⊥`
    removes at least one open mutable borrow. -/
theorem Write.openMbCount_wrap_lt {w w' u : Value} {P R : PathElems} {τ_b : BC.Ty}
    {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {v : Value}
    (hw : Write w P (.bot (some u) τ_b) w') (hr : Read w P u) (hb : PathElem.bot ∉ P)
    (hnv : w.NoVmlAlong P)
    (hR : Read u R (.mutBorrow ℓ α₀ α τ_p_0 τ_p v)) (hbR : PathElem.bot ∉ R)
    (hnvR : u.NoVmlAlong R) :
    w'.openMbCount < w.openMbCount := by
  have h1 := hw.openMbCount_add hr hb hnv
  have h2 := hR.openMbCount_le hbR hnvR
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
  | bot | deadMutBorrow | deadShrBorrow | var | derefBox | pinnedMutBorrow | cyclicMutBorrow | virtualMutLoan | fakeMutLoan | shrLoan | activatedResBorrow | resLoan | activatedResLoan | cyclicResLoan | ifThenElse | fieldTuple | fieldAdt => simp_all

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

/-- Proof-only: `P` reaches a `⊥` region (`Value.BotRegionAlong`) through a decomposition whose
    structural path to the `⊥` of the field type crosses no mutable borrow of the field type related
    to the field only by Subtype-MutableBorrow-Dead-Right (`BC.SubtypeTF.DeadRightAlong`, at the
    folded value's index), which does not compare the contents: the premise of the field
    retyping of WRAP (`BC.SubtypeTF.at_bot_alpha_or_deadRight`,
    `BC.Subtype.replace_botAt_or_deadRight`). -/
def Value.BotRegionNoDeadRight (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (root : Value)
    (P : PathElems) : Prop :=
  ∃ (Q₀ Q R : PathElems) (k : Nat) (T : String) (n : Nat) (αs? : Option AdtHeader)
    (τs : List BC.Ty) (vs : List Value) (ηs : List Lifetime) (φ : Bool) (T_d : BC.TypeDecl)
    (f u : Value) (τk A : BC.Ty),
    P = Q₀ ++ .field k :: (Q ++ R) ∧
    Read root Q₀ (.adt T n false αs? τs vs ηs none φ) ∧ D.HasTypeDecl T T_d ∧
    vs[k]? = some f ∧
    (T_d.fieldTypesExists n ((αs?.map Prod.fst).getD []) τs (ηs.map some))[k]? = some τk ∧
    BC.Ty.StructAt τk (PathElems.toBCS Q) (.bot A) ∧
    Read f Q u ∧ f.StructAlong Q ∧ u.ForgetRecAlong R ∧
    ¬ BC.SubtypeTF.DeadRightAlong D Δ.toBC Γ (Value.alphaAt Γ ∅ root Q₀) f.toBC τk
      (PathElems.toBCS Q)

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

/-! ### WRAP at a `⊥` region: the data of the wrap (R6.2) -/

/-- A pin path is a folded spine. -/
theorem Value.PinAlong.foldedSpine : ∀ (P : PathElems) {v : Value}, v.PinAlong P →
    v.FoldedSpineAlong P
  | [], _, _ => trivial
  | e :: P, v, h => by
      obtain ⟨c, hc, hcP⟩ := Value.pinAlong_cons.mp h
      have ih := Value.PinAlong.foldedSpine P hcP
      unfold Value.pinChildAt at hc
      split at hc
      next => exact ⟨c, hc, ih⟩
      next => cases hc; exact ih
      next => cases hc; exact ih
      next => cases hc; exact ih
      next => cases hc; exact ih
      next => cases hc; exact ih
      next => exact ⟨c, hc, ih⟩
      next => cases hc; exact ih
      next => cases hc; exact ih
      next => cases hc; exact ih
      next => cases hc

theorem Value.FoldedSpineAlong.resLoan_inv {res vis : Bool} {ℓ : LoanId} {α₀ β₀ : Lifetime}
    {α β : Option Lifetime} {τ_p τ_f : BC.Ty} {τs : List BC.Ty} {v : Value} {P : PathElems}
    (h : (Value.resLoan res ℓ α₀ α τ_p v vis β₀ β τ_f τs).FoldedSpineAlong (.loan :: P)) :
    v.FoldedSpineAlong P := by
  cases res with
  | true => exact h
  | false => exact h.elim

/-- A prefix of a pin path is a pin path. -/
theorem Value.PinAlong.prefix_of_append : ∀ (Q : PathElems) {S : PathElems} {v : Value},
    v.PinAlong (Q ++ S) → v.PinAlong Q
  | [], _, _, _ => trivial
  | _ :: Q, _, _, h => by
      obtain ⟨c, hc, hcP⟩ := Value.pinAlong_cons.mp h
      exact Value.pinAlong_cons.mpr ⟨c, hc, Value.PinAlong.prefix_of_append Q hcP⟩

/-- **Well-formedness at a read along a folded spine keeps the mode**: the spine nodes check
    their children at the mode of the node. -/
theorem Value.WellFormed.read_at_spine {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {ad : Bool} {v r : Value} {P : PathElems} (hread : Read v P r) :
    ∀ {Α : BC.LftSet}, v.WellFormed D Δ Γ Α ad → v.FoldedSpineAlong P →
      r.WellFormed D Δ Γ (Value.alphaAt Γ Α v P) ad := by
  induction hread with
  | base hP hv =>
      intro Α hwf _
      subst hv hP
      exact hwf
  | ifThenElse hv hP _ ih =>
      intro Α hwf hs
      subst hv hP
      simpa only [Value.alphaAt] using ih hwf.1 hs
  | derefBox hv hP _ ih =>
      intro Α hwf hs
      subst hv hP
      simpa only [Value.alphaAt] using ih hwf hs
  | derefMutBorrow hv hP _ ih =>
      intro Α hwf hs
      subst hv hP
      simpa only [Value.alphaAt] using ih hwf.2.2.2.1 hs
  | fakeMutLoan hv hP _ ih =>
      intro Α hwf hs
      subst hv hP
      simpa only [Value.alphaAt] using ih hwf hs
  | resLoan hv hP _ ih =>
      intro Α hwf hs
      subst hv hP
      simpa only [Value.alphaAt] using ih hwf.2.2.2.1 (Value.FoldedSpineAlong.resLoan_inv hs)
  | activatedResLoan hv hP _ ih =>
      intro Α hwf hs
      subst hv hP
      simpa only [Value.alphaAt] using ih hwf.2.2.1 hs
  | activatedResBorrow hv hP _ ih =>
      intro Α hwf hs
      subst hv hP
      simpa only [Value.alphaAt] using ih hwf.2.1 hs
  | shrLoan hv hP _ ih =>
      intro Α hwf hs
      subst hv hP
      simpa only [Value.alphaAt] using ih hwf.2 hs
  | fieldTuple hv hlookup hP _ ih =>
      intro Α hwf hs
      subst hv hP
      obtain ⟨hi, hget⟩ := List.getElem?_eq_some_iff.mp hlookup
      subst hget
      obtain ⟨c, hc, hcs⟩ := hs
      rw [hlookup] at hc
      cases hc
      simpa only [Value.alphaAt, hlookup] using ih (Values.WellFormed.get hwf _ hi) hcs
  | fieldAdt hv hlookup hP _ ih =>
      intro Α hwf hs
      subst hv hP
      obtain ⟨hi, hget⟩ := List.getElem?_eq_some_iff.mp hlookup
      subst hget
      obtain ⟨c, hc, hcs⟩ := hs
      rw [hlookup] at hc
      cases hc
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hvs, _⟩ := hwf
      simpa only [Value.alphaAt, hlookup] using ih (Values.WellFormed.get hvs _ hi) hcs
  | var hv hP _ _ | pinnedMutBorrow hv hP _ _ | cyclicMutBorrow hv hP _ _
  | virtualMutLoan hv hP _ _ | cyclicResLoan hv hP _ _ | bot hv hP _ _
  | deadMutBorrow hv hP _ _ | deadShrBorrow hv hP _ _ =>
      intro Α _ hs
      subst hv hP
      exact hs.elim

/-- Retargeting the index through a mutable borrow whose view is below its initial lifetime. -/
theorem Retarget.filterLe_le_init {Γ : BC.LftCtx} {Α Α' : BC.LftSet} {α : Option Lifetime}
    {α₀ : Lifetime} (h : BC.LftSet.Retarget Γ Α Α') (hle : BC.LftLe Γ α (some α₀)) :
    BC.LftSet.Retarget Γ (BC.LftSet.filterLe Γ α Α) (BC.LftSet.filterLe Γ (some α₀) Α') := by
  intro β hβ
  rcases h.filterLe α β hβ with hd | ⟨γ, hγ, hβγ⟩
  · exact .inl hd
  · obtain ⟨hv, hle', δ, hδ, hγδ⟩ := BC.LftSet.mem_filterLe.mp hγ
    exact .inr ⟨γ, BC.LftSet.mem_filterLe.mpr ⟨hv, hle'.trans hle, δ, hδ, hγδ⟩, hβγ⟩

/-- **The BC index along a structural path retargets to the LLBCα one** (the BC view filters at
    the current view `α` of a mutable borrow, LLBCα at its initial lifetime `α₀ ≥ α`). -/
theorem Value.alphaS_retarget {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} :
    ∀ (Q : PathElems) {f : Value} {Α Α' : BC.LftSet} {ad : Bool}, f.WellFormed D Δ Γ Α ad →
      f.StructAlong Q → BC.LftSet.Retarget Γ Α' Α →
      BC.LftSet.Retarget Γ (BC.Ty.alphaS Γ Α' f.toBC (PathElems.toBCS Q))
        (Value.alphaAt Γ Α f Q)
  | [], f, Α, Α', ad, _, _, h => by
      simpa [PathElems.toBCS, Value.alphaAt, BC.Ty.alphaS] using h
  | e :: Q, f, Α, Α', ad, hwf, hs, h => by
      cases f with
      | tuple vs =>
          cases e with
          | field i =>
              obtain ⟨v, hv, hvs⟩ := hs
              obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hv
              have ih := Value.alphaS_retarget Q (Values.WellFormed.get hwf _ hi) hvs h
              simpa [Value.toBC, PathElems.toBCS, BC.Ty.alphaS, Value.alphaAt, hv] using ih
          | var | deref | loan | cycle | bot | ifThenElse => exact hs.elim
      | box v =>
          cases e with
          | deref =>
              have ih := Value.alphaS_retarget Q (f := v) hwf hs h
              simpa [Value.toBC, PathElems.toBCS, BC.Ty.alphaS, Value.alphaAt] using ih
          | var | loan | cycle | bot | field | ifThenElse => exact hs.elim
      | mutBorrow ℓ α₀ α τ_p_0 τ_p v =>
          cases e with
          | deref =>
              have ih := Value.alphaS_retarget Q hwf.2.2.2.1 hs (Retarget.filterLe_le_init h hwf.1)
              simpa [Value.toBC, PathElems.toBCS, BC.Ty.alphaS, Value.alphaAt,
                BC.LftVar.toFree?_ofOpt] using ih
          | var | loan | cycle | bot | field | ifThenElse => exact hs.elim
      | adt T n cons αs? τs vs ηs ζ φ =>
          cases cons with
          | true =>
              cases e with
              | field i =>
                  obtain ⟨v, hv, hvs⟩ := hs
                  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hv
                  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hvsw, _⟩ := hwf
                  have ih := Value.alphaS_retarget Q (Values.WellFormed.get hvsw _ hi) hvs h
                  simpa [Value.toBC, PathElems.toBCS, BC.Ty.alphaS, Value.alphaAt, hv] using ih
              | var | deref | loan | cycle | bot | ifThenElse => exact hs.elim
          | false =>
              cases e with
              | var | deref | loan | cycle | bot | field | ifThenElse => exact hs.elim
      | lit | var | mutLoan | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow | pinnedMutBorrow | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow | resBorrow | activatedResBorrow | cyclicResBorrow | resLoan | activatedResLoan | cyclicResLoan | bot | fnPtr | ifThenElse =>
          cases e with
          | var | deref | loan | cycle | bot | field | ifThenElse => exact hs.elim

/-- A node reaching a mutable borrow along `ForgetRecAlong` has no hard initial lifetime. -/
theorem Value.ForgetRecAlong.hardInitLfts_eq {u m : Value} {R : PathElems}
    (hs : u.ForgetRecAlong R) (hr : Read u R m)
    (hm : ∃ ℓ α₀ α τ_p_0 τ_p v, m = .mutBorrow ℓ α₀ α τ_p_0 τ_p v) : u.hardInitLfts = ∅ := by
  cases R with
  | nil =>
      obtain ⟨_, _, _, _, _, _, rfl⟩ := hm
      cases hr.det (.base rfl rfl)
      rfl
  | cons e R =>
      cases u with
      | mutLoan | virtualMutLoan | resLoan | resBorrow | cyclicResLoan | cyclicResBorrow =>
          cases e with
          | var | deref | loan | cycle | bot | field | ifThenElse => exact hs.elim
      | lit | var | tuple | mutBorrow | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow | pinnedMutBorrow | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow | activatedResBorrow | activatedResLoan | box | adt | bot | fnPtr | ifThenElse => rfl

/-- A write at the root of binding `i` decreasing the measure there decreases it. -/
theorem Env.openMbCount_update_lt {Ω : Env} {i : Nat} {b : BC.Binder} {root out : Value}
    (hget : Ω.bindings[i]? = some (b, root)) (hlt : out.openMbCount < root.openMbCount) :
    (Ω.update i out).openMbCount < Ω.openMbCount := by
  unfold Env.openMbCount
  rw [Env.bindings_update Ω i out hget]
  have hs : ((Ω.bindings.set i (b, out)).map fun q => q.2.openMbCount).sum + root.openMbCount =
      (Ω.bindings.map fun q => q.2.openMbCount).sum + out.openMbCount := sum_map_set' hget
  omega

/-- A write at the root of binding `i` keeping the measure there keeps it. -/
theorem Env.openMbCount_update_eq {Ω : Env} {i : Nat} {b : BC.Binder} {root out : Value}
    (hget : Ω.bindings[i]? = some (b, root)) (heq : out.openMbCount = root.openMbCount) :
    (Ω.update i out).openMbCount = Ω.openMbCount := by
  unfold Env.openMbCount
  rw [Env.bindings_update Ω i out hget]
  have hs : ((Ω.bindings.set i (b, out)).map fun q => q.2.openMbCount).sum + root.openMbCount =
      (Ω.bindings.map fun q => q.2.openMbCount).sum + out.openMbCount := sum_map_set' hget
  omega

/-- **The visible dead pins are kept** by a write whose new node has no visible position below it
    (a folded value) and is not a dead mutable borrow. -/
theorem Env.DeadVisiblePinnedP.write_noVisibleBelow {A : Lifetime → Prop} {Ω Ω' : Env}
    {π : Path} {nv : Value} (h : Env.DeadVisiblePinnedP A Ω) (hw : EnvWrite Ω π nv Ω')
    (hnvis : ∀ e S, ¬ nv.VisibleAlong (e :: S))
    (hnmb : ∀ ℓ α₀ τ_p_0 τ_p v_c, nv ≠ .mutBorrow ℓ α₀ none τ_p_0 τ_p v_c) :
    Env.DeadVisiblePinnedP A Ω' := by
  intro ρ ℓ α₀ τ_p_0 τ_p v_c hx hvis hcur hA
  have hcur' : ¬ Ω.OutsideCurFrame ρ := by
    unfold Env.OutsideCurFrame at hcur ⊢
    rwa [← hw.curFrame_bindings_length]
  by_cases hρ : ∃ (e : PathElem) (S : PathElems), ρ = π ++ (e :: S)
  · obtain ⟨e, S, rfl⟩ := hρ
    exact hnvis e S ((hw.read_written.visiblePath_append (e :: S)).mp hvis).2
  have hext : ∀ (e : PathElem) (S : PathElems), ρ ≠ π ++ (e :: S) :=
    fun e S he => hρ ⟨e, S, he⟩
  have hvis₀ := (hw.visiblePath_iff ρ hext).mp hvis
  obtain ⟨hl, hwv, hΩ⟩ := hw
  subst hΩ
  obtain ⟨hlx, hrx⟩ := hx
  by_cases hpos : π.pos = ρ.pos
  · rw [← hpos, Env.lookup_update_self hl] at hlx
    cases hlx
    rcases hwv.read_cases hrx with ⟨_, hs⟩ | ⟨S, hR, hn⟩ | ⟨S, hS, hSne, old, hold, hwo⟩
    · exact h ρ ℓ α₀ τ_p_0 τ_p v_c (.base (hpos ▸ hl) hs) hvis₀ hcur' hA
    · cases S with
      | nil => exact hnmb ℓ α₀ τ_p_0 τ_p v_c (hn.det (.base rfl rfl)).symm
      | cons e S =>
          refine (hext e S ?_).elim
          cases ρ
          cases π
          simp only at hpos hR
          subst hpos
          subst hR
          rfl
    · cases S with
      | nil => exact (hSne rfl).elim
      | cons e S =>
          obtain ⟨w₀, rfl⟩ := hwo.mutBorrow_cons_back
          exact h ρ ℓ α₀ τ_p_0 τ_p w₀ (.base (hpos ▸ hl) hold) hvis₀ hcur' hA
  · rw [Env.lookup_update_ne hpos] at hlx
    exact h ρ ℓ α₀ τ_p_0 τ_p v_c (.base hlx hrx) hvis₀ hcur' hA

/-! ### One step of the pass -/

/-- Proof-only: **the caller-frame carry of a part of the pass** (`Call.Env.KillCarry`, in the
    context `Γ₀` of the pass), for every tracked set of lifetimes frozen in `Γ₀`. -/
def Env.FoldPassCarry (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ₀ : BC.LftCtx) (Ω Ω' : Env) : Prop :=
  ∀ (L Φ : Nat → Finset Lifetime), (∀ k, L k ⊆ Γ₀.frozen) →
    Call.Env.KillCarry D Δ L Φ Γ₀ Ω Γ₀ Ω'

theorem Env.FoldPassCarry.refl {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx} (Ω : Env) :
    Env.FoldPassCarry D Δ Γ₀ Ω Ω :=
  fun _ _ _ => Call.Env.KillCarry.refl Γ₀ Ω

theorem Env.FoldPassCarry.trans {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx}
    {Ω Ω' Ω'' : Env} (h : Env.FoldPassCarry D Δ Γ₀ Ω Ω') (h' : Env.FoldPassCarry D Δ Γ₀ Ω' Ω'') :
    Env.FoldPassCarry D Δ Γ₀ Ω Ω'' :=
  fun L Φ hL => (h L Φ hL).trans (h' L Φ hL)

/-- The run context and the chains of a step keeping the hidden lifetimes and the anchor pairs. -/
theorem Env.FoldPassCarry.hctx_chain_eq {Γ₀ : BC.LftCtx} {Ω Ω' : Env}
    (hhid : Ω'.hidden = Ω.hidden) (hanc : ∀ q, q ∈ Ω'.anchors ↔ q ∈ Ω.anchors) :
    Env.hctx Γ₀ Ω' = Env.hctx Γ₀ Ω ∧ ∀ a, Env.chain Ω a = Env.chain Ω' a :=
  ⟨Env.hctx_congr (fun x => by rw [hhid]) hanc,
    Env.chain_congr_perm (fun x => by rw [hhid]) (fun q => (hanc q).symm)⟩

/-- A step keeping the outer frames, the hidden lifetimes and the anchor pairs carries
    (`Call.Env.KillCarry.of_outFrames_eq`). -/
theorem Env.FoldPassCarry.of_outFrames_eq {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx}
    {Ω Ω' : Env} (hout : Ω'.outFrames = Ω.outFrames) (hhid : Ω'.hidden = Ω.hidden)
    (hanc : ∀ q, q ∈ Ω'.anchors ↔ q ∈ Ω.anchors) : Env.FoldPassCarry D Δ Γ₀ Ω Ω' :=
  fun _ _ _ => Call.Env.KillCarry.of_outFrames_eq hout (fun _ ha => hhid ▸ ha)
    (fun q hq => (hanc q).mpr hq)

/-- Proof-only: **the part of the caller-frame carry of a step of the pass that the crossing
    hypothesis owes, at the consumer's `Φ`** (R16; round 27, M4-A): the fields of
    `Call.Env.KillCarry` but `frz`, for the `Φ` above `Z` only (`PreparedReorgFrameResult` reads
    the carry at `Φ k ⊇ Γ₀.frozen`, `Γ₀` its var-frozen context). The frozen hidden lifetimes
    (`Call.Env.FrzCarry`) are carried by every step of the pass, from its frame transport and its
    anchor pairs (`Env.FoldPassCarryZ.killCarry`), so they are not asked. The covers are asked
    for the tracked sets outside `Φ k` only, as in `Call.Env.KillCarry` (round 27). -/
def Env.FoldPassCarryZ (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ₀ : BC.LftCtx) (Z : Finset Lifetime)
    (Ω Ω' : Env) : Prop :=
  ∀ (L Φ : Nat → Finset Lifetime), (∀ k, L k ⊆ Γ₀.frozen) → (∀ k, Z ⊆ Φ k) →
    Call.Env.KillStepsCarry D Δ L Φ Γ₀ Ω Γ₀ Ω' ∧
      Call.Env.RevealCarry D Δ (fun k => L k \ Φ k) Γ₀ Ω Γ₀ Ω' ∧
      Call.Env.KillStepsCarryVW D Δ L Φ Γ₀ Ω Γ₀ Ω' ∧ Call.Env.OuterFormsCarry D Δ L Γ₀ Ω Γ₀ Ω'

theorem Env.FoldPassCarryZ.ofKillCarry {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx}
    {Z : Finset Lifetime} {Ω Ω' : Env}
    (h : ∀ (L Φ : Nat → Finset Lifetime), (∀ k, L k ⊆ Γ₀.frozen) → (∀ k, Z ⊆ Φ k) →
      Call.Env.KillCarry D Δ L Φ Γ₀ Ω Γ₀ Ω') : Env.FoldPassCarryZ D Δ Γ₀ Z Ω Ω' :=
  fun L Φ hL hΦ => ⟨(h L Φ hL hΦ).steps, (h L Φ hL hΦ).reveal, (h L Φ hL hΦ).stepsV,
    (h L Φ hL hΦ).outer⟩

/-- The full carry from the owed part and the frozen hidden lifetimes. -/
theorem Env.FoldPassCarryZ.killCarry {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx}
    {Z : Finset Lifetime} {Ω Ω' : Env} (h : Env.FoldPassCarryZ D Δ Γ₀ Z Ω Ω')
    {L Φ : Nat → Finset Lifetime} (hL : ∀ k, L k ⊆ Γ₀.frozen) (hΦ : ∀ k, Z ⊆ Φ k)
    (hfrz : Call.Env.FrzCarry L Ω Ω') : Call.Env.KillCarry D Δ L Φ Γ₀ Ω Γ₀ Ω' :=
  ⟨(h L Φ hL hΦ).1, (h L Φ hL hΦ).2.1, hfrz, (h L Φ hL hΦ).2.2.1, (h L Φ hL hΦ).2.2.2⟩

theorem Env.FoldPassCarry.toZ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx} {Ω Ω' : Env}
    (h : Env.FoldPassCarry D Δ Γ₀ Ω Ω') (Z : Finset Lifetime) : Env.FoldPassCarryZ D Δ Γ₀ Z Ω Ω' :=
  Env.FoldPassCarryZ.ofKillCarry fun L Φ hL _ => h L Φ hL

theorem Env.FoldPassCarryZ.refl {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx}
    {Z : Finset Lifetime} (Ω : Env) : Env.FoldPassCarryZ D Δ Γ₀ Z Ω Ω :=
  Env.FoldPassCarryZ.ofKillCarry fun _ _ _ _ => Call.Env.KillCarry.refl Γ₀ Ω

theorem Env.FoldPassCarryZ.trans {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx}
    {Z : Finset Lifetime} {Ω Ω' Ω'' : Env} (h : Env.FoldPassCarryZ D Δ Γ₀ Z Ω Ω')
    (h' : Env.FoldPassCarryZ D Δ Γ₀ Z Ω' Ω'') : Env.FoldPassCarryZ D Δ Γ₀ Z Ω Ω'' := by
  intro L Φ hL hΦ
  obtain ⟨hs, hr, hv, ho⟩ := h L Φ hL hΦ
  obtain ⟨hs', hr', hv', ho'⟩ := h' L Φ hL hΦ
  exact ⟨fun k F hF hk => hs' k F hF (hs k F hF hk), hr.trans hr',
    Call.Env.KillStepsCarryV.trans hv hv', ho.trans ho'⟩

/-- Proof-only: **the kill-step part of `Env.FoldPassCarryZ`** (round 27, M4-A): the caller
    kill-steps and the outer-view kill-steps, at the consumer's `Φ ⊇ Z`. It is all an own outer
    ⊥-wrap at depth along a box/tuple/borrow path owes without a crossing fact
    (`Env.FoldPassCrossOn.wrap`): its covers are carried by `Call.Env.RevealCarry.outerWrapAt` and
    its outer forms by the `outerWrapAtUnc` row of `Call.Env.OuterFormsCarry.touchOpen_TODO`
    (`Env.OuterWrapStepAtDepthF.revealOuter_fp`). -/
def Env.FoldPassKillZ (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ₀ : BC.LftCtx) (Z : Finset Lifetime)
    (Ω Ω' : Env) : Prop :=
  ∀ (L Φ : Nat → Finset Lifetime), (∀ k, L k ⊆ Γ₀.frozen) → (∀ k, Z ⊆ Φ k) →
    Call.Env.KillStepsCarry D Δ L Φ Γ₀ Ω Γ₀ Ω' ∧ Call.Env.KillStepsCarryVW D Δ L Φ Γ₀ Ω Γ₀ Ω'

/-- Proof-only: **`Env.FoldPassCarryZ` without its outer forms** (round 53): what the
    `structWrap` and `norm` fields of `Env.FoldPassCrossOn` owe besides their crossing facts, the
    outer forms being derived (`Env.WrapStepAtDepthF.outerForms_fp`,
    `Env.NormStepAtDepthF.outerForms_fp`). -/
def Env.FoldPassCarryZO (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ₀ : BC.LftCtx) (Z : Finset Lifetime)
    (Ω Ω' : Env) : Prop :=
  ∀ (L Φ : Nat → Finset Lifetime), (∀ k, L k ⊆ Γ₀.frozen) → (∀ k, Z ⊆ Φ k) →
    Call.Env.KillStepsCarry D Δ L Φ Γ₀ Ω Γ₀ Ω' ∧
      Call.Env.RevealCarry D Δ (fun k => L k \ Φ k) Γ₀ Ω Γ₀ Ω' ∧
      Call.Env.KillStepsCarryVW D Δ L Φ Γ₀ Ω Γ₀ Ω'

/-- The owed part and the outer forms give `Env.FoldPassCarryZ`. -/
theorem Env.FoldPassCarryZO.withOuter {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx}
    {Z : Finset Lifetime} {Ω Ω' : Env} (h : Env.FoldPassCarryZO D Δ Γ₀ Z Ω Ω')
    (ho : ∀ L : Nat → Finset Lifetime, Call.Env.OuterFormsCarry D Δ L Γ₀ Ω Γ₀ Ω') :
    Env.FoldPassCarryZ D Δ Γ₀ Z Ω Ω' :=
  fun L Φ hL hΦ => ⟨(h L Φ hL hΦ).1, (h L Φ hL hΦ).2.1, (h L Φ hL hΦ).2.2, ho L⟩

/-- **The covers and the outer forms across an outer ⊥-wrap at depth** (no crossing fact): the
    covers by `Call.Env.RevealCarry.outerWrapAt`, the outer forms by the `outerWrapAtUnc` row of
    `Call.Env.OuterFormsCarry.touchOpen_TODO` (UNKNOWN there). -/
theorem Env.OuterWrapStepAtDepthF.revealOuter_fp {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Tr : Lifetime → Prop} {Ω Ω' : Env} (hwf : Env.WellFormedAndLive D Δ Γ Ω)
    (h : Env.OuterWrapStepAtDepthF D Δ Γ Tr Ω Ω') (hH : Env.OuterWrapCrossH D Δ Ω Ω')
    (hh : Ω'.hidden = Ω.hidden) (ha : Ω'.anchors = Ω.anchors) (L : Nat → Finset Lifetime)
    (Ξ : BC.LftCtx) :
    Call.Env.RevealCarry D Δ L Ξ Ω Ξ Ω' ∧ Call.Env.OuterFormsCarry D Δ L Ξ Ω Ξ Ω' := by
  obtain ⟨i, x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, c, τ_b, A, f', -, -,
    hget, -, hrK, hw, hwfK, hP, hrc, hwP, -, -, -, -, -, -, rfl⟩ := h
  have hD : D.WellFormed := hwf.declsWf
  have hwfv := ((hwfK.foldedField hk).1).weak hD
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hr : EnvRead Ω ⟨i, Q⟩ (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ) := .base hl hrK
  have hw' : EnvWrite Ω ⟨i, Q⟩ (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ)
      (Ω.update i out) := .base hl hw rfl
  exact ⟨Call.Env.RevealCarry.outerWrapAt hD hk hr hw' hwfv hP hrc hwP
      (Env.hctx_congr (fun a => by rw [hh]) (fun q => by rw [ha])),
    Call.Env.OuterFormsCarry.touchOpen_TODO (.outerWrapAtUnc hD hk hr hw' hwfv hP hrc hwP hh ha
      (hH i x root out Q T n _ τs vs ηs ζ φ k hk P c f' τ_b hget hrK hw rfl hrc hwP))⟩

/-- Proof-only: **a step of the fold's own pass in an outer frame**: a write, at a prefix `P` of
    its path, into the binding of a mutable borrow of an outer frame whose initial lifetime is in
    the pass's set `A` (the borrows the pass visits). -/
def Env.FoldPassOwnStep (A : Lifetime → Prop) (Ω Ω' : Env) : Prop :=
  ∃ (i : Nat) (x : String) (root : Value) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
    (τ_p_0 τ_p : BC.Ty) (w : Value) (P R : PathElems) (nv out : Value),
    Ω.curFrame.bindings.length ≤ i ∧ A α₀ ∧ Ω.bindings[i]? = some (.named x, root) ∧
    Read root (P ++ R) (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) ∧ Write root P nv out ∧
    Ω' = Ω.update i out

/-- What a step of the fold's pin pass keeps, without the carry: a reorganization in `Γ₀` keeping
    `sim_inv`, the BC view, the visible dead pins, the hidden lifetimes and the anchor pairs, and
    the caller-frame facts (`Call.Env.FoldPassFramed`). -/
def Env.FoldPassStep0 (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ₀ : BC.LftCtx) (A : Lifetime → Prop)
    (Ω Ω' : Env) : Prop :=
  Reorg D Δ Γ₀ Ω Γ₀ Ω' ∧ Env.SimInvariant D Δ Γ₀ [] Ω' ∧ Ω'.toBC = Ω.toBC ∧
    Env.DeadVisiblePinnedP A Ω' ∧ Ω'.hidden = Ω.hidden ∧ (∀ q, q ∈ Ω'.anchors ↔ q ∈ Ω.anchors) ∧
    Call.Env.FoldPassFramed Ω Ω'

/-- Proof-only (round m5b): **DEAD-RIGHT-F at depth** in the named binding `i` (any frame). Inside
    the field `k` of a folded value `K` read at `Q` along a folded spine, the mutable borrow
    `C = MB(ℓ, α₀, α, τ_p_0, τ_p, w)` at the loan spine `P` of the field is rewritten into the dead
    borrow `DMB(β, τ'_p, τ'_p, τ'_c, τ'_c, some C)` by an LLBCα subtyping at its index (in practice
    Subtype-MutableBorrow-Dead-Right), the new node well formed and valid, the new field re-checked
    against `K`'s field type; the nodes the path crosses have no hard initial lifetime (P37 (b) of the
    write). `Env.FoldDeadRightStep` (`Reorg/FoldDeadRight.lean`) is its current-frame instance. -/
def Env.FoldDeadRightAt (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (i : Nat) (Ω Ω' : Env) :
    Prop :=
  ∃ (x : String) (root out : Value) (Q : PathElems) (T : String) (n : Nat)
    (αs : List (Option Lifetime)) (θ₀ : BC.Ty) (τs : List BC.Ty) (vs : List Value)
    (ηs : List Lifetime) (φ : Bool) (k : Nat) (hk : k < vs.length) (P : PathElems) (f' : Value)
    (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value)
    (β : Option Lifetime) (τ'_p τ'_c : BC.Ty),
    Ω.bindings[i]? = some (.named x, root) ∧ root.FoldedSpineAlong Q ∧
    Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs none φ) ∧
    Write root Q (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs none φ) out ∧
    vs[k].LoanSpineAlong false P ∧ Read vs[k] P (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) ∧
    Write vs[k] P (.deadMutBorrow β τ'_p τ'_p τ'_c τ'_c (some (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)))
      f' ∧
    (∀ P' S y, P = P' ++ S → Read vs[k] P' y → y.hardInitLfts = ∅) ∧
    (∀ Λ, Subtype D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) vs[k] P) Λ
      (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)
      (.deadMutBorrow β τ'_p τ'_p τ'_c τ'_c (some (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)))) ∧
    (Value.deadMutBorrow β τ'_p τ'_p τ'_c τ'_c (some (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))).WellFormed
      D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) vs[k] P) ∧
    (Value.deadMutBorrow β τ'_p τ'_p τ'_c τ'_c
      (some (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))).AllValidLifetimes (Env.hctx Γ Ω) ∧
    (∀ T_d, D.HasTypeDecl T T_d →
      ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
        BC.Subtype D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) f'.toBC
          (T_d.fieldTypesExists n αs τs (ηs.map some))[k]) ∧
    Ω' = Ω.update i out

/-- Proof-only: **the moves of the fold's pass** (round 27, M4-A (b)): what one step of the pass
    rewrites. In an outer frame the pass only pins a dead mutable borrow (PIN), `⊥`-wraps at depth
    (WRAP, `Env.WrapStepAtDepthF`), NORMs at depth (`Env.NormStepAtDepthF`) or (round m5b) rewrites
    a Dead-Right-only mutable borrow into a dead borrow (DEAD-RIGHT-F, `Env.FoldDeadRightAt`);
    every other step
    (the pins of `fold_hide_pinsA`, P-RELAX, P-DEMOTE, P-RETYPE's raise, and the current-frame
    PIN/WRAP/NORM) keeps the outer frames (`cur`). -/
inductive Env.FoldPassMove (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ₀ : BC.LftCtx) :
    Env → Env → Prop where
  | cur {Ω Ω' : Env} : Ω'.outFrames = Ω.outFrames → Env.FoldPassMove D Δ Γ₀ Ω Ω'
  | pin {Ω Ω' : Env} {π : Path} {ℓ : LoanId} {α₀ : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value} :
      EnvRead Ω π (.mutBorrow ℓ α₀ none τ_p_0 τ_p w) →
      EnvWrite Ω π (.pinnedMutBorrow ℓ α₀ none τ_p_0 τ_p w.toBC w) Ω' →
      Env.FoldPassMove D Δ Γ₀ Ω Ω'
  | wrap {Ω Ω' : Env} : Env.WrapStepAtDepthF D Δ Γ₀ Ω Ω' → Env.FoldPassMove D Δ Γ₀ Ω Ω'
  | norm {Ω Ω' : Env} {i : Nat} : Env.NormStepAtDepthF D Δ Γ₀ i Ω Ω' →
      Env.FoldPassMove D Δ Γ₀ Ω Ω'
  | deadRight {Ω Ω' : Env} {i : Nat} : Env.FoldDeadRightAt D Δ Γ₀ i Ω Ω' →
      Env.FoldPassMove D Δ Γ₀ Ω Ω'

/-- Proof-only: **the states the pass reaches from `E`** (R16; restricted round 27, M4-A (b)):
    the reflexive-transitive closure of the pass's own moves (`Env.FoldPassMove`) that keep the
    seven facts of `Env.FoldPassStep0`. Before round 27 it was the closure of *any* `Reorg` in
    `Γ₀` keeping those facts, which over-approximated the pass's trajectory (review r16–18
    item 1); now a reached state differs from `E` in its outer frames only by PIN, WRAP and NORM
    steps. -/
def Env.FoldPassReach (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ₀ : BC.LftCtx) (A : Lifetime → Prop)
    (E : Env) : Env → Prop :=
  Relation.ReflTransGen
    (fun Ω Ω' => Env.FoldPassStep0 D Δ Γ₀ A Ω Ω' ∧ Env.FoldPassMove D Δ Γ₀ Ω Ω') E

/-- Proof-only, **an explicit hypothesis, not a claim** (design v17.8 R8.1 (a′), R8.5; G-17,
    `reports/bc3-assess-g17.md`, `reports/bc3-w1-r15.md`, `reports/bc3-w2-r16.md`): the caller-frame
    carry of the pass's **own** outer-frame steps (`Env.FoldPassOwnStep`) **from the states `R` the
    pass reaches**, at the consumer's `Φ ⊇ Z` (`Env.FoldPassCarryZ`). Current-frame steps carry by
    `Env.FoldPassCarry.of_outFrames_eq` and need nothing. The earlier form (`Env.FoldPassCross`,
    every `sim_inv` state, every `Φ`) was FALSE-as-stated (assessment crate A; `reports/bc3-w2-r16.md`
    §1).
    - `wrap`: an own outer ⊥-wrap at depth along a box/tuple/borrow path has the crossing fact
      `Cross′` for the crossed borrows whose initial lifetime is frozen in `Γ₀` (then the carry is
      `Env.OuterWrapStepAtDepthF.killCarry`), or carries the kill-steps at `Φ ⊇ Z`
      (`Env.FoldPassKillZ`; round 27: its covers and outer forms are not owed,
      `Env.OuterWrapStepAtDepthF.revealOuter_fp`), and in both cases the crossing fact of the
      dead hidden-`α₀` borrows it crosses (`Env.OuterWrapCrossH`, round 28, for the outer
      forms).
    - `structWrap`: an own ⊥-wrap at depth along a structural path not of that form carries.
    - `norm`: an own NORM at depth carries.
    - `deadRight` (round m5b, approved proposal P-a of `reports/bc3-w1-m5.md`): an own outer
      DEAD-RIGHT-F (`Env.FoldDeadRightAt` in an outer binding, at a prefix of the path of a borrow
      of the pass) carries the whole `Env.FoldPassCarryZ` at `Φ ⊇ Z`: the kill-steps, the
      outer-view kill-steps, the covers of the tracked sets and the outer forms. The rewritten
      borrow `C` stops being a live borrow (its rows vanish) and the borrows of its content move
      below the dead borrow's `.bot` child, as WRAP's `⊥` moves them; the crossed caller borrows
      are those of WRAP/NORM. Verdict: **UNKNOWN**, the same open core as `wrap`/`norm` (a crossed
      caller borrow whose initial lifetime is tracked, G-17, `reports/bc3-assess-g17.md` §1.1);
      TRUE-argued for the content moved below `.bot` (as `Env.OuterWrapStepAtDepthF.killCarry`
      for WRAP's `⊥`).

    Round 27 (M4-A): none of the fields owes the frozen hidden lifetimes (`Env.FoldPassCarryZ`),
    and `R` is meant to be the restricted `Env.FoldPassReach` (the pass's own moves). -/
structure Env.FoldPassCrossOpen (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ₀ : BC.LftCtx)
    (A : Lifetime → Prop) (Z : Finset Lifetime) (R : Env → Prop) : Prop where
  wrap : ∀ Ω Ω', R Ω → Env.SimInvariant D Δ Γ₀ [] Ω → Env.FoldPassOwnStep A Ω Ω' →
    Env.OuterWrapStepAtDepthF D Δ Γ₀ (fun _ => False) Ω Ω' →
    (Env.OuterWrapStepAtDepthF D Δ Γ₀ (· ∈ Γ₀.frozen) Ω Ω' ∨ Env.FoldPassKillZ D Δ Γ₀ Z Ω Ω') ∧
      Env.OuterWrapCrossH D Δ Ω Ω'
  structWrap : ∀ Ω Ω', R Ω → Env.SimInvariant D Δ Γ₀ [] Ω → Env.FoldPassOwnStep A Ω Ω' →
    Env.WrapStepAtDepthF D Δ Γ₀ Ω Ω' →
    ¬ Env.OuterWrapStepAtDepthF D Δ Γ₀ (fun _ => False) Ω Ω' →
    Env.FoldPassCarryZO D Δ Γ₀ Z Ω Ω' ∧ Env.OuterWrapCrossH D Δ Ω Ω'
  norm : ∀ (i : Nat) (Ω Ω' : Env), R Ω → Env.SimInvariant D Δ Γ₀ [] Ω →
    Env.FoldPassOwnStep A Ω Ω' → Env.NormStepAtDepthFA D Δ Γ₀ A i Ω Ω' →
    Env.FoldPassCarryZO D Δ Γ₀ Z Ω Ω' ∧ Env.NormCrossH D Δ Ω Ω' ∧
      Env.NormNewFormLive D Δ Γ₀ A i Ω Ω'
  deadRight : ∀ (i : Nat) (Ω Ω' : Env), R Ω → Env.SimInvariant D Δ Γ₀ [] Ω →
    Env.FoldPassOwnStep A Ω Ω' → Ω.curFrame.bindings.length ≤ i →
    Env.FoldDeadRightAt D Δ Γ₀ i Ω Ω' → Env.FoldPassCarryZ D Δ Γ₀ Z Ω Ω'

/-- `Env.FoldPassCrossOpen` with claim 4 of `reports/bc3-inv-normform.md` (`protA`: a hidden
    lifetime of the pass set is protected at every reached state), proved at the producer
    (round 56, `Env.foldPass_normProtA`). -/
structure Env.FoldPassCrossOn (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ₀ : BC.LftCtx)
    (A : Lifetime → Prop) (Z : Finset Lifetime) (R : Env → Prop) : Prop
    extends Env.FoldPassCrossOpen D Δ Γ₀ A Z R where
  protA : ∀ Ω, R Ω → Env.SimInvariant D Δ Γ₀ [] Ω → Env.NormProtA Γ₀ A Ω

/-- The carry component of a step of the pass: from a state reached from `E`, given the crossing
    hypothesis on the states reached from `E`. -/
def Env.FoldPassCarryOn (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ₀ : BC.LftCtx) (A : Lifetime → Prop)
    (Ω Ω' : Env) : Prop :=
  ∀ (E : Env) (Z : Finset Lifetime), Env.FoldPassReach D Δ Γ₀ A E Ω →
    Env.FoldPassCrossOn D Δ Γ₀ A Z (Env.FoldPassReach D Δ Γ₀ A E) →
    Env.FoldPassCarryZ D Δ Γ₀ Z Ω Ω'

/-- What a step of the fold's pin pass keeps (`Env.FoldPassStep0`) and the caller-frame carry,
    given the crossing hypothesis on the reached states (`Env.FoldPassCarryOn`), and the moves it
    is made of (`Env.FoldPassReach`, last conjunct; round 27). -/
def Env.FoldPassStep (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ₀ : BC.LftCtx) (A : Lifetime → Prop)
    (Ω Ω' : Env) : Prop :=
  Reorg D Δ Γ₀ Ω Γ₀ Ω' ∧ Env.SimInvariant D Δ Γ₀ [] Ω' ∧ Ω'.toBC = Ω.toBC ∧
    Env.DeadVisiblePinnedP A Ω' ∧ Ω'.hidden = Ω.hidden ∧ (∀ q, q ∈ Ω'.anchors ↔ q ∈ Ω.anchors) ∧
    Call.Env.FoldPassFramed Ω Ω' ∧ Env.FoldPassCarryOn D Δ Γ₀ A Ω Ω' ∧
    (∀ L Φ : Nat → Finset Lifetime, Env.P3D D L Φ Ω → Env.P3D D L Φ Ω') ∧
    Env.FoldPassReach D Δ Γ₀ A Ω Ω'

theorem Env.FoldPassStep.trans {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx}
    {A : Lifetime → Prop} {Ω Ω' Ω'' : Env} (h : Env.FoldPassStep D Δ Γ₀ A Ω Ω')
    (h' : Env.FoldPassStep D Δ Γ₀ A Ω' Ω'') : Env.FoldPassStep D Δ Γ₀ A Ω Ω'' := by
  obtain ⟨hr, -, ht, -, hh, ha, hf, hc, hp, hR⟩ := h
  obtain ⟨hr', hi', ht', hd', hh', ha', hf', hc', hp', hR'⟩ := h'
  exact ⟨hr.trans hr', hi', ht'.trans ht, hd', hh'.trans hh, fun q => (ha' q).trans (ha q),
    hf.trans hf', fun E Z hE hX => (hc E Z hE hX).trans (hc' E Z (hE.trans hR) hX),
    fun L Φ hP3 => hp' L Φ (hp L Φ hP3), hR.trans hR'⟩

/-- **One move of the pass** with the seven facts of `Env.FoldPassStep0` reaches its target. -/
theorem Env.FoldPassReach.single_move {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx}
    {A : Lifetime → Prop} {Ω Ω' : Env} (h0 : Env.FoldPassStep0 D Δ Γ₀ A Ω Ω')
    (hm : Env.FoldPassMove D Δ Γ₀ Ω Ω') : Env.FoldPassReach D Δ Γ₀ A Ω Ω' :=
  .single ⟨h0, hm⟩

/-- Proof-only: the node rewrites of the pass's PIN, WRAP and NORM: a `⊥`-wrap, a change of a
    borrow's view, a pin. They keep the nodes below (the second component of the pass measure,
    the reserved loans with a current, `Env.rlTrueCount`, is kept). -/
def Value.RlSame (u u' : Value) : Prop :=
  (∃ τ, u' = .bot (some u) τ) ∨
  (∃ ℓ α₀ α α' τ_p_0 τ_p w, u = .mutBorrow ℓ α₀ α τ_p_0 τ_p w ∧
    u' = .mutBorrow ℓ α₀ α' τ_p_0 τ_p w) ∨
  (∃ ℓ α₀ τ_p_0 τ_p w, u = .mutBorrow ℓ α₀ none τ_p_0 τ_p w ∧
    u' = .pinnedMutBorrow ℓ α₀ none τ_p_0 τ_p w.toBC w)

/-- Proof-only: `Ω'` is `Ω` with one node rewritten as in `Value.RlSame`. -/
def Env.RlKept (Ω Ω' : Env) : Prop :=
  ∃ π u u', EnvRead Ω π u ∧ EnvWrite Ω π u' Ω' ∧ Value.RlSame u u'

/-- **P3D across a node rewrite of the pass** (PIN, WRAP, NORM; `Value.RlSame`), the P3D
    component of `Env.FoldPassStep` (round 35; the old P3 form was `reports/bc3-w1-r19.md`). WRAP
    inserts a `⊥` (`Env.P3D.envWrite_bot`). PIN writes a pinned borrow, which no folded spine passes
    (`Env.P3D.envWrite_kill_tuD`). The view change keeps the shape (`Env.P3D.envWrite_same_tuD`),
    and keeps P3D when the new view is tracked only where the borrow already was (`hview`; vacuous
    for NORM's view `none`). -/
theorem Env.P3D.of_rlSame {D : BC.DeclCtx} {L Φ : Nat → Finset Lifetime}
    {Ω Ω' : Env} {π : Path} {u u' : Value} (hP3 : Env.P3D D L Φ Ω)
    (hr : EnvRead Ω π u) (hw : EnvWrite Ω π u' Ω') (hs : Value.RlSame u u')
    (hview : ∀ (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (a : Lifetime)
      (τ_p_0 τ_p : BC.Ty) (w : Value), u = .mutBorrow ℓ α₀ α τ_p_0 τ_p w →
      u' = .mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w → ∀ k, a ∈ L k → a ∉ Φ k →
      (α₀ ∈ L k ∧ α₀ ∉ Φ k) ∨ ∃ b, α = some b ∧ b ∈ L k ∧ b ∉ Φ k) :
    Env.P3D D L Φ Ω' := by
  rcases hs with ⟨τ, rfl⟩ | ⟨ℓ, α₀, α, α', τ_p_0, τ_p, w, rfl, rfl⟩ |
    ⟨ℓ, α₀, τ_p_0, τ_p, w, rfl, rfl⟩
  · exact hP3.envWrite_bot hw (Env.ChainSubTuD.iterate_of_envWrite hr hw rfl rfl)
  · refine hP3.envWrite_same_tuD hr hw Value.walkHeadEq_mutBorrow_tuD
      Value.anchorHeadEq_mutBorrow_tuD Value.walkHeadEq_mutBorrow_tuD
      Value.anchorHeadEq_mutBorrow_tuD (fun k ℓ' α₀' αx τ₁ τ₂ w' he htr => ?_)
      (fun a hl => absurd hl (Value.not_hardLoanAt_tuD
        (Value.not_loanAt_tuD (fun _ _ _ _ _ _ he => by cases he)
          (fun _ _ _ _ _ he => by cases he)) (by exact fun h => h) a))
      (Env.ChainSubTuD.iterate_of_envWrite hr hw rfl rfl)
    simp only [Value.mutBorrow.injEq] at he
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := he
    refine ⟨ℓ, α₀, α, τ_p_0, τ_p, w, rfl, ?_⟩
    rcases htr with h₀ | ⟨a, rfl, hla, hn⟩
    · exact .inl h₀
    · exact hview ℓ α₀ α a τ_p_0 τ_p w rfl rfl k hla hn
  · exact hP3.envWrite_kill_tuD hw
      (fun e hs => by
        cases e with
        | var | deref | loan | cycle | bot | field | ifThenElse =>
          simp [Value.FoldedSpineAlong] at hs)
      (fun _ _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ h => by cases h)
      (Env.ChainSubTuD.iterate_of_envWrite hr hw rfl rfl)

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
    ∃ Ω', Env.FoldPassStep D Δ Γ₀ A Ω Ω' ∧ Ω'.openMbCount < Ω.openMbCount ∧ Env.RlKept Ω Ω' := by
  have hl : Ω.lookup π_b.pos = some root := by simp [Env.lookup, hget]
  have hr : EnvRead Ω π_b (.mutBorrow ℓ α₀ none τ_p_0 τ_p w) := .base hl hrr
  obtain ⟨out, hwv⟩ := read_write_exists hrr (.pinnedMutBorrow ℓ α₀ none τ_p_0 τ_p w.toBC w)
  have hw : EnvWrite Ω π_b (.pinnedMutBorrow ℓ α₀ none τ_p_0 τ_p w.toBC w)
      (Ω.update π_b.pos out) := .base hl hwv rfl
  obtain ⟨hr₁, hinv₁, hto₁⟩ :=
    hinv.pinDeadMutBorrow hget hrr hpa hsub hw (.inr fun h => hnv ⟨x, root, hget, h⟩)
  have hdvp₁ : Env.DeadVisiblePinnedP A (Ω.update π_b.pos out) :=
    hdvp.write_invisible hl hrr hpa hw pin_childAt hnv (fun _ _ _ _ _ h => by cases h)
  have hfr : Call.Env.FoldPassFramed Ω (Ω.update π_b.pos out) :=
    Call.Env.FoldPassFramed.of_write hget hrr hwv (fun _ h => hnv ⟨x, root, hget, h⟩)
      hpa.var_not_mem (fun _ _ _ h => Read.pinned_var h)
  have hhid₁ := EnvWrite.hidden_eq hw hr (by simp only [Value.hidden])
  have hanc₁ := hw.anchors_iff_of_folds hr (by simp [Value.folds])
  have hnvb : ∀ b r, Ω.bindings[π_b.pos]? = some (b, r) → ¬ r.VisibleAlong π_b.projs := by
    intro b r hg hv
    rw [hget] at hg
    cases hg
    exact hnv ⟨x, root, hget, hv⟩
  /- The carry: in the current frame the outer frames are kept, and the target is a `sim_inv`
     state (no KC bridge); in an outer frame, `Call.Env.KillCarry.pin` (w1's Call/Frame producer). -/
  have hcarry : Env.FoldPassCarryOn D Δ Γ₀ A Ω (Ω.update π_b.pos out) := by
    intro _ Z _ _
    by_cases hcur : π_b.pos < Ω.curFrame.bindings.length
    · exact (Env.FoldPassCarry.of_outFrames_eq (Env.outFrames_update_of_lt Ω _ _ hcur) hhid₁
        hanc₁).toZ Z
    · exact Env.FoldPassCarryZ.ofKillCarry fun _ _ _ _ =>
        Call.Env.KillCarry.pin hr hw hnvb hhid₁ hanc₁
  have hP3 : ∀ L Φ : Nat → Finset Lifetime, Env.P3D D L Φ Ω →
      Env.P3D D L Φ (Ω.update π_b.pos out) := fun L Φ h =>
    h.of_rlSame hr hw (.inr (.inr ⟨ℓ, α₀, τ_p_0, τ_p, w, rfl, rfl⟩))
      fun _ _ _ _ _ _ _ _ he => by cases he
  exact ⟨_, ⟨hr₁, hinv₁, hto₁, hdvp₁, hhid₁, hanc₁, hfr, hcarry, hP3,
    .single_move ⟨hr₁, hinv₁, hto₁, hdvp₁, hhid₁, hanc₁, hfr⟩ (.pin hr hw)⟩,
    EnvWrite.openMbCount_pin hget hrr hpa hw,
    ⟨π_b, _, _, hr, hw, .inr (.inr ⟨ℓ, α₀, τ_p_0, τ_p, w, rfl, rfl⟩)⟩⟩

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

/-- **WRAP at a `⊥` region** (`reports/bc3-hcs-design-v17.md` §3.0, §3.2, R6.2): the node of a
    `⊥` region at the `⊥` of the field type (`Value.BotRegionAlong`) is wrapped below a `⊥`
    (`Env.SimInvariant.wrapAtDepthF_outer`), in any frame. The legality comes from the folded
    value's local well-formedness: the field typing, inverted at the `⊥`
    (`BC.SubtypeTF.at_bot_alpha_or_deadRight`, `BC.SubtypeTF.forgettable_of_forgetAt`), makes the node
    forgettable in BC,
    hence in LLBCα (`transportForgettableBackward`). The borrow goes below the `⊥`, so the measure
    decreases. The path to the `⊥` crosses no mutable borrow of the field type related only by
    Subtype-MutableBorrow-Dead-Right along the decomposition WRAP uses
    (`Value.BotRegionNoDeadRight`, a `Value.BotRegionAlong` witness); dead crossed borrows related
    by the congruence Subtype-MutableBorrow are allowed. -/
theorem fold_pass_wrap {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx} {A : Lifetime → Prop}
    {Ω : Env} (hinv : Env.SimInvariant D Δ Γ₀ [] Ω) (hdvp : Env.DeadVisiblePinnedP A Ω)
    {π_b : Path} {x : String} {root : Value} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
    {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hget : Ω.bindings[π_b.pos]? = some (.named x, root))
    (hrr : Read root π_b.projs (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) (hpa : root.PinAlong π_b.projs)
    (hA : A α₀) (hreg : root.BotRegionNoDeadRight D Δ (Env.hctx Γ₀ Ω) π_b.projs) :
    ∃ Ω', Env.FoldPassStep D Δ Γ₀ A Ω Ω' ∧ Ω'.openMbCount < Ω.openMbCount ∧ Env.RlKept Ω Ω' := by
  obtain ⟨Q₀, Q, R, k, T, n, αs?, τs, vs, ηs, φ, T_d, f, u, τk, Ab, hP, hK, hT, hf, hτk, hbot,
    hQ, hsQ, hsR, hnd⟩ := hreg
  have hcons : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
  have hwf : Env.WellFormedAndLive D Δ Γ₀ Ω := hcons ▸ hinv.core.wellFormedAndLive
  have hD : D.WellFormed := hwf.declsWf
  have hhw : Env.HiddenWf Γ₀ Ω := hcons ▸ hinv.hiddenWf
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hl : Ω.lookup π_b.pos = some root := by simp [Env.lookup, hget]
  have hwfRoot := hwf.bindingsWf _ hmem
  rw [hP] at hrr hpa
  have hspine : root.FoldedSpineAlong Q₀ :=
    Value.PinAlong.foldedSpine Q₀ (Value.PinAlong.prefix_of_append Q₀ hpa)
  have hwfK := Value.WellFormed.read_at_spine hK hwfRoot hspine
  obtain ⟨αs, θ₀, rfl⟩ : ∃ αs θ₀, αs? = some (αs, θ₀) := by
    obtain ⟨-, -, hc, -⟩ := hwfK
    cases αs? with
    | none => simp at hc
    | some h => exact ⟨h.1, h.2, rfl⟩
  obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.mp hf
  have hwfK₀ := hwfK
  obtain ⟨T_d', hT', -, -, hτs, -, -, -, hlen, -, hty, hvs, hτwf⟩ := hwfK₀
  cases hT.unique hT'
  simp only [Bool.false_eq_true, if_false, Option.map_some, Option.getD_some] at hlen hty hτk
  have hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length := hlen ▸ hk
  have hτkeq : (T_d.fieldTypesExists n αs τs (ηs.map some))[k] = τk :=
    (List.getElem?_eq_some_iff.mp hτk).2
  have hsubBC : BC.Subtype D Δ.toBC (Env.hctx Γ₀ Ω) (Value.alphaAt (Env.hctx Γ₀ Ω) ∅ root Q₀)
      vs[k].toBC τk := by
    have h := hty trivial k hk hk'
    rw [hτkeq] at h
    exact h
  have hwfk := Values.WellFormed.get hvs k hk
  have hfwf : vs[k].toBC.WellFormed D Δ.toBC := (hwfk.weak hD).toBCWF
  have hKf : Read root (Q₀ ++ [.field k]) vs[k] :=
    hK.append (Read.cons_iff.mpr ⟨vs[k], by simp [Value.childAt, hk], .base rfl rfl⟩)
  have hKu : Read root (Q₀ ++ .field k :: Q) u := by
    have h := hKf.append hQ
    simpa using h
  have hr' : Read root ((Q₀ ++ .field k :: Q) ++ R) (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) := by
    simpa using hrr
  have hpa' : root.PinAlong ((Q₀ ++ .field k :: Q) ++ R) := by simpa using hpa
  obtain ⟨u', hu', hR⟩ := Read.split hr'
  cases Read.det hu' hKu
  have hσQ := Read.structAt_toBC hQ hsQ
  have htf : BC.SubtypeTF D Δ.toBC (Env.hctx Γ₀ Ω)
      (BC.Ty.alphaS (Env.hctx Γ₀ Ω) (Value.alphaAt (Env.hctx Γ₀ Ω) ∅ root Q₀) vs[k].toBC
        (PathElems.toBCS Q)) u.toBC (.bot Ab) := by
    rcases BC.SubtypeTF.at_bot_alpha_or_deadRight hσQ hfwf (hsubBC.toTransFree hD hfwf) hbot with
      h | hdr
    · exact h
    · exact absurd hdr hnd
  have hforgBC := BC.SubtypeTF.forgettable_of_forgetAt (Read.forgetAt_toBC hR hsR)
    (by simp [Value.toBC]) htf
  have hret := Value.alphaS_retarget Q hwfk hsQ
    (BC.LftSet.Retarget.of_mem_or_dead (fun β hβ => .inl hβ))
  have hforgBC' := hforgBC.retargetOr (.inr hret)
  have hKspine : (Value.adt T n false (some (αs, θ₀)) τs vs ηs none φ).FoldedSpineAlong
      (.field k :: Q) :=
    ⟨vs[k], List.getElem?_eq_getElem hk, Value.StructAlong.foldedSpine Q hsQ⟩
  have hcwf := Value.WellFormed.read_at_spine
    (Read.cons_iff.mpr ⟨vs[k], by simp [Value.childAt, hk], hQ⟩) hwfK hKspine
  simp only [Value.alphaAt, List.getElem?_eq_getElem hk] at hcwf
  have hπu : EnvRead Ω ⟨π_b.pos, Q₀ ++ .field k :: Q⟩ u := .base hl hKu
  have hval := hwf.allLive_read_hctx hπu
  have hHL : u.HiddenLive (Env.hctx Γ₀ Ω) := fun η hη =>
    (Env.hctx_live_mem_iff Γ₀ Ω η).mpr (.inr (hπu.hidden_subset η hη))
  have hbotFree : PathElem.bot ∉ (Q₀ ++ .field k :: Q) ++ R := hpa'.bot_not_mem
  have hbu : PathElem.bot ∉ Q₀ ++ .field k :: Q := fun h => hbotFree (List.mem_append_left _ h)
  have hbR : PathElem.bot ∉ R := fun h => hbotFree (List.mem_append_right _ h)
  have hanc : u.AnchorsDead (Env.hctx Γ₀ Ω) :=
    (hKu.anchorsHidden hbu (hhw.2.2.2 _ _ hmem)).anchorsDead
  have hforg := transportForgettableBackward hD hcwf hval rfl hforgBC' hHL hanc
  have huwf : u.toBC.WellFormed D Δ.toBC := hσQ.wellFormed hfwf
  have hcomp : CompatType D u Ab := BC.Compat.bot_right (htf.toSubtype.toCompat hD huwf)
  have hτkwf : τk.WellFormed D Δ.toBC := by
    have h := BC.TypeDecl.fieldTypesExists_wellFormed_of_args hD hT hτs.symm hτwf k hk'
    rwa [hτkeq] at h
  have hAb : Ab.WellFormed D Δ.toBC := BC.Ty.WellFormed.bot_iff.mp (hbot.wellFormed hτkwf)
  have hcA : BC.Compat D Ab (.bot Ab) := BC.Compat.symm (BC.Compat.bot rfl (BC.Compat.reflOld rfl))
  have hbotF : ∀ T_d', D.HasTypeDecl T T_d' →
      ∀ (hk'' : k < (T_d'.fieldTypesExists n αs τs (ηs.map some)).length),
        BC.Ty.StructAt (T_d'.fieldTypesExists n αs τs (ηs.map some))[k] (PathElems.toBCS Q)
          (.bot Ab) ∧
        (T_d'.fieldTypesExists n αs τs (ηs.map some))[k].WellFormed D Δ.toBC := by
    intro T_d' hT'' hk''
    cases hT.unique hT''
    rw [hτkeq]
    exact ⟨hbot, hτkwf⟩
  have hP37 : vs[k].ForgetFreeAlong Q →
      ∀ a ∈ u.hardInitLfts, a ∈ Γ₀.frozen ∨ a ∈ Ω.hidden := by
    intro _ a ha
    rw [hsR.hardInitLfts_eq hR ⟨_, _, _, _, _, _, rfl⟩] at ha
    simp at ha
  obtain ⟨f', hwP⟩ := read_write_exists hQ (.bot (some u) Ab)
  obtain ⟨out, hwK⟩ :=
    read_write_exists hK (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs none φ)
  have hrt : ∀ T_d', D.HasTypeDecl T T_d' →
      ∀ (hk'' : k < (T_d'.fieldTypesExists n αs τs (ηs.map some)).length),
        BC.Subtype D Δ.toBC ((Env.hctx Γ₀ Ω).killOpt none)
          (Value.alphaAt (Env.hctx Γ₀ Ω) ∅ root Q₀) vs[k].toBC
          (T_d'.fieldTypesExists n αs τs (ηs.map some))[k] →
        BC.Subtype D Δ.toBC ((Env.hctx Γ₀ Ω).killOpt none)
          (Value.alphaAt (Env.hctx Γ₀ Ω) ∅ root Q₀) f'.toBC
          (T_d'.fieldTypesExists n αs τs (ηs.map some))[k] := by
    intro T_d' hT'' hk'' hsub'
    cases hT.unique hT''
    rw [hτkeq] at hsub' ⊢
    rcases BC.Subtype.replace_botAt_or_deadRight hD hsub' hfwf hτkwf
        (by simpa only [Value.toBC] using Write.toBC_replaceAt_struct Q hsQ hQ hwP) hbot hcA with
      h | hdr
    · exact h
    · exact absurd hdr hnd
  obtain ⟨hreorg, hinv', hto, hhid, hanc'⟩ := hinv.wrapAtDepthF_outerRt hk hget hspine hK hwK
    hwfK hsQ hQ hwP hrt hcwf hforg hcomp hAb hP37
  have hew : EnvWrite Ω ⟨π_b.pos, Q₀⟩
      (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs none φ) (Ω.update π_b.pos out) :=
    .base hl hwK rfl
  have hdvp' := hdvp.write_noVisibleBelow hew
    (fun e S h => by
      cases e with
      | var | deref | loan | cycle | bot | field | ifThenElse => exact h.elim)
    (fun _ _ _ _ _ h => by cases h)
  have hlt : out.openMbCount < root.openMbCount := by
    have hb0 : PathElem.bot ∉ Q₀ := fun h => hbu (List.mem_append_left _ h)
    have hbQ : PathElem.bot ∉ Q := fun h =>
      hbu (List.mem_append_right _ (List.mem_cons_of_mem _ h))
    have h1 := hwK.openMbCount_add hK hb0 (Value.FoldedSpineAlong.noVml hspine)
    have h2 := hwP.openMbCount_add hQ hbQ (Value.StructAlong.noVml hsQ)
    have h3 := Values.openMbCount_set (x := f') (List.getElem?_eq_getElem hk)
    have h4 := hR.openMbCount_le hbR (Value.ForgetRecAlong.pinAlong R hsR).noVml
    simp only [Value.openMbCount] at h1 h2 h4
    omega
  have hwAll : Write root (Q₀ ++ .field k :: Q) (.bot (some u) Ab) out :=
    Write.append hK (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl rfl hwP) hwK
  have hfr : Call.Env.FoldPassFramed Ω (Ω.update π_b.pos out) :=
    Call.Env.FoldPassFramed.of_write hget hKu hwAll
      (fun _ h => Call.Env.not_visiblePath_field (p := π_b.pos) (Q := Q₀) (.base hl hK) k Q
        ⟨x, root, hget, h⟩)
      (fun hm => hpa'.var_not_mem (List.mem_append_left _ hm))
      (fun _ _ _ h => Read.bot_var h)
  /- The carry: in the current frame the outer frames are kept; in an outer frame, along a
     box/tuple/borrow path, `Env.OuterWrapStepAtDepthF.killCarry` with the crossing fact of the
     tracked crossed borrows (G-17, `Env.FoldPassCrossOn.wrap`); else `Env.FoldPassCrossOn.structWrap`. -/
  have hws : Env.WrapStepAtDepthF D Δ Γ₀ Ω (Ω.update π_b.pos out) :=
    ⟨π_b.pos, x, root, out, Q₀, T, n, αs, θ₀, τs, vs, ηs, none, φ, k, hk, Q, u, Ab, Ab, f',
      hget, hspine, hK, hwK, hwfK, hsQ, hQ, hwP, hbotF, hcA, hcwf, hforg, hcomp, hAb, rfl⟩
  have hcarry : Env.FoldPassCarryOn D Δ Γ₀ A Ω (Ω.update π_b.pos out) := by
    intro _ Z hR hX
    by_cases hcur : π_b.pos < Ω.curFrame.bindings.length
    · exact (Env.FoldPassCarry.of_outFrames_eq (Env.outFrames_update_of_lt Ω _ _ hcur) hhid
        (fun q => by rw [hanc'])).toZ Z
    have hown : Env.FoldPassOwnStep A Ω (Ω.update π_b.pos out) :=
      ⟨π_b.pos, x, root, ℓ, α₀, α, τ_p_0, τ_p, w, Q₀ ++ .field k :: Q, R, _, out,
        Nat.le_of_not_lt hcur, hA, hget, by simpa using hrr, hwAll, rfl⟩
    by_cases hbb : Env.OuterWrapStepAtDepthF D Δ Γ₀ (fun _ => False) Ω (Ω.update π_b.pos out)
    · obtain ⟨hcr | hcz, hH⟩ := hX.wrap Ω _ hR hinv hown hbb
      · exact Env.FoldPassCarryZ.ofKillCarry fun L Φ hL _ =>
          hcr.killCarry hwf hH hhid hanc' L Φ Γ₀ fun k a ha => hL k ha
      · intro L Φ hL hΦ
        obtain ⟨hrv, hof⟩ := hbb.revealOuter_fp hwf hH hhid hanc' L Γ₀
        exact ⟨(hcz L Φ hL hΦ).1, hrv.mono fun _ => Finset.sdiff_subset, (hcz L Φ hL hΦ).2,
          hof⟩
    · obtain ⟨hz, hH⟩ := hX.structWrap Ω _ hR hinv hown hws hbb
      exact hz.withOuter fun L => hws.outerForms_fp hH hhid hanc' L Γ₀
  have hP3 : ∀ L Φ : Nat → Finset Lifetime, Env.P3D D L Φ Ω →
      Env.P3D D L Φ (Ω.update π_b.pos out) := fun L Φ h =>
    h.of_rlSame (π := ⟨π_b.pos, Q₀ ++ .field k :: Q⟩) (.base hl hKu) (.base hl hwAll rfl)
      (.inl ⟨Ab, rfl⟩)
      fun _ _ _ _ _ _ _ _ he => by cases he
  exact ⟨Ω.update π_b.pos out, ⟨hreorg, hinv', hto, hdvp', hhid, fun q => by rw [hanc'], hfr,
    hcarry, hP3, .single_move ⟨hreorg, hinv', hto, hdvp', hhid, fun q => by rw [hanc'], hfr⟩
      (.wrap hws)⟩, Env.openMbCount_update_lt hget hlt,
    ⟨⟨π_b.pos, Q₀ ++ .field k :: Q⟩, u, _, .base hl hKu, .base hl hwAll rfl, .inl ⟨Ab, rfl⟩⟩⟩

/-! ### NORM below a folded value (R6.3) -/

/-- A write at the end of a path keeps it pinnable (the nodes strictly above keep their heads). -/
theorem Write.pinnableAlong_leaf {root out nv : Value} {R : PathElems} {H : Lifetime → Prop}
    (hw : Write root R nv out) (hp : root.PinnableAlong H R) : out.PinnableAlong H R := by
  intro P₁ e P₂ x hR hx hb
  rcases Write.read_cases hw hx with ⟨-, h⟩ | ⟨S, hS, -⟩ | ⟨S, -, hS, old, hold, hwo⟩
  · exact hp P₁ e P₂ x hR h hb
  · have h := congrArg List.length hS
    rw [hR] at h
    simp only [List.length_append, List.length_cons] at h
    omega
  · cases S with
    | nil => exact hS rfl
    | cons e' S => exact hp P₁ e P₂ old hR hold ((Write.pinBlocks_iff hwo).mp hb)

/-- A structural path crosses no node with a hard initial lifetime strictly above its end. -/
theorem Value.StructAlong.hardInit_strict : ∀ (P' : PathElems) {f x : Value} {S : PathElems},
    f.StructAlong (P' ++ S) → S ≠ [] → Read f P' x → x.hardInitLfts = ∅
  | [], f, x, S, hs, hS, hr => by
      cases Read.det hr (.base rfl rfl)
      obtain ⟨e, S', rfl⟩ := List.exists_cons_of_ne_nil hS
      simp only [List.nil_append] at hs
      cases f with
      | tuple _ => rfl
      | box _ => rfl
      | mutBorrow _ _ _ _ _ _ => rfl
      | adt _ _ _ _ _ _ _ _ _ => rfl
      | lit | var | mutLoan | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow | pinnedMutBorrow | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow | resBorrow | activatedResBorrow | cyclicResBorrow | resLoan | activatedResLoan | cyclicResLoan | bot | fnPtr | ifThenElse =>
          cases e with
          | var | deref | loan | cycle | bot | field | ifThenElse => exact hs.elim
  | e :: P', f, x, S, hs, hS, hr => by
      obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hr
      refine Value.StructAlong.hardInit_strict P' (f := c) ?_ hS hcr
      cases f with
      | tuple vs =>
          cases e with
          | field i =>
              obtain ⟨v, hv, h⟩ := hs
              simp only [Value.childAt] at hc
              rw [hc] at hv
              cases hv
              exact h
          | var | deref | loan | cycle | bot | ifThenElse => exact hs.elim
      | box v =>
          cases e with
          | deref =>
              simp only [Value.childAt, Option.some.injEq] at hc
              subst hc
              exact hs
          | var | loan | cycle | bot | field | ifThenElse => exact hs.elim
      | mutBorrow _ _ _ _ _ v =>
          cases e with
          | deref =>
              simp only [Value.childAt, Option.some.injEq] at hc
              subst hc
              exact hs
          | var | loan | cycle | bot | field | ifThenElse => exact hs.elim
      | adt T n cons αs τs vs ηs ζ φ =>
          cases cons with
          | true =>
              cases e with
              | field i =>
                  obtain ⟨v, hv, h⟩ := hs
                  simp only [Value.childAt] at hc
                  rw [hc] at hv
                  cases hv
                  exact h
              | var | deref | loan | cycle | bot | ifThenElse => exact hs.elim
          | false =>
              cases e with
              | var | deref | loan | cycle | bot | field | ifThenElse => exact hs.elim
      | lit | var | mutLoan | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow | pinnedMutBorrow | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow | resBorrow | activatedResBorrow | cyclicResBorrow | resLoan | activatedResLoan | cyclicResLoan | bot | fnPtr | ifThenElse =>
          cases e with
          | var | deref | loan | cycle | bot | field | ifThenElse => exact hs.elim

/-- NORM applies directly at `P` (`reports/bc3-hcs-design-v17.md` R6.3, no LOWER needed): `P`
    goes through the field `k` of a folded value read at `Q₀` and continues along a loan spine
    `Q` inside the field (`Value.LoanSpineAlong`, R9.2 (ii); across an activated reserved borrow
    or loan the borrow is dead), whose nodes strictly above the end
    have their hard initial lifetimes in `H` (at a forgettability-free position); the field with
    `nv` written at `Q` is typed by the field type. -/
def Value.NormReadyAlong (D : BC.DeclCtx) (Δ : TyVarCtx) (Γh : BC.LftCtx) (H : Lifetime → Prop)
    (root : Value) (P : PathElems) (nv : Value) : Prop :=
  ∃ (Q₀ : PathElems) (k : Nat) (Q : PathElems) (T : String) (n : Nat)
    (αs : List (Option Lifetime)) (θ₀ : BC.Ty) (τs : List BC.Ty) (vs : List Value)
    (ηs : List Lifetime) (ζ : Option Lifetime) (φ : Bool) (f f' : Value) (act : Bool),
    P = Q₀ ++ .field k :: Q ∧
    Read root Q₀ (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ) ∧ vs[k]? = some f ∧
    f.LoanSpineAlong act Q ∧
    (act = true → ∃ (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty)
      (w : Value), Read f Q (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) ∧ BC.LftDead Γh α) ∧
    (∀ P' S x, Q = P' ++ S → S ≠ [] → Read f P' x → f.ForgetFreeAlong P' →
      ∀ a ∈ x.hardInitLfts, H a) ∧ Write f Q nv f' ∧
    ∀ T_d, D.HasTypeDecl T T_d →
      ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
        BC.Subtype D Δ.toBC (Γh.killOpt ζ) (Value.alphaAt Γh ∅ root Q₀) f'.toBC
          (T_d.fieldTypesExists n αs τs (ηs.map some))[k]

/-- **NORM applies directly at a dead view**: the field with the borrow at `∅` is a subtype of the
    old field (`BC.SubtypeTF.replaceIn_le` along the loan spine, leaf `&∅ mut ≤ &α mut` for `α`
    dead), so the old field typing re-checks it. -/
theorem Value.normReadyAlong_of_dead {D : BC.DeclCtx} {Δ : TyVarCtx} {Γh : BC.LftCtx}
    {H : Lifetime → Prop} (hD : D.WellFormed) {root : Value} {P Q₀ Q : PathElems} {k : Nat} {T : String} {n : Nat}
    {αs : List (Option Lifetime)} {θ₀ : BC.Ty} {τs : List BC.Ty} {vs : List Value}
    {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool} {f : Value} {ℓ : LoanId}
    {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hwfRoot : root.WellFormed D Δ Γh ∅) (hpa : root.PinAlong P)
    (hrr : Read root P (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) (hP : P = Q₀ ++ .field k :: Q)
    (hK : Read root Q₀ (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ)) (hf : vs[k]? = some f)
    {act : Bool} (hsQ : f.LoanSpineAlong act Q)
    (hH : ∀ P' S x, Q = P' ++ S → S ≠ [] → Read f P' x → f.ForgetFreeAlong P' →
      ∀ a ∈ x.hardInitLfts, H a) (hd : BC.LftDead Γh α) :
    root.NormReadyAlong D Δ Γh H P (.mutBorrow ℓ α₀ none τ_p_0 τ_p w) := by
  obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.mp hf
  subst hP
  have hspine : root.FoldedSpineAlong Q₀ :=
    Value.PinAlong.foldedSpine Q₀ (Value.PinAlong.prefix_of_append Q₀ hpa)
  have hwfK := Value.WellFormed.read_at_spine hK hwfRoot hspine
  obtain ⟨K', hK', hrc⟩ := Read.split hrr
  cases Read.det hK' hK
  obtain ⟨f₀, hf₀, hrc'⟩ := Read.cons_iff.mp hrc
  simp only [Value.childAt, List.getElem?_eq_getElem hk, Option.some.injEq] at hf₀
  subst hf₀
  obtain ⟨f', hwP⟩ := read_write_exists hrc' (.mutBorrow ℓ α₀ none τ_p_0 τ_p w)
  refine ⟨Q₀, k, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, vs[k], f', act, rfl, hK,
    List.getElem?_eq_getElem hk, hsQ, fun _ => ⟨ℓ, α₀, α, τ_p_0, τ_p, w, hrc', hd⟩, hH, hwP,
    fun T_d hT hk' => ?_⟩
  obtain ⟨hwff, hfield⟩ := hwfK.foldedField hk
  obtain ⟨-, hold⟩ := hfield T_d hT hk'
  have hwfσ : vs[k].toBC.WellFormed D Δ.toBC := (hwff.weak hD).toBCWF
  have hrep := Write.toBC_replaceIn Q hsQ hrc' hwP
  have hτp : τ_p.WellFormed D Δ.toBC :=
    (Value.WellFormed.read_at_spine hrc' hwff (Value.LoanSpineAlong.foldedSpine Q hsQ)).2.2.2.2
  have hleaf : ∀ Α, BC.SubtypeTF D Δ.toBC (Γh.killOpt ζ) Α
      (Value.mutBorrow ℓ α₀ none τ_p_0 τ_p w).toBC (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p w).toBC :=
    fun _ => by
      rw [Value.toBC, Value.toBC]
      exact BC.SubtypeTF.mutBorrow_none_le_dead ((BC.Ctx.Le.kill_self Γh ζ).lftDead hd) hτp
  exact BC.Subtype.trans (BC.SubtypeTF.replaceIn_le hrep hwfσ hleaf).toSubtype hold

/-- **NORM applies directly at a dead region** (`reports/bc3-hcs-design-v17.md` R9.2 (i) item 2,
    R10.3 consumer): when the folded value's fields are typed at the empty index
    (`Value.FoldedFieldsLocal`, R9.1 (a) or the carry `Env.FoldedFieldsAtEmpty`) and its field
    type has, at the structural path of the borrow, a mutable borrow whose lifetime is dead, the
    field with the borrow at `∅` re-checks against the field type at `∅`
    (`BC.SubtypeTF.replace_norm_deadRegion`: inversion along the structural path, then
    Subtype-MutableBorrow with `LftGe ∅ β`, the content at the same index `∅`), hence at the
    field's index (`BC.Subtype.retarget_alpha`, `AlphaRetarget.empty`). Merge with `main`: no
    mutable borrow crossed by the path is related only by Subtype-MutableBorrow-Dead-Right
    (`BC.SubtypeTF.DeadRightAlong`), and if the borrow itself is, its current is below its promise
    (Forgettable-MutableBorrow at `∅`). -/
theorem Value.normReadyAlong_of_deadRegion {D : BC.DeclCtx} {Δ : TyVarCtx} {Γh : BC.LftCtx}
    (hD : D.WellFormed) {root : Value} {P Q₀ Q : PathElems} {k : Nat} {T : String} {n : Nat}
    {αs : List (Option Lifetime)} {θ₀ : BC.Ty} {τs : List BC.Ty} {vs : List Value}
    {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool} {f : Value} {ℓ : LoanId}
    {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hwfRoot : root.WellFormed D Δ Γh ∅) (hpa : root.PinAlong P)
    (hrr : Read root P (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) (hP : P = Q₀ ++ .field k :: Q)
    (hK : Read root Q₀ (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ)) (hf : vs[k]? = some f)
    {H : Lifetime → Prop} (hsQ : f.StructAlong Q)
    (hffK : (Value.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ).FoldedFieldsLocal D Δ Γh)
    (hreg : ∀ T_d, D.HasTypeDecl T T_d →
      ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
        ∃ (β : Option Lifetime) (τ'_p τ'_c : BC.Ty),
          BC.Ty.StructAt (T_d.fieldTypesExists n αs τs (ηs.map some))[k] (PathElems.toBCS Q)
            (.mutBorrow β τ'_p τ'_c) ∧ BC.LftDead (Γh.killOpt ζ) β ∧
          ¬ BC.SubtypeTF.DeadRightAlong D Δ.toBC (Γh.killOpt ζ) ∅ f.toBC
            (T_d.fieldTypesExists n αs τs (ηs.map some))[k] (PathElems.toBCS Q) ∧
          (BC.SubtypeTF.OnlyDeadRight D Δ.toBC (Γh.killOpt ζ) ∅ α β τ_p w.toBC τ'_p τ'_c →
            BC.Subtype D Δ.toBC (Γh.killOpt ζ) ∅ w.toBC τ_p)) :
    root.NormReadyAlong D Δ Γh H P (.mutBorrow ℓ α₀ none τ_p_0 τ_p w) := by
  obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.mp hf
  subst hP
  have hspine : root.FoldedSpineAlong Q₀ :=
    Value.PinAlong.foldedSpine Q₀ (Value.PinAlong.prefix_of_append Q₀ hpa)
  have hwfK := Value.WellFormed.read_at_spine hK hwfRoot hspine
  obtain ⟨K', hK', hrc⟩ := Read.split hrr
  cases Read.det hK' hK
  obtain ⟨f₀, hf₀, hrc'⟩ := Read.cons_iff.mp hrc
  simp only [Value.childAt, List.getElem?_eq_getElem hk, Option.some.injEq] at hf₀
  subst hf₀
  obtain ⟨f', hwP⟩ := read_write_exists hrc' (.mutBorrow ℓ α₀ none τ_p_0 τ_p w)
  have hH : ∀ P' S x, Q = P' ++ S → S ≠ [] → Read vs[k] P' x → vs[k].ForgetFreeAlong P' →
      ∀ a ∈ x.hardInitLfts, H a := fun P' S x hPS hS hx _ a ha => by
    rw [Value.StructAlong.hardInit_strict P' (hPS ▸ hsQ) hS hx] at ha
    exact absurd ha (Finset.notMem_empty a)
  refine ⟨Q₀, k, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, vs[k], f', false, rfl, hK,
    List.getElem?_eq_getElem hk, Value.StructAlong.loanSpine Q hsQ, (fun h => by cases h), hH, hwP,
    fun T_d hT hk' => ?_⟩
  obtain ⟨hwff, -⟩ := hwfK.foldedField hk
  have hold : BC.Subtype D Δ.toBC (Γh.killOpt ζ) ∅ vs[k].toBC
      (T_d.fieldTypesExists n αs τs (ηs.map some))[k] :=
    hffK T n αs θ₀ τs vs ηs ζ φ T_d rfl hT k hk hk'
  obtain ⟨β, τ'_p, τ'_c, hτQ, hb, hndr, hdr⟩ := hreg T_d hT hk'
  have hwfσ : vs[k].toBC.WellFormed D Δ.toBC := (hwff.weak hD).toBCWF
  have hrep := Write.toBC_replaceAt_struct Q hsQ hrc' hwP
  have hσQ := Read.structAt_toBC hrc' hsQ
  simp only [Value.toBC] at hrep hσQ
  rcases BC.SubtypeTF.replace_norm_deadRegion hD hσQ hwfσ (hold.toTransFree hD hwfσ) hτQ hb hrep
    with hle | hdra | ⟨hodr, hnpc⟩
  · exact BC.Subtype.retarget_alpha hle.toSubtype BC.AlphaRetarget.empty
  · exact absurd hdra hndr
  · exact absurd (hdr hodr) hnpc

/-- **NORM** (`reports/bc3-hcs-design-v17.md` §3.0, §3.1 step 2, R6.3): a live mutable borrow at
    an invisible pin path (any frame), inside the field of a folded value whose field
    typing accepts the borrow at `∅` (`Value.NormReadyAlong`), gets the current lifetime `∅`
    (`Env.NormStepAtDepthF`). The step keeps the pass's facts and the measure, and leaves the borrow
    dead, invisible and pinnable. -/
theorem fold_pass_norm {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx} {A : Lifetime → Prop}
    {Ω : Env} (hinv : Env.SimInvariant D Δ Γ₀ [] Ω) (hdvp : Env.DeadVisiblePinnedP A Ω)
    {π_b : Path} {x : String} {root : Value} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
    {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hget : Ω.bindings[π_b.pos]? = some (.named x, root))
    (hrr : Read root π_b.projs (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) (hpa : root.PinAlong π_b.projs)
    (hA : A α₀) (hnv : ¬ Ω.VisiblePath π_b) (hpin : Ω.PinnablePath α₀ π_b)
    (hready : root.NormReadyAlong D Δ (Env.hctx Γ₀ Ω)
      (fun a => Ω.curFrame.bindings.length ≤ π_b.pos → a ∈ Γ₀.frozen ∨ a ∈ Ω.hidden)
      π_b.projs (.mutBorrow ℓ α₀ none τ_p_0 τ_p w)) :
    ∃ Ω_n, Env.FoldPassStep D Δ Γ₀ A Ω Ω_n ∧ Ω_n.openMbCount = Ω.openMbCount ∧
      EnvRead Ω_n π_b (.mutBorrow ℓ α₀ none τ_p_0 τ_p w) ∧ ¬ Ω_n.VisiblePath π_b ∧
      Ω_n.PinnablePath α₀ π_b ∧ Env.RlKept Ω Ω_n := by
  obtain ⟨Q₀, k, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, f, f', act, hP, hK, hf, hsQ, hact, hH, hwP,
    hre⟩ := hready
  obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.mp hf
  have hcons : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
  have hwf : Env.WellFormedAndLive D Δ Γ₀ Ω := hcons ▸ hinv.core.wellFormedAndLive
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hl : Ω.lookup π_b.pos = some root := by simp [Env.lookup, hget]
  have hwfRoot := hwf.bindingsWf _ hmem
  have hrr₀ := hrr
  have hpa₀ := hpa
  rw [hP] at hrr₀ hpa₀
  have hspine : root.FoldedSpineAlong Q₀ :=
    Value.PinAlong.foldedSpine Q₀ (Value.PinAlong.prefix_of_append Q₀ hpa₀)
  have hwfK := Value.WellFormed.read_at_spine hK hwfRoot hspine
  have hKf : Read (Value.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ) [.field k] vs[k] :=
    Read.cons_iff.mpr ⟨vs[k], by simp [Value.childAt, hk], .base rfl rfl⟩
  obtain ⟨K', hK', hrc⟩ := Read.split hrr₀
  cases Read.det hK' hK
  obtain ⟨f₀, hf₀, hrc'⟩ := Read.cons_iff.mp hrc
  simp only [Value.childAt, List.getElem?_eq_getElem hk, Option.some.injEq] at hf₀
  subst hf₀
  have hKspine : (Value.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ).FoldedSpineAlong
      (.field k :: Q) :=
    ⟨vs[k], List.getElem?_eq_getElem hk, Value.LoanSpineAlong.foldedSpine Q hsQ⟩
  have hcwf := Value.WellFormed.read_at_spine hrc hwfK hKspine
  simp only [Value.alphaAt, List.getElem?_eq_getElem hk] at hcwf
  obtain ⟨out, hwK⟩ :=
    read_write_exists hK (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ)
  have hP37 : Ω.curFrame.bindings.length ≤ π_b.pos → ∀ P' S x, Q = P' ++ S → Read vs[k] P' x →
      vs[k].ForgetFreeAlong P' → ∀ a ∈ x.hardInitLfts, a ∈ Γ₀.frozen ∨ a ∈ Ω.hidden :=
    fun hout P' S x hPS hx hff a ha => by
      by_cases hS : S = []
      · subst hS
        rw [List.append_nil] at hPS
        subst hPS
        cases Read.det hx hrc'
        simp [Value.hardInitLfts] at ha
      · exact hH P' S x hPS hS hx hff a ha hout
  have hact' : act = true → BC.LftDead (Env.hctx Γ₀ Ω) α := fun h => by
    obtain ⟨ℓ', α₀', α', τ_p_0', τ_p', w', hr', hd⟩ := hact h
    have he := Read.det hr' hrc'
    simp only [Value.mutBorrow.injEq] at he
    obtain ⟨-, -, rfl, -⟩ := he
    exact hd
  have hstep : Env.NormStepAtDepthF D Δ Γ₀ π_b.pos Ω (Ω.update π_b.pos out) :=
    ⟨x, root, out, Q₀, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, Q, ℓ, α₀, α, τ_p_0, τ_p,
      w, f', act, hget, hspine, hK, hwK, hwfK, hsQ, hact', hrc', hwP, hP37, hcwf, hre, rfl⟩
  have hstepA : Env.NormStepAtDepthFA D Δ Γ₀ A π_b.pos Ω (Ω.update π_b.pos out) :=
    ⟨x, root, out, Q₀, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, Q, ℓ, α₀, α, τ_p_0, τ_p,
      w, f', act, hA, hget, hspine, hK, hwK, hwfK, hsQ, hact', hrc', hwP, hP37, hcwf, hre, rfl⟩
  obtain ⟨hreorg, hinv', hto, hhid, hanc⟩ := hstep.simInvariant_outer hinv
  have hew : EnvWrite Ω ⟨π_b.pos, Q₀⟩
      (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ) (Ω.update π_b.pos out) :=
    .base hl hwK rfl
  have hdvp' := hdvp.write_noVisibleBelow hew
    (fun e S h => by
      cases e with
      | var | deref | loan | cycle | bot | field | ifThenElse => exact h.elim)
    (fun _ _ _ _ _ h => by cases h)
  -- the whole write, at the borrow
  have hwK₁ : Write (Value.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ) (.field k :: Q)
      (.mutBorrow ℓ α₀ none τ_p_0 τ_p w) (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ) :=
    .fieldAdt rfl (List.getElem?_eq_getElem hk) rfl rfl hwP
  have hwAll : Write root π_b.projs (.mutBorrow ℓ α₀ none τ_p_0 τ_p w) out := by
    rw [hP]
    exact Write.append hK hwK₁ hwK
  have hlt : out.openMbCount = root.openMbCount := by
    have h := hwAll.openMbCount_add hrr hpa.bot_not_mem hpa.noVml
    simp only [Value.openMbCount] at h
    omega
  have hl' : (Ω.update π_b.pos out).lookup π_b.pos = some out := Env.lookup_update_self hl
  have hget' : (Ω.update π_b.pos out).bindings[π_b.pos]? = some (.named x, out) := by
    rw [Env.bindings_update Ω π_b.pos out hget]
    simp [(List.getElem?_eq_some_iff.mp hget).1]
  have hfr : Call.Env.FoldPassFramed Ω (Ω.update π_b.pos out) :=
    Call.Env.FoldPassFramed.of_write hget hrr hwAll (fun _ h => hnv ⟨x, root, hget, h⟩)
      hpa.var_not_mem (fun _ _ _ h => Read.mutBorrow_var h)
  have hcarry : Env.FoldPassCarryOn D Δ Γ₀ A Ω (Ω.update π_b.pos out) := by
    intro _ Z hR hX
    by_cases hcur : π_b.pos < Ω.curFrame.bindings.length
    · exact (Env.FoldPassCarry.of_outFrames_eq (Env.outFrames_update_of_lt Ω _ _ hcur) hhid
        (fun q => by rw [hanc])).toZ Z
    · obtain ⟨hz, hcr, hnl⟩ := hX.norm π_b.pos Ω _ hR hinv
        ⟨π_b.pos, x, root, ℓ, α₀, α, τ_p_0, τ_p, w, π_b.projs, [], _, out,
          Nat.le_of_not_lt hcur, hA, hget, by simpa using hrr, hwAll, rfl⟩ hstepA
      exact hz.withOuter fun L => Env.NormStepAtDepthF.outerForms_fp hstepA hcr
        (Env.NormNewForm.of_parts hinv (hX.protA Ω hR hinv) hnl) hhid hanc L
  have hP3 : ∀ L Φ : Nat → Finset Lifetime, Env.P3D D L Φ Ω →
      Env.P3D D L Φ (Ω.update π_b.pos out) := fun L Φ h =>
    h.of_rlSame (.base hl hrr) (.base hl hwAll rfl)
      (.inr (.inl ⟨ℓ, α₀, α, none, τ_p_0, τ_p, w, rfl, rfl⟩))
      fun _ _ _ _ _ _ _ _ he => by cases he
  refine ⟨Ω.update π_b.pos out, ⟨hreorg, hinv', hto, hdvp', hhid, fun q => by rw [hanc], hfr,
    hcarry, hP3, .single_move ⟨hreorg, hinv', hto, hdvp', hhid, fun q => by rw [hanc], hfr⟩
      (.norm hstep)⟩, ?_, .base hl' hwAll.readback, ?_, ?_,
    ⟨π_b, _, _, .base hl hrr, .base hl hwAll rfl,
      .inr (.inl ⟨ℓ, α₀, α, none, τ_p_0, τ_p, w, rfl, rfl⟩)⟩⟩
  · exact Env.openMbCount_update_eq hget hlt
  · intro hvis
    have hπ : π_b = (⟨π_b.pos, Q₀⟩ : Path) ++ (.field k :: Q) := by
      cases π_b
      simp only at hP
      simp [HAppend.hAppend, hP]
    rw [hπ] at hvis
    exact ((hew.visiblePath_append _).mp hvis).2.elim
  · obtain ⟨x', root', hget₀, hpal⟩ := hpin
    rw [hget] at hget₀
    cases hget₀
    refine ⟨x, out, hget', ?_⟩
    rw [Env.chain_congr hhid hanc]
    exact hwAll.pinnableAlong_leaf hpal

/-- A position pinnable for `α₀` lies inside no folded value hiding `α₀` or its chain. -/
theorem Env.PinnablePath.not_insideFoldedHidingChain {Ω : Env} {α₀ : Lifetime} {π : Path}
    (hp : Ω.PinnablePath α₀ π) : ¬ Ω.InsideFoldedHidingChain π α₀ := by
  rintro ⟨π_f, e, S, Tau, n, αs, τs, υs, ηs, ζ, φ, hpos, hprojs, hrf, hm⟩
  obtain ⟨x, root, hget, hpin⟩ := hp
  cases hrf with
  | base hl hread =>
      have hl' : Ω.lookup π_f.pos = some root := by simp [Env.lookup, hpos, hget]
      cases hl.symm.trans hl'
      refine hpin π_f.projs e S _ hprojs hread ?_
      rcases hm with hm | ⟨η, hη, hc⟩
      · exact ⟨α₀, by simpa [Value.ownHidden, Value.foldInfo] using hm, .inl rfl⟩
      · exact ⟨η, by simpa [Value.ownHidden, Value.foldInfo] using hη, .inr hc⟩

end BorrowCheck.LLBCA

end
