module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldEvidence
public import BorrowCheck.LLBCA.Proofs.Typing.BotRegionPin
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.RetargetOne
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.LandingFwd224
public import BorrowCheck.BC.Proofs.StructPathInv
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.FoldedFieldsAtEmpty
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.PinCarry
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.KitRetype
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.OuterRevealedTransport
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.OutOffset
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.ReorgFF487
public import BorrowCheck.LLBCA.Proofs.ProtWP2
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.TrackedUncrossableDSame
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldPassForms
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldPassActDefs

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
  | .tuple vs | .adt _ _ _ _ _ vs _ _ _ | .variants _ _ _ vs _ => Values.openMbCount vs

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
  | @fieldVariants v v_n out υ_f υ' T n τs υs V f projs Pi hv hlookup hP hout hinner ih =>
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

/- `Value.NoVmlAlong` is defined in `FoldPassActDefs.lean` (round m152A: moved there unchanged). -/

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
      | variants T n τs vs V =>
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
      | lit | var | mutLoan | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow | pinnedMutBorrow | virtualMutLoan | shrBorrow | deadShrBorrow | resBorrow | activatedResBorrow | cyclicResBorrow | resLoan | activatedResLoan | cyclicResLoan | bot | fnPtr | ifThenElse | variants =>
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
  | fieldTuple hv hget hP _ ih | fieldAdt hv hget hP _ ih | fieldVariants hv hget hP _ ih =>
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
  | @fieldVariants v v_n out υ_f υ' T n τs υs V f projs Pi hv hlookup hP hout _ ih =>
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
  | bot | deadMutBorrow | deadShrBorrow | var | derefBox | pinnedMutBorrow | cyclicMutBorrow | virtualMutLoan | fakeMutLoan | shrLoan | activatedResBorrow | resLoan | activatedResLoan | cyclicResLoan | ifThenElse | fieldTuple | fieldAdt | fieldVariants => simp_all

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

/-- Proof-only (round m169A, O1 of `reports/bc3-wC-m165.md`): the **generalized `⊥`-region
    witness of WRAP at the folded value read at `Q₀`**. `P` goes through the field `k` of the
    unanchored folded value `K` read at `Q₀`, whose field type has a `⊥` at the structural path `Q`
    (the wrapped node `u` is read there), and continues below `u` along `R₁ ++ R₂`: `R₁` follows
    the recursion of `Forgettable` (`Value.ForgetRecAlong`) to a node `v` that is either the end of
    `P` (`R₂ = []`) or a **folded value**, from which `R₂` is any path (the callers' `P` is a pin
    path). The decomposition crosses no mutable borrow of the field type related to the field only
    by Subtype-MutableBorrow-Dead-Right (`BC.SubtypeTF.DeadRightAlong`, at the folded value's
    index), which does not compare the contents: the premise of the field retyping of WRAP
    (`BC.SubtypeTF.at_bot_alpha_or_deadRight`, `BC.Subtype.replace_botAt_or_deadRight`). The
    field value `f` and the path `Q` satisfy the side condition `S` (the pass's selection).
    Before round m169A `R₂` was always `[]`, which made the fold of the witness the innermost fold
    above the subject (`Value.botRegion_fold_innermost_m165C`) and excluded the keeping WRAP of
    m165C's crates KFF / KFFC (the `⊥` of an outer fold above an inner one). -/
def Value.BotRegionNoDeadRightAt (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (root : Value)
    (P Q₀ : PathElems) (S : Value → PathElems → Prop) : Prop :=
  ∃ (Q R₁ R₂ : PathElems) (k : Nat) (T : String) (n : Nat) (αs? : Option AdtHeader)
    (τs : List BC.Ty) (vs : List Value) (ηs : List Lifetime) (φ : Bool) (T_d : BC.TypeDecl)
    (f u v : Value) (τk A : BC.Ty),
    P = Q₀ ++ .field k :: (Q ++ (R₁ ++ R₂)) ∧
    Read root Q₀ (.adt T n false αs? τs vs ηs none φ) ∧ D.HasTypeDecl T T_d ∧
    vs[k]? = some f ∧
    (T_d.fieldTypesExists n ((αs?.map Prod.fst).getD []) τs (ηs.map some))[k]? = some τk ∧
    BC.Ty.StructAt τk (PathElems.toBCS Q) (.bot A) ∧
    Read f Q u ∧ f.StructAlong Q ∧ u.ForgetRecAlong R₁ ∧ Read u R₁ v ∧
    (R₂ = [] ∨ ∃ (T' : String) (n' : Nat) (h' : Option AdtHeader) (τs' : List BC.Ty)
      (vs' : List Value) (ηs' : List Lifetime) (ζ' : Option Lifetime) (φ' : Bool),
      v = .adt T' n' false h' τs' vs' ηs' ζ' φ') ∧
    ¬ BC.SubtypeTF.DeadRightAlong D Δ.toBC Γ (Value.alphaAt Γ ∅ root Q₀) f.toBC τk
      (PathElems.toBCS Q) ∧
    S f Q

/-- Proof-only: `P` reaches a `⊥` region through some generalized witness
    (`Value.BotRegionNoDeadRightAt`, no side condition `S`; round m169A). -/
def Value.BotRegionNoDeadRight (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (root : Value)
    (P : PathElems) : Prop :=
  ∃ Q₀, root.BotRegionNoDeadRightAt D Δ Γ P Q₀ fun _ _ => True

/-! ### The fold of an old `⊥`-region witness is innermost (m165C, ported in round m169A) -/

/-- The child of a forget-recursion path's first step continues it. -/
theorem Value.ForgetRecAlong.cons_child_m165C {f : Value} {e : PathElem} {P : PathElems}
    (h : f.ForgetRecAlong (e :: P)) {c : Value} (hc : f.childAt e = some c) :
    c.ForgetRecAlong P := by
  cases f with
  | tuple vs =>
      cases e with
      | field i =>
          obtain ⟨v, hv, hs⟩ := h
          simp only [Value.childAt] at hc
          rw [hc] at hv
          cases hv
          exact hs
      | var | deref | loan | cycle | bot | ifThenElse => exact (show False from h).elim
  | box d =>
      cases e with
      | deref =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          exact h
      | var | loan | cycle | bot | field | ifThenElse => exact (show False from h).elim
  | mutBorrow ℓ a₀ a p0 p d =>
      cases e with
      | deref =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          exact h
      | var | loan | cycle | bot | field | ifThenElse => exact (show False from h).elim
  | adt T n cb hd τs vs ηs ζ φ =>
      cases cb with
      | true =>
          cases e with
          | field i =>
              obtain ⟨v, hv, hs⟩ := h
              simp only [Value.childAt] at hc
              rw [hc] at hv
              cases hv
              exact hs
          | var | deref | loan | cycle | bot | ifThenElse => exact (show False from h).elim
      | false =>
          cases e with
          | var | deref | loan | cycle | bot | field | ifThenElse => exact (show False from h).elim
  | fakeMutLoan g d =>
      cases e with
      | loan =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          exact h
      | var | deref | cycle | bot | field | ifThenElse => exact (show False from h).elim
  | shrLoan vis ℓ a d =>
      cases e with
      | loan =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          exact h
      | var | deref | cycle | bot | field | ifThenElse => exact (show False from h).elim
  | lit | var | mutLoan | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow | pinnedMutBorrow | virtualMutLoan | shrBorrow | deadShrBorrow | resBorrow | activatedResBorrow | cyclicResBorrow | resLoan | activatedResLoan | cyclicResLoan | bot | fnPtr | ifThenElse | variants =>
      cases e with | var | deref | loan | cycle | bot | field | ifThenElse => exact (show False from h).elim

/-- A structural step followed by a forget-rec path is a forget-rec path, and the child of a
    structural path's first step continues it. -/
theorem Value.StructAlong.cons_forgetRec_m165C {f : Value} {e : PathElem} {Q P : PathElems}
    (h : f.StructAlong (e :: Q)) {c : Value} (hc : f.childAt e = some c)
    (hP : c.ForgetRecAlong P) : c.StructAlong Q ∧ f.ForgetRecAlong (e :: P) := by
  cases f with
  | tuple vs =>
      cases e with
      | field i =>
          obtain ⟨v, hv, hs⟩ := h
          simp only [Value.childAt] at hc
          rw [hc] at hv
          cases hv
          exact ⟨hs, c, hc, hP⟩
      | var | deref | loan | cycle | bot | ifThenElse => exact (show False from h).elim
  | box d =>
      cases e with
      | deref =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          exact ⟨h, hP⟩
      | var | loan | cycle | bot | field | ifThenElse => exact (show False from h).elim
  | mutBorrow ℓ a₀ a p0 p d =>
      cases e with
      | deref =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          exact ⟨h, hP⟩
      | var | loan | cycle | bot | field | ifThenElse => exact (show False from h).elim
  | adt T n cb hd τs vs ηs ζ φ =>
      cases cb with
      | true =>
          cases e with
          | field i =>
              obtain ⟨v, hv, hs⟩ := h
              simp only [Value.childAt] at hc
              rw [hc] at hv
              cases hv
              exact ⟨hs, c, hc, hP⟩
          | var | deref | loan | cycle | bot | ifThenElse => exact (show False from h).elim
      | false =>
          cases e with
          | var | deref | loan | cycle | bot | field | ifThenElse => exact (show False from h).elim
  | lit | var | mutLoan | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow | pinnedMutBorrow | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow | resBorrow | activatedResBorrow | cyclicResBorrow | resLoan | activatedResLoan | cyclicResLoan | bot | fnPtr | ifThenElse | variants =>
      cases e with | var | deref | loan | cycle | bot | field | ifThenElse => exact (show False from h).elim

/-- `Q ++ R` of a structural path `Q` followed by a forget-rec path `R` is a forget-rec path. -/
theorem Value.StructAlong.forgetRec_append_m165C : ∀ (Q : PathElems) {f u : Value}
    {R : PathElems}, f.StructAlong Q → Read f Q u → u.ForgetRecAlong R →
    f.ForgetRecAlong (Q ++ R)
  | [], f, u, R, _, hr, hR => by
      obtain rfl := Read.det hr (.base rfl rfl)
      exact hR
  | e :: Q, f, u, R, hs, hr, hR => by
      obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
      have hsc : c.StructAlong Q := (Value.StructAlong.cons_forgetRec_m165C (P := []) hs hc trivial).1
      exact (Value.StructAlong.cons_forgetRec_m165C hs hc
        (Value.StructAlong.forgetRec_append_m165C Q hsc hrc hR)).2

/-- A forget-rec path enters no field of a folded value. -/
theorem Value.ForgetRecAlong.no_foldedField_m165C : ∀ (A : PathElems) {f x : Value} {k : Nat}
    {B : PathElems}, f.ForgetRecAlong (A ++ .field k :: B) → Read f A x →
    ∀ (T : String) (n : Nat) (h : Option AdtHeader) (τs : List BC.Ty) (vs : List Value)
      (ηs : List Lifetime) (ζ : Option Lifetime) (φ : Bool),
      x ≠ .adt T n false h τs vs ηs ζ φ
  | [], f, x, k, B, hs, hr => by
      obtain rfl := Read.det hr (.base rfl rfl)
      intro T n h τs vs ηs ζ φ he
      subst he
      exact hs
  | e :: A, f, x, k, B, hs, hr => by
      obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
      exact Value.ForgetRecAlong.no_foldedField_m165C A
        (Value.ForgetRecAlong.cons_child_m165C hs hc) hrc

/-- **The fold of an old `⊥`-region decomposition is the innermost fold above the subject**
    (m165C, kernel-checked in `Tests/M165CInnermostScratch.lean`): with the data of the witness
    before round m169A (`f` the field, `Q` structural to the wrapped node `u`, `R` forget-rec
    below it), no folded value read inside the field has one of its fields entered by `Q ++ R`.
    This is why the generalized witness `Value.BotRegionNoDeadRightAt` lets `R₁` end at a folded
    value. -/
theorem Value.botRegion_fold_innermost_m165C {f u : Value} {Q R : PathElems}
    (hQ : f.StructAlong Q) (hr : Read f Q u) (hR : u.ForgetRecAlong R)
    {A : PathElems} {k : Nat} {B : PathElems} {x : Value} (hA : Q ++ R = A ++ .field k :: B)
    (hx : Read f A x) (T : String) (n : Nat) (h : Option AdtHeader) (τs : List BC.Ty)
    (vs : List Value) (ηs : List Lifetime) (ζ : Option Lifetime) (φ : Bool) :
    x ≠ .adt T n false h τs vs ηs ζ φ :=
  Value.ForgetRecAlong.no_foldedField_m165C A
    (hA ▸ Value.StructAlong.forgetRec_append_m165C Q hQ hr hR) hx T n h τs vs ηs ζ φ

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
  | fieldVariants hv hlookup hP _ ih =>
      intro Α hwf hs
      subst hv hP
      obtain ⟨hi, hget⟩ := List.getElem?_eq_some_iff.mp hlookup
      subst hget
      obtain ⟨c, hc, hcs⟩ := hs
      rw [hlookup] at hc
      cases hc
      simpa only [Value.alphaAt, hlookup] using ih (Values.WellFormed.get hwf.2.2 _ hi) hcs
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
      | lit | var | mutLoan | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow | pinnedMutBorrow | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow | resBorrow | activatedResBorrow | cyclicResBorrow | resLoan | activatedResLoan | cyclicResLoan | bot | fnPtr | ifThenElse | variants =>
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
      | mutLoan | virtualMutLoan | resLoan | resBorrow | cyclicResLoan | cyclicResBorrow | variants =>
          cases e with
          | var | deref | loan | cycle | bot | field | ifThenElse => exact hs.elim
      | lit | var | tuple | mutBorrow | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow | pinnedMutBorrow | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow | activatedResBorrow | activatedResLoan | box | adt | bot | fnPtr | ifThenElse => rfl

/-- `Value.ForgetRecAlong.hardInitLfts_eq` with the end point a mutable borrow or a folded value
    (round m169A, the generalized witness `Value.BotRegionNoDeadRightAt`). -/
theorem Value.ForgetRecAlong.hardInitLfts_eq_m169A {u m : Value} {R : PathElems}
    (hs : u.ForgetRecAlong R) (hr : Read u R m)
    (hm : (∃ ℓ α₀ α τ_p_0 τ_p v, m = .mutBorrow ℓ α₀ α τ_p_0 τ_p v) ∨
      ∃ T n h τs vs ηs ζ φ, m = .adt T n false h τs vs ηs ζ φ) : u.hardInitLfts = ∅ := by
  rcases hm with hm | ⟨_, _, _, _, _, _, _, _, rfl⟩
  · exact hs.hardInitLfts_eq hr hm
  · cases R with
    | nil =>
        cases hr.det (.base rfl rfl)
        rfl
    | cons e R =>
        cases u with
        | mutLoan | virtualMutLoan | resLoan | resBorrow | cyclicResLoan | cyclicResBorrow | variants =>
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
    (hhid : Ω'.hidden = Ω.hidden) (hanc : ∀ q, q ∈ Ω'.anchors ↔ q ∈ Ω.anchors)
    (hu : Ω'.upConstraints = Ω.upConstraints := by rfl) :
    Env.hctx Γ₀ Ω' = Env.hctx Γ₀ Ω ∧ ∀ a, Env.chain Ω a = Env.chain Ω' a :=
  ⟨Env.hctx_congr (fun x => by rw [hhid]) hanc hu,
    Env.chain_congr_perm (fun x => by rw [hhid]) (fun q => (hanc q).symm)⟩

/-- A step keeping the outer frames, the hidden lifetimes and the anchor pairs carries
    (`Call.Env.KillCarry.of_outFrames_eq`). -/
theorem Env.FoldPassCarry.of_outFrames_eq {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx}
    {Ω Ω' : Env} (hout : Ω'.outFrames = Ω.outFrames) (hhid : Ω'.hidden = Ω.hidden)
    (hanc : ∀ q, q ∈ Ω'.anchors ↔ q ∈ Ω.anchors)
    (hu : Ω'.upConstraints = Ω.upConstraints := by rfl) : Env.FoldPassCarry D Δ Γ₀ Ω Ω' :=
  fun _ _ _ => Call.Env.KillCarry.of_outFrames_eq hout (fun _ ha => hhid ▸ ha)
    (fun q hq => (hanc q).mpr hq)
    (Env.hctx_up_of_sub (le_of_eq hu.symm) (fun x hx => .inl (by rwa [hhid]))
      (fun _ _ hl hnh => ⟨hl, fun h => hnh (by rwa [hhid] at h)⟩))

/-- Proof-only: **the part of the caller-frame carry of a step of the pass that the crossing
    record owes, at ONE family `(L, Φ)`** (round m144A; `Env.FoldPassCarryX` of
    `reports/m142D-part-A.md` cp. 4 (C1), replacing `Env.FoldPassCarryZ`, which quantified over
    every `L ⊆ Γ₀.frozen` and **every** `Φ ⊇ Z` although the consumer reads one `Φ`): the fields
    of `Call.Env.KillCarry` but `frz`. The premise P3-X (`Env.TrackedUncrossableX D L Φ`) is at the
    pass's start (`Env.FoldPassCarryOn`; at every reached state by
    `Env.FoldPassReach.tuX_m144A`). The frozen hidden lifetimes (`Call.Env.FrzCarry`) are carried
    by every step of the pass, from its frame transport and its anchor pairs
    (`Env.FoldPassCarryX.killCarry`), so they are not asked. -/
def Env.FoldPassCarryX (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ₀ : BC.LftCtx)
    (L Φ : Nat → Finset Lifetime) (Ω Ω' : Env) : Prop :=
  Call.Env.KillStepsCarry D Δ L Φ Γ₀ Ω Γ₀ Ω' ∧
    Call.Env.RevealCarry D Δ (fun k => L k \ Φ k) Γ₀ Ω Γ₀ Ω' ∧
    Call.Env.KillStepsCarryVW D Δ L Φ Γ₀ Ω Γ₀ Ω' ∧ Call.Env.OuterFormsCarry D Δ L Γ₀ Ω Γ₀ Ω'

theorem Env.FoldPassCarryX.ofKillCarry {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx}
    {L Φ : Nat → Finset Lifetime} {Ω Ω' : Env} (h : Call.Env.KillCarry D Δ L Φ Γ₀ Ω Γ₀ Ω') :
    Env.FoldPassCarryX D Δ Γ₀ L Φ Ω Ω' :=
  ⟨h.steps, h.reveal, h.stepsV, h.outer⟩

/-- The full carry from the owed part and the frozen hidden lifetimes. -/
theorem Env.FoldPassCarryX.killCarry {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx}
    {L Φ : Nat → Finset Lifetime} {Ω Ω' : Env} (h : Env.FoldPassCarryX D Δ Γ₀ L Φ Ω Ω')
    (hfrz : Call.Env.FrzCarry L Ω Ω') (hanch : Call.Env.AnchCarryP_m155I L Ω Ω') :
    Call.Env.KillCarry D Δ L Φ Γ₀ Ω Γ₀ Ω' :=
  ⟨h.1, h.2.1, hfrz, h.2.2.1, h.2.2.2, hanch⟩

theorem Env.FoldPassCarry.toX {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx} {Ω Ω' : Env}
    (h : Env.FoldPassCarry D Δ Γ₀ Ω Ω') {L Φ : Nat → Finset Lifetime}
    (hL : ∀ k, L k ⊆ Γ₀.frozen) : Env.FoldPassCarryX D Δ Γ₀ L Φ Ω Ω' :=
  Env.FoldPassCarryX.ofKillCarry (h L Φ hL)

theorem Env.FoldPassCarryX.refl {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx}
    {L Φ : Nat → Finset Lifetime} (Ω : Env) : Env.FoldPassCarryX D Δ Γ₀ L Φ Ω Ω :=
  Env.FoldPassCarryX.ofKillCarry (Call.Env.KillCarry.refl Γ₀ Ω)

theorem Env.FoldPassCarryX.trans {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx}
    {L Φ : Nat → Finset Lifetime} {Ω Ω' Ω'' : Env} (h : Env.FoldPassCarryX D Δ Γ₀ L Φ Ω Ω')
    (h' : Env.FoldPassCarryX D Δ Γ₀ L Φ Ω' Ω'') : Env.FoldPassCarryX D Δ Γ₀ L Φ Ω Ω'' := by
  obtain ⟨hs, hr, hv, ho⟩ := h
  obtain ⟨hs', hr', hv', ho'⟩ := h'
  exact ⟨fun k F hF hk => hs' k F hF (hs k F hF hk), hr.trans hr',
    Call.Env.KillStepsCarryV.trans hv hv', ho.trans ho'⟩

/-- Proof-only: **the kill-step part of `Env.FoldPassCarryX`** (round 27, M4-A; per family since
    round m144A): the caller kill-steps and the outer-view kill-steps. It is all an own outer
    ⊥-wrap at depth along a box/tuple/borrow path owes without a crossing fact
    (the former field `Env.FoldPassCrossOn.wrap`, deleted round m175A): its covers are carried by
    `Call.Env.RevealCarry.outerWrapAt` and its outer forms by the `outerWrapAtUnc` row of
    `Call.Env.OuterFormsCarry.touchOpen_TODO` (`Env.OuterWrapStepAtDepthF.revealOuter_fp`). -/
def Env.FoldPassKillX (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ₀ : BC.LftCtx)
    (L Φ : Nat → Finset Lifetime) (Ω Ω' : Env) : Prop :=
  Call.Env.KillStepsCarry D Δ L Φ Γ₀ Ω Γ₀ Ω' ∧ Call.Env.KillStepsCarryVW D Δ L Φ Γ₀ Ω Γ₀ Ω'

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

/-- Proof-only (round m301B, C-DRL (ii) of `reports/bc3-wC-m296.md`): **DEAD-RIGHT-F at depth
    with P37 relaxed to "frozen or hidden"**. As `Env.FoldDeadRightAt`, except that the nodes at
    the prefixes of the rewritten borrow's path, read along a forget-free path of the field, have
    their hard initial lifetimes frozen in `Γ` or hidden in `Ω` (before: none). This is exactly the
    premise `hP37b` of `Env.OuterRevealedCovered.walk` and of `Env.WalkSpineOk`; at crate KD7 the
    crossed caller reservation `RL(true, ℓ1, a, …, c, …)` has hard initial lifetimes `{a, c}`,
    frozen in the callee (m296C `p37_fails`, m299I `kd7_crossed_hard`), so only the relaxed step
    rewrites the Dead-Right-typed borrow below it. The strict `Env.FoldDeadRightAt` is kept: two of
    its readers (`Env.PostWalkStepDRG.revealCarry_m191A`, `Env.FoldDeadRightAt.killCarry_guard_m188B`)
    conclude carries at EVERY tracked family and need the strict conjunct. -/
def Env.FoldDeadRightAtFH_m301B (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (i : Nat)
    (Ω Ω' : Env) : Prop :=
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
    (∀ P' S y, P = P' ++ S → Read vs[k] P' y → vs[k].ForgetFreeAlong P' →
      ∀ a ∈ y.hardInitLfts, a ∈ Γ.frozen ∨ a ∈ Ω.hidden) ∧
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

/-- The strict step is a relaxed one (no hard initial lifetime at all). -/
theorem Env.FoldDeadRightAt.toFH_m301B {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {i : Nat}
    {Ω Ω' : Env} (h : Env.FoldDeadRightAt D Δ Γ i Ω Ω') :
    Env.FoldDeadRightAtFH_m301B D Δ Γ i Ω Ω' := by
  obtain ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, φ, k, hk, P, f', ℓ, α₀, α, τ_p_0, τ_p, w, β,
    τ'_p, τ'_c, hget, hQ, hrK, hwK, hP, hrN, hwP, hhard, hleaf, hxwf, hxal, hre, hΩ⟩ := h
  refine ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, φ, k, hk, P, f', ℓ, α₀, α, τ_p_0, τ_p, w, β,
    τ'_p, τ'_c, hget, hQ, hrK, hwK, hP, hrN, hwP, fun P' S y hS hy _ a ha => ?_, hleaf, hxwf, hxal,
    hre, hΩ⟩
  rw [hhard P' S y hS hy] at ha
  exact absurd ha (Finset.notMem_empty a)

/-- Proof-only (round m172A, G1 of `reports/bc3-wC-m171.md` cp. 2.2): **the guard of an outer
    DEAD-RIGHT-F** from `Ω` to `Ω'` in the named binding `i`: for every decomposition of the step
    (`Env.FoldDeadRightAt`'s write data: the folded value read at `Q`, the field `k`, the rewritten
    borrow at `P`, the new field `f'`), every position the write crosses inside the field passes
    the m22 good-header gate (`Env.CrossAllGood_m171C`). It is stated over every decomposition so
    that it can be decided on the step pair alone (the pass decides it by `by_cases`); the written
    node is a dead borrow, so no node gate is asked. -/
def Env.DrOuterGuard_m172A (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (i : Nat)
    (Ω Ω' : Env) : Prop :=
  ∀ (x : String) (root out : Value) (Q : PathElems) (T : String) (n : Nat)
    (αs : List (Option Lifetime)) (θ₀ : BC.Ty) (τs : List BC.Ty) (vs : List Value)
    (ηs : List Lifetime) (φ : Bool) (k : Nat) (f : Value) (P : PathElems) (f' : Value)
    (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value)
    (β : Option Lifetime) (τ'_p τ'_c : BC.Ty),
    Ω.bindings[i]? = some (.named x, root) →
    Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs none φ) →
    Write root Q (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs none φ) out →
    Ω' = Ω.update i out → vs[k]? = some f → Read f P (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
    Write f P (.deadMutBorrow β τ'_p τ'_p τ'_c τ'_c (some (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))) f' →
    Env.CrossAllGood_m171C D Δ Γ Ω root Q T n αs τs vs ηs k f' P

/-- Proof-only (round m172A, R1′ of `reports/bc3-wC-m171.md` cp. 2.3): **the step from `Ω` to `Ω'`
    in the binding `i` is a GUARDED NORM**: the NORM's own data (`Env.NormStepAt`: the folded value
    read at `Q`, the field `k`, the normed borrow at `P`, the new field `f'`), the normed borrow's
    initial lifetime in the pass set (`A α₀`), and the guard `Env.NormGuard_m171C` AT THAT
    decomposition. Supplied by `fold_pass_norm` (from `Value.NormReadyGuarded_m171C`), in an outer
    frame; the premise of the `norm` field of `Env.FoldPassCrossOpen`.
    Round m188B (m184I cp. 1–2, T1): restated as ONE existential. Before, the guard sat on a second
    existential `(Q, k, P, f')` not tied to the NORM step's own path, so a sibling position passing
    the gates satisfied it at a NORM unguarded at its own path, and the field was not provable. -/
def Env.NormStepGuarded_m172A (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx)
    (A : Lifetime → Prop) (i : Nat) (Ω Ω' : Env) : Prop :=
  ∃ (x : String) (root out : Value) (Q : PathElems) (T : String) (n : Nat)
    (αs : List (Option Lifetime)) (θ₀ : BC.Ty) (τs : List BC.Ty) (vs : List Value)
    (ηs : List Lifetime) (ζ : Option Lifetime) (φ : Bool) (k : Nat) (hk : k < vs.length)
    (P : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty)
    (w f' : Value) (act : Bool),
    A α₀ ∧ Env.NormStepAt D Δ Γ i Ω Ω' x root out Q T n αs θ₀ τs vs ηs ζ φ k hk P ℓ α₀ α τ_p_0
      τ_p w f' act ∧ Env.NormGuard_m171C D Δ Γ Ω root Q T n αs τs vs ηs k f' P

/-- Proof-only (round m175A, W1-s of `reports/bc3-wC-m171.md` cp. 3.2): **a zero-crossing `⊥`-wrap
    at depth given by its field retyping**, in the binding `i`, at the wrapped position `W`
    (`= Q ++ .field k :: P`). As `Env.WrapStepAtDepthF`, but the legality of the field typing is the
    retyping of the field against its declared type (`hrt`-style premise) instead of the own-header
    premise `BC.Ty.StructAt … (⊥ A)`: the keeping step of m168C's KFFO′ and m171C's KFFON (the `⊥` read
    through the type argument of a constructed ADT value, which `BC.Ty.StructAt` does not see, m174C
    class B1). The path `P` crosses no mutable borrow of the field (`Value.ZeroCross_m171C`), and
    the wrapped node's hard initial lifetimes are frozen or hidden on a forget-free path (P37).
    Any frame.
    Round m180B (m174C round 3b, m176C round 8a): the path `P` is a LOAN SPINE of the field
    (`Value.LoanSpineAlong false`: boxes, tuples, mutable borrows, constructed ADT fields, fake
    mutable loans, shared loans, reserved loans, conditionals) whose nodes strictly above the
    wrapped one have no hard initial lifetime (no reserved loan above `c`; on a structural path
    this holds by `Value.StructAlong.hardInit_strict`). Before, `P` was structural
    (`Value.StructAlong`); the generalization is m174C's `Env.WrapStepRtL_m174C`
    (`Tests/M174CWalkScratch.lean`; its P37 at every crossed prefix replaced by the strict clause,
    which the covers of the caller carry need) and takes m176C's crate KSL (a `⊥` leaf below a
    shared loan of the anchor's field, class B3). -/
def Env.WrapStepRtAt_m175A (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (i : Nat)
    (W : PathElems) (Ω Ω' : Env) : Prop :=
  ∃ (x : String) (root out : Value) (Q : PathElems) (T : String) (n : Nat)
    (αs : List (Option Lifetime)) (θ₀ : BC.Ty) (τs : List BC.Ty) (vs : List Value)
    (ηs : List Lifetime) (ζ : Option Lifetime) (φ : Bool) (k : Nat) (hk : k < vs.length)
    (P : PathElems) (c : Value) (τ_b : BC.Ty) (f' : Value),
    W = Q ++ .field k :: P ∧
    Ω.bindings[i]? = some (.named x, root) ∧
    root.FoldedSpineAlong Q ∧ Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ) ∧
    Write root Q (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ) out ∧
    (Value.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ).WellFormed D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) ∧
    vs[k].LoanSpineAlong false P ∧
    (∀ P' S y, P = P' ++ S → S ≠ [] → Read vs[k] P' y → y.hardInitLfts = ∅) ∧
    Read vs[k] P c ∧ Write vs[k] P (.bot (some c) τ_b) f' ∧
    (∀ T_d, D.HasTypeDecl T T_d →
      ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
        BC.Subtype D Δ.toBC ((Env.hctx Γ Ω).killOpt ζ) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q)
          vs[k].toBC (T_d.fieldTypesExists n αs τs (ηs.map some))[k] →
        BC.Subtype D Δ.toBC ((Env.hctx Γ Ω).killOpt ζ) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q)
          f'.toBC (T_d.fieldTypesExists n αs τs (ηs.map some))[k]) ∧
    c.WellFormed D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) vs[k] P) ∧
    Forgettable D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) vs[k] P) false c ∧
    CompatType D c τ_b ∧ BC.Ty.WellFormed D Δ.toBC τ_b ∧
    (vs[k].ForgetFreeAlong P → ∀ a ∈ c.hardInitLfts, a ∈ Γ.frozen ∨ a ∈ Ω.hidden) ∧
    vs[k].ZeroCross_m171C P ∧
    Ω' = Ω.update i out

/-- Proof-only (m171C cp. 3.2, round m175A): **a zero-crossing `⊥`-wrap at depth given by its field
    retyping**, at some binding and position (`Env.WrapStepRtAt_m175A`). -/
def Env.WrapStepRt_m171C (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω Ω' : Env) : Prop :=
  ∃ (i : Nat) (W : PathElems), Env.WrapStepRtAt_m175A D Δ Γ i W Ω Ω'

/-- **P-RELAX at depth** (`reports/bc3-inv-rlrec.md` §6.1): inside the field `k` of a folded value
    `K` read at `Q`, the unanchored folded value at the loan spine `P` has its header
    `(αs₁, τs₁)` re-typed to `(αs'₁, τs'₁)` along the declared variances or by a structure round
    trip (`Env.RelaxHeaderData`), the new header valid, as a generic leaf rewrite
    (`Env.LeafStepAtDepthF`). -/
def Env.RelaxStepAtDepthF (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (i : Nat)
    (Ω Ω' : Env) : Prop :=
  ∃ (x : String) (root out : Value) (Q : PathElems) (T : String) (n : Nat)
    (αs : List (Option Lifetime)) (θ₀ : BC.Ty) (τs : List BC.Ty) (vs : List Value)
    (ηs : List Lifetime) (ζ : Option Lifetime) (φ : Bool) (k : Nat) (hk : k < vs.length)
    (P : PathElems) (T₁ : String) (n₁ : Nat) (αs₁ αs'₁ : List (Option Lifetime))
    (θ₁ : BC.Ty) (τs₁ τs'₁ : List BC.Ty) (vs₁ : List Value) (ηs₁ : List Lifetime)
    (φ₁ : Bool) (T_d₁ : BC.TypeDecl) (f' : Value),
    Ω.bindings[i]? = some (.named x, root) ∧
    root.FoldedSpineAlong Q ∧ Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ) ∧
    Write root Q (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ) out ∧
    (Value.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ).WellFormed D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) ∧
    vs[k].LoanSpineAlong false P ∧
    Read vs[k] P (.adt T₁ n₁ false (some (αs₁, θ₁)) τs₁ vs₁ ηs₁ none φ₁) ∧
    Write vs[k] P (.adt T₁ n₁ false (some (αs'₁, θ₁)) τs'₁ vs₁ ηs₁ none φ₁) f' ∧
    D.HasTypeDecl T₁ T_d₁ ∧
    Env.RelaxHeaderData D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) vs[k] P) T₁ T_d₁ n₁
      αs₁ αs'₁ τs₁ τs'₁ ηs₁ ∧
    (∀ a ∈ αs'₁, BC.LftValid (Env.hctx Γ Ω) a) ∧
    (∀ v ∈ τs'₁, BC.Ty.ValidLifetimes (Env.hctx Γ Ω) v) ∧
    (Ω.curFrame.bindings.length ≤ i → ∀ P' S x, P = P' ++ S → Read vs[k] P' x →
      vs[k].ForgetFreeAlong P' → ∀ a ∈ x.hardInitLfts, a ∈ Γ.frozen ∨ a ∈ Ω.hidden) ∧
    (Value.adt T₁ n₁ false (some (αs₁, θ₁)) τs₁ vs₁ ηs₁ none φ₁).WellFormed D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) vs[k] P) ∧
    (∀ T_d, D.HasTypeDecl T T_d →
      ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
        BC.Subtype D Δ.toBC ((Env.hctx Γ Ω).killOpt ζ) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q)
          f'.toBC (T_d.fieldTypesExists n αs τs (ηs.map some))[k]) ∧
    Ω' = Ω.update i out

/-- Proof-only (m174C, round m177B): **the certificate of an outer RAISE** in the binding `i`, at
    every decomposition of the step as a header rewrite of a fold `K₁` at the loan-spine path `P`
    of the field `k` of the anchor at `Q`:
    1. zero crossing (`Value.ZeroCross_m171C`, the build's form of m174C's `ZeroCross_m174C`, same
       definition): no mutable borrow between the anchor and `K₁`, so no borrow of the binding
       changes content type;
    2. the crossing-path half of F-WKC3′ (relaxed in round m244B, `reports/bc3-wC-m242.md`): the
       anchor's crossing walk reaches `K₁` along `P` at SOME header of `T₁`, not necessarily the
       new one: the raise is a BETWEEN-raise, `old ≤ new` by `Env.RelaxHeaderData`, `new ≤
       assigned` by the field re-check of `Env.RelaxStepAtDepthF`. The former exact form ("raised to
       exactly the assigned arguments") had no reader (the six `Env.RaiseStepOuter_m174C` lemmas
       never read this clause) and refused, with clause 4, the partial raise of the hide-time twin
       of crate KF2P (m240C);
    3. the forgettable ancestors of `K₁` in the field stay forgettable (the `hkeep` premise of
       `Call.Env.KillCarry.of_sameFold_m110A`);
    4. no landing walk is lost (rules out m162's Dead-Right un-burying), in the ANCHOR-LOCAL form
       `Value.RaiseLocal_m224B` since round m224B (a landing walk to a `⊥` from a field of `K₁` at
       its declared type under the old header is, on a prefix, one under the new header; before:
       `∀ S, root.BelowBotD D S → out.BelowBotD D S`, which follows,
       `Value.BelowBotD.write_raise_m224B`): read by (l) to pull the exposure of a borrow back,
       and by the landing transports of (k) (`Env.RaiseStepOuter_m174C.landing_m224B`; the promise
       clause reads deep `⊥` INSIDE a borrow's content, where only the anchor-local form serves);
    Former clause 5 ("no exposed mutable borrow becomes wrap-crossable") was REMOVED in round
    m250A (m242C's N-form `Env.RaiseCertN_m242C`, plan P6): it is FALSE for the partial raise of the
    hide-time twin of crate KF2P (m242C, kernel-checked `kf2p_partial_raise_clause5_fails`: the
    crossed borrow `M2` of the raised fold becomes wrap-crossable), so with it the pass had no
    admissible move there. Its only reader, P3-X across the RAISE (lemma (l)), now takes the
    FAMILY-RELATIVE clause `Env.RaiseNoNewCrossX_m250A`, a conjunct of the move
    (`Env.RaiseStepOuter_m174C`); P3-N across the RAISE needs clause 4 only
    (`Env.RaiseStepOuter_m174C.tuN_m250A`). -/
def Env.RaiseCert_m174C (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (i : Nat)
    (Ω Ω' : Env) : Prop :=
  ∀ (x : String) (root out : Value) (Q : PathElems) (T : String) (n : Nat)
    (αs : List (Option Lifetime)) (θ₀ : BC.Ty) (τs : List BC.Ty) (vs : List Value)
    (ηs : List Lifetime) (ζ : Option Lifetime) (φ : Bool) (k : Nat) (hk : k < vs.length)
    (P : PathElems) (T₁ : String) (n₁ : Nat) (αs₁ αs'₁ : List (Option Lifetime))
    (θ₁ : BC.Ty) (τs₁ τs'₁ : List BC.Ty) (vs₁ : List Value) (ηs₁ : List Lifetime)
    (φ₁ : Bool) (f' : Value),
    Ω.bindings[i]? = some (.named x, root) →
    Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ) →
    Write root Q (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ) out →
    Ω' = Ω.update i out →
    Read vs[k] P (.adt T₁ n₁ false (some (αs₁, θ₁)) τs₁ vs₁ ηs₁ none φ₁) →
    Write vs[k] P (.adt T₁ n₁ false (some (αs'₁, θ₁)) τs'₁ vs₁ ηs₁ none φ₁) f' →
    vs[k].ZeroCross_m171C P ∧
    (∀ T_d, D.HasTypeDecl T T_d →
      ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
        ∃ (αsA : List (Option Lifetime)) (τsA : List BC.Ty),
          Value.StructAtD D false vs[k] (T_d.fieldTypesExists n αs τs (ηs.map some))[k] P
            (.adt T₁ (αsA.map BC.LftVar.ofOpt) τsA)) ∧
    (∀ (P₁ P₂ : PathElems) (y y' : Value) (Α : BC.LftSet) (inside : Bool),
      P = P₁ ++ P₂ → Read vs[k] P₁ y →
      Write y P₂ (.adt T₁ n₁ false (some (αs'₁, θ₁)) τs'₁ vs₁ ηs₁ none φ₁) y' →
      BC.Forgettable D Δ.toBC (Env.hctx Γ.thaw Ω) Α inside y.toBC →
      BC.Forgettable D Δ.toBC (Env.hctx Γ.thaw Ω) Α inside y'.toBC) ∧
    Value.RaiseLocal_m224B D T₁ n₁ αs₁ αs'₁ τs₁ τs'₁ vs₁ ηs₁

/-- Proof-only (m242C, `Tests/M242CStatementsScratch.lean` §A′; ported round m250A): **former
    clause 5, FAMILY-RELATIVE** — at the family `(L, Φ)`, a TRACKED exposed mutable borrow of the
    rewritten binding that is wrap-crossable after the step was wrap-crossable before. The
    untracked crossed borrows (KF2P's `M2`: its initial lifetime and view `'a` are in `Φ_b 0` at the
    build's families) are not constrained. -/
def Env.RaiseNoNewCrossT_m242C (D : BC.DeclCtx) (L Φ : Nat → Finset Lifetime) (i : Nat)
    (Ω Ω' : Env) : Prop :=
  ∀ (x : String) (root out : Value), Ω.bindings[i]? = some (.named x, root) →
    Ω' = Ω.update i out →
    ∀ (d : Nat) (S : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
      (τ_p_0 τ_p : BC.Ty) (w : Value), Read out S (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
      Env.TrackedAtD L Φ d α₀ α → out.ExposedMB D S → out.WrapCrossableAt D S →
      root.WrapCrossableAt D S

/-- Proof-only (round m250A, m242C's plan P6): **the family-relative clause 5 of an outer RAISE,
    at every family whose P3-X holds at the source** (`Env.RaiseNoNewCrossT_m242C`). It is exactly
    what P3-X across the RAISE reads (`Env.RaiseStepOuter_m174C.tuX`) and it is family-free, so the
    move and the reach relation keep no family. At the hide-time twin of KF2P it holds (argued,
    `reports/bc3-wA-m250.md`): a family tracking `'a` at the caller's depth fails P3-X at the
    source (the sibling borrow `M'` of `M2`, also of lifetime `'a`, is exposed and wrap-crossable
    under `K1<A, B>`), and at every other family `M2`, the only borrow newly made wrap-crossable,
    is untracked. -/
def Env.RaiseNoNewCrossX_m250A (D : BC.DeclCtx) (i : Nat) (Ω Ω' : Env) : Prop :=
  ∀ L Φ : Nat → Finset Lifetime, Env.TrackedUncrossableX D L Φ Ω →
    Env.RaiseNoNewCrossT_m242C D L Φ i Ω Ω'

/-- Proof-only (m174C, round m177B): **the outer RAISE move of the fold pass**
    (`Env.FoldPassMove.raise`, round m180B): P-RELAX at depth with its certificate (round m250A:
    the N-form, clauses 1–4) and the family-relative clause 5 (`Env.RaiseNoNewCrossX_m250A`), read
    only by P3-X across the move; to be dropped with P3-X (R5). -/
def Env.RaiseStepOuter_m174C (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (i : Nat)
    (Ω Ω' : Env) : Prop :=
  Env.RelaxStepAtDepthF D Δ Γ i Ω Ω' ∧ Env.RaiseCert_m174C D Δ Γ i Ω Ω' ∧
    Env.RaiseNoNewCrossX_m250A D i Ω Ω'

/-- Proof-only (round m195B, FOLD-LEAF of `reports/bc3-wI-m190.md` cp. 6 round 4′): **every mutable
    borrow of the field `f` crossed by the write `f ↦ f'` at `W` keeps its typing at its promise in
    EVERY context** — m165C's kept form, the form `Call.Env.CrossOwedKeptCarry_m187I.of_kept` takes.
    It contains the build's (K) at every owed class (the stored one, the carry's of every family,
    the dead-borrow crossing fact `Env.WrapCrossHAtCT`): no class, no family, no gate. -/
def Env.CrossKeptAll_m195B (D : BC.DeclCtx) (Δ : TyVarCtx) (f f' : Value) (W : PathElems) :
    Prop :=
  ∀ (P₁ P₂ : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty)
    (w w' : Value), W = P₁ ++ .deref :: P₂ →
    Read f P₁ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) → Read f' P₁ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w') →
    ∀ G : BC.LftCtx, HasType D Δ G ∅ w τ_p → HasType D Δ G ∅ w' τ_p

/-- Proof-only (round m195B, FOLD-LEAF): **the tests of a leaf wrap candidate** — the node `c` read
    at the structural path `W` of the field `k` (value `f`) of the folded value read at `Q₀` is
    wrapped as `⊥(c) : τ_b`, giving the field `f'`:
    1. the wrapped node: `CompatType c τ_b`, `τ_b` well formed, `c` forgettable at its position
       (LLBCα, at the index the field descent assigns it);
    2. (R) the field's re-check: `f'` is a BC subtype of the declared field type, at the folded
       value's index, in `Γ^Ω`;
    3. (K) every crossed mutable borrow keeps its typing in every context
       (`Env.CrossKeptAll_m195B`).
    No test asks the field type to have a `⊥` at `W`: where it has none on `W` the re-check fails
    (a `⊥` type is below no box / borrow / ADT type), so the passing positions are at or BELOW a
    `⊥` of the field type (m190I's "landing reading"; argued, not used). -/
def Env.WrapLeafTest_m195B (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env)
    (root : Value) (Q₀ : PathElems) (T : String) (n : Nat) (αs : List (Option Lifetime))
    (τs : List BC.Ty) (ηs : List Lifetime) (k : Nat) (c : Value) (τ_b : BC.Ty) (f f' : Value)
    (W : PathElems) : Prop :=
  CompatType D c τ_b ∧ BC.Ty.WellFormed D Δ.toBC τ_b ∧
    Forgettable D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q₀) f W) false c ∧
    (∀ T_d, D.HasTypeDecl T T_d →
      ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
        BC.Subtype D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q₀) f'.toBC
          (T_d.fieldTypesExists n αs τs (ηs.map some))[k]) ∧
    Env.CrossKeptAll_m195B D Δ f f' W

/-- Proof-only (round m195B, FOLD-LEAF): **a tested `⊥`-wrap at depth** — inside the field `k` of
    the folded value read at `Q₀` along a folded spine, the node `c` at the structural path `W` is
    wrapped below `⊥ τ_b`, the write passing the leaf tests (`Env.WrapLeafTest_m195B`). Unlike
    `Env.WrapStepAtDepthF` the field type need not have a `⊥` at `W` (the re-check is tested), and
    unlike `Env.WrapStepRtAt_m175A` mutable borrows may be crossed (kept in every context). -/
def Env.WrapStepLeaf_m195B (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω Ω' : Env) : Prop :=
  ∃ (i : Nat) (x : String) (root out : Value) (Q₀ : PathElems) (T : String) (n : Nat)
    (αs : List (Option Lifetime)) (θ₀ : BC.Ty) (τs : List BC.Ty) (vs : List Value)
    (ηs : List Lifetime) (φ : Bool) (k : Nat) (hk : k < vs.length) (W : PathElems) (c : Value)
    (τ_b : BC.Ty) (f' : Value),
    Ω.bindings[i]? = some (.named x, root) ∧
    root.FoldedSpineAlong Q₀ ∧ Read root Q₀ (.adt T n false (some (αs, θ₀)) τs vs ηs none φ) ∧
    Write root Q₀ (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs none φ) out ∧
    vs[k].StructAlong W ∧ Read vs[k] W c ∧ Write vs[k] W (.bot (some c) τ_b) f' ∧
    Env.WrapLeafTest_m195B D Δ Γ Ω root Q₀ T n αs τs ηs k c τ_b vs[k] f' W ∧
    Ω' = Ω.update i out

/-- Proof-only (round m314A, R4 of `reports/bc3-wI-m311.md`): **the crossing record of a
    `⊥`-wrap in the field of a folded value** — one decomposition of the step (the folded value
    read at `Q` of the named binding `i`, its field `k`, the wrapped node `c` at `P`, the new field
    `f'`) and, in an outer frame, the crossing transfer (`Value.CrossTransfer`, every context above
    `Γ^Ω`) of every crossed mutable borrow with a HIDDEN initial lifetime. The guard of the outer
    WRAP that `fold_pass_wrap` tests gives it (`Env.wrapHidKept_of_guard_m311I`,
    `Env.wrapA_noHidCross_m311I`); it is what the reach-tracked V2 carry reads (every V2 subject
    has a hidden initial lifetime). Recorded in the move `Env.FoldPassMove.wrap`. -/
def Env.WrapCrossHid_m311 (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω Ω' : Env) : Prop :=
  ∃ (i : Nat) (x : String) (root out : Value) (Q : PathElems) (T : String) (n : Nat)
    (h : Option AdtHeader) (τs : List BC.Ty) (vs : List Value) (ηs : List Lifetime)
    (ζ : Option Lifetime) (φ : Bool) (k : Nat) (hk : k < vs.length) (P : PathElems) (c : Value)
    (τ_b : BC.Ty) (f' : Value),
    Ω.bindings[i]? = some (.named x, root) ∧ Read root Q (.adt T n false h τs vs ηs ζ φ) ∧
    Write root Q (.adt T n false h τs (vs.set k f') ηs ζ φ) out ∧
    Read vs[k] P c ∧ Write vs[k] P (.bot (some c) τ_b) f' ∧
    (Ω.curFrame.bindings.length ≤ i → ∀ (P₁ P₂ : PathElems) (ℓ : LoanId) (α₀ : Lifetime)
      (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty) (w w' : Value), P = P₁ ++ .deref :: P₂ →
      Read vs[k] P₁ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) → Write w P₂ (.bot (some c) τ_b) w' →
      (α₀ ∈ Ω.hidden → Value.CrossTransfer D Δ (Env.hctx Γ Ω) w w' τ_p) ∧
      (∀ a, α = some a → a ∈ Ω.hidden →
        HasType D Δ ((Env.hctx Γ Ω).killOpt (some a)) ∅ w τ_p →
        HasType D Δ ((Env.hctx Γ Ω).killOpt (some a)) ∅ w' τ_p)) ∧
    Ω' = Ω.update i out

/-- Proof-only (round m314A, R4 of `reports/bc3-wI-m311.md`): **the guard of an outer NORM, at
    the step's own decomposition** — in an outer frame the step is a guarded NORM
    (`Env.NormStepGuarded_m172A` at the trivial pass set). `fold_pass_norm` holds it; recorded in
    the move `Env.FoldPassMove.norm` for the reach-tracked V2 carry. -/
def Env.NormCrossKept_m311 (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (i : Nat)
    (Ω Ω' : Env) : Prop :=
  Ω.curFrame.bindings.length ≤ i → Env.NormStepGuarded_m172A D Δ Γ (fun _ => True) i Ω Ω'

/-- Proof-only (round m314A, R4 of `reports/bc3-wI-m311.md`): **the guard of an outer
    DEAD-RIGHT-F** (`Env.DrOuterGuard_m172A`), in an outer frame. `fold_pass_deadRightF_outer`
    holds it; recorded in the move `Env.FoldPassMove.deadRight` for the reach-tracked V2 carry. -/
def Env.DrOuterGuardO_m311 (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (i : Nat)
    (Ω Ω' : Env) : Prop :=
  Ω.curFrame.bindings.length ≤ i → Env.DrOuterGuard_m172A D Δ Γ i Ω Ω'

/-- Proof-only (round m314A): **the crossing record of an activated W-DR** — one decomposition of
    the step (the activated node `u` read at `Q` of the named binding `i`, its content `c`, the
    node `n` at `P` rewritten into the dead borrow `d`, the new content `c'`) and, in an OUTER
    frame, the kept form (K) of its crossed borrows (`Env.ActCrossKeptT_m131A` at the trivial
    class, in the killed contexts of `Γ^Ω`). `Env.ExitWrapDRStepAct` records (K) in the CURRENT
    frame only (its outer frames carry by the gate of the End exit's step); the fold pass's
    producer `fold_pass_actWrapDR_m185B` has (K) in every frame. Recorded in the move
    `Env.FoldPassMove.actWrapDR` for the reach-tracked V2 carry. -/
def Env.ActWDRKept_m314 (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω Ω' : Env) : Prop :=
  ∃ (i : Nat) (x : String) (root out : Value) (Q : PathElems) (u c c' : Value) (τ_s : BC.Ty)
    (P : PathElems) (n d : Value),
    Ω.bindings[i]? = some (.named x, root) ∧ Read root Q u ∧ Write root Q (u.actSet c') out ∧
    u.actStored = some τ_s ∧ u.childAt .loan = some c ∧ Read c P n ∧ d.DeadWrapOf n ∧
    Write c P d c' ∧
    (Ω.curFrame.bindings.length ≤ i →
      Env.ActCrossKeptT_m131A D Δ (Env.hctx Γ Ω) (fun _ _ => True) c c' P) ∧
    Ω' = Ω.update i out

/-- Proof-only: **the moves of the fold's pass** (round 27, M4-A (b)): what one step of the pass
    rewrites. In an outer frame the pass only pins a dead mutable borrow (PIN), `⊥`-wraps at depth
    (WRAP, `Env.WrapStepAtDepthF`), NORMs at depth (`Env.NormStepAtDepthF`) or (round m5b) rewrites
    a Dead-Right-only mutable borrow into a dead borrow (DEAD-RIGHT-F, `Env.FoldDeadRightAt`);
    every other step
    (the pins of `fold_hide_pinsA`, P-RELAX, P-DEMOTE, P-RETYPE's raise, and the current-frame
    PIN/WRAP/NORM) keeps the outer frames (`cur`). Round m152A (plan P5 of
    `reports/bc3-wD-m147.md`): the End exit's activated `⊥`-wrap (`Env.ExitWrapStepAct`: the
    content of an activated reserved node read along a folded spine, wrapped at a loan-spine
    path, re-checked against the node's stored type), in any frame (`actWrap`); without it a
    live outer-frame subject below an activated node and below no folded value is never
    rewritten (crate KGF, `reports/m142D-part-B.md` §3). The pass's producer
    (`fold_pass_actWrap_m152A`) takes it in the kept form (every crossed borrow keeps its
    typings), so its kill carry reads no row. Round m175A: the retyped zero-crossing `⊥`-wrap
    (`wrapRt`; round m180B: along a loan spine). Round m180B: the outer RAISE (`raise`, a certified
    P-RELAX at depth, any frame), taken only in a chain ending in a `wrapRt` or (round m250A) a
    `wrapLeaf`. -/
inductive Env.FoldPassMove (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ₀ : BC.LftCtx) :
    Env → Env → Prop where
  | cur {Ω Ω' : Env} : Ω'.outFrames = Ω.outFrames → Env.FoldPassMove D Δ Γ₀ Ω Ω'
  /-- Round m314A: the pin path is invisible (`fold_pass_pin`'s premise), recorded for the
      reach-tracked V2 carry (a pin at a visible path would make its content's borrows new
      invisible subjects). -/
  | pin {Ω Ω' : Env} {π : Path} {ℓ : LoanId} {α₀ : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value} :
      EnvRead Ω π (.mutBorrow ℓ α₀ none τ_p_0 τ_p w) →
      EnvWrite Ω π (.pinnedMutBorrow ℓ α₀ none τ_p_0 τ_p w.toBC w) Ω' →
      (∀ b root, Ω.bindings[π.pos]? = some (b, root) → ¬ root.VisibleAlong π.projs) →
      Env.FoldPassMove D Δ Γ₀ Ω Ω'
  /-- Round m314A (R4 of `reports/bc3-wI-m311.md`): with its crossing record
      (`Env.WrapCrossHid_m311`). -/
  | wrap {Ω Ω' : Env} : Env.WrapStepAtDepthF D Δ Γ₀ Ω Ω' → Env.WrapCrossHid_m311 D Δ Γ₀ Ω Ω' →
      Env.FoldPassMove D Δ Γ₀ Ω Ω'
  /-- Round m314A (R4 of `reports/bc3-wI-m311.md`): with its outer-frame guard
      (`Env.NormCrossKept_m311`). -/
  | norm {Ω Ω' : Env} {i : Nat} : Env.NormStepAtDepthF D Δ Γ₀ i Ω Ω' →
      Env.NormCrossKept_m311 D Δ Γ₀ i Ω Ω' → Env.FoldPassMove D Δ Γ₀ Ω Ω'
  /-- Round m314A (R4 of `reports/bc3-wI-m311.md`): with its outer-frame guard
      (`Env.DrOuterGuardO_m311`). -/
  | deadRight {Ω Ω' : Env} {i : Nat} : Env.FoldDeadRightAt D Δ Γ₀ i Ω Ω' →
      Env.DrOuterGuardO_m311 D Δ Γ₀ i Ω Ω' → Env.FoldPassMove D Δ Γ₀ Ω Ω'
  | actWrap {Ω Ω' : Env} : Env.ExitWrapStepAct D Δ Γ₀ Ω Ω' → Env.FoldPassMove D Δ Γ₀ Ω Ω'
  /-- Round m175A (W1-s): a zero-crossing `⊥`-wrap at depth given by its field retyping (round
      m180B: along a loan spine). -/
  | wrapRt {Ω Ω' : Env} : Env.WrapStepRt_m171C D Δ Γ₀ Ω Ω' → Env.FoldPassMove D Δ Γ₀ Ω Ω'
  /-- Round m180B (m174C's round 5, W1-w): an outer RAISE, P-RELAX at depth with its certificate
      (`Env.RaiseStepOuter_m174C`), in any frame. It keeps the measure and is taken only in a
      chain ending in a leaf: a `wrapRt` or (round m250A) a tested `wrapLeaf`
      (`fold_pass_raiseWrap_m180B`). -/
  | raise {Ω Ω' : Env} {i : Nat} : Env.RaiseStepOuter_m174C D Δ Γ₀ i Ω Ω' →
      Env.FoldPassMove D Δ Γ₀ Ω Ω'
  /-- Round m185B (round 8b of `reports/bc3-wC-m179.md`, class A1): the End exit's activated
      W-DR step (a node of an activated node's content rewritten into a dead borrow retaining it,
      LLBCα Subtype-MutableBorrow/SharedBorrow-Dead-Right), in any frame
      (`fold_pass_actWrapDR_m185B`). Round m314A: with its crossing record
      (`Env.ActWDRKept_m314`, (K) in an outer frame). -/
  | actWrapDR {Ω Ω' : Env} : Env.ExitWrapDRStepAct D Δ Γ₀ Ω Ω' →
      Env.ActWDRKept_m314 D Δ Γ₀ Ω Ω' → Env.FoldPassMove D Δ Γ₀ Ω Ω'
  /-- Round m195B (FOLD-LEAF, round 4′ of `reports/bc3-wI-m190.md`): a tested `⊥`-wrap at depth
      at a prefix of the subject's path inside a folded field, in any frame
      (`Env.WrapStepLeaf_m195B`, `fold_pass_wrapLeaf_m195B`). -/
  | wrapLeaf {Ω Ω' : Env} : Env.WrapStepLeaf_m195B D Δ Γ₀ Ω Ω' → Env.FoldPassMove D Δ Γ₀ Ω Ω'

/-- Proof-only: **the states the pass reaches from `E`** (R16; restricted round 27, M4-A (b)):
    the reflexive-transitive closure of the pass's own moves (`Env.FoldPassMove`) that keep the
    seven facts of `Env.FoldPassStep0`. Before round 27 it was the closure of *any* `Reorg` in
    `Γ₀` keeping those facts, which over-approximated the pass's trajectory (review r16–18
    item 1); now a reached state differs from `E` in its outer frames only by PIN, WRAP, NORM,
    DEAD-RIGHT-F, (round m152A) activated-WRAP, (round m175A) retyped-WRAP, (round m180B)
    certified RAISE and (round m195B) tested leaf WRAP steps. -/
def Env.FoldPassReach (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ₀ : BC.LftCtx) (A : Lifetime → Prop)
    (E : Env) : Env → Prop :=
  Relation.ReflTransGen
    (fun Ω Ω' => Env.FoldPassStep0 D Δ Γ₀ A Ω Ω' ∧ Env.FoldPassMove D Δ Γ₀ Ω Ω') E

/-- Proof-only: **the crossing record of the pass's own outer-frame steps** (design v17.8 R8.1
    (a′), R8.5; G-17, `reports/bc3-assess-g17.md`, `reports/bc3-w2-r16.md`): the caller-frame
    carry of the pass's **own** outer-frame steps (`Env.FoldPassOwnStep`) **from the states `R` the
    pass reaches**, at ONE family `(L, Φ)` (`Env.FoldPassCarryX`, round m144A). Current-frame steps
    carry by `Env.FoldPassCarry.of_outFrames_eq` and need nothing; the outer ⊥-wraps carry by
    `Env.FoldPassCarryX.wrapZero_m175A` / `wrapGuarded_m179C` at their producer (`fold_pass_wrap`).
    - `norm`: an own GUARDED outer NORM (`Env.NormStepGuarded_m172A`: the guard at the step's own
      decomposition) carries the whole `Env.FoldPassCarryX`.
    - `deadRight`: an own guarded outer DEAD-RIGHT-F (`Env.FoldDeadRightAt` in an outer binding,
      `Env.DrOuterGuard_m172A`) carries the whole `Env.FoldPassCarryX`.

    Round m188B (m184I cp. 1–2): **both fields are a theorem** for every `(L, Φ, R)`, with no P3-X
    premise: `Env.FoldPassCrossOpen.of_guards` (`Reorg/FoldPassGuardCarry.lean`, downstream of the
    kill-carry kernels `Call.Env.KillCarry.of_norm_m105A` / `of_deadWrap_m51A`): the m22 gate at a
    crossed position IS the kept form of the crossed borrow in every context above `Γ^Ω`, in
    particular in the killed contexts of the thawed one, and the node gate gives the normed borrow's
    full form. The record stays as the interface of `Env.FoldPassCarryOn` because its provider lives
    downstream of this file. -/
structure Env.FoldPassCrossOpen (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ₀ : BC.LftCtx)
    (A : Lifetime → Prop) (L Φ : Nat → Finset Lifetime) (R : Env → Prop) : Prop where
  /-- Round m188B: at an outer NORM guarded at its own decomposition, the whole carry. -/
  norm : ∀ (i : Nat) (Ω Ω' : Env), R Ω → Env.SimInvariant D Δ Γ₀ [] Ω →
    Env.FoldPassOwnStep A Ω Ω' → Ω.curFrame.bindings.length ≤ i →
    Env.NormStepGuarded_m172A D Δ Γ₀ A i Ω Ω' → Env.FoldPassCarryX D Δ Γ₀ L Φ Ω Ω'
  /-- Round m172A (R1′): owed only at a guarded outer DEAD-RIGHT-F (`Env.DrOuterGuard_m172A`),
      the only ones the pass takes. -/
  deadRight : ∀ (i : Nat) (Ω Ω' : Env), R Ω → Env.SimInvariant D Δ Γ₀ [] Ω →
    Env.FoldPassOwnStep A Ω Ω' → Ω.curFrame.bindings.length ≤ i →
    Env.FoldDeadRightAt D Δ Γ₀ i Ω Ω' → Env.DrOuterGuard_m172A D Δ Γ₀ i Ω Ω' →
    Env.FoldPassCarryX D Δ Γ₀ L Φ Ω Ω'

/-- `Env.FoldPassCrossOpen` with P3-X of the family at every reached state (`tuX`). Round m188B:
    the field `protA` (claim 4 of `reports/bc3-inv-normform.md`, read only by the former `norm`
    field's NORM-form route) is deleted. -/
structure Env.FoldPassCrossOn (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ₀ : BC.LftCtx)
    (A : Lifetime → Prop) (L Φ : Nat → Finset Lifetime) (R : Env → Prop) : Prop
    extends Env.FoldPassCrossOpen D Δ Γ₀ A L Φ R where
  /-- Round m182B (m176C's import-order note, `reports/bc3-wC-m176.md` 6.2 round 7 (3)): **P3-X of
      the family at every reached state**. Read by the gated crossing WRAP's carry
      (`Env.FoldPassCarryX.wrapGuarded_m179C`, `fold_pass_wrap`), which is sound only under P3-X
      at the state of the wrap (`reports/bc3-wC-m179.md` cp. 3). Provided at the producer
      (`Call/Source/PreparedRuntimeReorganization.lean`) by the proved
      `Env.FoldPassReach.tuX_m144A` from P3-X at the pass's start; at depth P3-X rests on the open
      row `Env.P3DTransportOpen.p3CallEntry`. -/
  tuX : ∀ Ω, R Ω → Env.TrackedUncrossableX D L Φ Ω

/-- The carry component of a step of the pass: from a state reached from `E`, at each family
    `(L, Φ)` with `L ⊆ Γ₀.frozen` and P3-X of `(L, Φ)` at `E`, given the crossing record of that
    family on the states reached from `E` (round m144A: per family, under P3-X;
    `reports/m142D-part-A.md` cp. 4 (C1)). -/
def Env.FoldPassCarryOn (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ₀ : BC.LftCtx) (A : Lifetime → Prop)
    (Ω Ω' : Env) : Prop :=
  ∀ (E : Env) (L Φ : Nat → Finset Lifetime), (∀ k, L k ⊆ Γ₀.frozen) →
    Env.TrackedUncrossableX D L Φ E → Env.FoldPassReach D Δ Γ₀ A E Ω →
    Env.FoldPassCrossOn D Δ Γ₀ A L Φ (Env.FoldPassReach D Δ Γ₀ A E) →
    Env.FoldPassCarryX D Δ Γ₀ L Φ Ω Ω'

/-- Proof-only (round m533B): **some folded value of a binding is below a visible shared loan** (or
    a cycle) — its LLBCα index `Value.alphaAt` from `∅` is not empty. It replaces round m503A's
    staging marker `Env.FFPending_m503A` (`True`, deleted) as the residual disjunct of
    `Env.FoldPassStep`: without it, every node of every binding is well formed at an empty index
    (`Value.WellFormed.read_at`), so R10.3 holds outright (`Env.ffOfIdx_m533B`). -/
def Env.FoldBelowShr_m533B (Γ : BC.LftCtx) (Ω : Env) : Prop :=
  ∃ (i : Nat) (b : BC.Binder) (root : Value) (Q : PathElems) (T : String) (n : Nat)
    (hd : Option AdtHeader) (τs : List BC.Ty) (vs : List Value) (ηs : List Lifetime)
    (ζ : Option Lifetime) (φ : Bool),
    Ω.bindings[i]? = some (b, root) ∧ Read root Q (.adt T n false hd τs vs ηs ζ φ) ∧
    Value.alphaAt (Env.hctx Γ Ω) ∅ root Q ≠ ∅

/-- Without `Env.FoldBelowShr_m533B`, the value index of a fold is `∅`. -/
theorem Env.FoldBelowShr_m533B.alpha_empty {Γ : BC.LftCtx} {Ω : Env}
    (h : ¬ Env.FoldBelowShr_m533B Γ Ω) {i : Nat} {b : BC.Binder} {root : Value}
    (hget : Ω.bindings[i]? = some (b, root)) {Q : PathElems} {T : String} {n : Nat}
    {hd : Option AdtHeader} {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime}
    {ζ : Option Lifetime} {φ : Bool} (hrK : Read root Q (.adt T n false hd τs vs ηs ζ φ)) :
    Value.alphaAt (Env.hctx Γ Ω) ∅ root Q = ∅ :=
  Classical.byContradiction fun hne => h ⟨i, b, root, Q, T, n, hd, τs, vs, ηs, ζ, φ, hget, hrK, hne⟩

/-- **R10.3 holds when no fold is below a visible shared loan** (round m533B): a node read in a
    well-formed binding is well formed at its value index (`Value.WellFormed.read_at`, any path);
    a fold's fields are typed there (`Value.WellFormed`, folded ADT clause), and that index is
    `∅`. -/
theorem Env.ffOfIdx_m533B {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hBS : ¬ Env.FoldBelowShr_m533B Γ Ω) :
    Env.FoldedFieldsAtEmpty D Δ Γ [] Ω := by
  have hcons : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
  have hD : D.WellFormed := hwf.declsWf
  intro p hp
  rw [hcons] at hp ⊢
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hp
  intro P T n αs θ₀ τs vs ηs ζ φ T_d hr hT k hk hk'
  have hwfr := (hwf.bindingsWf p hp).read_at hr
  rw [Env.FoldBelowShr_m533B.alpha_empty hBS (b := p.1) (root := p.2) hi hr] at hwfr
  obtain ⟨T_d', hT', -, -, -, -, -, -, -, -, hty, -, -⟩ := hwfr
  cases hT.unique hT'
  have h := hty rfl
  simp only [Bool.false_eq_true, ↓reduceIte, Option.map_some, Option.getD_some] at h
  exact h k hk hk'

/-- **The R10.3 conjunct of a pass step, from the target's invariant alone** (round m533B): R10.3
    is carried, or the target has a fold below a visible shared loan. -/
theorem Env.ffOrBS_m533B {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx} {Ω Ω' : Env}
    (hinv' : Env.SimInvariant D Δ Γ₀ [] Ω') :
    (Env.FoldedFieldsAtEmpty D Δ Γ₀ [] Ω → Env.FoldedFieldsAtEmpty D Δ Γ₀ [] Ω') ∨
      Env.FoldBelowShr_m533B Γ₀ Ω' := by
  by_cases h : Env.FoldBelowShr_m533B Γ₀ Ω'
  · exact .inr h
  · have hcons : Env.consAnonList [] Ω' = Ω' := by simp [Env.consAnonList]
    exact .inl fun _ => Env.ffOfIdx_m533B (hcons ▸ hinv'.core.wellFormedAndLive) h

/-- What a step of the fold's pin pass keeps (`Env.FoldPassStep0`) and the caller-frame carry,
    given the crossing hypothesis on the reached states (`Env.FoldPassCarryOn`), and the moves it
    is made of (`Env.FoldPassReach`; round 27). Round m503A (R10.3 round I): last conjunct, the step
    keeps R10.3 (`Env.FoldedFieldsAtEmpty`), or (round m533B, replacing the staging marker
    `Env.FFPending_m503A`) the target has a fold below a visible shared loan
    (`Env.FoldBelowShr_m533B`; otherwise R10.3 holds there outright, `Env.ffOfIdx_m533B`). -/
def Env.FoldPassStep (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ₀ : BC.LftCtx) (A : Lifetime → Prop)
    (Ω Ω' : Env) : Prop :=
  Reorg D Δ Γ₀ Ω Γ₀ Ω' ∧ Env.SimInvariant D Δ Γ₀ [] Ω' ∧ Ω'.toBC = Ω.toBC ∧
    Env.DeadVisiblePinnedP A Ω' ∧ Ω'.hidden = Ω.hidden ∧ (∀ q, q ∈ Ω'.anchors ↔ q ∈ Ω.anchors) ∧
    Call.Env.FoldPassFramed Ω Ω' ∧ Env.FoldPassCarryOn D Δ Γ₀ A Ω Ω' ∧
    Env.FoldPassReach D Δ Γ₀ A Ω Ω' ∧
    ((Env.FoldedFieldsAtEmpty D Δ Γ₀ [] Ω → Env.FoldedFieldsAtEmpty D Δ Γ₀ [] Ω') ∨
      Env.FoldBelowShr_m533B Γ₀ Ω')

theorem Env.FoldPassStep.trans {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx}
    {A : Lifetime → Prop} {Ω Ω' Ω'' : Env} (h : Env.FoldPassStep D Δ Γ₀ A Ω Ω')
    (h' : Env.FoldPassStep D Δ Γ₀ A Ω' Ω'') : Env.FoldPassStep D Δ Γ₀ A Ω Ω'' := by
  obtain ⟨hr, -, ht, -, hh, ha, hf, hc, hR, hF⟩ := h
  obtain ⟨hr', hi', ht', hd', hh', ha', hf', hc', hR', hF'⟩ := h'
  refine ⟨hr.trans hr', hi', ht'.trans ht, hd', hh'.trans hh, fun q => (ha' q).trans (ha q),
    hf.trans hf', fun E L Φ hL hP hE hX => (hc E L Φ hL hP hE hX).trans
      (hc' E L Φ hL hP (hE.trans hR) hX),
    hR.trans hR', ?_⟩
  rcases hF' with hF' | hp'
  · rcases hF with hF | -
    · exact .inl fun h0 => hF' (hF h0)
    · exact Env.ffOrBS_m533B hi'
  · exact .inr hp'

/-- Round m503A: **the R10.3 implication of a pass step, supplied by its producer** (replaces the
    last conjunct). -/
theorem Env.FoldPassStep.withFF_m503A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx}
    {A : Lifetime → Prop} {Ω Ω' : Env} (h : Env.FoldPassStep D Δ Γ₀ A Ω Ω')
    (hF : Env.FoldedFieldsAtEmpty D Δ Γ₀ [] Ω → Env.FoldedFieldsAtEmpty D Δ Γ₀ [] Ω') :
    Env.FoldPassStep D Δ Γ₀ A Ω Ω' := by
  obtain ⟨hr, hi, ht, hd, hh, ha, hf, hc, hR, -⟩ := h
  exact ⟨hr, hi, ht, hd, hh, ha, hf, hc, hR, .inl hF⟩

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
    intro _ _ _ hL _ _ _
    by_cases hcur : π_b.pos < Ω.curFrame.bindings.length
    · exact (Env.FoldPassCarry.of_outFrames_eq (Env.outFrames_update_of_lt Ω _ _ hcur) hhid₁
        hanc₁).toX hL
    · exact Env.FoldPassCarryX.ofKillCarry (Call.Env.KillCarry.pin hr hw hnvb hhid₁ hanc₁)
  exact ⟨_, ⟨hr₁, hinv₁, hto₁, hdvp₁, hhid₁, hanc₁, hfr, hcarry,
    .single_move ⟨hr₁, hinv₁, hto₁, hdvp₁, hhid₁, hanc₁, hfr⟩ (.pin hr hw hnvb),
    .inl fun hff => hff.pinDeadMutBorrow_m487A hr hw
      (Env.hctx_congr (fun a => by rw [hhid₁]) hanc₁)⟩,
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

/-- View-lifetime twin of `fold_pass_root`: a borrow `MB(ℓ, α₀, some a, ...)` whose current
    lifetime `a ∈ γ⃗ ∪ hidden(Ω)` is pinnable along `π_b` enters no variable payload, since
    `var_frozen` would freeze `a`. -/
theorem fold_pass_root_view {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {γs : List Lifetime}
    {Ω : Env} (hh : HideCtx Γ γs) (hinv : Env.SimInvariant D Δ (hideBase Γ γs) [] Ω)
    {π_b : Path} {ℓ : LoanId} {α₀ a : Lifetime} {τ_p_0 τ_p : BC.Ty}
    {w : Value} (hr : EnvRead Ω π_b (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w))
    (ha : a ∈ γs ∨ a ∈ Ω.hidden) (hpin : Ω.PinnablePath a π_b) :
    ∃ x root, Ω.bindings[π_b.pos]? = some (.named x, root) ∧
      Read root π_b.projs (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) ∧ root.PinAlong π_b.projs := by
  have hcons : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
  have hhw : Env.HiddenWf (hideBase Γ γs) Ω := hcons ▸ hinv.hiddenWf
  have hvf : Env.VarPayloadsFrozen (hideBase Γ γs) Ω := hcons ▸ hinv.varFrozen
  have hnf := hh.not_frozen_of_hidden hhw ha
  obtain ⟨x, root, hget, hal⟩ := hpin
  have hl : Ω.lookup π_b.pos = some root := by simp [Env.lookup, hget]
  have hrr : Read root π_b.projs (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) := by
    cases hr with
    | base hl' hr' =>
        rw [hl] at hl'
        cases hl'
        exact hr'
  have hvar : PathElem.var ∉ π_b.projs := hvf.envRead_no_var hr (fun hfz => hnf hfz.2.1)
  exact ⟨x, root, hget, hrr, Value.PinnableAlong.pinAlong hrr hal hvar⟩

/-- A step of the fold pass preserves the upward-outgoing visibility invariant `hU_vis`:
    the current frame keeps `toBC` unchanged and outer frames keep `toBC.lifetimes` via
    `FrameTransport`. -/
theorem Env.FoldPassStep.hU_vis {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {γs : List Lifetime} {A : Lifetime → Prop} {Ω Ω' : Env}
    (hstep : Env.FoldPassStep D Δ (hideBase Γ γs) A Ω Ω')
    (hU_vis : ∀ c ∈ HideCtx.upOut Γ γs, ∀ β, BC.LftLe (hideBase Γ γs) (some c.longer) (some β) →
      ∀ x v, (BC.Binder.named x, v) ∈ Ω.bindings → β ∉ v.toBC.lifetimes) :
    ∀ c ∈ HideCtx.upOut Γ γs, ∀ β, BC.LftLe (hideBase Γ γs) (some c.longer) (some β) →
      ∀ x v, (BC.Binder.named x, v) ∈ Ω'.bindings → β ∉ v.toBC.lifetimes := by
  intro c hc β hle x v hm hβ
  rw [Env.bindings_eq_curFrame_append, List.mem_append] at hm
  rcases hm with hcur | hout
  · have hmBC : (x, v.toBC) ∈ Ω.toBC.bindings := by
      rw [← hstep.2.2.1]
      exact List.mem_filterMap.mpr ⟨(BC.Binder.named x, v), hcur, rfl⟩
    obtain ⟨⟨b₀, v₀⟩, hcur₀, he₀⟩ := List.mem_filterMap.mp hmBC
    cases b₀ with
    | anon => simp at he₀
    | named x₀ =>
        simp only [Option.some.injEq, Prod.mk.injEq] at he₀
        obtain ⟨rfl, hv₀⟩ := he₀
        exact hU_vis c hc β hle x₀ v₀ (Env.mem_bindings_of_mem_curFrame hcur₀) (hv₀ ▸ hβ)
  · have htr := hstep.2.2.2.2.2.2.1.2.1.bindings
    have hmem_out : (BC.Binder.named x, v) ∈ Ω'.outFrames.bindings := by
      rwa [Env.outFrames_bindings]
    have hfind : ∀ {xs ys : List (BC.Binder × Value)}, List.Forall₂ Call.NamedImage xs ys →
        ∀ q ∈ ys, ∃ p ∈ xs, Call.NamedImage p q := by
      intro xs ys hrel
      induction hrel with
      | nil => intro _ h; cases h
      | @cons p q ps qs hpq _ ih =>
          intro r hr
          rcases List.mem_cons.mp hr with rfl | hr
          · exact ⟨p, List.mem_cons_self .., hpq⟩
          · obtain ⟨p', hp', hrel'⟩ := ih r hr
            exact ⟨p', List.mem_cons_of_mem _ hp', hrel'⟩
    obtain ⟨⟨b₀, v₀⟩, hmem₀, hb₀, hni⟩ := hfind htr _ hmem_out
    simp only at hb₀
    subst hb₀
    have hlf : v.toBC.lifetimes = v₀.toBC.lifetimes :=
      BC.Ty.lifetimes_eq_of_skel (hni (by simp)).1.skel
    rw [Env.outFrames_bindings] at hmem₀
    exact hU_vis c hc β hle x v₀
      (by rw [Env.bindings_eq_curFrame_append]; exact List.mem_append_right _ hmem₀) (hlf ▸ hβ)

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

/-- Proof-only (round m182B, m179C's corrected side condition of the gated crossing WRAP,
    `reports/bc3-wC-m179.md` cp. 4): for the wrap of the node read at `Q` in the field value `f` of
    the folded value read at `Q₀`, (1) `Q` is a box / borrow path (`Value.BoxBorrowIteAlong`: what
    `Value.WrapCrossableAt`, hence P3-X, sees; m176C's `Env.WrapSelectG_m176C` omitted it), and
    (2) the write passes the guard `Env.CrossAllExposedGood_m176C` (every crossed borrow exposed,
    and frozen or passing the m22 gate) for every annotation of the new `⊥`. -/
def Env.WrapGuardG_m182B (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ₀ : BC.LftCtx) (Ω : Env)
    (root : Value) (Q₀ : PathElems) (f : Value) (Q : PathElems) : Prop :=
  f.BoxBorrowIteAlong Q ∧
    ∀ (T : String) (n : Nat) (αs : List (Option Lifetime)) (θ₀ : BC.Ty) (τs : List BC.Ty)
      (vs : List Value) (ηs : List Lifetime) (φ : Bool) (k : Nat) (u f' : Value) (τ_b : BC.Ty),
      Read root Q₀ (.adt T n false (some (αs, θ₀)) τs vs ηs none φ) → vs[k]? = some f →
      Read f Q u → Write f Q (.bot (some u) τ_b) f' →
      Env.CrossAllExposedGood_m176C D Δ Γ₀ Ω root Q₀ T n αs τs vs ηs k f' Q

/-- Proof-only (round m182B, m179C's corrected `Env.WrapSelectG_m179C`): **the selection of the
    gated crossing WRAP** — a generalized `⊥`-region witness (`Value.BotRegionNoDeadRightAt`)
    whose side condition is `Env.WrapGuardG_m182B` (box / borrow path, guard). Taken by
    `fold_pass_wrap`, whose outer carry then reads **P3-X at the state of the wrap** (the field
    `tuX` of `Env.FoldPassCrossOn`): the guard alone is unsound (three-frame shape,
    `reports/bc3-wC-m179.md` cp. 3); P3-X at depth rests on the open row
    `Env.P3DTransportOpen.p3CallEntry`. Excluded by the exposure clause: m165C's KFF family
    (KFF / KFFC / KFFA / KFFO / KFFO′ / KFFON), where the crossed `X1` is below an anchor's `⊥`
    (`Value.BelowBotD`), and m179C's KGFA (the crossed `X1` in activated content). -/
def Env.WrapSelectG_m179C (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ₀ : BC.LftCtx) (Ω : Env)
    (root : Value) (π_b : Path) : Prop :=
  ∃ Q₀, root.BotRegionNoDeadRightAt D Δ (Env.hctx Γ₀ Ω) π_b.projs Q₀
    (Env.WrapGuardG_m182B D Δ Γ₀ Ω root Q₀)

/-- Proof-only (round m192B, HDR-GOOD of `reports/bc3-wI-m187.md` cp. 4.5 / 6): **the fold at `Q₀`
    lies below the stored `⊥` of an enclosing activated node** — the activated node `u_a` read at
    `Q_a`, its content `c_a`, a structural path `R₁` in `c_a` to a node `σ` at a `⊥` of the stored
    type `τ_s` (related by no Dead-Right crossing), then a forget-recursion path `R₂` from `σ` to the
    fold. Then the fold's BC view is forgettable now, by the activated node's re-check
    (`Value.foldForgettable_of_actBot_m192B`): a shape test, no typing test. -/
def Env.ActBotAbove_m192B (D : BC.DeclCtx) (Δ : TyVarCtx) (Θ : BC.LftCtx) (root : Value)
    (Q₀ : PathElems) : Prop :=
  ∃ (Q_a R₁ R₂ : PathElems) (u_a c_a σ : Value) (τ_s A : BC.Ty),
    Q₀ = Q_a ++ .loan :: (R₁ ++ R₂) ∧ Read root Q_a u_a ∧ u_a.actStored = some τ_s ∧
    u_a.childAt .loan = some c_a ∧ c_a.StructAlong R₁ ∧ Read c_a R₁ σ ∧ σ.ForgetRecAlong R₂ ∧
    BC.Ty.StructAt τ_s (PathElems.toBCS R₁) (.bot A) ∧
    ¬ BC.SubtypeTF.DeadRightAlong D Δ.toBC Θ (Value.alphaAt Θ ∅ root Q_a) c_a.toBC τ_s
      (PathElems.toBCS R₁)

/-- Proof-only (round m192B): **the per-crossing tests of the kill-good-header route** — every
    mutable borrow of the field `f` crossed by the wrap at `Q` is live, has a non-hidden initial
    lifetime, and the new field `f'`'s re-check against the field type `τk` relates it by the
    congruence (no Dead-Right crossing at it). -/
def Env.CrossHdrTest_m192B (D : BC.DeclCtx) (Δ : TyVarCtx) (Θ : BC.LftCtx) (Α : BC.LftSet)
    (Ω : Env) (f f' : Value) (τk : BC.Ty) (Q : PathElems) : Prop :=
  ∀ (P₁ P₂ : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty)
    (w : Value), Q = P₁ ++ .deref :: P₂ → Read f P₁ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
    α₀ ∉ Ω.hidden ∧ (∃ a, α = some a) ∧
      ¬ BC.SubtypeTF.DeadRightAlong D Δ.toBC Θ Α f'.toBC τk (PathElems.toBCS P₁ ++ [.deref])

/-- Proof-only (round m182B, round 8c of `reports/bc3-wC-m179.md`, class A2): the side condition of
    the WRAP inside a fold `K` (read at `Q₀`) of activated content: (1) `K`'s position is not visible
    up to folded values (`K` is below an activated node, or otherwise invisible); (2) (K′)
    (`Env.CrossKilledKept_m179C`, kill-step forms only — NOT `Env.ActCrossKeptT_m131A`, which also
    asks the unkilled context and is false at KFF's `X1`) for every annotation of the new `⊥`. The
    test is TAKEN as the branch condition (as `actWrap` takes its (K)), not derived. Round m192B:
    m182B's clause "no crossed borrow frozen" is DELETED — the carry is taken at the owed class
    (`Env.FoldPassCarryX.wrapOwed_m187I`), which (K′) supplies for frozen (tracked) crossed borrows
    too, and the stored rows (`Env.passRowsActFoldKept_m182B`) never read it. A FROZEN (collapsed)
    crossed borrow in activated content (KFFC's pattern there, slice `actFoldFrozen`) now takes
    this branch when (K′) holds. Round m192B (HDR-GOOD): (2) is (K′) OR the kill-good-header
    route — the fold lies below the stored `⊥` of an enclosing activated node
    (`Env.ActBotAbove_m192B`, a shape test) and every crossed borrow is live, non-hidden and
    crossed by the congruence (`Env.CrossHdrTest_m192B`); (K′) is then DERIVED
    (`Env.crossKilledKept_of_actBot_m192B`: the fold is forgettable by the enclosing re-check, and
    (G) makes the crossed images kill-good). -/
def Env.WrapGuardA_m182B (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ₀ : BC.LftCtx) (Ω : Env)
    (root : Value) (Q₀ : PathElems) (f : Value) (Q : PathElems) : Prop :=
  ¬ root.VisibleAlongUpToFolded Q₀ ∧
    ∀ (T : String) (n : Nat) (αs : List (Option Lifetime)) (θ₀ : BC.Ty) (τs : List BC.Ty)
      (vs : List Value) (ηs : List Lifetime) (φ : Bool) (k : Nat) (u f' : Value) (τ_b : BC.Ty),
      Read root Q₀ (.adt T n false (some (αs, θ₀)) τs vs ηs none φ) → vs[k]? = some f →
      Read f Q u → Write f Q (.bot (some u) τ_b) f' →
      Env.CrossKilledKept_m179C D Δ Γ₀ Ω f f' Q ∨
        (Env.ActBotAbove_m192B D Δ (Env.hctx Γ₀ Ω) root Q₀ ∧
          ∀ T_d, D.HasTypeDecl T T_d →
            ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
              Env.CrossHdrTest_m192B D Δ (Env.hctx Γ₀ Ω)
                (Value.alphaAt (Env.hctx Γ₀ Ω) ∅ root Q₀) Ω f f'
                (T_d.fieldTypesExists n αs τs (ηs.map some))[k] Q)

/-- Proof-only (round m182B, round 8c): **the selection of the WRAP inside a fold of activated
    content** — a generalized `⊥`-region witness of the fold `K` (its own header's `⊥`) whose side
    condition is `Env.WrapGuardA_m182B`. No new move kind: the step is `Env.FoldPassMove.wrap`
    (`fold_pass_wrap`); the branch is tested after the activated WRAP (`hact`) in
    `fold_pass_residual`. Member: m179C's crate KGFA (BC acceptance kernel-checked; the type facts
    of the step kernel-checked by m165C / m179C; the LLBCα state argued). -/
def Env.WrapSelectA_m182B (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ₀ : BC.LftCtx) (Ω : Env)
    (root : Value) (π_b : Path) : Prop :=
  ∃ Q₀, root.BotRegionNoDeadRightAt D Δ (Env.hctx Γ₀ Ω) π_b.projs Q₀
    (Env.WrapGuardA_m182B D Δ Γ₀ Ω root Q₀)

/-- Proof-only (round m172A, O1′ of `reports/bc3-wC-m171.md` cp. 2.1): **the selection of the
    WRAP branch of the pass** — a zero-crossing `⊥`-region witness (any frame), or, in the CURRENT
    frame only, any witness. Round m169A's branch 1b (an outer witness whose fold is not deep below
    `⊥`, `Value.WrapSel_m169A`'s second disjunct) is dropped: its WRAP may cross borrows of the
    outer binding (verdict UNKNOWN in m171C cp. 1.4, not proved); those states go to the open
    residue of `fold_pass_residual`. Round m182B (round 7 of `reports/bc3-wC-m179.md`): third
    disjunct, the GATED crossing WRAP (`Env.WrapSelectG_m179C`, any frame; class B4, crates
    KXGKa / KXGKb of `reports/bc3-wC-m176.md`). -/
def Env.WrapSelect_m171C (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ₀ : BC.LftCtx) (Ω : Env)
    (root : Value) (π_b : Path) : Prop :=
  (∃ Q₀, root.BotRegionNoDeadRightAt D Δ (Env.hctx Γ₀ Ω) π_b.projs Q₀ Value.ZeroCross_m171C) ∨
    (π_b.pos < Ω.curFrame.bindings.length ∧
      root.BotRegionNoDeadRight D Δ (Env.hctx Γ₀ Ω) π_b.projs) ∨
    Env.WrapSelectG_m179C D Δ Γ₀ Ω root π_b

/-- Proof-only (round m195B, FOLD-LEAF of `reports/bc3-wI-m190.md` cp. 6 round 4′): **the prefix
    search for a leaf wrap inside a fold container** — SOME prefix `W` of the subject's path inside
    the field `k` of the (unanchored) folded value read at `Q₀` is a candidate: `W` structural in
    the field, the node `c` read at `W` reaching the subject (or a folded value above it) along a
    forget-recursion path `R₁` (as in `Value.BotRegionNoDeadRightAt`), and the write
    `c ↦ ⊥(c) : τ_b` passing the leaf tests (`Env.WrapLeafTest_m195B`: forgettability and
    compatibility of `c`, (R) the field's re-check, (K) every crossed borrow kept in every context).
    The existential over `W` IS the search: the pass takes any passing position, not only the
    outermost stored `⊥` of the field type (`Env.WrapSelect_m171C`'s witnesses). Member: m190I's
    crate KPL, with `W` the node at the PROMISE's `⊥` below the header's one (c_leaf; its (R) and
    (K) in every context kernel-checked at the type level by m190I, `kpl_cLeaf_R`, `kpl_cLeaf_K`;
    the LLBCα state argued). -/
def Env.WrapSelectL_m195B (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ₀ : BC.LftCtx) (Ω : Env)
    (root : Value) (π_b : Path) : Prop :=
  ∃ (Q₀ W R₁ R₂ : PathElems) (k : Nat) (T : String) (n : Nat) (αs : List (Option Lifetime))
    (θ₀ : BC.Ty) (τs : List BC.Ty) (vs : List Value) (ηs : List Lifetime) (φ : Bool)
    (f c v : Value) (τ_b : BC.Ty) (f' : Value),
    π_b.projs = Q₀ ++ .field k :: (W ++ (R₁ ++ R₂)) ∧
    Read root Q₀ (.adt T n false (some (αs, θ₀)) τs vs ηs none φ) ∧ vs[k]? = some f ∧
    f.StructAlong W ∧ Read f W c ∧ c.ForgetRecAlong R₁ ∧ Read c R₁ v ∧
    (R₂ = [] ∨ ∃ (T' : String) (n' : Nat) (h' : Option AdtHeader) (τs' : List BC.Ty)
      (vs' : List Value) (ηs' : List Lifetime) (ζ' : Option Lifetime) (φ' : Bool),
      v = .adt T' n' false h' τs' vs' ηs' ζ' φ') ∧
    Write f W (.bot (some c) τ_b) f' ∧
    Env.WrapLeafTest_m195B D Δ Γ₀ Ω root Q₀ T n αs τs ηs k c τ_b f f' W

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
      | lit | var | mutLoan | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow | pinnedMutBorrow | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow | resBorrow | activatedResBorrow | cyclicResBorrow | resLoan | activatedResLoan | cyclicResLoan | bot | fnPtr | ifThenElse | variants =>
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
      | lit | var | mutLoan | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow | pinnedMutBorrow | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow | resBorrow | activatedResBorrow | cyclicResBorrow | resLoan | activatedResLoan | cyclicResLoan | bot | fnPtr | ifThenElse | variants =>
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

/-- Proof-only (round m172A, G1 of `reports/bc3-wC-m171.md` cp. 2.2): **the guarded form of
    `Value.NormReadyAlong`** — a NORM-ready decomposition of the path of the binding `i` that, in an
    outer frame, satisfies the guard `Env.NormGuard_m171C` (the m22 gate at every crossed position
    and the node gate). The proposition of the `hready` branch of `fold_pass_residual`: an outer
    NORM is taken only at a guarded decomposition (m171C's crate KFFON is ready but not guarded:
    the gate fails at the crossed `X1`). -/
def Value.NormReadyGuarded_m171C (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ₀ : BC.LftCtx) (Ω : Env)
    (i : Nat) (H : Lifetime → Prop) (root : Value) (P : PathElems) (nv : Value) : Prop :=
  ∃ (Q₀ : PathElems) (k : Nat) (Q : PathElems) (T : String) (n : Nat)
    (αs : List (Option Lifetime)) (θ₀ : BC.Ty) (τs : List BC.Ty) (vs : List Value)
    (ηs : List Lifetime) (ζ : Option Lifetime) (φ : Bool) (f f' : Value) (act : Bool),
    P = Q₀ ++ .field k :: Q ∧
    Read root Q₀ (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ) ∧ vs[k]? = some f ∧
    f.LoanSpineAlong act Q ∧
    (act = true → ∃ (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty)
      (w : Value), Read f Q (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) ∧ BC.LftDead (Env.hctx Γ₀ Ω) α) ∧
    (∀ P' S x, Q = P' ++ S → S ≠ [] → Read f P' x → f.ForgetFreeAlong P' →
      ∀ a ∈ x.hardInitLfts, H a) ∧ Write f Q nv f' ∧
    (∀ T_d, D.HasTypeDecl T T_d →
      ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
        BC.Subtype D Δ.toBC ((Env.hctx Γ₀ Ω).killOpt ζ) (Value.alphaAt (Env.hctx Γ₀ Ω) ∅ root Q₀)
          f'.toBC (T_d.fieldTypesExists n αs τs (ηs.map some))[k]) ∧
    (Ω.curFrame.bindings.length ≤ i →
      Env.NormGuard_m171C D Δ Γ₀ Ω root Q₀ T n αs τs vs ηs k f' Q)

/-- The guarded readiness gives the plain one (port of m171C's kernel-checked lemma). -/
theorem Value.NormReadyGuarded_m171C.toReady {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx}
    {Ω : Env} {i : Nat} {H : Lifetime → Prop} {root : Value} {P : PathElems} {nv : Value}
    (h : root.NormReadyGuarded_m171C D Δ Γ₀ Ω i H P nv) :
    root.NormReadyAlong D Δ (Env.hctx Γ₀ Ω) H P nv := by
  obtain ⟨Q₀, k, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, f, f', act, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈,
    -⟩ := h
  exact ⟨Q₀, k, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, f, f', act, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩

/-- In the CURRENT frame the guard is vacuous: the plain readiness is guarded (round m172A). -/
theorem Value.NormReadyGuarded_m171C.of_cur {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx}
    {Ω : Env} {i : Nat} {H : Lifetime → Prop} {root : Value} {P : PathElems} {nv : Value}
    (hcur : i < Ω.curFrame.bindings.length)
    (h : root.NormReadyAlong D Δ (Env.hctx Γ₀ Ω) H P nv) :
    root.NormReadyGuarded_m171C D Δ Γ₀ Ω i H P nv := by
  obtain ⟨Q₀, k, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, f, f', act, h₁, h₂, h₃, h₄, h₅, h₆, h₇,
    h₈⟩ := h
  exact ⟨Q₀, k, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, f, f', act, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈,
    fun ho => absurd ho (Nat.not_le_of_lt hcur)⟩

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
    dead, invisible and pinnable. Round m172A (G1 of `reports/bc3-wC-m171.md`): the readiness is
    GUARDED (`Value.NormReadyGuarded_m171C`): in an outer frame every crossed position and the
    normed node pass their gates, which is what `Env.NormStepAtDepthF.simInvariant_outer` needs to
    prove the outer-class rows (no row read). -/
theorem fold_pass_norm {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx} {A : Lifetime → Prop}
    {Ω : Env} (hinv : Env.SimInvariant D Δ Γ₀ [] Ω) (hdvp : Env.DeadVisiblePinnedP A Ω)
    {π_b : Path} {x : String} {root : Value} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
    {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hget : Ω.bindings[π_b.pos]? = some (.named x, root))
    (hrr : Read root π_b.projs (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) (hpa : root.PinAlong π_b.projs)
    (hA : A α₀) (hnv : ¬ Ω.VisiblePath π_b) (hpin : Ω.PinnablePath α₀ π_b)
    (hready : root.NormReadyGuarded_m171C D Δ Γ₀ Ω π_b.pos
      (fun a => Ω.curFrame.bindings.length ≤ π_b.pos → a ∈ Γ₀.frozen ∨ a ∈ Ω.hidden)
      π_b.projs (.mutBorrow ℓ α₀ none τ_p_0 τ_p w)) :
    ∃ Ω_n, Env.FoldPassStep D Δ Γ₀ A Ω Ω_n ∧ Ω_n.openMbCount = Ω.openMbCount ∧
      EnvRead Ω_n π_b (.mutBorrow ℓ α₀ none τ_p_0 τ_p w) ∧ ¬ Ω_n.VisiblePath π_b ∧
      Ω_n.PinnablePath α₀ π_b ∧ Env.RlKept Ω Ω_n ∧
      ∃ out, Ω_n = Ω.update π_b.pos out ∧ Write root π_b.projs (.mutBorrow ℓ α₀ none τ_p_0 τ_p w) out := by
  obtain ⟨Q₀, k, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, f, f', act, hP, hK, hf, hsQ, hact, hH, hwP,
    hre, hguard⟩ := hready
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
  obtain ⟨hreorg, hinv', hto, hhid, hanc⟩ := Env.NormStepAtDepthF.simInvariant_outer hinv hk
    hget hspine hK hwK hwfK hsQ hact' hrc' hwP hP37 hcwf hre hguard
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
    intro _ L Φ hL _ hR hX
    by_cases hcur : π_b.pos < Ω.curFrame.bindings.length
    · exact (Env.FoldPassCarry.of_outFrames_eq (Env.outFrames_update_of_lt Ω _ _ hcur) hhid
        (fun q => by rw [hanc])).toX hL
    · exact hX.norm π_b.pos Ω _ hR hinv
        ⟨π_b.pos, x, root, ℓ, α₀, α, τ_p_0, τ_p, w, π_b.projs, [], _, out,
          Nat.le_of_not_lt hcur, hA, hget, by simpa using hrr, hwAll, rfl⟩ (Nat.le_of_not_lt hcur)
        ⟨x, root, out, Q₀, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, Q, ℓ, α₀, α, τ_p_0, τ_p, w, f',
          act, hA, ⟨hget, hspine, hK, hwK, hwfK, hsQ, hact', hrc', hwP, hP37, hcwf, hre, rfl⟩,
          hguard (Nat.le_of_not_lt hcur)⟩
  refine ⟨Ω.update π_b.pos out, ⟨hreorg, hinv', hto, hdvp', hhid, fun q => by rw [hanc], hfr,
    hcarry, .single_move ⟨hreorg, hinv', hto, hdvp', hhid, fun q => by rw [hanc], hfr⟩
      (.norm hstep fun ho =>
        ⟨x, root, out, Q₀, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, Q, ℓ, α₀, α, τ_p_0, τ_p, w, f',
          act, trivial, ⟨hget, hspine, hK, hwK, hwfK, hsQ, hact', hrc', hwP, hP37, hcwf, hre, rfl⟩,
          hguard ho⟩), Env.ffOrBS_m533B hinv'⟩, ?_, .base hl' hwAll.readback, ?_, ?_,
    ⟨π_b, _, _, .base hl hrr, .base hl hwAll rfl,
      .inr (.inl ⟨ℓ, α₀, α, none, τ_p_0, τ_p, w, rfl, rfl⟩)⟩, ⟨out, rfl, hwAll⟩⟩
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
