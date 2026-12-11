module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.Spines

@[expose] public section

namespace BorrowCheck.LLBCA

/-! # Spine-fixed rewrites (proof layer)

Fix F-A′ of `reports/bc3-atk-cycrepr.md` §4 (ported from the kernel-checked scratch
`AtkCycFixScratch`): `Value.SpineFixed v v'` says that `v'` agrees with `v` along every folded
spine (`Value.FoldedSpineAlong`). A node a folded spine leaves keeps its head and its children are
related; every other pair of nodes is spine-inert on both sides and keeps its mutable-loan head
and (round m9) its soft-subject head (`Value.SoftHeadSF`).
It is the premise of the cyclic representation step of the checked refinement
(`DirectRefine.cyclic`), discharged by its producers: the cyclic snapshot at `hidden = false`
(`Value.cyclicSnapshot_spineFixed`) and the leaf rewrites of a shared or cyclic reserved borrow
(`Write.spineFixed` with `Value.SpineFixed.shrBorrow_leaf`,
`Value.SpineFixed.cyclicResBorrow_leaf`).
It excludes the lowering of an activated reserved borrow's promise or an activated reserved loan's
future type (`Value.not_spineFixed_arb`, `Value.not_spineFixed_arl`). -/

/-- A mutable loan (`ML` or `VML`) head of initial lifetime `α₀`. -/
def Value.LoanHeadSF (n : Value) (α₀ : Lifetime) : Prop :=
  (∃ (vis : Bool) (ℓ : LoanId) (α : Lifetime) (τ_f : BC.Ty) (τs : List BC.Ty),
    n = .mutLoan vis ℓ α₀ α τ_f τs) ∨
  (∃ (α : Lifetime) (w : Value) (τ_f : BC.Ty) (τs : List BC.Ty),
    n = .virtualMutLoan α₀ α w τ_f τs)

/-- A soft-subject head (a reservation `RL(false)` or a cyclic reserved loan) of trigger lifetime
    `a` (round m9: the copy of `Value.SoftNode`, kept by the spine-fixed relation's inert pairs). -/
def Value.SoftHeadSF : Value → Lifetime → Prop
  | .resLoan false _ a' _ _ _ _ _ _ _ _, a => a' = a
  | .cyclicResLoan _ _ _ a' _ _ _ _, a => a' = a
  | _, _ => False

/-- A reserved-borrow subject head (round m402A): a reserved borrow of initial lifetime `a` with a
    different borrow lifetime (the node of `Value.RbNeAt_m402A`, a subject of the stored clause
    `outer_nf_syn`), kept by the spine-fixed relation's inert pairs. -/
def Value.RbHeadSF_m402A : Value → Lifetime → Prop
  | .resBorrow _ _ a' _ _ _ b' _ _ _, a => a' = a ∧ b' ≠ a
  | _, _ => False

/-- No folded spine leaves `n`. -/
def Value.SpineInert (n : Value) : Prop := ∀ e, ¬ n.FoldedSpineAlong [e]

/-- Proof-only: `v'` agrees with `v` along every folded spine. -/
inductive Value.SpineFixed : Value → Value → Prop
  | inert {n x : Value} : n.SpineInert → x.SpineInert → (∀ α₀, n.LoanHeadSF α₀ ↔ x.LoanHeadSF α₀) →
      (∀ a, n.SoftHeadSF a ↔ x.SoftHeadSF a) → (∀ a, n.RbHeadSF_m402A a ↔ x.RbHeadSF_m402A a) →
      Value.SpineFixed n x
  | box {c d : Value} : Value.SpineFixed c d → Value.SpineFixed (.box c) (.box d)
  | mutBorrow {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ0 τ : BC.Ty} {c d : Value} :
      Value.SpineFixed c d →
      Value.SpineFixed (.mutBorrow ℓ α₀ α τ0 τ c) (.mutBorrow ℓ α₀ α τ0 τ d)
  | tuple {cs ds : List Value} : cs.length = ds.length →
      (∀ i (h₁ : i < cs.length) (h₂ : i < ds.length), Value.SpineFixed cs[i] ds[i]) →
      Value.SpineFixed (.tuple cs) (.tuple ds)
  | adt {T : String} {n : Nat} {c : Bool} {h : Option AdtHeader} {τs : List BC.Ty}
      {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool} {cs ds : List Value} :
      cs.length = ds.length →
      (∀ i (h₁ : i < cs.length) (h₂ : i < ds.length), Value.SpineFixed cs[i] ds[i]) →
      Value.SpineFixed (.adt T n c h τs cs ηs ζ φ) (.adt T n c h τs ds ηs ζ φ)
  | variants {T : String} {n : Nat} {τs : List BC.Ty} {V : List (Option (List BC.Ty))}
      {cs ds : List Value} :
      cs.length = ds.length →
      (∀ i (h₁ : i < cs.length) (h₂ : i < ds.length), Value.SpineFixed cs[i] ds[i]) →
      Value.SpineFixed (.variants T n τs cs V) (.variants T n τs ds V)
  | fakeMutLoan {α : Option Lifetime} {c d : Value} : Value.SpineFixed c d →
      Value.SpineFixed (.fakeMutLoan α c) (.fakeMutLoan α d)
  | shrLoan {vis : Bool} {ℓ : LoanId} {α : Option Lifetime} {c d : Value} : Value.SpineFixed c d →
      Value.SpineFixed (.shrLoan vis ℓ α c) (.shrLoan vis ℓ α d)
  | resLoan {res : Bool} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {p : BC.Ty}
      {vis : Bool} {β₀ : Lifetime} {β : Option Lifetime} {f : BC.Ty} {ts : List BC.Ty}
      {c d : Value} : Value.SpineFixed c d →
      Value.SpineFixed (.resLoan res ℓ α₀ α p c vis β₀ β f ts)
        (.resLoan res ℓ α₀ α p d vis β₀ β f ts)
  | activatedResLoan {α : Option Lifetime} {p pc : BC.Ty} {β : Option Lifetime} {f : BC.Ty}
      {c d : Value} : Value.SpineFixed c d →
      Value.SpineFixed (.activatedResLoan α p pc β f c) (.activatedResLoan α p pc β f d)
  | activatedResBorrow {α : Option Lifetime} {p : BC.Ty} {β : Option Lifetime} {f : BC.Ty}
      {c d : Value} : Value.SpineFixed c d →
      Value.SpineFixed (.activatedResBorrow α p β f c) (.activatedResBorrow α p β f d)
  | ifThenElse {s : SymbolicId} {b : Bool} {τ0 τ : BC.Ty} {c d : Value} :
      Value.SpineFixed c d →
      Value.SpineFixed (.ifThenElse s b c τ0 τ) (.ifThenElse s b d τ0 τ)

/-- A folded spine leaving a node leaves it by its first element. -/
theorem Value.foldedSpineAlong_head {v : Value} {e : PathElem} {P : PathElems}
    (h : v.FoldedSpineAlong (e :: P)) : v.FoldedSpineAlong [e] := by
  match v, e, h with
  | .box _, .deref, _ => trivial
  | .mutBorrow .., .deref, _ => trivial
  | .tuple _, .field _, ⟨w, hw, _⟩ => exact ⟨w, hw, trivial⟩
  | .adt .., .field _, ⟨w, hw, _⟩ => exact ⟨w, hw, trivial⟩
  | .variants .., .field _, ⟨w, hw, _⟩ => exact ⟨w, hw, trivial⟩
  | .fakeMutLoan .., .loan, _ => trivial
  | .shrLoan .., .loan, _ => trivial
  | .resLoan true .., .loan, _ => trivial
  | .activatedResLoan .., .loan, _ => trivial
  | .activatedResBorrow .., .loan, _ => trivial
  | .ifThenElse .., .ifThenElse, _ => trivial

/-- The relation reads every folded spine of one side as one of the other. -/
theorem Value.SpineFixed.spine_iff {v v' : Value} (h : Value.SpineFixed v v') (P : PathElems) :
    v.FoldedSpineAlong P ↔ v'.FoldedSpineAlong P := by
  induction h generalizing P with
  | @inert n x hn hx _ _ =>
      cases P with
      | nil => exact ⟨fun _ => trivial, fun _ => trivial⟩
      | cons e P =>
          exact ⟨fun hs => (hn e (Value.foldedSpineAlong_head hs)).elim,
            fun hs => (hx e (Value.foldedSpineAlong_head hs)).elim⟩
  | box _ ih =>
      cases P with
      | nil => exact ⟨fun _ => trivial, fun _ => trivial⟩
      | cons e P =>
          cases e with
          | deref => exact ih P
          | var | loan | cycle | bot | field | ifThenElse => exact Iff.rfl
  | mutBorrow _ ih =>
      cases P with
      | nil => exact ⟨fun _ => trivial, fun _ => trivial⟩
      | cons e P =>
          cases e with
          | deref => exact ih P
          | var | loan | cycle | bot | field | ifThenElse => exact Iff.rfl
  | fakeMutLoan _ ih =>
      cases P with
      | nil => exact ⟨fun _ => trivial, fun _ => trivial⟩
      | cons e P =>
          cases e with
          | loan => exact ih P
          | var | deref | cycle | bot | field | ifThenElse => exact Iff.rfl
  | shrLoan _ ih =>
      cases P with
      | nil => exact ⟨fun _ => trivial, fun _ => trivial⟩
      | cons e P =>
          cases e with
          | loan => exact ih P
          | var | deref | cycle | bot | field | ifThenElse => exact Iff.rfl
  | @resLoan res _ _ _ _ _ _ _ _ _ _ _ _ ih =>
      cases P with
      | nil => exact ⟨fun _ => trivial, fun _ => trivial⟩
      | cons e P =>
          cases res with
          | true =>
              cases e with
              | loan => exact ih P
              | var | deref | cycle | bot | field | ifThenElse => exact Iff.rfl
          | false =>
              cases e with
              | var | deref | loan | cycle | bot | field | ifThenElse => exact Iff.rfl
  | activatedResLoan _ ih =>
      cases P with
      | nil => exact ⟨fun _ => trivial, fun _ => trivial⟩
      | cons e P =>
          cases e with
          | loan => exact ih P
          | var | deref | cycle | bot | field | ifThenElse => exact Iff.rfl
  | activatedResBorrow _ ih =>
      cases P with
      | nil => exact ⟨fun _ => trivial, fun _ => trivial⟩
      | cons e P =>
          cases e with
          | loan => exact ih P
          | var | deref | cycle | bot | field | ifThenElse => exact Iff.rfl
  | ifThenElse _ ih =>
      cases P with
      | nil => exact ⟨fun _ => trivial, fun _ => trivial⟩
      | cons e P =>
          cases e with
          | ifThenElse => exact ih P
          | var | deref | loan | cycle | bot | field => exact Iff.rfl
  | @tuple cs ds hlen _ ih =>
      cases P with
      | nil => exact ⟨fun _ => trivial, fun _ => trivial⟩
      | cons e P =>
          cases e with
          | field i =>
              simp only [Value.FoldedSpineAlong]
              by_cases hi : i < cs.length
              · have hi' : i < ds.length := hlen ▸ hi
                rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hi']
                simp only [Option.some.injEq, exists_eq_left']
                exact ih i hi hi' P
              · have hi' : ¬ i < ds.length := hlen ▸ hi
                rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
          | var | deref | loan | cycle | bot | ifThenElse => exact Iff.rfl
  | @adt _ _ _ _ _ _ _ _ cs ds hlen _ ih | @variants _ _ _ _ cs ds hlen _ ih =>
      cases P with
      | nil => exact ⟨fun _ => trivial, fun _ => trivial⟩
      | cons e P =>
          cases e with
          | field i =>
              simp only [Value.FoldedSpineAlong]
              by_cases hi : i < cs.length
              · have hi' : i < ds.length := hlen ▸ hi
                rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hi']
                simp only [Option.some.injEq, exists_eq_left']
                exact ih i hi hi' P
              · have hi' : ¬ i < ds.length := hlen ▸ hi
                rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
          | var | deref | loan | cycle | bot | ifThenElse => exact Iff.rfl

/-- A spine-inert node is related to itself. -/
theorem Value.SpineFixed.of_inert {n : Value} (h : n.SpineInert) : Value.SpineFixed n n :=
  .inert h h (fun _ => Iff.rfl) (fun _ => Iff.rfl) fun _ => Iff.rfl

/-- Reflexivity. -/
theorem Value.SpineFixed.refl : ∀ v : Value, Value.SpineFixed v v
  | .box c => .box (Value.SpineFixed.refl c)
  | .mutBorrow _ _ _ _ _ c => .mutBorrow (Value.SpineFixed.refl c)
  | .tuple cs => .tuple rfl (fun i _ _ => Value.SpineFixed.refl cs[i])
  | .adt _ _ _ _ _ cs _ _ _ => .adt rfl (fun i _ _ => Value.SpineFixed.refl cs[i])
  | .variants _ _ _ cs _ => .variants rfl (fun i _ _ => Value.SpineFixed.refl cs[i])
  | .fakeMutLoan _ c => .fakeMutLoan (Value.SpineFixed.refl c)
  | .shrLoan _ _ _ c => .shrLoan (Value.SpineFixed.refl c)
  | .resLoan _ _ _ _ _ c _ _ _ _ _ => .resLoan (Value.SpineFixed.refl c)
  | .activatedResLoan _ _ _ _ _ c => .activatedResLoan (Value.SpineFixed.refl c)
  | .activatedResBorrow _ _ _ _ c => .activatedResBorrow (Value.SpineFixed.refl c)
  | .ifThenElse _ _ c _ _ => .ifThenElse (Value.SpineFixed.refl c)
  | .lit .. | .var .. | .mutLoan .. | .deadMutBorrow .. | .cyclicMutBorrow .. | .pinnedMutBorrow ..
  | .virtualMutLoan .. | .shrBorrow .. | .deadShrBorrow .. | .bot .. | .cyclicMutLoan ..
  | .resBorrow .. | .cyclicResLoan .. | .cyclicResBorrow .. | .fnPtr .. =>
      .of_inert fun e h => by
        cases e with
        | var | deref | loan | cycle | bot | field | ifThenElse =>
            simp [Value.FoldedSpineAlong] at h
termination_by v => sizeOf v
decreasing_by
  all_goals simp_wf
  all_goals first
    | omega
    | (have := List.sizeOf_lt_of_mem (List.getElem_mem ‹_›); omega)

/-- Relating the `i`-th child of a list after a `set` at `i`. -/
theorem Value.SpineFixed.set_rel {cs : List Value} {i : Nat} {c d : Value}
    (hc : cs[i]? = some c) (hcd : Value.SpineFixed c d) :
    ∀ j (h₁ : j < cs.length) (h₂ : j < (cs.set i d).length),
      Value.SpineFixed cs[j] (cs.set i d)[j] := by
  intro j h₁ h₂
  rw [List.getElem_set]
  split
  · subst j
    obtain ⟨_, rfl⟩ := List.getElem?_eq_some_iff.mp hc
    exact hcd
  · exact Value.SpineFixed.refl _

/-- **A write of a node spine-fixed with respect to the node it replaces is spine-fixed**: the write
    path's nodes keep their heads (an inert ancestor stays inert, and is no mutable loan). -/
theorem Write.spineFixed {v x out : Value} {W : PathElems} (hw : Write v W x out)
    (hleaf : ∀ n, Read v W n → Value.SpineFixed n x) : Value.SpineFixed v out := by
  induction hw with
  | base hp ho =>
      subst hp ho
      exact hleaf _ (.base rfl rfl)
  | derefBox hv hp ho _ ih =>
      subst hv hp ho
      exact .box (ih fun n hr => hleaf n (.derefBox rfl rfl hr))
  | derefMutBorrow hv hp ho _ ih =>
      subst hv hp ho
      exact .mutBorrow (ih fun n hr => hleaf n (.derefMutBorrow rfl rfl hr))
  | fakeMutLoan hv hp ho _ ih =>
      subst hv hp ho
      exact .fakeMutLoan (ih fun n hr => hleaf n (.fakeMutLoan rfl rfl hr))
  | shrLoan hv hp ho _ ih =>
      subst hv hp ho
      exact .shrLoan (ih fun n hr => hleaf n (.shrLoan rfl rfl hr))
  | activatedResBorrow hv hp ho _ ih =>
      subst hv hp ho
      exact .activatedResBorrow (ih fun n hr => hleaf n (.activatedResBorrow rfl rfl hr))
  | resLoan hv hp ho _ ih =>
      subst hv hp ho
      exact .resLoan (ih fun n hr => hleaf n (.resLoan rfl rfl hr))
  | activatedResLoan hv hp ho _ ih =>
      subst hv hp ho
      exact .activatedResLoan (ih fun n hr => hleaf n (.activatedResLoan rfl rfl hr))
  | fieldTuple hv hi hp ho _ ih =>
      subst hv hp ho
      exact .tuple (List.length_set ..).symm
        (Value.SpineFixed.set_rel hi (ih fun n hr => hleaf n (.fieldTuple rfl hi rfl hr)))
  | fieldAdt hv hi hp ho _ ih =>
      subst hv hp ho
      exact .adt (List.length_set ..).symm
        (Value.SpineFixed.set_rel hi (ih fun n hr => hleaf n (.fieldAdt rfl hi rfl hr)))
  | ifThenElse hv hp ho _ ih =>
      subst hv hp ho
      exact .ifThenElse (ih fun n hr => hleaf n (.ifThenElse rfl rfl hr))
  | fieldVariants hv hi hp ho _ ih =>
      subst hv hp ho
      exact .variants (List.length_set ..).symm
        (Value.SpineFixed.set_rel hi (ih fun n hr => hleaf n (.fieldVariants rfl hi rfl hr)))
  | var hv hp ho | cyclicMutBorrow hv hp ho | pinnedMutBorrow hv hp ho | virtualMutLoan hv hp ho
  | bot hv hp ho | cyclicResLoan hv hp ho =>
      subst hv hp ho
      refine .inert ?_ ?_ (fun α₀ => ?_) (fun a => by simp [Value.SoftHeadSF])
        (fun a => by simp [Value.RbHeadSF_m402A])
      · intro e h
        cases e with
        | var | deref | loan | cycle | bot | field | ifThenElse =>
            simp [Value.FoldedSpineAlong] at h
      · intro e h
        cases e with
        | var | deref | loan | cycle | bot | field | ifThenElse =>
            simp [Value.FoldedSpineAlong] at h
      · simp [Value.LoanHeadSF]
  | deadMutBorrow hv hp ho _ _ | deadShrBorrow hv hp ho _ _ =>
      subst hv hp ho
      refine .inert ?_ ?_ (fun α₀ => ?_) (fun a => by simp [Value.SoftHeadSF])
        (fun a => by simp [Value.RbHeadSF_m402A])
      · intro e h
        cases e with
        | var | deref | loan | cycle | bot | field | ifThenElse =>
            simp [Value.FoldedSpineAlong] at h
      · intro e h
        cases e with
        | var | deref | loan | cycle | bot | field | ifThenElse =>
            simp [Value.FoldedSpineAlong] at h
      · simp [Value.LoanHeadSF]

/-- The shared-borrow leaf rewrite (the current-view producer) is spine-fixed. -/
theorem Value.SpineFixed.shrBorrow_leaf {ℓ : LoanId} {α₀ : Lifetime} {τ₀ : BC.Ty}
    {α : Option Lifetime} {τ τ' : BC.Ty} :
    Value.SpineFixed (.shrBorrow ℓ α₀ τ₀ α τ) (.shrBorrow ℓ α₀ τ₀ α τ') :=
  .inert (fun e h => by
      cases e with
      | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.FoldedSpineAlong] at h)
    (fun e h => by
      cases e with
      | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.FoldedSpineAlong] at h)
    (fun _ => by simp [Value.LoanHeadSF]) (fun _ => by simp [Value.SoftHeadSF])
    fun _ => by simp [Value.RbHeadSF_m402A]

/-- The cyclic reserved borrow leaf rewrite (the cyclic-base producers) is spine-fixed. -/
theorem Value.SpineFixed.cyclicResBorrow_leaf {ℓ : LoanId} {Α_c : BC.LftSet} {b₀ : Lifetime}
    {β : Option Lifetime} {f₀ f p p' : BC.Ty} {ts ts' : List BC.Ty} :
    Value.SpineFixed (.cyclicResBorrow ℓ Α_c b₀ β f₀ f p ts)
      (.cyclicResBorrow ℓ Α_c b₀ β f₀ f p' ts') :=
  .inert (fun e h => by
      cases e with
      | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.FoldedSpineAlong] at h)
    (fun e h => by
      cases e with
      | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.FoldedSpineAlong] at h)
    (fun _ => by simp [Value.LoanHeadSF]) (fun _ => by simp [Value.SoftHeadSF])
    fun _ => by simp [Value.RbHeadSF_m402A]

/-- The lowering of an activated reserved borrow's promise is not spine-fixed. -/
theorem Value.not_spineFixed_arb {a β : Option Lifetime} {p p' f : BC.Ty} {c c' : Value}
    (hne : p ≠ p') :
    ¬ Value.SpineFixed (.activatedResBorrow a p β f c) (.activatedResBorrow a p' β f c') := by
  intro h
  cases h with
  | inert hn _ _ => exact hn .loan (by simp [Value.FoldedSpineAlong])
  | activatedResBorrow _ => exact hne rfl

/-- The lowering of an activated reserved loan's future type is not spine-fixed. -/
theorem Value.not_spineFixed_arl {a β : Option Lifetime} {p pc f f' : BC.Ty} {c c' : Value}
    (hne : f ≠ f') :
    ¬ Value.SpineFixed (.activatedResLoan a p pc β f c) (.activatedResLoan a p pc β f' c') := by
  intro h
  cases h with
  | inert hn _ _ => exact hn .loan (by simp [Value.FoldedSpineAlong])
  | activatedResLoan _ => exact hne rfl

end BorrowCheck.LLBCA

end
