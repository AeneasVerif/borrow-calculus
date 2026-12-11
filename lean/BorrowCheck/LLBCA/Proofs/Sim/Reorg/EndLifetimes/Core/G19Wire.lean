module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Core.G19Typed

/-!
# G19 (a): the descent from the written output to the subject (round 35b)

A subject read below the written output `v_out` of Eval-CallPtr-Body-Return is reached along a
path whose nodes are of three kinds:

* nodes whose BC view shows the child covariantly (`Value.CovSeeAt`: tuples, boxes, mutable-borrow
  currents, constructed ADTs, fake and shared loans, the current of a reserved loan in its reserved
  view, conditionals);
* **typed nodes** (`Value.TypedChild`): the fields of a folded ADT of a constructor without
  existential lifetime (anchored at a lifetime dead in the phase context), the contents of a pinned
  mutable borrow and of the activated reserved pairs;
* the remaining nodes (`Value.G19Stop`): `var` payloads, cyclic mutable borrows (their content is
  typed cross-value), the forgettability sources (bottoms, dead borrows, virtual mutable loans, cyclic reserved
  loans, the non-reserved view of a reserved loan) and the folds of constructors with existential
  lifetimes.

`Value.g19Descent`: a read from a well-formed value either is a `Value.TypedPath` (in the context
of the well-formedness), or passes a `Value.G19Stop` node. With the CallPtr provenance, a typed path
gives the subject's kill-form (`ReorgEnd.CallPtrProv.typedPath_killForm`), so the subjects below
the output reduce to those below a stop node (`ReorgEnd.CallPtrProv.read_killForm_or_stop`).
Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx}

/-- Proof-only: **the nodes at which the G19 descent stops** (round 35b): a `var` payload, a cyclic
    mutable borrow, a forgettability source (bottom, virtual mutable loan, cyclic reserved loan, the
    non-reserved view of a reserved loan), or a fold of a constructor with existential lifetimes. -/
def Value.G19Stop : Value → Prop
  | .var .. => True
  | .cyclicMutBorrow .. => True
  | .virtualMutLoan .. => True
  | .bot .. => True
  | .deadMutBorrow .. => True
  | .deadShrBorrow .. => True
  | .cyclicResLoan .. => True
  | .resLoan false .. => True
  | .adt _ _ false _ _ _ ηs _ _ => ηs ≠ []
  | _ => False

/-- Proof-only: the folds of constructors read in `v` along a path without bottom are anchored
    at a lifetime dead in `Ξ` (the shape of G19-A, `ReorgEnd.CallPtrProv.hanch`). -/
def Value.G19Anchored (Ξ : BC.LftCtx) (v : Value) : Prop :=
  ∀ (S : PathElems) (T : String) (n : Nat) (hdr : Option AdtHeader) (τs : List BC.Ty)
    (υs : List Value) (ηs : List Lifetime) (ζ : Option Lifetime) (φ : Bool),
    Read v S (.adt T n false hdr τs υs ηs ζ φ) →
    (∀ (S₁ S₂ : PathElems) (o : Option Value) (τ : BC.Ty), S = S₁ ++ S₂ →
      ¬ Read v S₁ (.bot o τ)) →
    BC.LftDead Ξ ζ

/-- The anchoring passes to a child of a node that is not a bottom. -/
theorem Value.G19Anchored.child {Ξ : BC.LftCtx} {v c : Value} {e : PathElem}
    (h : Value.G19Anchored Ξ v) (hc : v.childAt e = some c)
    (hnb : ∀ (o : Option Value) (τ : BC.Ty), v ≠ .bot o τ) : Value.G19Anchored Ξ c := by
  intro S T n hdr τs υs ηs ζ φ hr hfree
  refine h (e :: S) T n hdr τs υs ηs ζ φ (Read.cons_iff.mpr ⟨c, hc, hr⟩) ?_
  intro S₁ S₂ o τ hS hb
  cases S₁ with
  | nil => exact hnb o τ (Read.det hb (.base rfl rfl)).symm
  | cons e' S₁' =>
      simp only [List.cons_append, List.cons.injEq] at hS
      obtain ⟨rfl, rfl⟩ := hS
      obtain ⟨c', hc', hb'⟩ := Read.cons_iff.mp hb
      rw [hc] at hc'
      cases hc'
      exact hfree S₁' S₂ o τ rfl hb'

/-- The fold at the root is anchored at a dead lifetime. -/
theorem Value.G19Anchored.self {Ξ : BC.LftCtx} {T : String} {n : Nat} {hdr : Option AdtHeader}
    {τs : List BC.Ty} {υs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool}
    (h : Value.G19Anchored Ξ (.adt T n false hdr τs υs ηs ζ φ)) : BC.LftDead Ξ ζ := by
  refine h [] T n hdr τs υs ηs ζ φ (.base rfl rfl) ?_
  intro S₁ S₂ o τ hS hb
  obtain ⟨rfl, -⟩ := List.append_eq_nil_iff.mp hS.symm
  cases Read.det hb (.base rfl rfl)

/-- Proof-only: a `Value.G19Stop` node is read in `v` at a prefix of the path `S`. -/
def Value.G19StopOn (v : Value) (S : PathElems) : Prop :=
  ∃ (S₁ S₂ : PathElems) (y : Value), S = S₁ ++ S₂ ∧ Read v S₁ y ∧ y.G19Stop

/-- A stop on a child's path is a stop on its parent's. -/
theorem Value.G19StopOn.parent {v c : Value} {e : PathElem} {S : PathElems}
    (hc : v.childAt e = some c) (h : c.G19StopOn S) : v.G19StopOn (e :: S) := by
  obtain ⟨S₁, S₂, y, rfl, hr, hs⟩ := h
  exact ⟨e :: S₁, S₂, y, rfl, Read.cons_iff.mpr ⟨c, hc, hr⟩, hs⟩

/-- A stop node is a stop on every path from itself. -/
theorem Value.G19StopOn.self {v : Value} {S : PathElems} (h : v.G19Stop) : v.G19StopOn S :=
  ⟨[], S, v, rfl, .base rfl rfl, h⟩

/-- A typed path from a child reached covariantly is a typed path from its parent. -/
theorem Value.TypedPath.lift {Δ : TyVarCtx} {Ξ : BC.LftCtx} {v c m : Value}
    (hstep : ∀ {S : PathElems} {y : Value}, Value.CovSeeAt c S y → ∃ S', Value.CovSeeAt v S' y)
    (h : Value.TypedPath D Δ Ξ c m) : Value.TypedPath D Δ Ξ v m := by
  cases h with
  | see hs =>
      obtain ⟨_, hs'⟩ := hstep hs
      exact .see hs'
  | typed hs htc hwc hΘ hp =>
      obtain ⟨_, hs'⟩ := hstep hs
      exact .typed hs' htc hwc hΘ hp

/-- A covariant step of the descent. -/
theorem Value.g19Descent_see {Δ : TyVarCtx} {Ξ : BC.LftCtx} {v c m : Value} {e : PathElem}
    {P : PathElems} (hc : v.childAt e = some c)
    (hstep : ∀ {S : PathElems} {y : Value}, Value.CovSeeAt c S y → ∃ S', Value.CovSeeAt v S' y)
    (h : Value.TypedPath D Δ Ξ c m ∨ c.G19StopOn P) :
    Value.TypedPath D Δ Ξ v m ∨ v.G19StopOn (e :: P) := by
  rcases h with h | h
  · exact .inl (h.lift hstep)
  · exact .inr (h.parent hc)

/-- A typed step of the descent. -/
theorem Value.g19Descent_typed {Δ : TyVarCtx} {Ξ Θ : BC.LftCtx} {Α : BC.LftSet} {v c m : Value}
    {τ : BC.Ty} {e : PathElem} {P : PathElems} (hc : v.childAt e = some c)
    (htc : Value.TypedChild D Δ Θ Α v c τ) (hwc : c.toBC.WellFormed D Δ.toBC)
    (hΘ : BC.Ctx.Le Θ Ξ) (h : Value.TypedPath D Δ Ξ c m ∨ c.G19StopOn P) :
    Value.TypedPath D Δ Ξ v m ∨ v.G19StopOn (e :: P) := by
  rcases h with h | h
  · exact .inl (.typed .nil htc hwc hΘ h)
  · exact .inr (h.parent hc)

/-- The BC view of a well-formed value is well formed. -/
theorem Value.WellFormed.toBCWF_g19 {Δ : TyVarCtx} {Ξ : BC.LftCtx} {Α : BC.LftSet} {ad : Bool}
    {v : Value} (h : v.WellFormed D Δ Ξ Α ad) : v.toBC.WellFormed D Δ.toBC :=
  h.toBC.toWF h.toBC_closed

/-- **The G19 descent** (round 35b): a read from a well-formed value whose folds are anchored at
    dead lifetimes is a `Value.TypedPath` in the context of the well-formedness, or passes a
    `Value.G19Stop` node on the path. -/
theorem Value.g19Descent {Δ : TyVarCtx} {Ξ : BC.LftCtx} {S : PathElems} {v m : Value}
    (hr : Read v S m) :
    ∀ {Α : BC.LftSet} {ad : Bool}, v.WellFormed D Δ Ξ Α ad → Value.G19Anchored Ξ v →
      Value.TypedPath D Δ Ξ v m ∨ v.G19StopOn S := by
  induction hr with
  | base _ he =>
      intro _ _ _ _
      subst he
      exact .inl (.see .nil)
  | var he _ _ _ =>
      intro _ _ _ _
      subst he
      exact .inr (.self trivial)
  | derefBox he hp _ ih =>
      intro Α ad hw ha
      subst he hp
      exact Value.g19Descent_see (e := .deref) rfl (fun hs => ⟨_, .box hs⟩)
        (ih hw (ha.child (e := .deref) rfl (by simp)))
  | derefMutBorrow he hp _ ih =>
      intro Α ad hw ha
      subst he hp
      exact Value.g19Descent_see (e := .deref) rfl (fun hs => ⟨_, .mutBorrow hs⟩)
        (ih hw.2.2.2.1 (ha.child (e := .deref) rfl (by simp)))
  | cyclicMutBorrow he _ _ _ =>
      intro _ _ _ _
      subst he
      exact .inr (.self trivial)
  | pinnedMutBorrow he hp _ ih =>
      intro Α ad hw ha
      subst he hp
      exact Value.g19Descent_typed (e := .deref) rfl (.pinnedMutBorrow hw.2.2.1)
        hw.2.2.2.1.toBCWF_g19 (BC.Ctx.Le.refl _)
        (ih hw.2.2.2.1 (ha.child (e := .deref) rfl (by simp)))
  | virtualMutLoan he _ _ _ =>
      intro _ _ _ _
      subst he
      exact .inr (.self trivial)
  | fakeMutLoan he hp _ ih =>
      intro Α ad hw ha
      subst he hp
      exact Value.g19Descent_see (e := .loan) rfl (fun hs => ⟨_, .fakeMutLoan hs⟩)
        (ih hw (ha.child (e := .loan) rfl (by simp)))
  | bot he _ _ _ =>
      intro _ _ _ _
      subst he
      exact .inr (.self trivial)
  | deadMutBorrow he _ _ _ =>
      intro _ _ _ _
      subst he
      exact .inr (.self trivial)
  | deadShrBorrow he _ _ _ =>
      intro _ _ _ _
      subst he
      exact .inr (.self trivial)
  | shrLoan he hp _ ih =>
      intro Α ad hw ha
      subst he hp
      exact Value.g19Descent_see (e := .loan) rfl (fun hs => ⟨_, .shrLoan hs⟩)
        (ih hw.2 (ha.child (e := .loan) rfl (by simp)))
  | activatedResBorrow he hp _ ih =>
      intro Α ad hw ha
      subst he hp
      exact Value.g19Descent_typed (e := .loan) rfl (.activatedResBorrow hw.2.2)
        hw.2.1.toBCWF_g19 (BC.Ctx.Le.refl _)
        (ih hw.2.1 (ha.child (e := .loan) rfl (by simp)))
  | @resLoan _ _ _ res _ _ _ _ _ _ _ _ _ _ _ he hp _ ih =>
      intro Α ad hw ha
      subst he hp
      cases res with
      | false => exact .inr (.self trivial)
      | true =>
          exact Value.g19Descent_see (e := .loan) rfl (fun hs => ⟨_, .resLoan hs⟩)
            (ih hw.2.2.2.1 (ha.child (e := .loan) rfl (by simp)))
  | activatedResLoan he hp _ ih =>
      intro Α ad hw ha
      subst he hp
      exact Value.g19Descent_typed (e := .loan) rfl (.activatedResLoan hw.2.2.2)
        hw.2.2.1.toBCWF_g19 (BC.Ctx.Le.refl _)
        (ih hw.2.2.1 (ha.child (e := .loan) rfl (by simp)))
  | cyclicResLoan he _ _ _ =>
      intro _ _ _ _
      subst he
      exact .inr (.self trivial)
  | fieldTuple he hget hp _ ih =>
      intro Α ad hw ha
      subst he hp
      obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hget
      exact Value.g19Descent_see (e := .field _) hget (fun hs => ⟨_, .tuple hget hs⟩)
        (ih (Values.WellFormed.get hw _ hi) (ha.child (e := .field _) hget (by simp)))
  | @fieldVariants _ _ υ_f T n τs υs V f _ _ he hget hp _ ih =>
      intro Α ad hw ha
      subst he hp
      obtain ⟨hi, hυ⟩ := List.getElem?_eq_some_iff.mp hget
      /- The guard `n < V.length` (`Value.WellFormed.variants_lt_length_ksb`). -/
      have hnV : n < V.length := by
        obtain ⟨-, ⟨T_d, hd, hn, hVwf, -⟩, -⟩ := hw
        obtain ⟨-, ⟨T_d', hd', -, hlenV, -⟩, -⟩ := BC.Ty.WellFormedL.variants_iff.mp hVwf.toL
        obtain rfl := hd.unique hd'
        rw [List.length_set] at hlenV
        omega
      have hwc : υ_f.WellFormed D Δ Ξ Α ad := hυ ▸ Values.WellFormed.get hw.2.2 f hi
      /- The field is a typed child at its own BC view, a field of the actual variant. -/
      have hmemV : some (υs.map Value.toBC) ∈ V.set n (some (υs.map Value.toBC)) :=
        List.mem_iff_getElem.mpr ⟨n, by simpa using hnV, by simp⟩
      have hmemυ : υ_f.toBC ∈ υs.map Value.toBC := List.mem_map_of_mem (List.mem_of_getElem? hget)
      have htc : Value.TypedChild D Δ Ξ Α (.variants T n τs υs V) υ_f υ_f.toBC :=
        ⟨.refl, fun ht => by
          simp only [Value.toBC]
          exact .variants rfl hmemV hmemυ ht, fun hn => by
          simp only [Value.toBC]
          exact .variants rfl hmemV hmemυ hn⟩
      exact Value.g19Descent_typed (e := .field f) hget htc hwc.toBCWF_g19 (BC.Ctx.Le.refl _)
        (ih hwc (ha.child (e := .field f) hget (by simp)))
  | ifThenElse he hp _ ih =>
      intro Α ad hw ha
      subst he hp
      exact Value.g19Descent_see (e := .ifThenElse) rfl (fun hs => ⟨_, .ifThenElse hs⟩)
        (ih hw.1 (ha.child (e := .ifThenElse) rfl (by simp)))
  | @fieldAdt _ _ υ_f T n cons hdr τs υs ηs ζ φ f _ _ he hget hp _ ih =>
      intro Α ad hw ha
      subst he hp
      have hac := ha.child (e := .field f) hget (by simp)
      obtain ⟨hi, hυ⟩ := List.getElem?_eq_some_iff.mp hget
      obtain ⟨T_d, hd, hcons, -, -, -, -, hfalse, hlen, -, htyped, hvs, -⟩ := hw
      have hwc : υ_f.WellFormed D Δ Ξ Α ad := hυ ▸ Values.WellFormed.get hvs f hi
      cases cons with
      | true =>
          exact Value.g19Descent_see (e := .field f) hget (fun hs => ⟨_, .cons hget hs⟩)
            (ih hwc hac)
      | false =>
          cases ηs with
          | cons η ηs => exact .inr (.self (by simp [Value.G19Stop]))
          | nil =>
              obtain ⟨⟨αs, θ₀⟩, rfl⟩ := Option.ne_none_iff_exists'.mp
                (fun h => Bool.false_ne_true (hcons.mpr h))
              have hex : T_d.ctorExists n = [] :=
                List.eq_nil_of_length_eq_zero ((hfalse rfl).1.symm)
              simp only [Bool.false_eq_true, if_false, Option.map_some, Option.getD_some,
                List.map_nil] at hlen htyped
              have hty := htyped trivial f hi (hlen ▸ hi)
              rw [hυ] at hty
              simp only [BC.TypeDecl.fieldTypes_of_ctorExists_nil hex] at hty
              have hΘ : BC.Ctx.Le (Ξ.killOpt ζ) Ξ := by
                rw [BC.LftCtx.kill_eq_of_dead ha.self]
                exact BC.Ctx.Le.refl _
              exact Value.g19Descent_typed (e := .field f) hget
                (.fold hd hex (List.getElem_mem _) hty) hwc.toBCWF_g19 hΘ (ih hwc hac)

/-- A read below the root of an environment read is a read of the root's value. -/
theorem EnvRead.read_below_g19 {Ω : Env} {π : Path} {v x : Value} {S : PathElems}
    (hv : EnvRead Ω π v) (hx : EnvRead Ω ⟨π.pos, π.projs ++ S⟩ x) : Read v S x := by
  cases hv with
  | base hl hr =>
      cases hx with
      | base hl' hr' =>
          rw [hl] at hl'
          cases hl'
          obtain ⟨x', hx', hS⟩ := Read.split hr'
          obtain rfl := Read.det hx' hr
          exact hS

/-- **The anchoring of the written output** (G19-A, `ReorgEnd.CallPtrProv.hanch`): the folds
    read in `v_out` along a path without bottom are anchored at `∅` or `γ`, both dead in the phase
    context `kill(Γ.freshBelow γ, {γ})^Ω` (`γ` is not hidden: it is a lifetime of
    `Γ.freshBelow γ`). -/
theorem ReorgEnd.CallPtrProv.anchored {Δ : TyVarCtx} {Γ : BC.LftCtx} {γ : Lifetime} {Ω : Env}
    {π_d : Path} {v_out : Value} {τ'_out : BC.Ty}
    (hp : ReorgEnd.CallPtrProv D Δ Γ γ Ω π_d v_out τ'_out)
    (hhw₀ : Ω.hidden.toFinset ∩ (Γ.freshBelow γ).lifetimes = ∅) :
    Value.G19Anchored (Env.hctx ((Γ.freshBelow γ).kill {γ}) Ω) v_out := by
  intro S T n hdr τs υs ηs ζ φ hr hfree
  have hread : EnvRead Ω ⟨π_d.pos, π_d.projs ++ S⟩ (.adt T n false hdr τs υs ηs ζ φ) := by
    cases hp.hread with
    | base hl hrd => exact .base hl (Read.append hrd hr)
  rcases hp.hanch ⟨π_d.pos, π_d.projs ++ S⟩ S T n hdr τs υs ηs ζ φ rfl rfl hread
      (fun ⟨S₁, S₂, o, τ, hS, hb⟩ =>
        hfree S₁ S₂ o τ hS (EnvRead.read_below_g19 hp.hread hb)) with rfl | rfl
  · exact (.emptyDead rfl)
  · refine .dead rfl fun hl => ?_
    rcases (Env.hctx_live_mem_iff _ _ _).mp hl with hl | hl
    · cases BC.LftDead.killSet_mem (Γ.freshBelow γ) (Finset.mem_singleton_self γ) with
      | emptyDead hα_eq => cases hα_eq
      | dead hα_eq hn => cases hα_eq; exact hn hl
    · have hm : γ ∈ Ω.hidden.toFinset ∩ (Γ.freshBelow γ).lifetimes :=
        Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hl, by
          simp only [BC.LftCtx.lifetimes, BC.LftCtx.freshBelow, Finset.mem_union,
            Finset.mem_insert, true_or]⟩
      rw [hhw₀] at hm
      exact Finset.notMem_empty γ hm

/-- **G19 (a) below the written output** (round 35b): at the relaxed `End {γ}`, a subject read
    below `v_out` (well-formed in the phase context), with its initial lifetime hidden and
    unprotected in the phase and its view below it, has its kill-form in the phase context, or
    is read below a `Value.G19Stop` node of `v_out` (`Value.g19Descent`,
    `ReorgEnd.CallPtrProv.typedPath_killForm`). -/
theorem ReorgEnd.CallPtrProv.read_killForm_or_stop {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {γ : Lifetime} {Ω : Env} {π_d : Path} {v_out : Value} {τ'_out : BC.Ty}
    (hp : ReorgEnd.CallPtrProv D Δ Γ γ Ω π_d v_out τ'_out) (hD : D.WellFormed)
    (hhw₀ : Ω.hidden.toFinset ∩ (Γ.freshBelow γ).lifetimes = ∅) {Α : BC.LftSet} {ad : Bool}
    (hwf : v_out.WellFormed D Δ (Env.hctx ((Γ.freshBelow γ).kill {γ}) Ω) Α ad)
    {S : PathElems} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty}
    {w : Value} (hS : Read v_out S (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) (hα₀ : α₀ ∈ Ω.hidden)
    (hprot : α₀ ∉ Env.prot ((Γ.freshBelow γ).kill {γ}) Ω)
    (hle : BC.LftLe (Env.hctx ((Γ.freshBelow γ).kill {γ}) Ω) α (some α₀)) :
    HasType D Δ ((Env.hctx ((Γ.freshBelow γ).kill {γ}) Ω).killOpt α) ∅ w τ_p ∨
      v_out.G19StopOn S := by
  have hhw : Ω.hidden.toFinset ∩ ((Γ.freshBelow γ).kill {γ}).lifetimes = ∅ :=
    Finset.eq_empty_of_forall_notMem fun z hz => by
      obtain ⟨h1, h2⟩ := Finset.mem_inter.mp hz
      have hm : z ∈ Ω.hidden.toFinset ∩ (Γ.freshBelow γ).lifetimes :=
        Finset.mem_inter.mpr ⟨h1, BC.Tactics.lifetimes_killSet_subset _ _ h2⟩
      rw [hhw₀] at hm
      exact Finset.notMem_empty z hm
  rcases Value.g19Descent hS hwf (hp.anchored hhw₀) with hpath | hstop
  · exact .inl (hp.typedPath_killForm hD hhw hpath hα₀ hprot hle)
  · exact .inr hstop

end BorrowCheck.LLBCA

end
