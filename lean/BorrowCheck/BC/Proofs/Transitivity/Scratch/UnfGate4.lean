/-
  BorrowCheck.BC.Proofs.Transitivity.Scratch.UnfGate4 —
  **laneH2's gate-4 experiment.**  A scratch module; nothing in `BorrowCheck.BC`
  proper imports it, and ⛔ it is deliberately **NOT registered** in
  `Scratch.lean` while it is being written.

  `Scratch/UnfGate3.lean` discharges `composeField`'s gates 2 and 3 from `Hunf`'s
  own hypotheses on an all-`base` covariant chain
  (`UnfGate3.gates23_of_hunf_hypotheses`).  Gate 4 —
  `SubtypeVT.mkAdtFields` — is the last one.

  ⭐ Read at source, `SubtypeVT.mkAdtFields` (`SubtypeTCompose.lean`) answers
  `none` in **exactly two** of its branches, and both are polarity failures:

  * `(cons, adt)` at a multi-constructor `T`, routed through
    `SubtypeVT.consAdtCov`, which is `some` **only** at `covariant`;
  * `(adt, cons)` at a multi-constructor `T`, routed through
    `SubtypeVT.adtStructContra`, which is `some` **only** at `contravariant`.

  Every other branch is an outright `some`, including `(adt, adt)`.

  ⇒ at `p = covariant` — the polarity `GenChain.Reachable.entry` produces — the
  only way gate 4 can fail is `(adt, cons)` at a multi-constructor `T`.  This
  module shows that shape **cannot arise** on an all-`base` chain whose header
  view fires, because the only rule that takes a folded endpoint to an unfolded
  one is `Subtype-Adt-Struct`, and it carries
  `(D.lookup T).constructors.length = 1`.

  ⛔ **No dead-loan reasoning is used anywhere in this file**, and nothing here
  mentions `SubtypeT.mutLoanDeadLeft` or `SubtypeT.shrLoanDeadLeft`.
-/
import BorrowCheck.BC.Proofs.Transitivity.Scratch.UnfGate3

namespace BorrowCheck.BC
namespace UnfGate4

open UnfGate3

/-! ## §1 — folded stays folded, unless the declaration is a struct -/

/-- **One covariant `base` element out of a folded endpoint.**  Either its right
    endpoint is folded at the same `T`, or the element is `Subtype-Adt-Struct`
    and hands over `(D.lookup T).constructors.length = 1`.

    The other two ADT rules — `Subtype-Cons` and `Subtype-Cons-Adt` — pin their
    *left* endpoint to a constructor value, so they cannot occur here. -/
theorem base_step_folded {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {a b : Value} (h : SubtypeT D Δ Γ a b)
    (hhdr : ((Gen.base (SubtypeVT.covariant h)).asAdtHeader?).isSome = true)
    {T : String} {αs : List (Option Lifetime)} {τs : List Value}
    (ha : a = Value.adt T αs τs) :
    (∃ αs' τs', b = Value.adt T αs' τs') ∨
      (D.lookup T).constructors.length = 1 := by
  cases h
  case adt T₀ αs₀ αs₀' τs₀ τs₀' hlenα hlenτ hα hτ hv hv' =>
      rw [ha] at hv
      injection hv with hT
      subst hT
      exact Or.inl ⟨_, _, hv'⟩
  case cons T₀ n αs₀ αs₀' τs₀ τs₀' υs υs' hlenυ hadt hf hv hv' =>
      rw [ha] at hv; exact absurd hv (by simp)
  case consAdt T₀ n αs₀ αs₀' τs₀ τs₀' υs τf st hn hft hlenυ hadt hf hv hv' =>
      rw [ha] at hv; exact absurd hv (by simp)
  case adtStruct T₀ αs₀ αs₀' τs₀ τs₀' υs τf st hone hft hlenυ hadt hf hv hv' =>
      rw [ha] at hv
      injection hv with hT
      subst hT
      exact Or.inr hone
  all_goals
    (exfalso; revert hhdr
     simp [Gen.asAdtHeader?, SubtypeVT.adtHeader?, SubtypeT.adtHeader?])

/-- The `Gen`-element form. -/
theorem gen_step_folded {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {a b : Value} (g : Gen D Δ Γ Variance.covariant a b) (hb : g.IsBase)
    (hhdr : (g.asAdtHeader?).isSome = true)
    {T : String} {αs : List (Option Lifetime)} {τs : List Value}
    (ha : a = Value.adt T αs τs) :
    (∃ αs' τs', b = Value.adt T αs' τs') ∨
      (D.lookup T).constructors.length = 1 := by
  obtain ⟨h, rfl⟩ := exists_base_of_isBase g hb
  cases h
  case covariant h₀ => exact base_step_folded h₀ hhdr ha

/-- ⭐⭐ **THE CHAIN FACT.**  On an all-`base` covariant chain whose header view
    fires, a folded left endpoint means either a folded right endpoint, or a
    **struct** declaration.  A folded-to-unfolded run at a multi-constructor `T`
    does not exist. -/
theorem struct_of_folded_left {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} :
    {a b : Value} → (c : GenChain D Δ Γ Variance.covariant a b) → c.AllBase →
    (c.asAdtHeader?).isSome = true →
    ∀ {T : String} {αs : List (Option Lifetime)} {τs : List Value},
      a = Value.adt T αs τs →
      (∃ αs' τs', b = Value.adt T αs' τs') ∨
        (D.lookup T).constructors.length = 1
  | _, _, .single g, hab, hs, _, _, _, ha =>
      gen_step_folded g hab (single_headered g hs) ha
  | _, _, .cons g c, hab, hs, _, _, _, ha => by
      rcases gen_step_folded g hab.1 (cons_head_headered g c hs) ha with
        ⟨αs', τs', hm⟩ | hone
      · exact struct_of_folded_left c hab.2 (cons_tail_headered g c hs) hm
      · exact Or.inr hone

/-! ## §2 — ⭐⭐⭐ GATE 4 -/

/-- **`SubtypeVT.mkAdtFields` fires at `covariant`** as soon as the left endpoint
    is a constructor value **or** the declaration is a struct.

    Branch by branch: `(cons, cons)` is an outright `some`; `(cons, adt)` is
    `some` at a struct and otherwise routes through `SubtypeVT.consAdtCov`, which
    is `some` **at covariant**; `(adt, cons)` is `some` at a struct — and only
    there, since `SubtypeVT.adtStructContra` is `none` at covariant; `(adt, adt)`
    is an outright `some`. -/
theorem mkAdtFields_isSome_covariant {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {a b : Value} {T : String} {ctor : Nat}
    {αs αs' : List (Option Lifetime)} {τs τs' left right : List Value}
    (hwa : a.WellFormed D Δ) (hwb : b.WellFormed D Δ)
    (ha : a.HasAdtFields D T αs τs ctor left)
    (hb : b.HasAdtFields D T αs' τs' ctor right)
    (hlen : left.length = right.length)
    (hadt : SubtypeVT D Δ Γ Variance.covariant (.adt T αs τs) (.adt T αs' τs'))
    (hfs : ∀ k (hk : k < left.length) (hk' : k < right.length),
      SubtypeVT D Δ Γ Variance.covariant left[k] right[k])
    (hok : a = Value.cons T ctor αs τs left ∨
      (D.lookup T).constructors.length = 1) :
    (SubtypeVT.mkAdtFields hwa hwb ha hb hlen hadt hfs).isSome = true := by
  unfold SubtypeVT.mkAdtFields
  split
  · split
    · simp
    · split
      · simp
      · rename_i hac hnb hns
        simp only [SubtypeVT.consAdtCov, Option.map_some, Option.isSome_some]
  · rename_i hna
    split
    · rename_i hbc
      have hstruct : (D.lookup T).constructors.length = 1 := by
        rcases hok with hc | hs
        · exact absurd hc hna
        · exact hs
      rw [dif_pos hstruct]
      simp
    · simp

/-! ## §3 — ⭐⭐⭐ ALL FOUR GATES: `Hunf` ON AN ALL-`base` COVARIANT CHAIN -/

/-- Gate 4's side condition, discharged from `Hunf`'s hypotheses. -/
theorem gate4_hok {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {a b : Value}
    {ctor n : Nat} {rs : List (Root D Δ)} {ns : List DerivSkel}
    (c : GenChain D Δ Γ Variance.covariant a b) (hab : c.AllBase)
    (hs : (c.asAdtHeader?).isSome = true)
    (v : AdtFieldsChain D Δ Γ Variance.covariant a b ctor n rs ns)
    (hnf : ¬ ((∃ T αs τs, a = Value.adt T αs τs) ∧
              (∃ T αs τs, b = Value.adt T αs τs))) :
    a = Value.cons v.T ctor v.αs v.τs v.left ∨
      (D.lookup v.T).constructors.length = 1 := by
  rcases v.ha with ⟨he, -⟩ | ⟨υs, he, hfs⟩
  · rcases struct_of_folded_left c hab hs he with ⟨αs', τs', hbf⟩ | hone
    · exact absurd ⟨⟨_, _, _, he⟩, ⟨_, _, _, hbf⟩⟩ hnf
    · exact Or.inr hone
  · exact Or.inl (by rw [hfs]; exact he)

/-- ⭐⭐⭐ **`Hunf`, ON AN ALL-`base` COVARIANT NORMALISED CHAIN.**  Every
    hypothesis is one of `Hunf`'s own, plus `(w.1).AllBase`.

    Gate 1 is `hch`; gate 2 is `UnfGate3.gate2_of_hunf_hypotheses`; gate 3 is
    `UnfGate3.gate3_guard_of_allBase`; gate 4 is
    `mkAdtFields_isSome_covariant` together with `gate4_hok`. -/
theorem composeField_isSome_of_allBase_covariant {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {a b : Value} (hD : D.WellFormed) (hwa : a.WellFormed D Δ)
    (hwb : b.WellFormed D Δ) (c : GenChain D Δ Γ Variance.covariant a b)
    (hr : c.Reachable) (hf : c.Fresh) (w : Normalised c)
    (rec : ComposeRec D Δ (c.comp₁, c.decl, c.mass))
    (hab : (w.1).AllBase)
    (hhdr : (GenChain.asAdtHeader? w.1).isSome = true)
    (hch : (composeHeader hwa hwb c hr hf w rec).isSome = true)
    (hnf : ¬ ((∃ T αs τs, a = Value.adt T αs τs) ∧
              (∃ T αs τs, b = Value.adt T αs τs))) :
    (composeField hD hwa hwb c hr hf w rec).isSome = true := by
  have h2 := UnfGate3.gate2_of_hunf_hypotheses hD (w.1) hab hhdr hwa hwb hnf
  unfold composeField
  split
  · rename_i hh; rw [hh] at hch; exact absurd hch (by simp)
  · split
    · rename_i v hfld
      rw [hfld] at h2; exact absurd h2 (by simp)
    · rename_i v hfld
      rw [dif_pos (UnfGate3.gate3_guard_of_allBase hD _ (by simp) (w.1) hab h2
        hnf v (Option.mem_def.mpr hfld))]
      exact mkAdtFields_isSome_covariant _ _ _ _ _ _ _
        (gate4_hok (w.1) hab hhdr v hnf)

/-! ## §4 — ⭐ THE `AllBase` HYPOTHESIS, MOVED ONTO THE STATE CHAIN

`GenKinds.allBase` is `⟨False, False, False, False⟩` and `Gen.Uses` is `True` on
a `base` and the corresponding flag on every other constructor, so
`Gen.Uses g GenKinds.allBase` **is** `Gen.IsBase g`.  `Normalised` carries
`∀ S, c.AllUses S → (w.1).AllUses S`, so the restriction can be stated on the
state chain `c` — where `GenChain.entry_allBase` discharges it — rather than on
the normalised `w.1`. -/

theorem isBase_of_uses_allBase {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a b : Value} (g : Gen D Δ Γ p a b)
    (h : g.Uses GenKinds.allBase) : g.IsBase := by
  cases g
  case base _ => trivial
  all_goals exact absurd h (by simp [Gen.Uses, GenKinds.allBase])

theorem allBase_of_allUses_allBase {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} :
    {a b : Value} → (c : GenChain D Δ Γ p a b) →
    c.AllUses GenKinds.allBase → c.AllBase
  | _, _, .single g, h => isBase_of_uses_allBase g h
  | _, _, .cons g c, h =>
      ⟨isBase_of_uses_allBase g h.1, allBase_of_allUses_allBase c h.2⟩

/-- ⭐⭐⭐ **`Hunf`, WITH THE RESTRICTION ON THE STATE CHAIN.**  `hallBase` is
    discharged for the compose entry by `GenChain.entry_allBase`. -/
theorem composeField_isSome_of_entry_allBase {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {a b : Value} (hD : D.WellFormed) (hwa : a.WellFormed D Δ)
    (hwb : b.WellFormed D Δ) (c : GenChain D Δ Γ Variance.covariant a b)
    (hr : c.Reachable) (hf : c.Fresh) (w : Normalised c)
    (rec : ComposeRec D Δ (c.comp₁, c.decl, c.mass))
    (hallBase : c.AllUses GenKinds.allBase)
    (hhdr : (GenChain.asAdtHeader? w.1).isSome = true)
    (hch : (composeHeader hwa hwb c hr hf w rec).isSome = true)
    (hnf : ¬ ((∃ T αs τs, a = Value.adt T αs τs) ∧
              (∃ T αs τs, b = Value.adt T αs τs))) :
    (composeField hD hwa hwb c hr hf w rec).isSome = true :=
  composeField_isSome_of_allBase_covariant hD hwa hwb c hr hf w rec
    (allBase_of_allUses_allBase (w.1) (w.2.2.2.2.2.2.2 _ hallBase))
    hhdr hch hnf

/-! ## §5 — ⏸ THE BLOCK RESTRICTION: WHAT `GenKinds.allBase` ACTUALLY EXCLUDES

`GenKinds.allBase = ⟨False, False, False, False⟩` and `Gen.Uses` is `True`
unconditionally on a `base`, so `AllUses GenKinds.allBase` is exactly "no
`subst`, no `declSub`, no `flip`, no `both` **element**".  It says nothing about
the *derivations* inside the `base`s.  Taking the four in turn, at source:

* **`declSub`** — free.  `NoDeclSub.reachable_allUses_noDeclSub_uncond` gives
  `Reachable → AllUses GenKinds.noDeclSub`, and `noDeclSub` is
  `⟨True, False, True, True⟩`, i.e. exactly "no `declSub`".
* **`flip` / `both`** — ⚠ **NOT delivered by `Normal`**, which is the natural
  guess and is refuted below.  What *is* true is weaker and is a grep, not a
  proof: `Gen.fieldBlockContra` (`Step/Fields.lean`) and `Gen.fieldBlockInv` have
  no application site in the tree, so nothing appears to build one.
* **`subst`** — ⛔ **NOT free, and the reason is recent.**  `Gen.fieldBlock`
  (`Step/Adt.lean`) returns `⟨.subst T_d ((T_d.ctor n).fields[k]) …⟩` — a
  `Gen.subst` — and it **does** have a live call site: `Gen.adtBlockField`
  (`Step/Fields.lean`), reached by `Gen.adtBlockFields?` → `Gen.baseAdtFields?`
  → `Gen.asAdtField?` → `GenChain.Reachable.adtField`.  So the ADT **field**
  descent manufactures `subst` elements, and a reachable chain below one is not
  all-`base`.

⚠⚠ **Consequence, and it is a stale-comment finding:** `SubtypeTCompose.lean`'s
`Gen.IsBase` docstring says `Gen.fieldBlock`, `Gen.fieldBlockContra` and
`Gen.fieldBlockInv` *"have no call site, so nothing is lost"*.  That is **half
false**: it holds for the latter two, but `Gen.fieldBlock` acquired a call site
when the `Gen.adtBlockFields?` arm landed — the very arm that made `Hole15b`
unconditional.  ⇒ the change that closed `Hole15b` is the same change that made
`AllBase` non-free for reachable chains.  ⛔ Not fixed here: `SubtypeTCompose.lean`
is another lane's. -/

/-- ⛔ **`Normal` does NOT deliver `AllBase`.**  `Gen.handOut?`'s `flip` arm is
    `(Gen.handOut? g₀).map …` — it **recurses** rather than answering `none`
    outright (RULE 39: read the arm).  So a `flip` over a `base` hands out
    nothing, is therefore `Normal`, and is **not** `Gen.IsBase`.

    ⇒ the block restriction cannot be discharged from `Normalised`'s `Normal`
    component. -/
theorem normal_not_allBase {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a b : Value} (h : SubtypeVT D Δ Γ p a b) :
    (GenChain.single (Gen.flip (Gen.base h))).Normal ∧
      ¬ (GenChain.single (Gen.flip (Gen.base h))).AllBase := by
  constructor
  · show Gen.handOut? (Gen.flip (Gen.base h)) = none
    rfl
  · simp [GenChain.AllBase, Gen.IsBase]

/-! ## §6 — ⛔ DECLINE DETECTION: the two `none` facts, MACHINE-CHECKED

⚠ §2's branch analysis of `SubtypeVT.mkAdtFields` rested on *reading* that
`SubtypeVT.consAdtCov` and `SubtypeVT.adtStructContra` answer `none` off their
own polarity.  A reading is not a verdict, and a **stuck** reduction is not a
verdict either.  Both facts are therefore checked here, at concrete polarities,
where the `cases p` in each definition really does reduce. -/

/-! ⚰ **OBITUARY — `UnfGate4.consAdtCov_none_contra` was a DUPLICATE and has been
    removed.**  It stated, byte for byte, `Hole15aProof.consAdtCov_none_contra`
    (`Scratch/Hole15aProof.lean`) — same binders, same conclusion, same `rfl`.
    ⭐ **Use that one.**

    ⚠ Kept as a record rather than deleted silently, because the *duplicate* is
    the finding: this lane had **cited `Hole15aProof.consAdtCov_none_contra` by
    name in its own report** and then re-proved it three rounds later.
    ⭐ **Citing a theorem is not the same as remembering it exists — grep the
    NAME you are about to DECLARE, not just the AREA you are about to work in.**
    An area-grep does not catch this class; only a name-grep at the moment of
    declaration does. -/

theorem consAdtCov_none_inv {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {T : String} {n : Nat} {αs αs' : List (Option Lifetime)}
    {τs τs' υs τf : List Value} (s : Nat)
    (hadt : SubtypeVT D Δ Γ Variance.invariant (.adt T αs τs) (.adt T αs' τs'))
    (hn : n < (D.lookup T).constructors.length)
    (hfld : (D.lookup T).fieldTypes n αs' τs' = τf)
    (hlen : υs.length = τf.length)
    (h : ∀ k (hk : k < υs.length),
      SubtypeVT D Δ Γ Variance.invariant υs[k] τf[k]) :
    SubtypeVT.consAdtCov s hadt hn hfld hlen h = none := rfl

theorem adtStructContra_none_cov {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {T : String} {n : Nat} {αs αs' : List (Option Lifetime)}
    {τs τs' υs τf : List Value} (s : Nat)
    (hadt : SubtypeVT D Δ Γ Variance.covariant (.adt T αs τs) (.adt T αs' τs'))
    (hn : n < (D.lookup T).constructors.length)
    (hfld : (D.lookup T).fieldTypes n αs τs = τf)
    (hlen : τf.length = υs.length)
    (h : ∀ k (hk : k < τf.length),
      SubtypeVT D Δ Γ Variance.covariant τf[k] υs[k]) :
    SubtypeVT.adtStructContra s hadt hn hfld hlen h = none := rfl

theorem adtStructContra_none_inv {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {T : String} {n : Nat} {αs αs' : List (Option Lifetime)}
    {τs τs' υs τf : List Value} (s : Nat)
    (hadt : SubtypeVT D Δ Γ Variance.invariant (.adt T αs τs) (.adt T αs' τs'))
    (hn : n < (D.lookup T).constructors.length)
    (hfld : (D.lookup T).fieldTypes n αs τs = τf)
    (hlen : τf.length = υs.length)
    (h : ∀ k (hk : k < τf.length),
      SubtypeVT D Δ Γ Variance.invariant τf[k] υs[k]) :
    SubtypeVT.adtStructContra s hadt hn hfld hlen h = none := rfl

/-! ## §7 — ⭐⭐ THE CONTRAVARIANT MIRROR

At `p = contravariant` every element is `SubtypeVT.contravariant h₀` with
`h₀ : SubtypeT D Δ Γ m a` — **the derivation runs against the chain**.  So the
four ADT rules present themselves reversed, and the two struct-carrying arms
swap roles:

| chain step | derivation | carries |
|---|---|---|
| `adt → adt` | `Subtype-Adt` | — |
| `cons T n → cons T n` | `Subtype-Cons` | index preserved |
| `adt → cons T n` | `Subtype-Cons-Adt` | `n < constructors.length` |
| `cons T 0 → adt` | `Subtype-Adt-Struct` | ⭐ `constructors.length = 1` |

⇒ at contravariant it is **unfolded → folded** that needs a struct, exactly
mirroring the covariant case where **folded → unfolded** does.  And that is the
shape `SubtypeVT.mkAdtFields` needs excluded here, since `SubtypeVT.consAdtCov`
is `none` off covariant (`Hole15aProof.consAdtCov_none_contra`).

⚠ One asymmetry that is **not** cosmetic: the `CtorOk` invariant runs
**right-to-left** at contravariant (the `adt → cons T n` step pins nothing on
the left), so the chain induction recurses on the tail *first*. -/

/-- The contravariant mirror of `base_step_folded`, from an **unfolded** left
    endpoint. -/
theorem base_step_unfolded_contra {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {a m : Value} (h₀ : SubtypeT D Δ Γ m a)
    (hhdr : ((Gen.base (SubtypeVT.contravariant h₀)).asAdtHeader?).isSome = true)
    {T : String} {k : Nat} {αs : List (Option Lifetime)} {τs υs : List Value}
    (ha : a = Value.cons T k αs τs υs) :
    (∃ αs' τs' υs', m = Value.cons T k αs' τs' υs') ∨
      (D.lookup T).constructors.length = 1 := by
  cases h₀
  case adt T₀ αs₀ αs₀' τs₀ τs₀' hlenα hlenτ hα hτ hv hv' =>
      rw [ha] at hv'; exact absurd hv' (by simp)
  case cons T₀ n αs₀ αs₀' τs₀ τs₀' υs₀ υs₀' hlenυ hadt hf hv hv' =>
      rw [ha] at hv'
      injection hv' with hT hn
      subst hT; subst hn
      exact Or.inl ⟨_, _, _, hv⟩
  case consAdt T₀ n αs₀ αs₀' τs₀ τs₀' υs₀ τf st hn hft hlenυ hadt hf hv hv' =>
      rw [ha] at hv'; exact absurd hv' (by simp)
  case adtStruct T₀ αs₀ αs₀' τs₀ τs₀' υs₀ τf st hone hft hlenυ hadt hf hv hv' =>
      rw [ha] at hv'
      injection hv' with hT
      subst hT
      exact Or.inr hone
  all_goals
    (exfalso; revert hhdr
     simp [Gen.asAdtHeader?, SubtypeVT.adtHeader?, SubtypeT.adtHeader?])

theorem gen_step_unfolded_contra {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {a m : Value} (g : Gen D Δ Γ Variance.contravariant a m) (hb : g.IsBase)
    (hhdr : (g.asAdtHeader?).isSome = true)
    {T : String} {k : Nat} {αs : List (Option Lifetime)} {τs υs : List Value}
    (ha : a = Value.cons T k αs τs υs) :
    (∃ αs' τs' υs', m = Value.cons T k αs' τs' υs') ∨
      (D.lookup T).constructors.length = 1 := by
  obtain ⟨h, rfl⟩ := UnfGate3.exists_base_of_isBase g hb
  cases h
  case contravariant h₀ => exact base_step_unfolded_contra h₀ hhdr ha

/-- ⭐⭐ **THE CONTRAVARIANT CHAIN FACT** — the mirror of
    `struct_of_folded_left`, and the one that makes the `laneH1` adjacency claim
    inheritable rather than argued: **an unfolded left endpoint keeps its
    constructor index all the way to the right endpoint, or the declaration is a
    struct.** -/
theorem struct_or_cons_contra {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} :
    {a b : Value} → (c : GenChain D Δ Γ Variance.contravariant a b) →
    c.AllBase → (c.asAdtHeader?).isSome = true →
    ∀ {T : String} {k : Nat} {αs : List (Option Lifetime)} {τs υs : List Value},
      a = Value.cons T k αs τs υs →
      (∃ αs' τs' υs', b = Value.cons T k αs' τs' υs') ∨
        (D.lookup T).constructors.length = 1
  | _, _, .single g, hab, hs, _, _, _, _, _, ha =>
      gen_step_unfolded_contra g hab (UnfGate3.single_headered g hs) ha
  | _, _, .cons g c, hab, hs, _, _, _, _, _, ha => by
      rcases gen_step_unfolded_contra g hab.1 (UnfGate3.cons_head_headered g c hs)
        ha with ⟨αs', τs', υs', hm⟩ | hone
      · exact struct_or_cons_contra c hab.2 (UnfGate3.cons_tail_headered g c hs) hm
      · exact Or.inr hone

/-! ### ⭐ The `laneH1` adjacency fact, now MACHINE-CHECKED -/

/-- ⭐⭐ **At `contravariant`, an all-`base` chain whose header view fires cannot
    run from a constructor value to a folded ADT unless the declaration is a
    struct.**  ⇒ the `(cons, adt)` pair that `SubtypeVT.mkAdtFields` answers
    `none` on at contravariant (`Hole15aProof.consAdtCov_none_contra`) is **unreachable**
    there.

    This was reported to the supervisor as *argued at source, not
    machine-checked*.  It is now machine-checked. -/
theorem struct_of_cons_to_adt_contra {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {a b : Value} (c : GenChain D Δ Γ Variance.contravariant a b)
    (hab : c.AllBase) (hs : (c.asAdtHeader?).isSome = true)
    {T : String} {k : Nat} {αs : List (Option Lifetime)} {τs υs : List Value}
    (ha : a = Value.cons T k αs τs υs)
    {U : String} {βs : List (Option Lifetime)} {σs : List Value}
    (hb : b = Value.adt U βs σs) :
    (D.lookup T).constructors.length = 1 := by
  rcases struct_or_cons_contra c hab hs ha with ⟨αs', τs', υs', hcons⟩ | hone
  · rw [hb] at hcons; exact absurd hcons (by simp)
  · exact hone

/-! ### Gate 2 at contravariant — the invariant runs right-to-left -/

/-- Contravariant mirror of `UnfGate3.base_step_covariant`.  ⚠ The element's
    derivation is `h₀ : m ≤ a`, so the invariant is *consumed* at `m` (the
    chain-right of the element) and *produced* at `a`. -/
theorem base_step_contravariant {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    (hD : D.WellFormed) {T : String} {ctor : Nat}
    (hlt : ctor < (D.lookup T).constructors.length) {a m : Value}
    (h₀ : SubtypeT D Δ Γ m a)
    (hhdr : ((Gen.base (SubtypeVT.contravariant h₀)).asAdtHeader?).isSome = true)
    (hwm : m.WellFormed D Δ) (hok : UnfGate3.CtorOk T ctor m) :
    (Gen.asAdtField? hD ctor
        (Gen.base (SubtypeVT.contravariant h₀))).isSome = true
      ∧ UnfGate3.CtorOk T ctor a := by
  cases h₀
  case adt T₀ αs αs' τs τs' hlenα hlenτ hα hτ hv hv' =>
      have hT : T₀ = T := UnfGate3.ctorOk_adt hok hv
      subst hT
      exact ⟨Gen.asAdtField?_isSome_of_adt_contra_wf hD hv hv' hlenα hα hlenτ hτ
        hwm hlt, Or.inl ⟨αs', τs', hv'⟩⟩
  case cons T₀ n αs αs' τs τs' υs υs' hlenυ hadt hf hv hv' =>
      obtain ⟨hT, hn⟩ := UnfGate3.ctorOk_cons hok hv
      subst hT; subst hn
      exact ⟨UnfGate3.base_fieldable_of_adtFields hD _ _ rfl
        (fun w _ => UnfGate3.adtFieldsV_ctor_right hv w),
        Or.inr ⟨αs', τs', υs', hv'⟩⟩
  case consAdt T₀ n αs αs' τs τs' υs τf st hn' hft hlenυ hadt hf hv hv' =>
      obtain ⟨hT, hn⟩ := UnfGate3.ctorOk_cons hok hv
      subst hT; subst hn
      exact ⟨UnfGate3.base_fieldable_of_adtFields hD _ _ rfl
        (fun w _ => UnfGate3.adtFieldsV_ctor_right hv w), Or.inl ⟨αs', τs', hv'⟩⟩
  case adtStruct T₀ αs αs' τs τs' υs τf st hone hft hlenυ hadt hf hv hv' =>
      have hT : T₀ = T := UnfGate3.ctorOk_adt hok hv
      subst hT
      have hc0 : ctor = 0 := by rw [hone] at hlt; omega
      subst hc0
      exact ⟨UnfGate3.base_fieldable_of_adtFields hD _ _ rfl
        (fun w _ => UnfGate3.adtFieldsV_ctor_left hv' w),
        Or.inr ⟨αs', τs', υs, hv'⟩⟩
  all_goals
    (exfalso; revert hhdr
     simp [Gen.asAdtHeader?, SubtypeVT.adtHeader?, SubtypeT.adtHeader?])

theorem gen_step_contravariant {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    (hD : D.WellFormed) {T : String} {ctor : Nat}
    (hlt : ctor < (D.lookup T).constructors.length) {a m : Value}
    (g : Gen D Δ Γ Variance.contravariant a m) (hb : g.IsBase)
    (hhdr : (g.asAdtHeader?).isSome = true) (hwm : m.WellFormed D Δ)
    (hok : UnfGate3.CtorOk T ctor m) :
    (Gen.asAdtField? hD ctor g).isSome = true ∧ UnfGate3.CtorOk T ctor a := by
  obtain ⟨h, rfl⟩ := UnfGate3.exists_base_of_isBase g hb
  cases h
  case contravariant h₀ => exact base_step_contravariant hD hlt h₀ hhdr hwm hok

/-- ⭐⭐ Gate 2's chain half at contravariant.  ⚠ Recurses on the **tail first**:
    the invariant travels right-to-left. -/
theorem allFieldable_of_allBase_contravariant {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} (hD : D.WellFormed) {T : String} {ctor : Nat}
    (hlt : ctor < (D.lookup T).constructors.length) :
    {a b : Value} → (c : GenChain D Δ Γ Variance.contravariant a b) →
    c.AllBase → (c.asAdtHeader?).isSome = true → b.WellFormed D Δ →
    UnfGate3.CtorOk T ctor b →
    GenChain.AllFieldable hD ctor c ∧ UnfGate3.CtorOk T ctor a
  | _, _, .single g, hab, hs, hwb, hok => by
      exact gen_step_contravariant hD hlt g hab (UnfGate3.single_headered g hs)
        hwb hok
  | _, _, .cons g c, hab, hs, hwb, hok => by
      have hwm : _ := (GenChain.wellFormed_iff hD c).mpr hwb
      have hrec := allFieldable_of_allBase_contravariant hD hlt c hab.2
        (UnfGate3.cons_tail_headered g c hs) hwb hok
      have hstep := gen_step_contravariant hD hlt g hab.1
        (UnfGate3.cons_head_headered g c hs) hwm hrec.2
      exact ⟨⟨hstep.1, hrec.1⟩, hstep.2⟩

/-- The invariant's seed at the **right** endpoint, from `Hunf`'s hypotheses.
    ⭐ The "both endpoints unfolded" case is where `struct_or_cons_contra` earns
    its keep: the two indices must agree, either because the chain never folds
    (so `Subtype-Cons` carried the index through) or because it does (so the
    declaration is a struct and both indices are `0`). -/
theorem ctorOk_right_contra {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {a b : Value} (c : GenChain D Δ Γ Variance.contravariant a b)
    (hab : c.AllBase) (hs : (c.asAdtHeader?).isSome = true)
    {T : String} {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (ha : a.HasAdtArgs T αs τs) (hb : b.HasAdtArgs T αs' τs')
    (hwa : a.WellFormed D Δ) (hwb : b.WellFormed D Δ)
    (hnf : ¬ ((∃ T αs τs, a = Value.adt T αs τs) ∧
              (∃ T αs τs, b = Value.adt T αs τs))) :
    UnfGate3.CtorOk T (Value.fieldCtor a b) b ∧
      Value.fieldCtor a b < (D.lookup T).constructors.length := by
  rcases ha with ha | ⟨k, υs, ha⟩
  · rcases hb with hb | ⟨m, υs', hb⟩
    · exact absurd ⟨⟨_, _, _, ha⟩, ⟨_, _, _, hb⟩⟩ hnf
    · subst ha; subst hb
      exact ⟨Or.inr ⟨_, _, _, rfl⟩, Value.WellFormed.cons_ctorLt hwb⟩
  · have hltk : k < (D.lookup T).constructors.length :=
      Value.WellFormed.cons_ctorLt (ha ▸ hwa)
    rcases hb with hb | ⟨m, υs', hb⟩
    · refine ⟨Or.inl ⟨_, _, hb⟩, ?_⟩
      rw [show Value.fieldCtor a b = k from by rw [ha]; rfl]
      exact hltk
    · have hfc : Value.fieldCtor a b = k := by rw [ha]; rfl
      refine ⟨?_, by rw [hfc]; exact hltk⟩
      rw [hfc]
      rcases struct_or_cons_contra c hab hs ha with ⟨βs, σs, ωs, hcons⟩ | hone
      · exact Or.inr ⟨_, _, _, hcons⟩
      · have hltm : m < (D.lookup T).constructors.length :=
          Value.WellFormed.cons_ctorLt (hb ▸ hwb)
        rw [hone] at hltk hltm
        have : k = m := by omega
        subst this
        exact Or.inr ⟨_, _, _, hb⟩

/-- ⭐⭐⭐ **GATE 2 AT CONTRAVARIANT**, from `Hunf`'s own hypotheses. -/
theorem gate2_of_hunf_hypotheses_contra {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {a b : Value} (hD : D.WellFormed)
    (c : GenChain D Δ Γ Variance.contravariant a b) (hab : c.AllBase)
    (hs : (c.asAdtHeader?).isSome = true)
    (hwa : a.WellFormed D Δ) (hwb : b.WellFormed D Δ)
    (hnf : ¬ ((∃ T αs τs, a = Value.adt T αs τs) ∧
              (∃ T αs τs, b = Value.adt T αs τs))) :
    (c.asAdtField? hD (Value.fieldCtor a b)).isSome = true := by
  cases hv : c.asAdtHeader? with
  | none => rw [hv] at hs; exact absurd hs (by simp)
  | some v =>
      obtain ⟨hok, hlt⟩ := ctorOk_right_contra c hab hs v.ha v.hb hwa hwb hnf
      exact GenChain.asAdtField?_isSome_of_allFieldable hD _ c
        (allFieldable_of_allBase_contravariant hD hlt c hab hs hwb hok).1

/-! ### Gate 4 at contravariant, and the four-gate assembly -/

/-- Contravariant mirror of `mkAdtFields_isSome_covariant`.  Here the `(cons,
    adt)` branch is the dangerous one — `SubtypeVT.consAdtCov` is `none` off
    covariant (`Hole15aProof.consAdtCov_none_contra`) — and `SubtypeVT.adtStructContra`
    carries the `(adt, cons)` branch. -/
theorem mkAdtFields_isSome_contravariant {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {a b : Value} {T : String} {ctor : Nat}
    {αs αs' : List (Option Lifetime)} {τs τs' left right : List Value}
    (hwa : a.WellFormed D Δ) (hwb : b.WellFormed D Δ)
    (ha : a.HasAdtFields D T αs τs ctor left)
    (hb : b.HasAdtFields D T αs' τs' ctor right)
    (hlen : left.length = right.length)
    (hadt : SubtypeVT D Δ Γ Variance.contravariant
      (.adt T αs τs) (.adt T αs' τs'))
    (hfs : ∀ k (hk : k < left.length) (hk' : k < right.length),
      SubtypeVT D Δ Γ Variance.contravariant left[k] right[k])
    (hok : b = Value.cons T ctor αs' τs' right ∨
      (D.lookup T).constructors.length = 1) :
    (SubtypeVT.mkAdtFields hwa hwb ha hb hlen hadt hfs).isSome = true := by
  unfold SubtypeVT.mkAdtFields
  split
  · split
    · simp
    · rename_i hnb
      have hstruct : (D.lookup T).constructors.length = 1 := by
        rcases hok with hc | hst
        · exact absurd hc hnb
        · exact hst
      rw [dif_pos hstruct]
      simp
  · split
    · split
      · simp
      · simp only [SubtypeVT.adtStructContra, Option.map_some, Option.isSome_some]
    · simp

/-- Gate 4's side condition at contravariant, from `Hunf`'s hypotheses. -/
theorem gate4_hok_contra {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {a b : Value}
    {ctor n : Nat} {rs : List (Root D Δ)} {ns : List DerivSkel}
    (c : GenChain D Δ Γ Variance.contravariant a b) (hab : c.AllBase)
    (hs : (c.asAdtHeader?).isSome = true)
    (v : AdtFieldsChain D Δ Γ Variance.contravariant a b ctor n rs ns)
    (hnf : ¬ ((∃ T αs τs, a = Value.adt T αs τs) ∧
              (∃ T αs τs, b = Value.adt T αs τs))) :
    b = Value.cons v.T ctor v.αs' v.τs' v.right ∨
      (D.lookup v.T).constructors.length = 1 := by
  rcases v.hb with ⟨he, -⟩ | ⟨υs, he, hfs⟩
  · rcases v.ha with ⟨hea, -⟩ | ⟨υsa, hea, -⟩
    · exact absurd ⟨⟨_, _, _, hea⟩, ⟨_, _, _, he⟩⟩ hnf
    · exact Or.inr (struct_of_cons_to_adt_contra c hab hs hea he)
  · exact Or.inl (by rw [hfs]; exact he)

/-- ⭐⭐⭐ **`Hunf` AT CONTRAVARIANT**, on an all-`base` normalised chain.  The
    exact mirror of `composeField_isSome_of_allBase_covariant`. -/
theorem composeField_isSome_of_allBase_contravariant {D : DeclCtx}
    {Δ : TyVarCtx} {Γ : LftCtx} {a b : Value} (hD : D.WellFormed)
    (hwa : a.WellFormed D Δ) (hwb : b.WellFormed D Δ)
    (c : GenChain D Δ Γ Variance.contravariant a b) (hr : c.Reachable)
    (hf : c.Fresh) (w : Normalised c)
    (rec : ComposeRec D Δ (c.comp₁, c.decl, c.mass))
    (hab : (w.1).AllBase)
    (hhdr : (GenChain.asAdtHeader? w.1).isSome = true)
    (hch : (composeHeader hwa hwb c hr hf w rec).isSome = true)
    (hnf : ¬ ((∃ T αs τs, a = Value.adt T αs τs) ∧
              (∃ T αs τs, b = Value.adt T αs τs))) :
    (composeField hD hwa hwb c hr hf w rec).isSome = true := by
  have h2 := gate2_of_hunf_hypotheses_contra hD (w.1) hab hhdr hwa hwb hnf
  unfold composeField
  split
  · rename_i hh; rw [hh] at hch; exact absurd hch (by simp)
  · split
    · rename_i v hfld
      rw [hfld] at h2; exact absurd h2 (by simp)
    · rename_i v hfld
      rw [dif_pos (UnfGate3.gate3_guard_of_allBase hD _ (by simp) (w.1) hab h2
        hnf v (Option.mem_def.mpr hfld))]
      exact mkAdtFields_isSome_contravariant _ _ _ _ _ _ _
        (gate4_hok_contra (w.1) hab hhdr v hnf)

/-- The contravariant mirror of `composeField_isSome_of_entry_allBase`. -/
theorem composeField_isSome_of_entry_allBase_contra {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {a b : Value} (hD : D.WellFormed) (hwa : a.WellFormed D Δ)
    (hwb : b.WellFormed D Δ) (c : GenChain D Δ Γ Variance.contravariant a b)
    (hr : c.Reachable) (hf : c.Fresh) (w : Normalised c)
    (rec : ComposeRec D Δ (c.comp₁, c.decl, c.mass))
    (hallBase : c.AllUses GenKinds.allBase)
    (hhdr : (GenChain.asAdtHeader? w.1).isSome = true)
    (hch : (composeHeader hwa hwb c hr hf w rec).isSome = true)
    (hnf : ¬ ((∃ T αs τs, a = Value.adt T αs τs) ∧
              (∃ T αs τs, b = Value.adt T αs τs))) :
    (composeField hD hwa hwb c hr hf w rec).isSome = true :=
  composeField_isSome_of_allBase_contravariant hD hwa hwb c hr hf w rec
    (allBase_of_allUses_allBase (w.1) (w.2.2.2.2.2.2.2 _ hallBase))
    hhdr hch hnf

/-! ## Axiom audit

⚠ Acceptance is
`lake build BorrowCheck.BC.Proofs.Transitivity.Scratch.UnfGate4`, judged by greps
**scoped to my own declarations**, with coverage checked by `comm -23` in **both**
directions against a list **generated from the files** — a hand-maintained list is
a second copy of the declaration list, and two copies are two things to go stale.

⚠ The generator must be **comment-aware** (docstrings here quote `lean` blocks)
and must use a **negated / `\S+`** class: an ASCII character class silently
truncates names at `₀`, `σ`, `τ`, `α`, `β`, `'` and reports a phantom gap.

⚠ `#print axioms` has **two** output forms — `'X' depends on axioms: […]` and
`'X' does not depend on any axioms`; matching only the first silently drops the
*cleanest* declarations.

⭐ The second block audits the **frozen, registered** `Scratch/UnfGate3.lean`
from here: `#print axioms` reaches across the import, so its coverage is under
fleet acceptance with **zero edits to that file**. 
⛔⛔ **The `sorryAx` check must match the WHOLE `[...]` block, not the name
line.**  Lake wraps long axiom lists:
`'X' depends on axioms: [propext,` / ` sorryAx,` / ` Classical.choice,` /
` Quot.sound]`.  A scoped grep of the form `grep sorryAx | grep <Module>`
therefore returns **0 while `sorryAx` is present**, because the continuation
line carries no name.  Verified against a known-positive
(`Scratch/DeclineSpec.lean`): the name-line grep found **1 of 2** tainted
declarations; the block parser found **2 of 2**.
⭐ **A checker that has never been shown to fire is not a check.**
-/

#print axioms adtStructContra_none_cov
#print axioms adtStructContra_none_inv
#print axioms allBase_of_allUses_allBase
#print axioms allFieldable_of_allBase_contravariant
#print axioms base_step_contravariant
#print axioms base_step_folded
#print axioms base_step_unfolded_contra
#print axioms composeField_isSome_of_allBase_contravariant
#print axioms composeField_isSome_of_allBase_covariant
#print axioms composeField_isSome_of_entry_allBase
#print axioms composeField_isSome_of_entry_allBase_contra
#print axioms consAdtCov_none_inv
#print axioms ctorOk_right_contra
#print axioms gate2_of_hunf_hypotheses_contra
#print axioms gate4_hok
#print axioms gate4_hok_contra
#print axioms gen_step_contravariant
#print axioms gen_step_folded
#print axioms gen_step_unfolded_contra
#print axioms isBase_of_uses_allBase
#print axioms mkAdtFields_isSome_contravariant
#print axioms mkAdtFields_isSome_covariant
#print axioms normal_not_allBase
#print axioms struct_of_cons_to_adt_contra
#print axioms struct_of_folded_left
#print axioms struct_or_cons_contra

/-! ### Cross-module audit of the frozen `UnfGate3` -/

#print axioms UnfGate3.CtorOk
#print axioms UnfGate3.adtFieldsV_ctor_left
#print axioms UnfGate3.adtFieldsV_ctor_right
#print axioms UnfGate3.allFieldable_of_allBase_covariant
#print axioms UnfGate3.base_consumesUnfold_of_adt_endpoint
#print axioms UnfGate3.base_endpoints_adt_of_adtFields?_none
#print axioms UnfGate3.base_fieldable_of_adtFields
#print axioms UnfGate3.base_step_covariant
#print axioms UnfGate3.base_unfold_or_endpoints_adt
#print axioms UnfGate3.c'_asAdtField?_isSome
#print axioms UnfGate3.c'_asAdtHeader?_isSome
#print axioms UnfGate3.c'_flipFree
#print axioms UnfGate3.c'_fresh
#print axioms UnfGate3.c'_gate3
#print axioms UnfGate3.c'_head_fieldable
#print axioms UnfGate3.c'_noRefl
#print axioms UnfGate3.c'_normal
#print axioms UnfGate3.c'_tail_consumesUnfold
#print axioms UnfGate3.c'_tail_fieldable
#print axioms UnfGate3.c_not_fresh
#print axioms UnfGate3.cons_head_fieldable
#print axioms UnfGate3.cons_head_headered
#print axioms UnfGate3.cons_tail_fieldable
#print axioms UnfGate3.cons_tail_headered
#print axioms UnfGate3.consumesUnfold_of_adt_endpoint
#print axioms UnfGate3.consumesUnfold_of_adt_endpointV
#print axioms UnfGate3.consumesUnfold_of_allBaseUnfold_adt
#print axioms UnfGate3.ctorOk_adt
#print axioms UnfGate3.ctorOk_cons
#print axioms UnfGate3.ctorOk_of_hasAdtArgs
#print axioms UnfGate3.exists_base_of_isBase
#print axioms UnfGate3.fieldCtor_a_b
#print axioms UnfGate3.gate2_of_allBase_covariant
#print axioms UnfGate3.gate2_of_hunf_hypotheses
#print axioms UnfGate3.gate3_guard_of_allBase
#print axioms UnfGate3.gate3_of_allBase
#print axioms UnfGate3.gates23_of_hunf_hypotheses
#print axioms UnfGate3.gen_step_covariant
#print axioms UnfGate3.single_fieldable
#print axioms UnfGate3.single_headered

end UnfGate4
end BorrowCheck.BC
