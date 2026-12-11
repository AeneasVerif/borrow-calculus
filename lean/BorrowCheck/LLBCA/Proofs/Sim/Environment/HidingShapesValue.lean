module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HidingShapes
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.DeepBot
public import BorrowCheck.LLBCA.Proofs.WellFormed
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.Invariant

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.LLBCA.HidingShapes

/-! # The value-level bridge (V) for the hiding shapes (round m62D)

`reports/bc3-wD-m62.md`. Round m61 (`HidingShapes.lean`) proved, on BC types alone, that the
seven hiding shapes of `HidAt_m61D` are closed under BC subtyping (`hidAt_subtype_m61D`) and that
subtyping keeps a loan lifetime reflected (`Sees_m61D`) or passes a hiding shape
(`reflects_subtype_m61D`). This file connects that fact to LLBCα **values**.

(V) (`Value.landSubject_seesOrHid_m62D`): let `v` be well formed in `Γ` (`Value.WellFormed`, as
`Env.WellFormed.bindingsWf` provides it in `Env.hctx Γ Ω`) with hidden fold anchors
(`Value.AnchorsHidden`, from `Env.HiddenWf`), and let `P` reach a landing subject of lifetime `γ`
(`Value.LandSubjectAt`, the subjects of `loans_landed`) on the folded spine and outside activated
content (the two value-level disjuncts of `Value.LandedAt` that do not hold). Then, for the type
path `π` of `P` (`SpineTo_m62D`), in every weakening `Γw` of `Γ`: the walk of the BC view `v.toBC`
along `π` reflects `γ` (`Sees_m61D`) or passes a hiding shape (`HidAt_m61D`). With a typing
`v.toBC ≤ τ` (`Value.landSubject_seesOrHid_typed_m62D`) the same holds of `τ`.

How the five difficulties of round m61 are settled (the decisions are argued in the report):
* loans invisible to BC (`ML(vis = false)`, `RL(false, vis = false)`, `CRL(vis = false)`): their
  current lifetime is dead in `Γ` (`Value.WellFormed`), and the subject's lifetime is below it,
  hence dead in `Γ`: `Sees_m61D` holds with the empty walk (a dead lifetime is never hidden, since
  hidden lifetimes are live in `Env.hctx`);
* the lifetimes `α₀` and `β₀` of a live reservation: both are below its current future lifetime
  `β` (`α₀ ≤ β₀ ≤ β`, `Value.WellFormed`), and the walk kills `β` at the reserved-loan view, so
  both are reflected; the `res β` steps of the walk use the node's own `β`, as shapes 5–7 need;
* views that drop content (DMB, CMB, PMB, `⊥(some)`, `VML`, `RL(false)`, `CRL`, `var`): not on
  the folded spine (`Value.FoldedSpineAlong`), i.e. landed by the existing first disjunct;
* nested folds: the view `adt T αs τs` hides the fields, which are typed at the fold's stored
  arguments by the fold's own field typing (`Value.WellFormed`, in `Γ.killOpt ζ`, `ζ = none` by
  `AnchorsHidden`); (V) for the field, then `reflects_subtype_m61D` / `hidAt_subtype_m61D` through
  that typing, then the walk's `adt` step;
* the m62 hypothesis `AdtFieldsMono_m61D` is discharged (round m67D): the m61 inductions carry
  the well-formedness of the source type, here the view `w.toBC` of a well-formed field
  (`Value.WellFormed.toBC`), and take `D.WellFormed` (`Env.WellFormed.declsWf`). -/

/-! ## Landing subjects -/

/-- The node of a landing subject (`Value.LandSubjectAt`) of lifetime `a`: a mutable loan or a
    virtual mutable loan of initial lifetime `a`, a live reservation whose initial reservation or
    initial future lifetime is `a`, a non-live reservation of initial lifetime `a`, or a cyclic
    reserved loan of initial lifetime `a`. -/
def Value.LandNode_m62D : Value → Lifetime → Prop
  | .mutLoan _ _ α₀ _ _ _, a => α₀ = a
  | .virtualMutLoan α₀ _ _ _ _, a => α₀ = a
  | .resLoan true _ α₀ _ _ _ _ β₀ _ _ _, a => a = α₀ ∨ a = β₀
  | .resLoan false _ α₀ _ _ _ _ _ _ _ _, a => α₀ = a
  | .cyclicResLoan _ _ _ β₀ _ _ _ _, a => β₀ = a
  | _, _ => False

/-- A landing subject is read at a landing node. -/
theorem Value.LandSubjectAt.node_m62D {root : Value} {P : PathElems} {a : Lifetime}
    (h : root.LandSubjectAt P a) : ∃ u, Read root P u ∧ u.LandNode_m62D a := by
  rcases h with (⟨⟨vis, ℓ, α, τ_f, τs, hr⟩ | ⟨α, v, τ_f, τs, hr⟩⟩ |
      ⟨ℓ, α₀, α, τ_p, v_c, vis, β₀, β, τ_f, τs, hr, ha⟩) |
    (⟨ℓ, α, τ_p, v_c, vis, β₀, β, τ_f, τs, hr⟩ | ⟨vis, ℓ, Α_c, β, τ_f, τs, v_c, hr⟩)
  · exact ⟨_, hr, rfl⟩
  · exact ⟨_, hr, rfl⟩
  · exact ⟨_, hr, ha⟩
  · exact ⟨_, hr, rfl⟩
  · exact ⟨_, hr, rfl⟩

/-- **The own view of a landing node reflects its lifetime.** The view of a visible mutable loan
    (or virtual loan) is a type-level loan of its current lifetime `α ≥ α₀`; that of a live
    reservation carries its current future lifetime `β ≥ β₀ ≥ α₀`; that of a visible non-live
    reservation or cyclic reserved loan is a type-level loan of `β ≥ β₀ (≥ α₀)`. Killing that
    lifetime kills the subject's. An invisible loan has a dead current lifetime, so the subject's
    lifetime is already dead in `Γ` (empty walk). -/
theorem Value.sees_landNode_m62D {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {ad : Bool} {u : Value} {a : Lifetime}
    (hwf : u.WellFormed D Δ Γ Α ad) (hn : u.LandNode_m62D a) {Γw : BC.LftCtx}
    (hΓ : BC.Ctx.Le Γ Γw) : Sees_m61D D Γw u.toBC [] (some a) := by
  cases u with
  | mutLoan vis ℓ α₀ α τ_f τs =>
      change α₀ = a at hn
      subst hn
      simp only [Value.WellFormed] at hwf
      obtain ⟨hle, hvis, -⟩ := hwf
      cases vis with
      | true =>
          simp only [Value.toBC]
          exact ⟨Γw.killOpt (some α), _, .mutLoanL rfl .nil,
            BC.LftDead.of_le_kill (BC.LftLe.kill_mono _ (hΓ.lftLe hle))⟩
      | false =>
          exact ⟨Γw, _, .nil, hΓ.lftDead (BC.LftDead.leDead (hvis rfl) hle)⟩
  | virtualMutLoan α₀ α v τ_f τs =>
      change α₀ = a at hn
      subst hn
      simp only [Value.WellFormed] at hwf
      obtain ⟨-, hle, -⟩ := hwf
      simp only [Value.toBC]
      exact ⟨Γw.killOpt (some α), _, .mutLoanL rfl .nil,
        BC.LftDead.of_le_kill (BC.LftLe.kill_mono _ (hΓ.lftLe hle))⟩
  | resLoan res ℓ α₀ α τ_p v_c vis β₀ β τ_f τs =>
      simp only [Value.WellFormed] at hwf
      obtain ⟨-, hβ, hαβ, -, -, -, -, -, hvis, -⟩ := hwf
      have hβ₀ : BC.LftLe Γ (some α₀) β := BC.LftLe.trans hαβ hβ
      cases res with
      | true =>
          have hle : BC.LftLe Γ (some a) β := by
            rcases hn with rfl | rfl
            · exact hβ₀
            · exact hβ
          simp only [Value.toBC]
          exact ⟨Γw.killOpt β, _, .resLoanF (BC.LftVar.monadLift_eq_ofOpt β) .nil,
            BC.LftDead.of_le_kill (BC.LftLe.kill_mono _ (hΓ.lftLe hle))⟩
      | false =>
          change α₀ = a at hn
          subst hn
          cases vis with
          | true =>
              simp only [Value.toBC]
              exact ⟨Γw.killOpt β, _, .mutLoanL (BC.LftVar.monadLift_eq_ofOpt β) .nil,
                BC.LftDead.of_le_kill (BC.LftLe.kill_mono _ (hΓ.lftLe hβ₀))⟩
          | false =>
              exact ⟨Γw, _, .nil, hΓ.lftDead (BC.LftDead.leDead (hvis rfl) hβ₀)⟩
  | cyclicResLoan vis ℓ Α_c β₀ β τ_f τs v_c =>
      change β₀ = a at hn
      subst hn
      simp only [Value.WellFormed] at hwf
      obtain ⟨hle, hvis, -⟩ := hwf
      cases vis with
      | true =>
          simp only [Value.toBC]
          exact ⟨Γw.killOpt (some β), _, .mutLoanL rfl .nil,
            BC.LftDead.of_le_kill (BC.LftLe.kill_mono _ (hΓ.lftLe hle))⟩
      | false =>
          exact ⟨Γw, _, .nil, hΓ.lftDead (BC.LftDead.leDead (hvis rfl) hle)⟩
  | lit | var | tuple | mutBorrow | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow
  | pinnedMutBorrow | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow | resBorrow
  | activatedResBorrow | cyclicResBorrow | activatedResLoan | box | adt | variants | bot | fnPtr
  | ifThenElse => exact hn.elim

/-! ## The type path of a value path along the folded spine -/

/-- `SpineTo_m62D v P π u`: the value path `P` of `v` reaches `u`, on the folded spine
    (`Value.FoldedSpineAlong`), entering no activated content (`Value.InArlArbContent`) and no
    folded ADT with a fold anchor; `π` is its type path: boxes and mutable borrows give `deref`, a
    tuple field `field 0 [] i`, a field of an ADT `field n γs k` with the value's variant `n` and
    existential instantiation `γs` (`[]` for a constructed value, `ηs` for a folded one, as in
    `Value.StructAtD.adt`), the content of a live reservation of current future lifetime `β` the
    step `res β`, a conditional its branch; fake and shared loans are transparent. -/
inductive SpineTo_m62D : Value → PathElems → List HStep_m61D → Value → Prop
  | nil {v : Value} : SpineTo_m62D v [] [] v
  | box {w u : Value} {R : PathElems} {π : List HStep_m61D} :
      SpineTo_m62D w R π u → SpineTo_m62D (.box w) (.deref :: R) (.deref :: π) u
  | mutBorrow {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τp0 τp : BC.Ty} {w u : Value}
      {R : PathElems} {π : List HStep_m61D} :
      SpineTo_m62D w R π u →
      SpineTo_m62D (.mutBorrow ℓ α₀ α τp0 τp w) (.deref :: R) (.deref :: π) u
  | tuple {ws : List Value} {i : Nat} {w u : Value} {R : PathElems} {π : List HStep_m61D} :
      ws[i]? = some w → SpineTo_m62D w R π u →
      SpineTo_m62D (.tuple ws) (.field i :: R) (.field 0 [] i :: π) u
  | adt {T : String} {n : Nat} {c : Bool} {h : Option AdtHeader} {τs : List BC.Ty}
      {vs : List Value} {ηs : List Lifetime} {φ : Bool} {k : Nat} {w u : Value} {R : PathElems}
      {π : List HStep_m61D} :
      vs[k]? = some w → SpineTo_m62D w R π u →
      SpineTo_m62D (.adt T n c h τs vs ηs none φ) (.field k :: R)
        (.field n (if c then [] else ηs.map some) k :: π) u
  | variants {T : String} {n : Nat} {τs : List BC.Ty} {vs : List Value}
      {V : List (Option (List BC.Ty))} {k : Nat} {w u : Value} {R : PathElems}
      {π : List HStep_m61D} :
      vs[k]? = some w → SpineTo_m62D w R π u →
      SpineTo_m62D (.variants T n τs vs V) (.field k :: R) (.field n [] k :: π) u
  | fakeMutLoan {a : Option Lifetime} {w u : Value} {R : PathElems} {π : List HStep_m61D} :
      SpineTo_m62D w R π u → SpineTo_m62D (.fakeMutLoan a w) (.loan :: R) π u
  | shrLoan {vis : Bool} {ℓ : LoanId} {a : Option Lifetime} {w u : Value} {R : PathElems}
      {π : List HStep_m61D} :
      SpineTo_m62D w R π u → SpineTo_m62D (.shrLoan vis ℓ a w) (.loan :: R) π u
  | resLoan {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τp : BC.Ty} {w : Value}
      {vis : Bool} {β₀ : Lifetime} {β : Option Lifetime} {τf : BC.Ty} {τs : List BC.Ty}
      {u : Value} {R : PathElems} {π : List HStep_m61D} :
      SpineTo_m62D w R π u →
      SpineTo_m62D (.resLoan true ℓ α₀ α τp w vis β₀ β τf τs) (.loan :: R) (.res β :: π) u
  | ite {s : SymbolicId} {b : Bool} {w : Value} {τ₀ τ : BC.Ty} {u : Value} {R : PathElems}
      {π : List HStep_m61D} :
      SpineTo_m62D w R π u →
      SpineTo_m62D (.ifThenElse s b w τ₀ τ) (.ifThenElse :: R) (.branch b :: π) u

/-- The coercion of an ADT's lifetime arguments into BC's optional lifetime variables. -/
theorem adt_args_coe_m62D (αs : List (Option Lifetime)) :
    (αs >>= fun a => pure (BC.LftVar.ofOpt a)) = αs.map BC.LftVar.ofOpt := by
  induction αs with
  | nil => rfl
  | cons a αs ih =>
      simp only [List.bind_eq_flatMap, List.flatMap_cons, List.pure_def, List.singleton_append,
        List.map_cons, List.cons.injEq] at ih ⊢
      exact ⟨by simp, ih⟩

/-! ## (V) -/

/-- **(V), own view.** Along a spine path to a landing node of lifetime `a`, the BC view of a
    well-formed value with hidden fold anchors reflects `a` or passes a hiding shape, in every
    weakening `Γw` of the well-formedness context. Premise `D.WellFormed`, used at nested folds
    (round m67D; it replaces the m62 hypothesis `AdtFieldsMono_m61D`). -/
theorem SpineTo_m62D.seesOrHid {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    (hD : D.WellFormed) {v u : Value} {R : PathElems} {π : List HStep_m61D}
    (h : SpineTo_m62D v R π u) {a : Lifetime} (hn : u.LandNode_m62D a) :
    ∀ {Α : BC.LftSet} {ad : Bool} {Γw : BC.LftCtx}, v.WellFormed D Δ Γ Α ad → v.AnchorsHidden →
      BC.Ctx.Le Γ Γw → Sees_m61D D Γw v.toBC π (some a) ∨ HidAt_m61D D Γw v.toBC π := by
  induction h with
  | nil =>
      rintro Α ad Γw hwf - hΓ
      exact .inl (Value.sees_landNode_m62D hwf hn hΓ)
  | box _ ih =>
      intro Α ad Γw hwf hah hΓ
      simp only [Value.toBC]
      simp only [Value.WellFormed] at hwf
      simp only [Value.AnchorsHidden] at hah
      exact seesOr_map_m61D (fun hw => .box hw) .box (ih hn hwf hah hΓ)
  | mutBorrow _ ih =>
      intro Α ad Γw hwf hah hΓ
      simp only [Value.toBC]
      simp only [Value.WellFormed] at hwf
      simp only [Value.AnchorsHidden] at hah
      obtain ⟨-, -, -, hwc, -⟩ := hwf
      exact seesOr_map_m61D (fun hw => .mutBorrow hw) .mutBorrow (ih hn hwc hah hΓ)
  | @tuple ws i w u R π hget _ ih =>
      intro Α ad Γw hwf hah hΓ
      simp only [Value.toBC]
      simp only [Value.WellFormed] at hwf
      simp only [Value.AnchorsHidden] at hah
      obtain ⟨hi, hw⟩ := List.getElem?_eq_some_iff.mp hget
      have hwfw : w.WellFormed D Δ Γ Α ad := hw ▸ Values.WellFormed.get hwf i hi
      have hahw : w.AnchorsHidden := hw ▸ Values.AnchorsHidden.get hah i hi
      have hk : (ws.map Value.toBC)[i]? = some w.toBC := by simp [hget]
      exact seesOr_map_m61D (fun hw => .tuple hk hw) (.tuple hk) (ih hn hwfw hahw hΓ)
  | @adt T n c hd τs vs ηs φ k w u R π hget _ ih =>
      intro Α ad Γw hwf hah hΓ
      simp only [Value.AnchorsHidden] at hah
      obtain ⟨-, hahs⟩ := hah
      obtain ⟨hk, hw⟩ := List.getElem?_eq_some_iff.mp hget
      simp only [Value.WellFormed] at hwf
      obtain ⟨T_d, hT, hch, -, -, -, -, -, hlen, -, hty, hvs, -⟩ := hwf
      have hwfw : w.WellFormed D Δ Γ Α ad := hw ▸ Values.WellFormed.get hvs k hk
      have hahw : w.AnchorsHidden := hw ▸ Values.AnchorsHidden.get hahs k hk
      have ih' := ih hn hwfw hahw hΓ
      cases c with
      | true =>
          simp only [Value.toBC]
          have hk' : (vs.map Value.toBC)[k]? = some w.toBC := by simp [hget]
          exact seesOr_map_m61D (fun hw => .cons hk' hw) (.cons hk') ih'
      | false =>
          cases hd with
          | none => exact absurd (hch.mpr rfl) (by simp)
          | some p =>
              obtain ⟨αs, θ₀⟩ := p
              simp only [Bool.false_eq_true, if_false, Option.map_some, Option.getD_some,
                forall_const] at hlen hty
              have hkf : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length := hlen ▸ hk
              have hsub : BC.Subtype D Δ.toBC Γ Α w.toBC
                  (T_d.fieldTypesExists n αs τs (ηs.map some))[k] := by
                have h1 := hty k hk hkf
                simp only [hw] at h1
                exact h1
              have hfk : (T_d.fieldTypesExists n αs τs
                  (if false = true then [] else ηs.map some))[k]? =
                  some (T_d.fieldTypesExists n αs τs (ηs.map some))[k] := by
                simp only [Bool.false_eq_true, if_false]
                exact List.getElem?_eq_getElem hkf
              have hbc : (Value.adt T n false (some (αs, θ₀)) τs vs ηs none φ).toBC =
                  .adt T (αs.map BC.LftVar.ofOpt) τs := by
                simp only [Value.toBC, adt_args_coe_m62D]
              have hwbc : w.toBC.WellFormed D Δ.toBC := hwfw.toBC.toWF hwfw.toBC_closed
              rw [hbc]
              rcases ih' with hs | hh
              · exact seesOr_map_m61D (fun hw => .adt rfl hT hfk hw) (.adt rfl hT hfk)
                  (reflects_subtype_m61D hD π Γ Α _ _ hsub hwbc Γw (some a) hΓ hs)
              · exact .inr (.adt rfl hT hfk
                  (hidAt_subtype_m61D hD π Γ Α _ _ hsub hwbc Γw hΓ hh))
  | @variants T n τs vs V k w u R π hget _ ih =>
      intro Α ad Γw hwf hah hΓ
      simp only [Value.AnchorsHidden] at hah
      obtain ⟨hk, hw⟩ := List.getElem?_eq_some_iff.mp hget
      simp only [Value.WellFormed] at hwf
      obtain ⟨-, ⟨T_d, hd, hnc, hVwf, -⟩, hvs⟩ := hwf
      have hnV : n < V.length := by
        obtain ⟨-, ⟨T_d', hd', -, hlenV, -⟩, -⟩ := BC.Ty.WellFormedL.variants_iff.mp hVwf.toL
        obtain rfl := hd.unique hd'
        rw [List.length_set] at hlenV
        omega
      have hwfw : w.WellFormed D Δ Γ Α ad := hw ▸ Values.WellFormed.get hvs k hk
      have hahw : w.AnchorsHidden := hw ▸ Values.AnchorsHidden.get hah k hk
      have hl : BC.Variants.lookup (V.set n (some (vs.map Value.toBC))) n =
          some (vs.map Value.toBC) := by
        simp [BC.Variants.lookup, hnV]
      have hk' : (vs.map Value.toBC)[k]? = some w.toBC := by simp [hget]
      simp only [Value.toBC]
      exact seesOr_map_m61D (fun hw => .variants hl hk' hw) (.variants hl hk')
        (ih hn hwfw hahw hΓ)
  | @fakeMutLoan α w u R π _ ih =>
      intro Α ad Γw hwf hah hΓ
      simp only [Value.toBC]
      simp only [Value.WellFormed] at hwf
      simp only [Value.AnchorsHidden] at hah
      have hk : BC.Ctx.Le Γ (Γw.killOpt α) := hΓ.trans (BC.Ctx.Le.kill_self Γw α)
      exact seesOr_layer_m61D (fun hw => .mutLoanL (BC.LftVar.monadLift_eq_ofOpt α) hw)
        (.mutLoanL (BC.LftVar.monadLift_eq_ofOpt α)) (ih hn hwf hah hk)
  | @shrLoan vis ℓ α w u R π _ ih =>
      intro Α ad Γw hwf hah hΓ
      simp only [Value.WellFormed] at hwf
      simp only [Value.AnchorsHidden] at hah
      obtain ⟨-, hwc⟩ := hwf
      cases vis with
      | true =>
          simp only [Value.toBC]
          exact seesOr_map_m61D (fun hw => .shrLoanL hw) .shrLoanL (ih hn hwc hah hΓ)
      | false =>
          simp only [Value.toBC]
          exact ih hn hwc hah hΓ
  | @resLoan ℓ α₀ α τp w vis β₀ β τf τs u R π _ ih =>
      intro Α ad Γw hwf hah hΓ
      simp only [Value.toBC]
      simp only [Value.WellFormed] at hwf
      simp only [Value.AnchorsHidden] at hah
      obtain ⟨-, -, -, hwc, -⟩ := hwf
      exact seesOr_map_m61D (fun hw => .resCur (BC.LftVar.monadLift_eq_ofOpt β) .refl hw)
        (.resCur (BC.LftVar.monadLift_eq_ofOpt β) .refl) (ih hn hwc hah hΓ)
  | @ite s b w τ₀ τ u R π _ ih =>
      intro Α ad Γw hwf hah hΓ
      simp only [Value.toBC]
      simp only [Value.WellFormed] at hwf
      simp only [Value.AnchorsHidden] at hah
      obtain ⟨hwc, -⟩ := hwf
      cases b with
      | true => exact seesOr_map_m61D (fun hw => .ite hw) .ite (ih hn hwc hah hΓ)
      | false => exact seesOr_map_m61D (fun hw => .ite hw) .ite (ih hn hwc hah hΓ)

/-! ## From the landing disjuncts to a spine path -/

/-- Activated content of a child is activated content of the parent. -/
theorem Value.InArlArbContent.cons_m62D {v c : Value} {e : PathElem} {R : PathElems}
    (hc : v.childAt e = some c) (h : c.InArlArbContent R) : v.InArlArbContent (e :: R) := by
  obtain ⟨Q₀, R', x, hR, hx, hk⟩ := h
  exact ⟨e :: Q₀, R', x, by simp [hR], Read.cons_iff.mpr ⟨c, hc, hx⟩, hk⟩

/-- **The landing disjuncts that fail give a spine path.** A path on the folded spine, outside
    activated content, of a value with hidden fold anchors, is a `SpineTo_m62D` path to the node it
    reads. -/
theorem SpineTo_m62D.of_spine {R : PathElems} {v u : Value} (hr : Read v R u)
    (hsp : v.FoldedSpineAlong R) (harl : ¬ v.InArlArbContent R) (hah : v.AnchorsHidden) :
    ∃ π, SpineTo_m62D v R π u := by
  induction R generalizing v with
  | nil =>
      cases hr.det (.base rfl rfl)
      exact ⟨[], .nil⟩
  | cons e R ih =>
      obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
      have harl' : ¬ c.InArlArbContent R := fun h => harl (Value.InArlArbContent.cons_m62D hc h)
      unfold Value.FoldedSpineAlong at hsp
      split at hsp
      next heq => exact absurd heq (by simp)
      next w P heq =>
          obtain ⟨rfl, rfl⟩ := List.cons.inj heq
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          simp only [Value.AnchorsHidden] at hah
          obtain ⟨π, hπ⟩ := ih hrc hsp harl' hah
          exact ⟨_, .box hπ⟩
      next ℓ α₀ α τp0 τp w P heq =>
          obtain ⟨rfl, rfl⟩ := List.cons.inj heq
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          simp only [Value.AnchorsHidden] at hah
          obtain ⟨π, hπ⟩ := ih hrc hsp harl' hah
          exact ⟨_, .mutBorrow hπ⟩
      next ws i P heq =>
          obtain ⟨rfl, rfl⟩ := List.cons.inj heq
          simp only [Value.childAt] at hc
          simp only [Value.AnchorsHidden] at hah
          obtain ⟨hi, hw⟩ := List.getElem?_eq_some_iff.mp hc
          have hahc : c.AnchorsHidden := hw ▸ Values.AnchorsHidden.get hah i hi
          obtain ⟨π, hπ⟩ := ih hrc
            (by obtain ⟨w, hw', hs⟩ := hsp; rw [hc] at hw'; cases hw'; exact hs) harl' hahc
          exact ⟨_, .tuple hc hπ⟩
      next T n cb hd τs vs ηs ζ φ i P heq =>
          obtain ⟨rfl, rfl⟩ := List.cons.inj heq
          simp only [Value.childAt] at hc
          simp only [Value.AnchorsHidden] at hah
          obtain ⟨rfl, hahs⟩ := hah
          obtain ⟨hi, hw⟩ := List.getElem?_eq_some_iff.mp hc
          have hahc : c.AnchorsHidden := hw ▸ Values.AnchorsHidden.get hahs i hi
          obtain ⟨π, hπ⟩ := ih hrc
            (by obtain ⟨w, hw', hs⟩ := hsp; rw [hc] at hw'; cases hw'; exact hs) harl' hahc
          exact ⟨_, .adt hc hπ⟩
      next T n τs vs V i P heq =>
          obtain ⟨rfl, rfl⟩ := List.cons.inj heq
          simp only [Value.childAt] at hc
          simp only [Value.AnchorsHidden] at hah
          obtain ⟨hi, hw⟩ := List.getElem?_eq_some_iff.mp hc
          have hahc : c.AnchorsHidden := hw ▸ Values.AnchorsHidden.get hah i hi
          obtain ⟨π, hπ⟩ := ih hrc
            (by obtain ⟨w, hw', hs⟩ := hsp; rw [hc] at hw'; cases hw'; exact hs) harl' hahc
          exact ⟨_, .variants hc hπ⟩
      next α w P heq =>
          obtain ⟨rfl, rfl⟩ := List.cons.inj heq
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          simp only [Value.AnchorsHidden] at hah
          obtain ⟨π, hπ⟩ := ih hrc hsp harl' hah
          exact ⟨_, .fakeMutLoan hπ⟩
      next vis ℓ α w P heq =>
          obtain ⟨rfl, rfl⟩ := List.cons.inj heq
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          simp only [Value.AnchorsHidden] at hah
          obtain ⟨π, hπ⟩ := ih hrc hsp harl' hah
          exact ⟨_, .shrLoan hπ⟩
      next ℓ α₀ α τp w vis β₀ β τf τs P heq =>
          obtain ⟨rfl, rfl⟩ := List.cons.inj heq
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          simp only [Value.AnchorsHidden] at hah
          obtain ⟨π, hπ⟩ := ih hrc hsp harl' hah
          exact ⟨_, .resLoan hπ⟩
      next α τp τc β τf w P heq =>
          obtain ⟨rfl, rfl⟩ := List.cons.inj heq
          exact (harl ⟨[], R, _, rfl, .base rfl rfl, .inr ⟨α, τp, τc, β, τf, w, rfl⟩⟩).elim
      next α τp β τf w P heq =>
          obtain ⟨rfl, rfl⟩ := List.cons.inj heq
          exact (harl ⟨[], R, _, rfl, .base rfl rfl, .inl ⟨α, τp, β, τf, w, rfl⟩⟩).elim
      next s b w τ₀ τ P heq =>
          obtain ⟨rfl, rfl⟩ := List.cons.inj heq
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          simp only [Value.AnchorsHidden] at hah
          obtain ⟨π, hπ⟩ := ih hrc hsp harl' hah
          exact ⟨_, .ite hπ⟩
      next => exact hsp.elim

/-! ## (V), stated against the landing subjects -/

/-- **(V).** A landing subject of lifetime `a` at `P` of a well-formed value with hidden fold
    anchors, on the folded spine and outside activated content, is reached by a spine path whose
    type path `π` either reflects `a` in the value's BC view or passes a hiding shape there, in
    every weakening `Γw` of the well-formedness context. Premise `D.WellFormed` (round m67D). -/
theorem Value.landSubject_seesOrHid_m62D {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {ad : Bool} (hD : D.WellFormed) {root : Value}
    {P : PathElems} {a : Lifetime} (hwf : root.WellFormed D Δ Γ Α ad) (hah : root.AnchorsHidden)
    (hsub : root.LandSubjectAt P a) (hsp : root.FoldedSpineAlong P)
    (harl : ¬ root.InArlArbContent P) {Γw : BC.LftCtx} (hΓ : BC.Ctx.Le Γ Γw) :
    ∃ π u, SpineTo_m62D root P π u ∧ u.LandNode_m62D a ∧
      (Sees_m61D D Γw root.toBC π (some a) ∨ HidAt_m61D D Γw root.toBC π) := by
  obtain ⟨u, hr, hn⟩ := hsub.node_m62D
  obtain ⟨π, hπ⟩ := SpineTo_m62D.of_spine hr hsp harl hah
  exact ⟨π, u, hπ, hn, hπ.seesOrHid hD hn hwf hah hΓ⟩

/-- **(V), at a supertype of the view.** If moreover `root.toBC ≤ τ` in a context `Γt` that `Γw`
    weakens, the same holds of `τ` (by `reflects_subtype_m61D` / `hidAt_subtype_m61D`). This is the
    form a fold, a retype or a field typing consumes. -/
theorem Value.landSubject_seesOrHid_typed_m62D {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {ad : Bool} (hD : D.WellFormed) {root : Value}
    {P : PathElems} {a : Lifetime} (hwf : root.WellFormed D Δ Γ Α ad) (hah : root.AnchorsHidden)
    (hsub : root.LandSubjectAt P a) (hsp : root.FoldedSpineAlong P)
    (harl : ¬ root.InArlArbContent P) {Γt Γw : BC.LftCtx} {Αt : BC.LftSet} {τ : BC.Ty}
    (hty : BC.Subtype D Δ.toBC Γt Αt root.toBC τ) (hΓ : BC.Ctx.Le Γ Γw)
    (hΓt : BC.Ctx.Le Γt Γw) :
    ∃ π u, SpineTo_m62D root P π u ∧ u.LandNode_m62D a ∧
      (Sees_m61D D Γw τ π (some a) ∨ HidAt_m61D D Γw τ π) := by
  obtain ⟨π, u, hπ, hn, h⟩ := Value.landSubject_seesOrHid_m62D hD hwf hah hsub hsp harl hΓ
  have hwbc : root.toBC.WellFormed D Δ.toBC := hwf.toBC.toWF hwf.toBC_closed
  refine ⟨π, u, hπ, hn, ?_⟩
  rcases h with hs | hh
  · exact reflects_subtype_m61D hD π Γt Αt _ _ hty hwbc Γw (some a) hΓt hs
  · exact .inr (hidAt_subtype_m61D hD π Γt Αt _ _ hty hwbc Γw hΓt hh)

/-- **(V), at the invariant.** In a well-formed environment with `hidden_wf`, every landing subject
    of a binding that `Value.LandedAt` does not land is reached by a spine path whose type path
    reflects its lifetime in the binding's BC view, or passes a hiding shape there, in `Γ^Ω`
    (`Env.hctx`, the context of `bindingsWf`, in which the hidden lifetimes are live). -/
theorem Env.landSubject_seesOrHid_m62D {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} {ad : Bool} (hwf : Env.WellFormed D Δ Γ Ω ad)
    (hhw : Env.HiddenWf Γ Ω) {i : Nat} {b : BC.Binder} {root : Value} {P : PathElems}
    {a : Lifetime} (hb : Ω.bindings[i]? = some (b, root)) (hsub : root.LandSubjectAt P a)
    (hnl : ¬ root.LandedAt D Ω P a) :
    ∃ π u, SpineTo_m62D root P π u ∧ u.LandNode_m62D a ∧
      (Sees_m61D D (Env.hctx Γ Ω) root.toBC π (some a) ∨
        HidAt_m61D D (Env.hctx Γ Ω) root.toBC π) := by
  have hmem : (b, root) ∈ Ω.bindings := List.mem_of_getElem? hb
  have hsp : root.FoldedSpineAlong P := by
    by_contra hns
    exact hnl (.inl hns)
  have harl : ¬ root.InArlArbContent P := fun h => hnl (.inr (.inr (.inl h)))
  exact Value.landSubject_seesOrHid_m62D hwf.declsWf (hwf.bindingsWf _ hmem)
    (hhw.2.2.2 b root hmem)
    hsub hsp harl (BC.Ctx.Le.refl _)

/-! ## The landing disjunct (V) supports (stated, not adopted)

`Value.HidBelow_m62D`: the type path of the subject's spine path passes a hiding shape of the
root's BC view, deadness read in the walk context started at `Γh` (for the invariant,
`Γh = Env.hctx Γ Ω`). `Value.LandedAtHS_m62D` adds it to `Value.LandedAt`. `StructAtD`,
`BelowBotD`, `ExposedMB`, `CrossedUnburied` are untouched. With `Env.SeesHiddenLanded_m62D` (a
reflected hidden lifetime is hidden by a fold on the path; proved from `Env.HiddenWf` in round
m67D, `Env.seesHiddenLanded_m67D` in `HidingShapesSees.lean`), the hidden clause of `loans_landed`
with this disjunct is a **consequence** of `Env.WellFormed` and `Env.HiddenWf`
(`Env.loansLandedHidden_m62D`, in `HidingShapesSees.lean` since round m67D). -/

/-- The subject at `P` lies at or below a hiding shape of the root's BC view (walk context
    started at `Γh`). -/
def Value.HidBelow_m62D (D : BC.DeclCtx) (Γh : BC.LftCtx) (root : Value) (P : PathElems) :
    Prop :=
  ∃ π u, SpineTo_m62D root P π u ∧ HidAt_m61D D Γh root.toBC π

/-- `Value.LandedAt` with the hiding-shape disjunct. -/
def Value.LandedAtHS_m62D (D : BC.DeclCtx) (Γh : BC.LftCtx) (Ω : Env) (root : Value)
    (P : PathElems) (α₀ : Lifetime) : Prop :=
  root.LandedAt D Ω P α₀ ∨ root.HidBelow_m62D D Γh P

/-- **A reflected hidden lifetime is hidden on the path** (an m62 hypothesis; **proved** in
    round m67D from `Env.HiddenWf` alone: `Env.seesHiddenLanded_m67D`). If the type path of a
    spine path to a landing node of a hidden lifetime `a` of a named binding reflects `a` in the
    binding's BC view, in `Γ^Ω`, then a folded value on the path hides `a`.

    Argument (`reports/bc3-wD-m62.md`, checkpoint 4; mechanized in m67D). The walk kills `a` only at a
    type-level loan layer of a lifetime `ℓ` with `a ≤ ℓ` in `Γ^Ω`; the walked types' lifetimes are
    those of the view (no hidden lifetime, `Env.HiddenWf`) and the existential instantiations
    `ηs` of the folds on the path; `a` is hidden, so it is in no constraint of `Γ` and `a ≤ ℓ`
    goes through anchor pairs `ζ ≤ η` only, all of hidden `η`; if `ℓ ≠ a`, the fold hiding `ℓ`
    would have an anchor, but the fold on the path hiding `ℓ` has none (`AnchorsHidden`) and
    `hidden(Ω)` is duplicate-free, so `ℓ = a ∈ ηs`. (`D.WellFormed` is not needed:
    `Ty.mem_substDecl_lifetimes`.) -/
def Env.SeesHiddenLanded_m62D (D : BC.DeclCtx) (Γ : BC.LftCtx) (Ω : Env) : Prop :=
  ∀ (i : Nat) (x : String) (root u : Value) (P : PathElems) (π : List HStep_m61D)
    (a : Lifetime),
    Ω.bindings[i]? = some (.named x, root) → SpineTo_m62D root P π u → u.LandNode_m62D a →
    a ∈ Ω.hidden → Sees_m61D D (Env.hctx Γ Ω) root.toBC π (some a) →
    root.InsideFoldedHidingChainAlong Ω P a

end BorrowCheck.LLBCA

end
