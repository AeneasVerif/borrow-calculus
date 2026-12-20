module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Est.EX
import all BorrowCheck.LLBCA.Proofs.ProtWP2

@[expose] public section

namespace BorrowCheck.LLBCA

open scoped Classical

/-- **P9″** (`reports/bc3-inv-p9.md` §2.1, `reports/bc3-inv-p9-deadex.md` §1): a field of a
    folded ADT value with existential lifetimes or an anchor inherits its endable evidence, when
    the anchor `ζ^?` is dead in `K = kill(Γ, Α)` and the existentials `η⃗` are not dead in `K`
    (`hη`) and valid (`hηv`). The fields are typed in `kill(Γ_w, ζ^?) ≤ K` at the declared field
    types `T_d.field_types n α⃗ τ⃗ η⃗` (`Value.EndableEvidence.adt_field_selfref_dead`), whose
    endable sources come from the header's at live existentials (`EXLive`). A live anchor is
    excluded by the callers (`Value.ReadMode`): the fold is then forgettable
    (`Value.EndableEvidence.adt_field_forgettable`) or below a variable payload. -/
theorem Value.EndableEvidence.adt_field_selfref {Δ : TyVarCtx}
    {Γ Γv Γw : BC.LftCtx} {Alpha : Finset Lifetime}
    {T : String} {n : Nat} {cons : Bool} {αs : Option AdtHeader}
    {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime}
    {φ : Bool} {i : Nat} {Α : BC.LftSet}
    (hD : D.WellFormed) (hle : BC.Ctx.Le Γw (Γ.kill Alpha))
    (hwf : (Value.adt T n cons αs τs vs ηs ζ φ).WellFormed D Δ Γw Α true)
    (hvalid : (Value.adt T n cons αs τs vs ηs ζ φ).AllValidLifetimes Γv)
    (he : (Value.adt T n cons αs τs vs ηs ζ φ).EndableEvidence D Δ Γ Γv Alpha)
    (hfold : ¬ (ηs = [] ∧ ζ = none))
    (hζ : BC.LftDead (Γ.kill Alpha) ζ)
    (hη : ∀ η ∈ ηs, ¬ BC.LftDead (Γ.kill Alpha) (some η))
    (hηv : ∀ η ∈ ηs, BC.LftLive Γv η)
    (hi : i < vs.length) :
    vs[i].EndableEvidence D Δ Γ Γv Alpha := by
  refine Value.EndableEvidence.adt_field_selfref_dead ?_ hD hle hwf hvalid he hfold hζ hi
  rintro lfts θ₀ rfl T_d' hd' hsrc hk
  have hwBC := (hwf.toBC).toWF (hwf.weak hD).toBC_closed
  obtain ⟨T_d, hd, hcons, -, -, -, -, hex, -⟩ := hwf
  obtain rfl := hd.unique hd'
  have hcf : cons = false := by
    cases cons with
    | false => rfl
    | true => exact absurd (hcons.mp rfl) (by simp)
  subst hcf
  simp only [Value.toBC] at hwBC
  rw [coeLft_eq_map] at hwBC hsrc
  exact EXLive hD hd hwBC hsrc (hex rfl).1 hη hηv hk

/-- The anchor pairs of a fold read from `Ω` whose anchor is live in `K` are derived by `K` when
    `Γ^Ω ≤ K` (`Env.anchorClosed_of_mem`). -/
theorem EnvRead.anchor_lftLe {Ω : Env} {K : BC.LftCtx} (hcl : BC.Ctx.Le (Env.hctx K Ω) K)
    {π : Path} {T : String} {n : Nat} {cons : Bool} {αs : Option AdtHeader}
    {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool}
    (henv : EnvRead Ω π (.adt T n cons αs τs vs ηs ζ φ)) (hζ : ¬ BC.LftDead K ζ) :
    ∀ z η, ζ = some z → η ∈ ηs → BC.LftLe K (some z) (some η) := by
  rintro z η rfl hη
  have hz : z ∈ K.live := by
    by_contra hn
    exact hζ (.dead rfl hn)
  cases henv with
  | base hlook hread =>
      obtain ⟨b, hm⟩ := Env.mem_bindings_of_lookup hlook
      have hac := (Env.anchorClosed_of_mem (Γ := K) hm).read hread
      exact hcl.1 _ (hac ηs z (by simp [Value.folds])
        ((Env.hctx_live_mem_iff _ _ _).2 (.inl hz)) η hη)

/-! ### Read modes (`reports/bc3-inv-p9.md` §2.2)

Along a read from a binding of `Ω`, a value is in one of three modes in the phase context `K`:
its fold anchors are dead in `K` (M1, `anchors_dead` at the root), or it is forgettable in a
context below `K` (M2, below a bottom), or it is well formed and frozen in a context whose frozen
lifetimes are frozen in `K` (M0, below a variable payload). `Value.AnchorsDead` descends through
every constructor but a bottom, whose content is forgettable; forgettability descends through every
constructor but a variable, whose payload is frozen; frozenness descends everywhere. At a fold the
mode decides P9's case: a dead anchor (M1), forgettable fields (M2), or endable fields (M0). -/

/-- The mode of a value read in `Ω` during lifetime ending, in the phase context `K`. -/
def Value.ReadMode (D : BC.DeclCtx) (Δ : TyVarCtx) (K : BC.LftCtx) (v : Value) : Prop :=
  v.AnchorsDead K ∨
    (∃ (Αf : BC.LftSet) (inside : Bool) (Γf : BC.LftCtx),
      BC.Ctx.Le Γf K ∧ Forgettable D Δ Γf Αf inside v) ∨
    ∃ (Γw : BC.LftCtx) (Α : BC.LftSet),
      Γw.frozen ⊆ K.frozen ∧ v.WellFormed D Δ Γw Α true ∧ v.Frozen Γw

/-- One step of a read other than a bottom keeps M1 and M0; M2 is the caller's (`hf`). -/
theorem Value.ReadMode.step {Δ : TyVarCtx} {K : BC.LftCtx} {v c : Value} {e : PathElem}
    (hD : D.WellFormed) (hm : v.ReadMode D Δ K) (hstep : Read v [e] c) (he : e ≠ .bot)
    (hf : ∀ (Αf : BC.LftSet) (inside : Bool) (Γf : BC.LftCtx), BC.Ctx.Le Γf K →
      Forgettable D Δ Γf Αf inside v → c.ReadMode D Δ K) :
    c.ReadMode D Δ K := by
  rcases hm with hAD | ⟨Αf, inside, Γf, hle, hfg⟩ | ⟨Γw, Α, hfr, hwf, hfz⟩
  · exact .inl (hstep.anchorsDead (by simpa using he.symm) hAD)
  · exact hf Αf inside Γf hle hfg
  · exact .inr (.inr ⟨Γw, _, hfr, hwf.read_at hstep, hfz.read hstep⟩)

theorem Value.ReadMode.of_forgettable {Δ : TyVarCtx} {K Γf : BC.LftCtx} {Αf : BC.LftSet}
    {inside : Bool} {c : Value} (hle : BC.Ctx.Le Γf K) (hf : Forgettable D Δ Γf Αf inside c) :
    c.ReadMode D Δ K :=
  .inr (.inl ⟨Αf, inside, Γf, hle, hf⟩)

/-- **The mode is carried down a read** from a value of `Ω` well formed in a context `Γ_w` below
    `K` whose frozen lifetimes are frozen in `K`. -/
theorem Value.ReadMode.read {Δ : TyVarCtx} {K Γw : BC.LftCtx} {Ω : Env}
    (hwfK : Env.WellFormed D Δ K Ω true) (hcl : BC.Ctx.Le (Env.hctx K Ω) K)
    (hle : BC.Ctx.Le Γw K) (hfr : Γw.frozen ⊆ K.frozen)
    {source target : Value} {π : Path} {Α : BC.LftSet}
    (henv : EnvRead Ω π source) (hwf : source.WellFormed D Δ Γw Α true)
    (hm : source.ReadMode D Δ K) {P : PathElems} (hread : Read source P target) :
    target.ReadMode D Δ K := by
  have hD := hwfK.declsWf
  induction hread generalizing π Α with
  | base hP htarget =>
      subst_vars
      exact hm
  | ifThenElse hv hP _ ih =>
      subst hP
      have hstep := Read.ifThenElse hv rfl (Read.base rfl rfl)
      subst hv
      refine ih (henv.append hstep) (hwf.read_at hstep) (hm.step hD hstep (by decide) ?_)
      intro Αf inside Γf hle' hf
      cases hf with
      | ifThenElse htarget hc _ =>
          injection htarget
          subst_vars
          exact .of_forgettable hle' hc
      | _ => simp only [reduceCtorEq] at *
  | resLoan hv hP _ ih =>
      subst hP
      have hstep := Read.resLoan hv rfl (Read.base rfl rfl)
      subst hv
      refine ih (henv.append hstep) (hwf.read_at hstep) (hm.step hD hstep (by decide) ?_)
      intro Αf inside Γf hle' hf
      cases hf with
      | resLoan htarget _ hfc _ =>
          injection htarget
          subst_vars
          exact .of_forgettable hle' hfc
      | _ => simp only [reduceCtorEq] at *
  | cyclicResLoan hv hP _ ih =>
      subst hP
      have hstep := Read.cyclicResLoan hv rfl (Read.base rfl rfl)
      subst hv
      exact ih (henv.append hstep) (hwf.read_at hstep)
        (.of_forgettable hcl (hwfK.crlCurrentForgettable_hctx henv))
  | activatedResLoan hv hP _ ih =>
      subst hP
      have hstep := Read.activatedResLoan hv rfl (Read.base rfl rfl)
      subst hv
      refine ih (henv.append hstep) (hwf.read_at hstep) (hm.step hD hstep (by decide) ?_)
      intro Αf inside Γf hle' hf
      cases hf with
      | activatedResLoan htarget _ hfl =>
          injection htarget
          subst_vars
          exact .of_forgettable hle' hfl
      | _ => simp only [reduceCtorEq] at *
  | activatedResBorrow hv hP _ ih =>
      subst hP
      have hstep := Read.activatedResBorrow hv rfl (Read.base rfl rfl)
      subst hv
      refine ih (henv.append hstep) (hwf.read_at hstep) (hm.step hD hstep (by decide) ?_)
      intro Αf inside Γf hle' hf
      cases hf with
      | activatedResBorrow htarget _ hfb =>
          injection htarget
          subst_vars
          exact .of_forgettable hle' hfb
      | _ => simp only [reduceCtorEq] at *
  | var hv hP _ ih =>
      subst hP
      have hstep := Read.var hv rfl (Read.base rfl rfl)
      subst hv
      refine ih (henv.append hstep) (hwf.read_at hstep) (hm.step hD hstep (by decide) ?_)
      intro _ _ _ _ _
      obtain ⟨_, _, hwfInner, _, hfrozen, _⟩ := hwf
      exact .inr (.inr ⟨Γw, _, hfr, hwfInner, hfrozen⟩)
  | derefBox hv hP _ ih =>
      subst hP
      have hstep := Read.derefBox hv rfl (Read.base rfl rfl)
      subst hv
      refine ih (henv.append hstep) (hwf.read_at hstep) (hm.step hD hstep (by decide) ?_)
      intro Αf inside Γf hle' hf
      cases hf with
      | box htarget hfi =>
          injection htarget
          subst_vars
          exact .of_forgettable hle' hfi
      | _ => simp only [reduceCtorEq] at *
  | derefMutBorrow hv hP _ ih =>
      subst hP
      have hstep := Read.derefMutBorrow hv rfl (Read.base rfl rfl)
      subst hv
      refine ih (henv.append hstep) (hwf.read_at hstep) (hm.step hD hstep (by decide) ?_)
      intro Αf inside Γf hle' hf
      cases hf with
      | mutBorrow htarget _ hfi =>
          injection htarget
          subst_vars
          exact .of_forgettable hle' hfi
      | _ => simp only [reduceCtorEq] at *
  | cyclicMutBorrow hv hP _ ih =>
      subst hP
      have hstep := Read.cyclicMutBorrow hv rfl (Read.base rfl rfl)
      subst hv
      refine ih (henv.append hstep) (hwf.read_at hstep) (hm.step hD hstep (by decide) ?_)
      intro Αf inside Γf hle' hf
      exact .of_forgettable hle' (Forgettable.cyclicMutBorrow_content hf)
  | pinnedMutBorrow hv hP _ ih =>
      subst hP
      have hstep := Read.pinnedMutBorrow hv rfl (Read.base rfl rfl)
      subst hv
      refine ih (henv.append hstep) (hwf.read_at hstep) (hm.step hD hstep (by decide) ?_)
      intro Αf inside Γf hle' hf
      exact .of_forgettable hle' (Forgettable.pinnedMutBorrow_content hf)
  | virtualMutLoan hv hP _ ih =>
      subst hP
      have hstep := Read.virtualMutLoan hv rfl (Read.base rfl rfl)
      subst hv
      refine ih (henv.append hstep) (hwf.read_at hstep) (hm.step hD hstep (by decide) ?_)
      intro Αf inside Γf hle' hf
      cases hf with
      | virtualMutLoan htarget _ hfi =>
          injection htarget
          subst_vars
          exact .of_forgettable hle' hfi
      | _ => simp only [reduceCtorEq] at *
  | fakeMutLoan hv hP _ ih =>
      subst hP
      have hstep := Read.fakeMutLoan hv rfl (Read.base rfl rfl)
      subst hv
      refine ih (henv.append hstep) (hwf.read_at hstep) (hm.step hD hstep (by decide) ?_)
      intro Αf inside Γf hle' hf
      cases hf with
      | fakeMutLoan htarget _ hfi =>
          injection htarget
          subst_vars
          exact .of_forgettable hle' hfi
      | _ => simp only [reduceCtorEq] at *
  | bot hv hP _ ih =>
      subst hP
      have hstep := Read.bot hv rfl (Read.base rfl rfl)
      subst hv
      exact ih (henv.append hstep) (hwf.read_at hstep) (.of_forgettable hle hwf.1)
  | deadMutBorrow hv hP _ ih =>
      subst hP
      have hstep := Read.deadMutBorrow hv rfl (Read.base rfl rfl)
      subst hv
      exact ih (henv.append hstep) (hwf.read_at hstep)
        (.of_forgettable hle hwf.2.2.2.2.2.2.2.1)
  | deadShrBorrow hv hP _ ih =>
      subst hP
      have hstep := Read.deadShrBorrow hv rfl (Read.base rfl rfl)
      subst hv
      exact ih (henv.append hstep) (hwf.read_at hstep) (.of_forgettable hle hwf.2.2.2.2.1)
  | shrLoan hv hP _ ih =>
      subst hP
      have hstep := Read.shrLoan hv rfl (Read.base rfl rfl)
      subst hv
      refine ih (henv.append hstep) (hwf.read_at hstep) (hm.step hD hstep (by decide) ?_)
      intro Αf inside Γf hle' hf
      cases hf with
      | shrLoan htarget _ hfi =>
          injection htarget
          subst_vars
          exact .of_forgettable hle' hfi
      | _ => simp only [reduceCtorEq] at *
  | fieldTuple hv hlookup hP _ ih =>
      subst hP
      have hstep := Read.fieldTuple hv hlookup rfl (Read.base rfl rfl)
      subst hv
      refine ih (henv.append hstep) (hwf.read_at hstep) (hm.step hD hstep nofun ?_)
      intro Αf inside Γf hle' hf
      obtain ⟨hi, hget⟩ := List.getElem?_eq_some_iff.mp hlookup
      have h := hf.tuple_get _ hi
      rw [hget] at h
      exact .of_forgettable hle' h
  | @fieldAdt _ _ _ T n cons αs τs vs ηs ζ φ f _ _ hv hlookup hP _ ih =>
      subst hP
      have hstep := Read.fieldAdt hv hlookup rfl (Read.base rfl rfl)
      subst hv
      refine ih (henv.append hstep) (hwf.read_at hstep) (hm.step hD hstep nofun ?_)
      intro Αf inside Γf hle' hf
      obtain ⟨hi, hget⟩ := List.getElem?_eq_some_iff.mp hlookup
      have hpairs : ∀ z η, ζ = some z → η ∈ ηs → BC.LftLe K (some z) (some η) := by
        by_cases hd : BC.LftDead K ζ
        · exact fun _ _ hz _ => .deadLe (hz ▸ hd)
        · exact henv.anchor_lftLe hcl hd
      cases hf with
      | adt hv' _ _ _ _ _ _ hΓh hfields =>
          cases hv'
          subst hΓh
          have h := hfields _ hi
          rw [hget] at h
          exact .of_forgettable (BC.Ctx.Le.extend_anchor_le hle' hpairs) h
      | _ => simp only [reduceCtorEq] at *
  | fieldVariants hv hlookup hP _ ih =>
      subst hP
      have hstep := Read.fieldVariants hv hlookup rfl (Read.base rfl rfl)
      subst hv
      refine ih (henv.append hstep) (hwf.read_at hstep) (hm.step hD hstep nofun ?_)
      intro Αf inside Γf hle' hf
      obtain ⟨hi, hget⟩ := List.getElem?_eq_some_iff.mp hlookup
      have h := hf.variants_get _ hi
      rw [hget] at h
      exact .of_forgettable hle' h

/-- **Every value read in `Ω` has a mode**, when the bindings have dead fold anchors in `K`
    (`anchors_dead`, `Env.HiddenWfEnd`). -/
theorem Env.readMode {Δ : TyVarCtx} {K : BC.LftCtx} {Ω : Env}
    (hwfK : Env.WellFormed D Δ K Ω true) (hcl : BC.Ctx.Le (Env.hctx K Ω) K)
    (hfr : (Env.hctx K Ω).frozen ⊆ K.frozen)
    (hAD : ∀ b v, (b, v) ∈ Ω.bindings → v.AnchorsDead K) :
    ∀ π c, EnvRead Ω π c → c.ReadMode D Δ K := by
  intro π c hr
  cases hr with
  | @base root hlook hread =>
      obtain ⟨b, hm⟩ := Env.mem_bindings_of_lookup hlook
      have hroot : EnvRead Ω ⟨π.pos, []⟩ root := .base hlook (.base rfl rfl)
      obtain ⟨Α, hwf⟩ := hwfK.readValue_hctx hroot
      exact Value.ReadMode.read hwfK hcl hcl hfr hroot hwf (.inl (hAD b root hm)) hread

/-! ### Carrying the endable evidence down a read

Ordinary mutable-borrow descent carries `Value.EndableEvidence`
unconditionally. A cyclic mutable borrow supplies the erased current's
evidence through its stored current type:

* at a pending mutable borrow, `Value.Endable` yields `v_c.Endable` directly;
* at a cyclic mutable borrow, whose retained value is invisible to BC, the
  stored current type `τ_c` carries the evidence and `Value.WellFormed` types
  the retained value at it.

Correspondingly `BCValueChildSources`' mutable-borrow clause is the plain
`BCValueEndableSource τ_c`, with no `∨ Γ' ⊢ τ_c ≤ τ_p` escape hatch. -/

theorem Value.EndableEvidence.readOf {Δ : TyVarCtx}
    {Γ Γv : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω : Env}
    (hwfK : Env.WellFormed D Δ (Γ.kill Alpha) Ω true) (hgroup : BC.NoOutliveFrozen Γ Alpha)
    {Γw : BC.LftCtx} (hle : BC.Ctx.Le Γw (Γ.kill Alpha))
    (hfr : Γw.frozen ⊆ (Γ.kill Alpha).frozen)
    (hcl : BC.Ctx.Le (Env.hctx (Γ.kill Alpha) Ω) (Γ.kill Alpha))
    (hmode : ∀ π c, EnvRead Ω π c → c.ReadMode D Δ (Γ.kill Alpha))
    (hhid : ∀ η ∈ Ω.hidden, ¬ BC.LftDead (Γ.kill Alpha) (some η))
    (hhidv : ∀ η ∈ Ω.hidden, BC.LftLive Γv η)
    {source target : Value} {π : Path} {Α : BC.LftSet}
    (henv : EnvRead Ω π source)
    (hwf : source.WellFormed D Δ Γw Α true)
    (hvalid : source.AllValidLifetimes Γv)
    (hevidence : source.EndableEvidence D Δ Γ Γv Alpha)
    {P : PathElems} (hread : Read source P target) :
    target.EndableEvidence D Δ Γ Γv Alpha := by
  have hDw := hwfK.declsWf
  induction hread generalizing π Α with
  | @ifThenElse source current target s b τ_i_0 τ P Q hv hP hi ih =>
      subst hv; subst hP
      rcases hevidence.forgettable_or_source hwfK.declsWf hwf hvalid with
        ⟨Αf, inside, Γf, hle', hf⟩ | hsource
      · cases hf with
        | ifThenElse htarget hc _ =>
            injection htarget
            subst_vars
            exact ih (henv.append (.ifThenElse rfl rfl (.base rfl rfl))) hwf.1 hvalid.1
              (.forgettable rfl hle' hc)
        | _ => simp only [reduceCtorEq] at *
      have hchildren := BCValueEndableSource_childSources
        hwfK.declsWf hwf.toBC (by simpa only [Value.toBC, BC.Ty.Closed] using
            (hwf.weak hwfK.declsWf).toBC_closed) hsource
      refine ih (henv.append (.ifThenElse rfl rfl (.base rfl rfl)))
        hwf.1 hvalid.1 (.source rfl ?_)
      cases b with
      | false =>
          simp only [Value.toBC, Bool.false_eq_true, ↓reduceIte, BCValueChildSources] at hchildren
          exact hchildren.2
      | true =>
          simp only [Value.toBC, ↓reduceIte, BCValueChildSources] at hchildren
          exact hchildren.1
  | @resLoan source result current res vis ℓ a₀ b₀ α β p f ts P Q hv hP hi ih =>
      subst_vars
      have henv' := henv.append (.resLoan rfl rfl (.base rfl rfl))
      refine ih henv' hwf.2.2.2.1 hvalid.2.2.2.2.1 ?_
      cases res with
      | false => exact .forgettable rfl hle ((hwf.2.2.2.2.2.2.2.1 rfl).2.2)
      | true =>
          rcases hevidence.forgettable_or_source hwfK.declsWf hwf hvalid with
            ⟨Αf, inside, Γf, hle', hf⟩ | hs
          · cases hf with
            | resLoan htarget _ hfc _ =>
                injection htarget
                subst_vars
                exact .forgettable rfl hle' hfc
            | _ => simp only [reduceCtorEq] at *
          have hc := BCValueEndableSource_childSources hwfK.declsWf hwf.toBC (by simpa
              only [Value.toBC, BC.Ty.Closed] using (hwf.weak
              hwfK.declsWf).toBC_closed) hs
          simp only [Value.toBC, BCValueChildSources] at hc
          exact .source rfl hc.1
  | cyclicResLoan hv hP hi ih =>
      subst_vars
      have henv' := henv.append (.cyclicResLoan rfl rfl (.base rfl rfl))
      exact ih henv' hwf.2.2.2.1 hvalid.2.2.2.1
        (.forgettable rfl hcl
          (hwfK.crlCurrentForgettable_hctx henv))
  | @activatedResLoan source result current α β p c f P Q hv hP hi ih =>
      subst_vars
      have henv' := henv.append (.activatedResLoan rfl rfl (.base rfl rfl))
      rcases hevidence.forgettable_or_source hwfK.declsWf hwf hvalid with
        ⟨Αf, inside, Γf, hle', hf⟩ | hs
      · cases hf with
        | activatedResLoan htarget _ hfl =>
            injection htarget
            subst_vars
            exact ih henv' hwf.2.2.1 hvalid.2.2.1 (.forgettable rfl hle' hfl)
        | _ => simp only [reduceCtorEq] at *
      have hm := BC.Ty.WellFormed.resLoan_iff.mp hwf.2.1
      have hbc : BC.Subtype D Δ.toBC (Γ.kill Alpha) Α
          (.mutLoan β f) (.resLoan α p c β f) :=
        .resLoanDeadRight rfl rfl (by decide) (hle.lftDead hwf.1) hm.1 (hm.1.symm.trans hm.2.1)
      exact ih henv' hwf.2.2.1 hvalid.2.2.1
        (.of_hasType (hwf.2.2.2.mono hle) hbc
          (by simpa only [Value.toBC] using hs))
  | @activatedResBorrow source result current α β p f P Q hv hP hi ih =>
      subst_vars
      have henv' := henv.append (.activatedResBorrow rfl rfl (.base rfl rfl))
      rcases hevidence.forgettable_or_source hwfK.declsWf hwf hvalid with
        ⟨Αf, inside, Γf, hle', hf⟩ | hs
      · cases hf with
        | activatedResBorrow htarget _ hfb =>
            injection htarget
            subst_vars
            exact ih henv' hwf.2.1 hvalid.2.2.1 (.forgettable rfl hle' hfb)
        | _ => simp only [reduceCtorEq] at *
      have hbc : BC.Subtype D Δ.toBC (Γ.kill Alpha) Α
          (.mutBorrow β f p) (.resBorrow α p β f) :=
        .trans (.resBorrowRight (α := none) rfl rfl)
          (.resBorrow rfl rfl (.deadLe (.emptyDead rfl)) (.reflOld rfl) (.reflOld rfl) (.reflOld rfl))
      exact ih henv' hwf.2.1 hvalid.2.2.1
        (.of_hasType (hwf.2.2.mono hle) hbc
          (by simpa only [Value.toBC] using hs))
  | base hP htarget =>
      subst_vars
      exact hevidence
  | var hvalue hP hinner ih =>
      subst_vars
      obtain ⟨_, _, hwfInner, _, hfrozen, _⟩ := hwf
      have henv' := henv.append
        (Read.var rfl rfl (Read.base rfl rfl))
      refine ih henv' hwfInner hvalid ?_
      exact .endable rfl
        (Value.Endable.of_wellFormed_frozen
          (fun γ hmem => by
            have hmem' : γ ∈ (Γ.kill Alpha).frozen := hfr hmem
            exact (Finset.mem_filter.mp hmem').1)
          hwfInner hfrozen hgroup)
  | derefBox hvalue hP hinner ih =>
      subst_vars
      have henv' := henv.append
        (Read.derefBox rfl rfl (Read.base rfl rfl))
      refine ih henv' hwf hvalid ?_
      · cases hevidence with
        | endable heq hend =>
            subst_vars
            exact .endable rfl (by
              simpa only [Value.Endable] using hend)
        | forgettable heq hle' hforget =>
            subst_vars
            cases hforget with
            | box htarget hforgetInner =>
                injection htarget
                subst_vars
                exact .forgettable rfl hle' hforgetInner
            | _ => simp only [reduceCtorEq] at *
        | source heq hsource =>
            subst_vars
            exact .source rfl (by
              simpa [Value.toBC, BCValueChildSources] using
                BCValueEndableSource_childSources hwfK.declsWf
                   (by simpa only [Value.toBC] using hwf.toBC) (by simpa only [Value.toBC,
                       BC.Ty.Closed] using (hwf.weak hwfK.declsWf).toBC_closed)
                       hsource)
  | @derefMutBorrow v target k α₀ α τ_p_0 τ_p current
      projs Pi hvalue hP hinner ih =>
      subst_vars
      have henv' := henv.append
        (Read.derefMutBorrow rfl rfl (Read.base rfl rfl))
      refine ih henv' hwf.2.2.2.1 hvalid.2.2.2.2 ?_
      · cases hevidence with
        | endable heq hend =>
            subst_vars
            /- `Value.Endable` always carries the endability of the current
               value, so the pending case does not have to go through the
               promised type. -/
            simp only [Value.Endable] at hend
            exact .endable rfl hend.2
        | forgettable heq hle' hforget =>
            subst_vars
            cases hforget with
            | mutBorrow htarget hsub hforgetInner =>
                injection htarget
                subst_vars
                exact .forgettable rfl hle' hforgetInner
            | _ => simp only [reduceCtorEq] at *
        | source heq hsource =>
            subst_vars
            have hwhole :
                BCValueEndableSource D Δ Γ Γv Alpha
                  (.mutBorrow α τ_p current.toBC) := by
              simpa [Value.toBC] using hsource
            exact .source rfl
              (BCValueEndableSource_mutBorrow_current
                hwfK.declsWf
                (by simpa only [Value.toBC] using hwf.toBC)
                (by simpa only [Value.toBC, BC.Ty.Closed] using (hwf.weak hwfK.declsWf).toBC_closed)
 hwhole)
  | @cyclicMutBorrow v target v_c k Α_c β σ_p_0 σ_p σ_c_0 σ_c projs Pi
      hvalue hP hinner ih =>
      /- `Read-CyclicMutableBorrow`: BC does not see the retained value, but the
         borrow *stores* its current type `σ_c`, `Value.WellFormed` types the
         retained value at it, and each of the three forms of evidence at the
         borrow yields an endable source for `σ_c` — endability because
         `Value.Endable`'s clause is BC's own on the projection, whose recursion
         into the current type is unconditional; forgettability because
         `Forgettable-CyclicMutableBorrow` states its obligation directly on
         `σ_c`; and an endable source because BC's projection is
         `mut_borrow β σ_p σ_c`. -/
      subst_vars
      have henv' := henv.append
        (Read.cyclicMutBorrow rfl rfl (Read.base rfl rfl))
      refine ih henv' hwf.2.2.2.1 hvalid.2.2.2.2.2.2 ?_
      cases hevidence with
      | endable heq hend =>
          subst_vars
          simp only [Value.Endable, BC.LftVar.monadLift_eq_ofOpt] at hend
          exact Value.EndableEvidence.of_hasType (hwf.2.2.1.mono hle) (BC.SubtypeM.reflOld rfl)
            (Or.inl ⟨∅, σ_c, .reflOld rfl, (BC.Ty.Endable_mutBorrow.mp hend).2,
              hvalid.2.2.2.2.2.1⟩)
      | forgettable heq hle' hforget =>
          -- Forgettable-CyclicMutableBorrow forgets the retained value itself
          subst_vars
          exact .forgettable rfl hle' (Forgettable.cyclicMutBorrow_content hforget)
      | source heq hsource =>
          subst_vars
          exact Value.EndableEvidence.of_hasType (hwf.2.2.1.mono hle) (BC.SubtypeM.reflOld rfl)
            (BCValueEndableSource_mutBorrow_current
              hwfK.declsWf
              (by simpa only [Value.toBC] using hwf.toBC)
              (by simpa only [Value.toBC, BC.Ty.Closed] using (hwf.weak hwfK.declsWf).toBC_closed)
              (by simpa [Value.toBC] using hsource))
  | pinnedMutBorrow hvalue hP hinner ih =>
      subst_vars
      have henv' := henv.append
        (Read.pinnedMutBorrow rfl rfl (Read.base rfl rfl))
      refine ih henv' hwf.2.2.2.1 hvalid.2.2.2.2.2 ?_
      cases hevidence with
      | endable heq hend =>
          subst_vars
          simp only [Value.Endable, BC.LftVar.monadLift_eq_ofOpt] at hend
          exact Value.EndableEvidence.of_hasType (hwf.2.2.1.mono hle) (BC.SubtypeM.reflOld rfl)
            (Or.inl ⟨∅, _, .reflOld rfl, BC.Ty.Endable_mutBorrow.mp hend |>.2,
              hvalid.2.2.2.2.1⟩)
      | forgettable heq hle' hforget =>
          -- Forgettable-PinnedMutableBorrow forgets the retained value itself
          subst_vars
          exact .forgettable rfl hle' (Forgettable.pinnedMutBorrow_content hforget)
      | source heq hsource =>
          subst_vars
          exact Value.EndableEvidence.of_hasType (hwf.2.2.1.mono hle) (BC.SubtypeM.reflOld rfl)
            (BCValueEndableSource_mutBorrow_current
              hwfK.declsWf
              (by simpa [Value.toBC] using hwf.toBC)
              (by simpa [Value.toBC, BC.Ty.Closed] using (hwf.weak hwfK.declsWf).toBC_closed)
              (by simpa [Value.toBC] using hsource))
  | virtualMutLoan hvalue hP hinner ih =>
      subst_vars
      have henv' := henv.append
        (Read.virtualMutLoan rfl rfl (Read.base rfl rfl))
      exact ih henv' hwf.1 hvalid.2.2.1
        (.forgettable rfl hle hwf.2.2.2.2.1)
  | fakeMutLoan hvalue hP hinner ih =>
      subst_vars
      have henv' := henv.append
        (Read.fakeMutLoan rfl rfl (Read.base rfl rfl))
      refine ih henv' hwf hvalid.2 ?_
      · cases hevidence with
        | endable heq hend =>
            subst_vars
            exact .endable rfl (by
              simpa only [Value.Endable] using hend)
        | forgettable heq hle' hforget =>
            subst_vars
            cases hforget with
            | fakeMutLoan htarget hallow hforgetInner =>
                injection htarget
                subst_vars
                exact .forgettable rfl hle' hforgetInner
            | _ => simp only [reduceCtorEq] at *
        | source heq hsource =>
            subst_vars
            exact .source rfl (by
              simpa [Value.toBC, BCValueChildSources] using
                BCValueEndableSource_childSources hwfK.declsWf
                   (by simpa only [Value.toBC] using hwf.toBC) (by simpa only [Value.toBC,
                       BC.Ty.Closed] using (hwf.weak hwfK.declsWf).toBC_closed)
                       hsource)
  | bot hvalue hP hinner ih =>
      subst_vars
      have henv' := henv.append
        (Read.bot rfl rfl (Read.base rfl rfl))
      exact ih henv' hwf.2.2.1 hvalid
        (.forgettable rfl hle hwf.1)
  | deadMutBorrow hvalue hP hinner ih =>
      subst_vars
      have henv' := henv.append
        (Read.deadMutBorrow rfl rfl (Read.base rfl rfl))
      have hw := hwf.2.2.2.2.2.2.2
      exact ih henv' hw.2.2 hvalid.2.2.2.2.2
        (.forgettable rfl hle hw.1)
  | deadShrBorrow hvalue hP hinner ih =>
      subst_vars
      have henv' := henv.append
        (Read.deadShrBorrow rfl rfl (Read.base rfl rfl))
      have hw := hwf.2.2.2.2
      exact ih henv' hw.2.2 hvalid.2.2.2
        (.forgettable rfl hle hw.1)
  | @shrLoan _ _ _ vis _ _ _ _ hvalue hP hinner ih =>
      subst_vars
      have henv' := henv.append
        (Read.shrLoan rfl rfl (Read.base rfl rfl))
      refine ih henv' hwf.2 hvalid.2 ?_
      · cases hevidence with
        | endable heq hend =>
            subst_vars
            exact .endable rfl (by
              simpa only [Value.Endable] using hend)
        | forgettable heq hle' hforget =>
            subst_vars
            cases hforget with
            | shrLoan htarget hallow hforgetInner =>
                injection htarget
                subst_vars
                exact .forgettable rfl hle' hforgetInner
            | _ => simp only [reduceCtorEq] at *
        | source heq hsource =>
            subst_vars
            refine .source rfl ?_
            cases vis with
            | true =>
                simpa [Value.toBC, BCValueChildSources] using
                  BCValueEndableSource_childSources
                    hwfK.declsWf
                    (by simpa only [Value.toBC] using hwf.toBC) (by simpa only [Value.toBC,
                        BC.Ty.Closed] using (hwf.weak hwfK.declsWf).toBC_closed)
                        hsource
            | false =>
                simpa only [Value.toBC] using hsource
  | @fieldTuple _ _ component values index _ Q
      hvalue hlookup hP hinner ih =>
      subst hvalue
      have henv' := henv.append
        (Read.fieldTuple rfl hlookup rfl (Read.base rfl rfl))
      obtain ⟨hi, hget⟩ :=
        List.getElem?_eq_some_iff.mp hlookup
      have hwfComponent := Values.WellFormed.get hwf index hi
      have hvalidComponent :=
        Values.AllValidLifetimes.get hvalid index hi
      rw [hget] at hwfComponent hvalidComponent
      refine ih henv' hwfComponent hvalidComponent ?_
      · cases hevidence with
        | endable heq hend =>
            have hendTuple :
                (Value.tuple values).Endable
                  D Δ (Γ.kill Alpha) :=
              heq.symm ▸ hend
            simp only [Value.Endable] at hendTuple
            exact .endable rfl
              (by
                have hcomponent :=
                  Values.Endable.get hendTuple index hi
                rwa [hget] at hcomponent)
        | forgettable heq hle' hforget =>
            subst heq
            have hforgetComponent :=
              hforget.tuple_get index hi
            rw [hget] at hforgetComponent
            exact .forgettable rfl hle' hforgetComponent
        | source heq hsource =>
            have hsourceTuple :
                BCValueEndableSource D Δ Γ Γv Alpha
                  (Value.tuple values).toBC :=
              heq.symm ▸ hsource
            exact .source rfl
              (by
                have hs :=
                  BCValueEndableSource_childSources hwfK.declsWf
                     (by simpa only [Value.toBC] using hwf.toBC) (by simpa only [Value.toBC,
                         BC.Ty.Closed] using (hwf.weak hwfK.declsWf).toBC_closed)
                         hsourceTuple
                simp only [Value.toBC, BCValueChildSources] at hs
                have hcomponentSource :=
                  hs index (by simpa using hi)
                simpa only [List.getElem_map, hget] using
                  hcomponentSource)
  | @fieldAdt _ _ component T n consFlag αs τs values ηs ζ φ index _ Q
      hvalue hlookup hP hinner ih =>
      subst hvalue
      have henv' := henv.append
        (Read.fieldAdt rfl hlookup rfl (Read.base rfl rfl))
      obtain ⟨hi, hget⟩ :=
        List.getElem?_eq_some_iff.mp hlookup
      have hwfComponent := Values.WellFormed.get hwf.adt_values index hi
      have hvalidFields : Values.AllValidLifetimes Γv values := by
        cases αs with
        | none => simpa only [Value.AllValidLifetimes] using hvalid.2
        | some lfts =>
            simp only [Value.AllValidLifetimes] at hvalid
            exact hvalid.2.2.2.2
      have hvalidComponent :=
        Values.AllValidLifetimes.get hvalidFields index hi
      rw [hget] at hwfComponent hvalidComponent
      refine ih henv' hwfComponent hvalidComponent ?_
      rw [← hget]
      by_cases hsimple : ηs = [] ∧ ζ = none
      · exact Value.EndableEvidence.adt_field hDw hle hwf hvalid hevidence hsimple hi
      have hηΩ : ∀ η ∈ ηs, η ∈ Ω.hidden := fun η hη =>
        henv.hidden_subset η (by simp only [Value.hidden]; exact List.mem_append_left _ hη)
      rcases hmode _ _ henv with hAD | ⟨Αf, inside, Γf, hle', hf⟩ | ⟨Γw', Α', hfr', hwf', hfz'⟩
      · -- M1: the anchor is dead (P9″)
        exact Value.EndableEvidence.adt_field_selfref hDw hle hwf hvalid hevidence hsimple hAD.1
          (fun η hη => hhid η (hηΩ η hη)) (fun η hη => hhidv η (hηΩ η hη)) hi
      · -- M2: the fold is forgettable
        by_cases hd : BC.LftDead (Γ.kill Alpha) ζ
        · exact Value.EndableEvidence.adt_field_forgettable_dead hle' hf hd hi
        · exact Value.EndableEvidence.adt_field_forgettable hle' hf (henv.anchor_lftLe hcl hd) hi
      · -- M0: below a variable payload, the field is endable
        have hstep : Read (.adt T n consFlag αs τs values ηs ζ φ) [.field index] values[index] :=
          Read.fieldAdt rfl (List.getElem?_eq_getElem hi) rfl (Read.base rfl rfl)
        exact .endable rfl (Value.Endable.of_wellFormed_frozen
          (fun γ hmem => (Finset.mem_filter.mp (hfr' hmem)).1)
          (hwf'.read_at hstep) (hfz'.read hstep) hgroup)
  | @fieldVariants _ _ component T n τs values V index _ Q hvalue hlookup hP hinner ih =>
      subst hvalue
      have henv' := henv.append (Read.fieldVariants rfl hlookup rfl (Read.base rfl rfl))
      obtain ⟨hi, hget⟩ := List.getElem?_eq_some_iff.mp hlookup
      have hwfComponent := Values.WellFormed.get hwf.2.2 index hi
      have hvalidComponent := Values.AllValidLifetimes.get hvalid.1 index hi
      rw [hget] at hwfComponent hvalidComponent
      refine ih henv' hwfComponent hvalidComponent ?_
      cases hevidence with
      | endable heq hend =>
          have hendV : (Value.variants T n τs values V).Endable D Δ (Γ.kill Alpha) :=
            heq.symm ▸ hend
          simp only [Value.Endable] at hendV
          exact .endable rfl (by rw [← hget]; exact hendV.1 _ (List.getElem_mem hi))
      | forgettable heq hle' hforget =>
          subst heq
          have h := hforget.variants_get index hi
          rw [hget] at h
          exact .forgettable rfl hle' h
      | source heq hsource =>
          have hsourceV : BCValueEndableSource D Δ Γ Γv Alpha
              (Value.variants T n τs values V).toBC := heq.symm ▸ hsource
          have hn : n < V.length := hwf.variants_lt_length_ksb
          have hs := BCValueEndableSource_childSources hwfK.declsWf
            (by simpa only [Value.toBC] using hwf.toBC) (by simpa only [Value.toBC,
                BC.Ty.Closed] using (hwf.weak hwfK.declsWf).toBC_closed) hsourceV
          simp only [Value.toBC, BCValueChildSources] at hs
          have hc := hs n _ (BC.Variants.lookup_set_self (by simpa using hn)) index
            (by simpa using hi)
          exact .source rfl (by simpa only [List.getElem_map, hget] using hc)

theorem extend_nil_frozen_subset (Γ : BC.LftCtx) (X : List Lifetime) :
    (Γ.extend X []).frozen ⊆ Γ.frozen :=
  fun _ h => by rwa [BC.LftCtx.extend_nil_frozen] at h

/-- `Env.AllValidLifetimes.read`, in `Env.hctx Γ Ω` (body-independent). -/
theorem Env.AllValidLifetimes.read_hctx {Γ : BC.LftCtx} {Ω : Env}
    (h : Env.AllValidLifetimes Γ Ω) {π : Path} {v : Value} (hread : EnvRead Ω π v) :
    v.AllValidLifetimes (Env.hctx Γ Ω) :=
  id (Value.AllValidLifetimes.hctx_iff.mpr (h.read hread))

/-- The anchor chain of a lifetime that is not hidden is empty: the last pair `ζ ≤ α₀` of a chain
    has `α₀` hidden (body-independent, through the glue `Env.chain_map_of_chain`). -/
theorem Env.notMem_chain_of_not_hidden {Ω : Env} {α₀ : Lifetime} (h : α₀ ∉ Ω.hidden)
    (η : Lifetime) : η ∉ Env.chain Ω α₀ := by
  intro hη
  have hc : ∀ y ∈ Env.chain Ω α₀, (fun _ => α₀) y ∈ Env.chain Ω ((fun _ => α₀) α₀) := by
    intro y hy
    exfalso
    cases Env.mem_chain.mp hy with
    | single hs => exact h (Env.mem_hidden_of_mem_anchors hs.1)
    | tail _ hs => exact h (Env.mem_hidden_of_mem_anchors hs.1)
  exact h (List.mem_toFinset.mp
    (Env.chain_subset_hidden Ω α₀ (Env.chain_map_of_chain (σ := fun _ => α₀) hc η hη)))

/-- Killing `Α ∖ hidden(Ω)` in `Env.hctx Γ Ω` gives `Ξh = Env.hctx (kill(Γ, Α)) Ω` (I7,
    `Env.hctx_killSet_filter`). -/
theorem Env.ReorgInvariant.killSet_hidden {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime} {Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω) :
    (Env.hctx Γ Ω).kill (Alpha.filter (· ∉ Ω.hidden)) =
      Env.hctx (Γ.kill Alpha) Ω :=
  Env.hctx_killSet_filter (Env.HiddenWfEnd.not_live hinv.hiddenWf) hinv.group hinv.upWf.1 hinv.upWf.2

/-- An environment well formed in `Γ` is so in its own `Env.hctx Γ Ω` (body-independent). -/
theorem Env.WellFormed.hctx_self' {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    {ad : Bool} (h : Env.WellFormed D Δ Γ Ω ad) (hX : ∀ x ∈ Ω.hidden, x ∉ Γ.live) :
    Env.WellFormed D Δ (Env.hctx Γ Ω) Ω ad :=
  h.congr_hctx (Env.hctx_idem Γ Ω).symm
    (TyVarCtx.WellFormed.hctx_of_declsWf h.declsWf hX h.tyVarsWf)

/-! ### The endable evidence in `Ξh`

The schedule decides and types its steps in `Ξh = kill(Γ, Α) ∪ {hidden(Ω), ∅}`, where
`endable_dying` is also checked. `Ξh` is the kill of `Γ ∪ {hidden(Ω), ∅}` at `Α ∖ hidden(Ω)`
(`Env.ReorgInvariant.killSet_hidden`), so the endable evidence is stated at that instantiation.
Its sources: the forgettability of the anonymous bindings and of the contents of forgettability
sources, both in `Ξh`; the endability of the named bindings of the current frame, whose BC views
mention no hidden lifetime (`hidden_wf_end`), so that it holds in `Ξh` as in `kill(Γ, Α)`; and
the covers of `Value.HardCovered`, stated in `Ξh`. -/

/-- `NoOutliveFrozen` at the instantiation of `Ξh`. -/
theorem Env.ReorgInvariant.groupH {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime} {Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω) :
    BC.NoOutliveFrozen (Env.hctx Γ Ω) (Alpha.filter (· ∉ Ω.hidden)) := by
  intro α hα
  rw [hinv.killSet_hidden]
  rcases Env.mem_hctx_frozen hα with h | h
  · exact (Env.hctx_live_mem_iff _ _ _).2 (.inl (hinv.group α h))
  · exact (Env.hctx_live_mem_iff _ _ _).2 (.inr h)

/-- Environment well-formedness at the instantiation of `Ξh`. -/
theorem Env.ReorgInvariant.wellFormedHK {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime} {Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω) :
    Env.WellFormed D Δ ((Env.hctx Γ Ω).kill (Alpha.filter (· ∉ Ω.hidden))) Ω true := by
  rw [hinv.killSet_hidden]
  exact hinv.wellFormed.hctx_self' (Env.HiddenWfEnd.not_live_killSet hinv.hiddenWf Alpha)

/-- A hidden lifetime of `Ω` is not dead in `Env.hctx Γ Ω`. -/
theorem Env.hidden_not_dead_hctx {Γ : BC.LftCtx} {Ω : Env} :
    ∀ η ∈ Ω.hidden, ¬ BC.LftDead (Env.hctx Γ Ω) (some η) := by
  intro η hη hd
  cases hd with
  | emptyDead hα_eq => cases hα_eq
  | dead hα_eq hn => cases hα_eq; exact hn ((Env.hctx_live_mem_iff _ _ _).2 (.inr hη))

/-- The anchor closure of `Ξh`. -/
theorem Env.ReorgInvariant.hclH {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime} {Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω) :
    BC.Ctx.Le (Env.hctx ((Env.hctx Γ Ω).kill (Alpha.filter (· ∉ Ω.hidden))) Ω)
      ((Env.hctx Γ Ω).kill (Alpha.filter (· ∉ Ω.hidden))) := by
  rw [hinv.killSet_hidden]
  exact Env.hctx_le_of_eq (Env.hctx_idem _ _)

/-- Every value read in `Ω` has a mode in `Ξh` (`Value.ReadMode`): the bindings' fold anchors are
    dead there (`hidden_wf_end`). -/
theorem Env.ReorgInvariant.readModeH {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime} {Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω) :
    ∀ π c, EnvRead Ω π c →
      c.ReadMode D Δ ((Env.hctx Γ Ω).kill (Alpha.filter (· ∉ Ω.hidden))) := by
  refine Env.readMode hinv.wellFormedHK hinv.hclH ?_ ?_
  · rw [hinv.killSet_hidden, Env.hctx_idem]
  · rw [hinv.killSet_hidden]
    exact hinv.hiddenWf.2.2.2.1

/-- The endable evidence in `Ξh` carried down a read. -/
theorem Env.ReorgInvariant.read_evidenceH {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime} {Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω) {π : Path} {source target : Value}
    (henv : EnvRead Ω π source)
    (hev : source.EndableEvidence D Δ (Env.hctx Γ Ω) (Env.hctx Γ Ω)
      (Alpha.filter (· ∉ Ω.hidden)))
    {P : PathElems} (hread : Read source P target) :
    target.EndableEvidence D Δ (Env.hctx Γ Ω) (Env.hctx Γ Ω)
      (Alpha.filter (· ∉ Ω.hidden)) :=
  Value.EndableEvidence.readOf hinv.wellFormedHK hinv.groupH
    (by rw [hinv.killSet_hidden]; exact BorrowCheck.BC.Ctx.Le.refl _)
    (by rw [hinv.killSet_hidden]) hinv.hclH hinv.readModeH
    (by rw [hinv.killSet_hidden]; exact Env.hidden_not_dead_hctx)
    (fun η hη => (Env.hctx_live_mem_iff _ _ _).2 (.inr hη)) henv
    (Env.wellFormed_read_at hinv.wellFormed.bindingsWf henv hinv.wellFormed.declsWf)
    (hinv.allValid.read_hctx henv) hev hread

/-- The content of a forgettability source (a `⊥`, a virtual mutable loan, a cyclic reserved loan,
    a reserved loan no longer reserved) has endable evidence in `Ξh`: its forgettability. -/
theorem Env.ReorgInvariant.forgetSource_evidenceH {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime} {Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω) {π : Path} {v c : Value} {e : PathElem}
    (hr : EnvRead Ω π v) (hc : v.forgetSourceAt e = some c) :
    c.EndableEvidence D Δ (Env.hctx Γ Ω) (Env.hctx Γ Ω)
      (Alpha.filter (· ∉ Ω.hidden)) := by
  have hw := Env.wellFormed_read_at hinv.wellFormed.bindingsWf hr hinv.wellFormed.declsWf
  obtain ⟨Α', inside, hf⟩ := hw.forgetSource hc
  exact .forgettable rfl (by rw [hinv.killSet_hidden]; exact BorrowCheck.BC.Ctx.Le.refl _) hf

/-- A cover of `Value.HardCovered` (an endable source or the forgettability of a BC view, both
    in `Ξh`) is an endable source in `Ξh`. -/
theorem Env.ReorgInvariant.coverSourceH {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime} {Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω) {τ : BC.Ty}
    (hcov : (∃ T, BC.Subtype D Δ.toBC (Env.hctx (Γ.kill Alpha) Ω) ∅ τ T ∧
        T.Endable D Δ.toBC (Env.hctx (Γ.kill Alpha) Ω) ∧
        T.ValidLifetimes (Env.hctx (Γ.kill Alpha) Ω)) ∨
      ∃ Α inside, BC.Forgettable D Δ.toBC (Env.hctx (Γ.kill Alpha) Ω) Α inside τ) :
    BCValueEndableSource D Δ (Env.hctx Γ Ω) (Env.hctx Γ Ω)
      (Alpha.filter (· ∉ Ω.hidden)) τ := by
  unfold BCValueEndableSource
  rw [hinv.killSet_hidden]
  rcases hcov with ⟨T, hs, he, hv⟩ | ⟨Α, inside, hf⟩
  · refine Or.inl ⟨∅, T, hs, he, hv.mono fun a ha => ?_⟩
    rcases (Env.hctx_live_mem_iff _ _ a).1 ha with h | h
    · exact (Env.hctx_live_mem_iff _ _ _).2 (.inl (Finset.mem_filter.mp h).1)
    · exact (Env.hctx_live_mem_iff _ _ a).2 (Or.inr h)
  · exact Or.inr (Or.inl ⟨Α, inside, hf⟩)

/-- A named binding of the current frame endable in `Ξ` (the phase invariant) is endable in
    `Ξh`. -/
theorem Env.ReorgInvariant.endable_namedH {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime} {Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω) {r : Value}
    (hend : r.Endable D Δ (Env.hctx (Γ.kill Alpha) Ω)) :
    r.Endable D Δ ((Env.hctx Γ Ω).kill (Alpha.filter (· ∉ Ω.hidden))) := by
  rw [hinv.killSet_hidden]
  exact hend

/-- The evidence below a node covered in `Ξh` by an endable source or by the forgettability of
    its BC view, carried down. -/
theorem Env.ReorgInvariant.cover_evidenceH {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime} {Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω) {π : Path} {w target : Value}
    {P : PathElems} (hr : EnvRead Ω π w) (hread : Read w P target)
    (hcov : (∃ T, BC.Subtype D Δ.toBC (Env.hctx (Γ.kill Alpha) Ω) ∅ w.toBC T ∧
        T.Endable D Δ.toBC (Env.hctx (Γ.kill Alpha) Ω) ∧
        T.ValidLifetimes (Env.hctx (Γ.kill Alpha) Ω)) ∨
      ∃ Α inside, BC.Forgettable D Δ.toBC (Env.hctx (Γ.kill Alpha) Ω) Α inside
        w.toBC) :
    target.EndableEvidence D Δ (Env.hctx Γ Ω) (Env.hctx Γ Ω)
        (Alpha.filter (· ∉ Ω.hidden)) :=
  hinv.read_evidenceH hr (.source rfl (hinv.coverSourceH hcov)) hread

/-- The evidence in `Ξh` below a root covered by endable sources (`Value.HardCovered`):
    following the read, the first cover met gives the evidence, lifted to `Ξh`, and the content
    of a forgettability source has its own; the target cannot be met before, since its head has a
    dying hard lifetime. -/
theorem Env.ReorgInvariant.hardCovered_evidenceH {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω) {P : PathElems} :
    ∀ {pos : Nat} {π : PathElems} {root target : Value},
      EnvRead Ω ⟨pos, π⟩ root →
      root.HardCovered D Δ (Env.hctx (Γ.kill Alpha) Ω) →
      Read root P target →
      ¬ target.HardHeadLive (Env.hctx (Γ.kill Alpha) Ω) →
      target.EndableEvidence D Δ (Env.hctx Γ Ω) (Env.hctx Γ Ω)
          (Alpha.filter (· ∉ Ω.hidden)) ∨
        target.KillStepCovered D Δ (Env.hctx (Γ.kill Alpha) Ω) := by
  induction P with
  | nil =>
      intro pos π root target henv hcov hread hhard
      have heq : target = root := by
        cases hread with
        | base _ h => exact h
        | var _ hP | derefBox _ hP | derefMutBorrow _ hP | cyclicMutBorrow _ hP
        | pinnedMutBorrow _ hP
        | virtualMutLoan _ hP | fakeMutLoan _ hP | bot _ hP | deadMutBorrow _ hP
        | deadShrBorrow _ hP | shrLoan _ hP
        | activatedResBorrow _ hP | resLoan _ hP | activatedResLoan _ hP
        | cyclicResLoan _ hP | fieldTuple _ _ hP | fieldAdt _ _ hP | fieldVariants _ _ hP
        | ifThenElse _ hP => cases hP
      subst heq
      cases hcov with
      | source hsub hend hvalid =>
          exact .inl (hinv.cover_evidenceH henv hread (.inl ⟨_, hsub, hend, hvalid⟩))
      | forgettable hf => exact .inl (hinv.cover_evidenceH henv hread (.inr ⟨_, _, hf⟩))
      | node hh _ => exact absurd hh hhard
      | killStep hv hk hw => exact .inr (.inl ⟨_, _, _, _, _, _, hv, hk, hw⟩)
      | resKillStep hv hk hf =>
          exact .inr (.inr (.inl ⟨_, _, _, _, _, _, _, _, _, _, _, hv, hk, hf⟩))
      | cyclicResKillStep hv hk hf =>
          exact .inr (.inr (.inr ⟨_, _, _, _, _, _, _, _, _, hv, hk, hf⟩))
  | cons e Q ih =>
      intro pos π root target henv hcov hread hhard
      obtain ⟨c, hc, hrest⟩ := Read.cons_iff.mp hread
      have henvc : EnvRead Ω ⟨pos, π ++ [e]⟩ c :=
        henv.append (Read.cons_iff.mpr ⟨c, hc, .base rfl rfl⟩)
      cases hcov with
      | source hsub hend hvalid =>
          exact .inl (hinv.cover_evidenceH henv hread (.inl ⟨_, hsub, hend, hvalid⟩))
      | forgettable hf => exact .inl (hinv.cover_evidenceH henv hread (.inr ⟨_, _, hf⟩))
      | node _ hch =>
          cases hs : root.forgetSourceAt e with
          | some c' =>
              have hcc : root.childAt e = some c' := Value.childAt_of_forgetSourceAt hs
              rw [hc] at hcc
              cases hcc
              exact .inl (hinv.read_evidenceH henvc (hinv.forgetSource_evidenceH henv hs) hrest)
          | none => exact ih henvc (hch e c hc hs) hrest hhard
      | killStep hv _ hw =>
          subst hv
          cases e with
          | deref =>
              simp only [Value.childAt, Option.some.injEq] at hc
              subst hc
              exact ih henvc hw hrest hhard
          | var | loan | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc
      | resKillStep hv _ _ =>
          subst hv
          cases e with
          | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc
      | cyclicResKillStep hv _ _ =>
          subst hv
          cases e with
          | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc

/-! ### Outer frames

The reference's `endable(D, Δ, Γ, Α, Ω)` reads the current frame only, and BC checks nothing of
the caller memory; `endable_dying` reads every frame. A hard head of an outer frame dies only when
its initial lifetime was hidden at the call and revealed by the callee
(`reports/bc3-callerloan-reveal.md`). Every BC step taking a live loan out of BC's view checks
the forgettability of a type containing it, which LLBCα keeps in the local well-formedness of the
forgettability sources (`⊥`, virtual mutable loan, cyclic reserved loan, reserved loan no longer
reserved): below them, a named binding of an outer frame is covered by that forgettability. -/

theorem Value.ForgetFreeAlong.snoc :
    ∀ {v u : Value} {Q : PathElems} {e : PathElem}, Read v Q u → v.ForgetFreeAlong Q →
      u.forgetSourceAt e = none → v.ForgetFreeAlong (Q ++ [e])
  | v, u, [], e, hr, _, hs => by
      obtain rfl : u = v := Read.det hr (.base rfl rfl)
      exact ⟨hs, fun _ _ => trivial⟩
  | v, u, e' :: Q, e, hr, hf, hs => by
      obtain ⟨c, hc, hrest⟩ := Read.cons_iff.mp hr
      refine ⟨hf.1, fun c' hc' => ?_⟩
      rw [hc] at hc'
      cases hc'
      exact Value.ForgetFreeAlong.snoc hrest (hf.2 c hc) hs

/-- A kill-step cover is a cover. -/
theorem Value.KillStepCovered.hardCovered {Δ : TyVarCtx} {Γh : BC.LftCtx} {v : Value}
    (h : v.KillStepCovered D Δ Γh) : v.HardCovered D Δ Γh := by
  rcases h with ⟨_, _, _, _, _, _, hv, hk, hw⟩ |
    ⟨_, _, _, _, _, _, _, _, _, _, _, hv, hk, hf⟩ | ⟨_, _, _, _, _, _, _, _, _, hv, hk, hf⟩
  · exact .killStep hv hk hw
  · exact .resKillStep hv hk hf
  · exact .cyclicResKillStep hv hk hf

/-- **EST, dead-view part** (design v16 §6.6 Step 2a, Round 25): a mutable borrow below the root
    of an anonymous binding, or of a named current-frame binding endable in the phase context, has
    its content typed in `Ξh` at its promised type once its view is dead in `Ξh` (`∅` included).
    The endable evidence of the root (its forgettability, or its endability) is carried down the
    read (`Value.EndableEvidence.readOf`, through every typed container) to the borrow, whose dead
    clause it is (`Value.EndableEvidence.targetFact`). -/
theorem Env.ReorgInvariant.deadView_hasType {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Alpha : Finset Lifetime} {Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω) {pos : Nat} {b : BC.Binder} {root : Value}
    (hget : Ω.bindings[pos]? = some (b, root))
    (hroot : b = .anon ∨ (pos < Ω.curFrame.bindings.length ∧
      root.Endable D Δ (Env.hctx (Γ.kill Alpha) Ω)))
    {P : PathElems} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty}
    {w : Value} (hr : Read root P (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    (hd : BC.LftDead (Env.hctx (Γ.kill Alpha) Ω) α) :
    HasType D Δ (Env.hctx (Γ.kill Alpha) Ω) ∅ w τ_p := by
  have hDw := hinv.wellFormed.declsWf
  have hmem : (b, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hlook : Ω.lookup pos = some root := by simp [Env.lookup, hget]
  have hrootRead : EnvRead Ω ⟨pos, []⟩ root := .base hlook (.base rfl rfl)
  have hev : root.EndableEvidence D Δ (Env.hctx Γ Ω) (Env.hctx Γ Ω)
      (Alpha.filter (· ∉ Ω.hidden)) := by
    rcases hroot with rfl | ⟨-, hend⟩
    · exact .forgettable rfl
        (by rw [hinv.killSet_hidden]; exact BorrowCheck.BC.Ctx.Le.refl _)
        (hinv.anonDroppable (b := .anon) (v := root) hmem rfl)
    · exact .endable rfl (hinv.endable_namedH hend)
  have henvT : EnvRead Ω ⟨pos, P⟩ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) := .base hlook hr
  have hw := Env.wellFormed_read_at hinv.wellFormed.bindingsWf henvT hDw
  rcases (hinv.read_evidenceH hrootRead hev hr).targetFact hDw
      (by rw [hinv.killSet_hidden]; exact BorrowCheck.BC.Ctx.Le.refl _) hw
      (hinv.allValid.read_hctx henvT) (.inl ⟨α₀, α, τ_p_0, τ_p, w, rfl⟩) with
    ⟨α₀', α', p₀', p', c', heq, hfact⟩ | ⟨_, _, _, _, _, heq, -⟩
  · injection heq with h1 h2 h3 h4 h5 h6
    subst h2 h3 h4 h5 h6
    rw [hinv.killSet_hidden] at hfact
    exact hfact hd
  · cases heq

end BorrowCheck.LLBCA

end
