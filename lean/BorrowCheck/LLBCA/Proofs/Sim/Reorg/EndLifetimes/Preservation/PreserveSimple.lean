module

public import BorrowCheck.LLBCA.Proofs.Endable
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Preservation.UnderVar

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Transform.TransformWrite
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Core.Endpoint
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Core.Endable
public import BorrowCheck.LLBCA.Proofs.Sim.BorrowGraph.ReorgBorrowGraph
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.SymbolicOrigins

@[expose] public section

namespace BorrowCheck.LLBCA

private theorem dead_of_invalid {Γ : BC.LftCtx} {α : Option Lifetime}
    (h : ¬ BC.LftLiveOpt Γ α) : BC.LftDead Γ α := by
  cases α with
  | none => exact .empty
  | some a => exact .mem h

private theorem normalize_le {Γ : BC.LftCtx} (α : Option Lifetime) :
    BC.LftLe Γ (BC.LftCtx.endLft Γ α) α := by
  by_cases hd : BC.LftDead Γ α
  · simpa only [BC.LftCtx.endLft, if_pos hd] using (BC.LftLe.deadLe (β := α) .empty)
  · simpa only [BC.LftCtx.endLft, if_neg hd] using (BC.LftLe.refl (α := α) rfl)

private theorem le_normalize {Γ : BC.LftCtx} (α : Option Lifetime) :
    BC.LftLe Γ α (BC.LftCtx.endLft Γ α) := by
  by_cases hd : BC.LftDead Γ α
  · simpa only [BC.LftCtx.endLft, if_pos hd] using (BC.LftLe.deadLe (β := none) hd)
  · simpa only [BC.LftCtx.endLft, if_neg hd] using (BC.LftLe.refl (α := α) rfl)

private theorem normalize_dead {Γ : BC.LftCtx} {α : Option Lifetime} :
    BC.LftDead Γ (BC.LftCtx.endLft Γ α) ↔ BC.LftDead Γ α :=
  ⟨fun hd => .leDead hd (le_normalize α), fun hd => .leDead hd (normalize_le α)⟩

private theorem kill_normalize (Γ : BC.LftCtx) (α : Option Lifetime) :
    Γ.kill (BC.LftCtx.endLft Γ α) = Γ.kill α := by
  by_cases hd : BC.LftDead Γ α
  · rw [BC.LftCtx.endLft, if_pos hd, BC.LftCtx.kill_eq_of_dead hd]
    rfl
  · rw [BC.LftCtx.endLft, if_neg hd]

private theorem endLftOpt_coe (Γ : BC.LftCtx) (α : Option Lifetime) :
    endLftOpt Γ α = BC.LftCtx.endLft Γ α := rfl

private theorem normalizeL_le {Γ : BC.LftCtx} (α : Option Lifetime) :
    BC.LftLe Γ (endLftOpt Γ α) α :=
  normalize_le α

private theorem le_normalizeL {Γ : BC.LftCtx} (α : Option Lifetime) :
    BC.LftLe Γ α (endLftOpt Γ α) :=
  le_normalize α

private theorem kill_normalizeL (Γ : LftCtx) (α : Option Lifetime) :
    Γ.kill (BC.LftCtx.endLft Γ α) = Γ.kill α := by
  by_cases hd : BC.LftDead Γ α
  · rw [BC.LftCtx.endLft, if_pos hd, LftCtx.kill_eq_of_dead hd, LftCtx.kill_none]
  · rw [BC.LftCtx.endLft, if_neg hd]

private theorem bcForgettable_normalize_borrow {D Δ} {Γ : LftCtx} {G} {ε : Polarity} {Α inside}
    {α : Option Lifetime} {p c}
    (h : ForgettableMixed D Δ Γ G ε Α inside (.mutBorrow α p c)) :
    ForgettableMixed D Δ Γ G ε Α inside (.mutBorrow (BC.LftCtx.endLft Γ α) p c) := by
  cases h with
  | mutBorrow hv hs hf =>
      injection hv with hα hp hc
      rw [BC.LftVar.monadLift_inj] at hα
      subst hα hp hc
      exact .mutBorrow rfl (by simpa only [kill_normalizeL] using hs) hf
  | _ => simp only [reduceCtorEq] at *

private theorem bcForgettable_normalize_loan {D Δ} {Γ : LftCtx} {G} {ε : Polarity} {Α inside}
    {α : Option Lifetime} {f}
    (h : ForgettableMixed D Δ Γ G ε Α inside (.mutLoan α f)) :
    ForgettableMixed D Δ Γ G ε Α inside (.mutLoan (BC.LftCtx.endLft Γ α) f) := by
  cases h with
  | mutLoan hv hf hs =>
      injection hv with hα hf'
      rw [BC.LftVar.monadLift_inj] at hα
      subst hα hf'
      exact .mutLoan rfl hf (hs.imp_right normalize_dead.mpr)
  | _ => simp only [reduceCtorEq] at *

private theorem bcForgettable_normalize_reservedLoan {D Δ} {Γ : LftCtx} {G} {ε : Polarity} {Α inside}
    {α β : Option Lifetime} {p c f}
    (h : ForgettableMixed D Δ Γ G ε Α inside (.resLoan α p c β f)) :
    ForgettableMixed D Δ Γ G ε Α inside
      (.resLoan (BC.LftCtx.endLft Γ α) p c (BC.LftCtx.endLft Γ β) f) := by
  cases h with
  | resLoan hv hb hl =>
      injection hv with hα hp hc hβ hf
      rw [BC.LftVar.monadLift_inj] at hα hβ
      subst hα hp hc hβ hf
      exact .resLoan rfl (bcForgettable_normalize_borrow hb)
        (bcForgettable_normalize_loan hl)
  | _ => simp only [reduceCtorEq] at *

private theorem bcForgettable_normalize_reservedBorrow {D Δ} {Γ : LftCtx} {G} {ε : Polarity} {Α inside}
    {α β : Option Lifetime} {p f}
    (h : ForgettableMixed D Δ Γ G ε Α inside (.resBorrow α p β f)) :
    ForgettableMixed D Δ Γ G ε Α inside
      (.resBorrow (BC.LftCtx.endLft Γ α) p (BC.LftCtx.endLft Γ β) f) := by
  cases h with
  | resBorrow hv hb =>
      injection hv with hα hp hβ hf
      rw [BC.LftVar.monadLift_inj] at hα hβ
      subst hα hp hβ hf
      exact .resBorrow rfl (bcForgettable_normalize_borrow hb)
  | _ => simp only [reduceCtorEq] at *

private theorem frozenOpt_not_dead
    {Γ : BC.LftCtx} {α : Option Lifetime}
    (hfrozen : BC.LftFrozenOpt Γ α)
    (hdead : BC.LftDead Γ α) : False := by
  cases α with
  | none => exact hfrozen
  | some α =>
      exact hdead.not_live (Γ.frozenLive hfrozen)

private theorem frozenOpt_valid {Γ : BC.LftCtx} {α : Option Lifetime}
    (hf : BC.LftFrozenOpt Γ α) : BC.LftLiveOpt Γ α := by
  cases α with
  | none => trivial
  | some a => exact Γ.frozenLive hf

/-- Inversion of `ForgettableMixed-MutableBorrow`. -/
private theorem bcForgettable_mutBorrow_inv {Δ' : TyVarCtx}
    {Γ : LftCtx} {G : Finset Lifetime} {ε : Polarity} {Α : BC.LftSet} {inside : Bool}
    {β : Option Lifetime} {τ_p τ_c : BC.Value}
    (h : ForgettableMixed D Δ' Γ G ε Α inside (.mutBorrow β τ_p τ_c)) :
    SubtypeMixed D Δ' (Γ.kill β) G ε ∅ τ_c τ_p ∧
      ForgettableMixed D Δ' Γ G ε ∅ true τ_c := by
  cases h with
  | mutBorrow htarget hsub hinner =>
      injection htarget with hβ hp hc
      rw [BC.LftVar.monadLift_inj] at hβ
      subst hβ
      subst hp
      subst hc
      exact ⟨hsub, hinner⟩
  | _ => simp only [reduceCtorEq] at *

/-- Inversion of `ForgettableMixed-MutableLoan`. -/
private theorem bcForgettable_mutLoan_inv {Δ' : TyVarCtx}
    {Γ : LftCtx} {G : Finset Lifetime} {ε : Polarity} {Α : BC.LftSet} {inside : Bool}
    {β : Option Lifetime} {τ : BC.Value}
    (h : ForgettableMixed D Δ' Γ G ε Α inside (.mutLoan β τ)) :
    ForgettableMixed D Δ' Γ G ε Α inside τ := by
  cases h with
  | mutLoan htarget hinner _ =>
      injection htarget with hβ hτ
      rw [BC.LftVar.monadLift_inj] at hβ
      subst hβ
      subst hτ
      exact hinner
  | _ => simp only [reduceCtorEq] at *

/-- Inversion of `Forgettable-CyclicMutableLoan`; the LLBCα counterpart of the
    `*_inv` family of `Preserve.lean`. -/
private theorem Forgettable.cyclicMutLoan_inv {Δ : TyVarCtx} {Γ : LftCtx} {ε : Polarity}
    {Α : BC.LftSet} {inside : Bool} {vis : Bool} {ℓ : LoanId}
    {α : Option Lifetime} {τ_f : BC.Value} {τs : List BC.Value}
    (h : ForgettablePol D Δ Γ ε Α inside (.cyclicMutLoan vis ℓ Α_c α τ_f τs)) :
    ForgettableGhostPol D Δ Γ ε Α inside (.mutLoan α (latestFuture τ_f τs)) := by
  cases h with
  | cyclicMutLoan htarget hbc =>
      injection htarget with hvis hℓ hA hα hf hs
      subst hvis
      subst hℓ
      subst hα
      subst hf
      subst hs
      exact hbc
  | _ => simp_all

/-- One `ReorgEnd` step that rewrites a single value in place.

    **The three local data are supplied as transports, not as absolute facts.**
    The write position's enclosing-shared-loan index is discovered by the
    descent inside `Value.endWrite_preserves_transport`, and the replacement is
    in general *not* well formed at `∅` — a `ReorgEnd` step under a live visible
    shared loan rewrites a value that only exists at the accumulated index. -/
private theorem Env.ReorgInvariant.preserve_simple_write {Δ : TyVarCtx}
    {Γ : LLBCA.LftCtx} {Alpha : Finset Lifetime}
    {Ω Ω' : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω)
    (hnosb : Ω.NoHardShrBorrow (Γ.killSet Alpha))
    {π : Path} {old new : Value}
    (hread : EnvRead Ω π old)
    (hwrite : EnvWrite Ω π new Ω')
    (hstep : DirectSimpleEnd
      (Γ.killSet Alpha) Ω Ω')
    (hnewWf : ∀ {Α : BC.LftSet},
      old.WellFormed D Δ (Γ.killSet Alpha) Α true →
      new.WellFormed D Δ (Γ.killSet Alpha) Α true)
    (hnewForget : ∀ {ε : Polarity} {Α : BC.LftSet} {inside : Bool},
      (ε = .circ ∨ ε = .pm (Γ.killSet Alpha)) →
      ForgettablePol D Δ (Γ.killSet Alpha) ε Α inside old →
      ForgettablePol D Δ (Γ.killSet Alpha) ε Α inside new)
    (hnewEndable :
      old.Endable D Δ (Γ.killSet Alpha) →
      new.Endable D Δ (Γ.killSet Alpha))
    (hnewHead :
      old.HeadLive (Γ.killSet Alpha) →
      new.HeadLive (Γ.killSet Alpha))
    (hchild : ∀ e : PathElem, old.childAt e = new.childAt e)
    (hnewFrozen :
      old.Frozen (Γ.killSet Alpha) →
      new.Frozen (Γ.killSet Alpha))
    (hsub : ∀ {Α : BC.LftSet},
      old.WellFormed D Δ (Γ.killSet Alpha) Α true →
      Subtype D Δ (Γ.killSet Alpha) Α Ω.loanSet old new)
    (hback :
      BC.Subtype D Δ.toBC (Γ.killSet Alpha) ∅ new.toBC old.toBC)
    (hkeep : old.CyclicLinks new) :
    Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω' ∧
      Ω'.NoHardShrBorrow (Γ.killSet Alpha) := by
  have hlocalTransform : ∀ {Α : BC.LftSet},
      old.WellFormed D Δ (Γ.killSet Alpha) Α true →
      Value.EndTransform D Δ (Γ.killSet Alpha) Α Ω.loanSet old new :=
    fun hwf =>
      (hsub hwf).toEndTransform hinv.wellFormed.declsWf hwf hback hkeep
  have hnewVal : new.AllValidLifetimes Γ :=
    (hstep.allValid hinv.allValid).read hwrite.read_written
  have hlocalPres :=
    hwrite.endWrite_preserves_transport hinv.wellFormed.declsWf
      hinv.wellFormed.bindingsWf
      hinv.endable
      hinv.anonDroppable
      hread (fun {mode} hm => by
        have hmt : mode = true := hm rfl
        subst hmt
        exact hnewWf) hnewForget hnewEndable
        (fun _ => Value.EndableOrNoHardDeep.of_childAt_eq hchild hnewHead hnewEndable hback)
        hnewFrozen hback
      hinv.allValid hnewVal
  have htargetRootWf : ∀ {root target : Value},
      Ω.lookup π.pos = some root →
      Write root π.projs new target →
      target.WellFormed D Δ (Γ.killSet Alpha) ∅ true := by
    intro root target hlook hwriteValue
    obtain ⟨⟨binder, root₀⟩, hget, hvalue⟩ :=
      Option.map_eq_some_iff.mp hlook
    simp only at hvalue
    subst root₀
    have hrootWf :=
      hinv.wellFormed.bindingsWf (binder, root)
        (List.mem_of_getElem? hget)
    exact (Value.endWrite_preserves_transport (hidden := true)
      hinv.wellFormed.declsWf
      hrootWf (fun hhidden => by simp at hhidden)
      (by
        cases hread with
        | base hlook' hreadValue =>
            have hrootEq :=
              Option.some.inj (hlook.symm.trans hlook')
            subst root
            exact hreadValue)
      hwriteValue (fun {mode} hm => by
        have hmt : mode = true := hm rfl
        subst hmt
        exact hnewWf) hnewForget hnewEndable hnewFrozen hback
      (hinv.allValid (binder, root) (List.mem_of_getElem? hget)) hnewVal).wellFormed
  obtain ⟨hwf', hnosb'⟩ :=
    hwrite.endWrite_rootPreserves
      hinv.wellFormed hnosb hread
      hlocalTransform htargetRootWf
      (hstep.toDirect (D := D) (Δ := Δ)).symbolicOrigin
      (hstep.toDirect (D := D) (Δ := Δ)).conditionalOrigin
  obtain ⟨Ω_r, hto, hend⟩ :=
    hinv.bcEnd
  rw [← hto] at hend
  have hend' := hstep.endTarget hend
  have hvalid' := hstep.allValid hinv.allValid
  exact ⟨⟨hinv.group, hlocalPres.endable,
    hvalid', hstep.outerFramesFrozen hinv.outerFrozen,
    ⟨Ω'.toBC, rfl, hend'⟩,
    hwf', hlocalPres.anonDroppable,
    Env.CyclicPairsSameFrame.envWrite hinv.cyclicPairsSameFrame
      hinv.wellFormed hwf' hwrite,
    hstep.cyclicResPairsUnderVar hinv.cyclicResPairsUnderVar hinv.wellFormed hwf',
    (SimpleReorgEnd.toReorgEnd (D := D) (Δ := Δ) (.tail .refl hstep)).borrowDepAcyclic
      hinv.borrowDepAcyclic⟩,
    hnosb'⟩

theorem Env.ReorgInvariant.preserve_simple {Δ : TyVarCtx}
    {Γ : LLBCA.LftCtx} {Alpha : Finset Lifetime}
    {Ω Ω' : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω)
    (hnosb : Ω.NoHardShrBorrow (Γ.killSet Alpha))
    (hstep : DirectSimpleEnd
      (Γ.killSet Alpha) Ω Ω') :
    Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω' ∧
      Ω'.NoHardShrBorrow (Γ.killSet Alpha) := by
  cases hstep with
  | activatedResLoan hread hmem hwrite =>
      rename_i π α p c β f current
      obtain ⟨Α₀, hw₀⟩ := hinv.wellFormed.wellFormed_read hread
      have ha := hw₀.1
      have hsub : ∀ {Α : BC.LftSet},
          (Value.activatedResLoan α p c β f current).WellFormed D Δ (Γ.killSet Alpha) Α true →
          Subtype D Δ (Γ.killSet Alpha) Α Ω.loanSet
            (.activatedResLoan α p c β f current)
            (.activatedResLoan (endLftOpt (Γ.killSet Alpha) α) p c
              (endLftOpt (Γ.killSet Alpha) β) f current) := by
        intro Α hw
        exact .activatedResLoan rfl rfl
          (.resLoan rfl rfl (normalizeL_le α) (le_normalizeL β)
            (.refl rfl) (.refl rfl) (.refl rfl))
          (by rw [endLftOpt_coe]; exact normalize_dead.mpr hw.1) (.refl rfl)
          (SubtypeMixed.transRule hw.2.2.2 (.mutLoan rfl rfl (le_normalizeL β) (.refl rfl)))
      refine hinv.preserve_simple_write hnosb hread hwrite
        (.activatedResLoan hread hmem hwrite)
        (fun hw => hw.subtype hinv.wellFormed.declsWf (hsub hw)) ?_ ?_ (fun h => h)
          (fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl) ?_ hsub ?_
          (Value.CyclicLinks.of_childAt_eq (fun e => by
            cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl) trivial trivial)
      · intro ε Α inside hε hf
        cases hf with
        | ifThenElse hv => cases hv
        | activatedResLoan hv hm hi =>
            cases hv
            refine .activatedResLoan rfl ?_ hi
            rw [endLftOpt_coe, endLftOpt_coe]
            exact bcForgettable_normalize_reservedLoan hm
        | var hv | lit hv | tuple hv | mutBorrow hv | deadMutBorrow hv | mutLoan hv
        | cyclicMutLoan hv | cyclicMutBorrow hv | virtualMutLoan hv | fakeMutLoan hv
        | shrLoan hv | shrBorrow hv | deadShrBorrow hv | resLoan hv | resBorrow hv
        | activatedResBorrow hv | cyclicResLoan hv | cyclicResBorrow hv | box hv | adt hv | bot hv
        | fnPtr hv => cases hv
      · intro he
        simp only [Value.Endable, endLftOpt_coe] at he ⊢
        have he' := he
        rw [BC.LftVar.monadLift_eq_ofOpt, BC.LftVar.monadLift_eq_ofOpt] at he'
        obtain ⟨hc', hf', hdα⟩ := BC.Value.Endable_resLoan.mp he'
        rw [← BC.LftVar.monadLift_eq_ofOpt] at hdα
        refine .resLoan rfl hc' hf' (fun hd => ?_)
        rw [normalize_dead] at hd
        obtain ⟨hpc, -, hp, hc, -⟩ := BC.Value.WellFormedL.resLoan_iff.mp hw₀.2.1.toL
        have hlcv : (BC.Value.resLoan α p c β f).Closed := by
          have h := hw₀.toBC_closed
          simpa only [Value.toBC] using h
        obtain ⟨ht, hf⟩ := (hdα hd).mutBorrow_selfBot_currentRec hinv.wellFormed.declsWf
          (BC.Value.WellFormedL.mutBorrow_iff.mpr ⟨hpc, hp, hc⟩)
          ⟨hlcv.1, hlcv.2.1, hlcv.2.2.1⟩
        rw [BC.LftCtx.kill_eq_of_dead hd] at ht
        exact .bot rfl rfl (.mutBorrow rfl (ht.mono (BC.Ctx.Le.kill_self _ _)) hf) (.refl rfl)
      · intro hf
        exact (hmem ⟨frozenOpt_valid hf.1, frozenOpt_valid hf.2.1⟩).elim
      · simp only [Value.toBC]
        exact .resLoan rfl rfl
          (le_normalizeL α) (normalizeL_le β) (.refl rfl) (.refl rfl) (.refl rfl)
  | activatedResBorrow hread hmem hwrite =>
      rename_i π α p β f current
      have hsub : ∀ {Α : BC.LftSet},
          (Value.activatedResBorrow α p β f current).WellFormed D Δ (Γ.killSet Alpha) Α true →
          Subtype D Δ (Γ.killSet Alpha) Α Ω.loanSet
            (.activatedResBorrow α p β f current)
            (.activatedResBorrow (endLftOpt (Γ.killSet Alpha) α) p
              (endLftOpt (Γ.killSet Alpha) β) f current) := by
        intro Α hw
        exact .activatedResBorrow rfl rfl
          (.resBorrow rfl rfl (le_normalizeL α) (normalizeL_le β) (.refl rfl) (.refl rfl))
          (.refl rfl)
          (SubtypeMixed.transRule hw.2.2
            (.mutBorrow rfl rfl (normalizeL_le β) (.refl rfl) (.refl rfl)))
      refine hinv.preserve_simple_write hnosb hread hwrite
        (.activatedResBorrow hread hmem hwrite)
        (fun hw => hw.subtype hinv.wellFormed.declsWf (hsub hw)) ?_ ?_ (fun h => h)
          (fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl) ?_ hsub ?_
          (Value.CyclicLinks.of_childAt_eq (fun e => by
            cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl) trivial trivial)
      · intro ε Α inside hε hf
        cases hf with
        | ifThenElse hv => cases hv
        | activatedResBorrow hv hm hi =>
            cases hv
            refine .activatedResBorrow rfl ?_ hi
            rw [endLftOpt_coe, endLftOpt_coe]
            exact bcForgettable_normalize_reservedBorrow hm
        | var hv | lit hv | tuple hv | mutBorrow hv | deadMutBorrow hv | mutLoan hv
        | cyclicMutLoan hv | cyclicMutBorrow hv | virtualMutLoan hv | fakeMutLoan hv
        | shrLoan hv | shrBorrow hv | deadShrBorrow hv | resLoan hv | resBorrow hv | activatedResLoan hv
        | cyclicResLoan hv | cyclicResBorrow hv | box hv | adt hv | bot hv | fnPtr hv => cases hv
      · intro he
        simp only [Value.Endable, endLftOpt_coe] at he ⊢
        rw [BC.LftVar.monadLift_eq_ofOpt, BC.LftVar.monadLift_eq_ofOpt] at he ⊢
        obtain ⟨hp', hdβ⟩ := BC.Value.Endable_resBorrow.mp he
        exact BC.Value.Endable_resBorrow.mpr ⟨hp', fun hd => hdβ (normalize_dead.mp hd)⟩
      · intro hf
        exact (hmem ⟨frozenOpt_valid hf.1, frozenOpt_valid hf.2.1⟩).elim
      · simp only [Value.toBC]
        exact .resBorrow rfl rfl (normalizeL_le α) (le_normalizeL β) (.refl rfl) (.refl rfl)
  | resLoanKeep hread hmem hlive hwrite =>
      rename_i π res vis ℓ α₀ α p current β₀ β f ts
      have hd := dead_of_invalid hmem
      have hsub : ∀ {Α : BC.LftSet},
          (Value.resLoan res ℓ α₀ α p current vis β₀ β f ts).WellFormed
            D Δ (Γ.killSet Alpha) Α true →
          Subtype D Δ (Γ.killSet Alpha) Α Ω.loanSet
            (.resLoan res ℓ α₀ α p current vis β₀ β f ts)
            (.resLoan res ℓ α₀ none p current vis β₀ β f ts) := by
        intro Α hw
        exact .resLoan rfl rfl (.deadLe .empty) (.refl rfl) (.refl rfl) (.refl rfl)
          List.prefix_rfl hw.2.2.2.2.2.2.1 (fun _ => .empty)
          (fun hv => (hw.2.2.2.2.2.2.2.1 hv).2.2)
          (fun hv => (hw.2.2.2.2.2.2.2.1 hv).2.1)
          hw.2.2.2.2.2.2.2.2.1
      refine hinv.preserve_simple_write hnosb hread hwrite
        (.resLoanKeep hread hmem hlive hwrite)
        (fun hw => hw.subtype hinv.wellFormed.declsWf (hsub hw)) ?_ ?_ (fun h => h)
          (fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl) ?_ hsub ?_
          (Value.CyclicLinks.of_childAt_eq (fun e => by
            cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl) trivial trivial)
      · intro ε Α inside hε hf
        cases hf with
        | ifThenElse hv => cases hv
        | resLoan hv ht hc hl =>
            cases hv
            rw [LftCtx.kill_eq_of_dead hd] at ht
            exact .resLoan rfl (by rw [LftCtx.kill_none]; exact ht) hc hl
        | var hv | lit hv | tuple hv | mutBorrow hv | deadMutBorrow hv | mutLoan hv
        | cyclicMutLoan hv | cyclicMutBorrow hv | virtualMutLoan hv | fakeMutLoan hv
        | shrLoan hv | shrBorrow hv | deadShrBorrow hv | resBorrow hv | activatedResLoan hv
        | activatedResBorrow hv | cyclicResLoan hv | cyclicResBorrow hv | box hv | adt hv | bot hv
        | fnPtr hv => cases hv
      · intro he
        have hw := Env.wellFormed_read_at hinv.wellFormed.bindingsWf hread
        cases res with
        | false =>
            simp only [Value.Endable] at he ⊢
            exact ⟨he.1, fun hv => Bool.noConfusion hv⟩
        | true =>
            obtain ⟨ht, hf⟩ := he.resLoan_dead hinv.wellFormed.declsWf hw hd
            simp only [Value.Endable] at he ⊢
            exact ⟨he.1, fun hv => ⟨(he.2 hv).1, fun _ => ht.reservedEndableGate hf⟩⟩
      · intro hf
        exact (frozenOpt_not_dead hf.2.1 hd).elim
      · cases res with
        | false =>
            cases vis with
            | false => exact .refl (by simp only [Value.toBC])
            | true => exact .refl (by simp only [Value.toBC])
        | true =>
            simp only [Value.toBC]
            exact .resLoan rfl rfl
              (.deadLe hd) (.refl rfl) (.refl rfl) (.refl rfl) (.refl rfl)
  | resBorrowKeep hread hmem hlive hwrite =>
      rename_i π res_b ℓ α₀ α p ts β₀ β f₀ f
      have hd := dead_of_invalid hmem
      have hsub : ∀ {Α : BC.LftSet},
          (Value.resBorrow res_b ℓ α₀ α p ts β₀ β f₀ f).WellFormed D Δ (Γ.killSet Alpha) Α true →
          Subtype D Δ (Γ.killSet Alpha) Α Ω.loanSet
            (.resBorrow res_b ℓ α₀ α p ts β₀ β f₀ f) (.resBorrow res_b ℓ α₀ α p ts β₀ none f₀ f) := by
        intro Α hw
        exact .resBorrow rfl rfl (.refl rfl) (.deadLe .empty) List.prefix_rfl
          hw.2.2.2.2.1 (.refl rfl) hw.2.2.2.1
      refine hinv.preserve_simple_write hnosb hread hwrite
        (.resBorrowKeep hread hmem hlive hwrite)
        (fun hw => hw.subtype hinv.wellFormed.declsWf (hsub hw)) ?_ ?_ (fun h => h)
          (fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl) ?_ hsub ?_
          (Value.CyclicLinks.of_childAt_eq (fun e => by
            cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl) trivial trivial)
      · intro ε Α inside hε hf
        cases hf with
        | ifThenElse hv => cases hv
        | resBorrow hv hb =>
            cases hv
            apply ForgettablePol.resBorrow rfl
            simpa only [BC.LftCtx.endLft, if_pos hd, BC.LftVar.monadLift_eq_ofOpt,
              BC.LftVar.ofOpt_none] using bcForgettable_normalize_borrow hb
        | var hv | lit hv | tuple hv | mutBorrow hv | deadMutBorrow hv | mutLoan hv
        | cyclicMutLoan hv | cyclicMutBorrow hv | virtualMutLoan hv | fakeMutLoan hv
        | shrLoan hv | shrBorrow hv | deadShrBorrow hv | resLoan hv | activatedResLoan hv
        | activatedResBorrow hv | cyclicResLoan hv | cyclicResBorrow hv | box hv | adt hv | bot hv
        | fnPtr hv => cases hv
      · intro he
        simp only [Value.Endable] at he ⊢
        exact ⟨he.1, fun _ => he.2 hd⟩
      · intro hf
        exact (frozenOpt_not_dead hf.2.2.2.1 hd).elim
      · cases res_b with
        | false =>
            simp only [Value.toBC]
            exact .mutBorrow rfl rfl (.deadLe hd) (.refl rfl) (.refl rfl)
        | true =>
            simp only [Value.toBC]
            exact .resBorrow (α := some α) (α' := some α) rfl rfl
              (.refl rfl) (.deadLe hd) (.refl rfl) (.refl rfl)
  | cyclicResBorrowKeep hread hmem hlive hwrite =>
      rename_i π ℓ Α_c β₀ β f₀ f p ts
      have hd := dead_of_invalid hmem
      have hsub : ∀ {Α : BC.LftSet},
          (Value.cyclicResBorrow ℓ Α_c β₀ β f₀ f p ts).WellFormed D Δ (Γ.killSet Alpha) Α true →
          Subtype D Δ (Γ.killSet Alpha) Α Ω.loanSet
            (.cyclicResBorrow ℓ Α_c β₀ β f₀ f p ts) (.cyclicResBorrow ℓ Α_c β₀ none f₀ f p ts) := by
        intro Α hw
        exact .cyclicResBorrow rfl rfl (.deadLe .empty) List.prefix_rfl
          (.refl rfl) hw.2.2.2.2.1
      refine hinv.preserve_simple_write hnosb hread hwrite
        (.cyclicResBorrowKeep hread hmem hlive hwrite)
        (fun hw => hw.subtype hinv.wellFormed.declsWf (hsub hw)) ?_ ?_ (fun h => h)
          (fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl) ?_ hsub ?_
          (Value.CyclicLinks.of_childAt_eq (fun e => by
            cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl) trivial trivial)
      · intro ε Α inside hε hf
        cases hf with
        | ifThenElse hv => cases hv
        | cyclicResBorrow hv hb =>
            cases hv
            apply ForgettablePol.cyclicResBorrow rfl
            simpa only [BC.LftCtx.endLft, if_pos hd, BC.LftVar.monadLift_eq_ofOpt,
              BC.LftVar.ofOpt_none] using bcForgettable_normalize_borrow hb
        | var hv | lit hv | tuple hv | mutBorrow hv | deadMutBorrow hv | mutLoan hv
        | cyclicMutLoan hv | cyclicMutBorrow hv | virtualMutLoan hv | fakeMutLoan hv
        | shrLoan hv | shrBorrow hv | deadShrBorrow hv | resLoan hv | resBorrow hv | activatedResLoan hv
        | activatedResBorrow hv | cyclicResLoan hv | box hv | adt hv | bot hv | fnPtr hv => cases hv
      · intro he
        simp only [Value.Endable, BC.LftVar.monadLift_eq_ofOpt] at he ⊢
        obtain ⟨hdβ, hc⟩ := BC.Value.Endable_mutBorrow.mp he
        exact BC.Value.Endable_mutBorrow.mpr ⟨fun _ => hdβ hd, hc⟩
      · intro hf
        exact (frozenOpt_not_dead hf.2.1 hd).elim
      · simp only [Value.toBC]
        exact .mutBorrow rfl rfl
          (.deadLe hd) (.refl rfl) (.refl rfl)
  | deadMutBorrow hread hmem hwrite =>
      rename_i π α τ_p_0 τ_p τ_c_0 τ_c
      have hdead : BC.LftDead (Γ.killSet Alpha) α := by
        cases α with
        | none => exact .empty
        | some a => exact .mem hmem
      have hnewWf : ∀ {Α : BC.LftSet},
          (Value.deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c).WellFormed
              D Δ (Γ.killSet Alpha) Α true →
            (Value.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c).WellFormed
              D Δ (Γ.killSet Alpha) Α true := by
        intro Α holdWf
        exact ⟨holdWf.1, .empty, holdWf.2.2⟩
      have hnewForget : ∀ {ε : Polarity} {Α : BC.LftSet} {inside : Bool},
          (ε = .circ ∨ ε = .pm (Γ.killSet Alpha)) →
          ForgettablePol D Δ (Γ.killSet Alpha) ε Α inside
              (.deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c) →
            ForgettablePol D Δ (Γ.killSet Alpha) ε Α inside
              (.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c) := by
        intro ε Α inside hε hf
        obtain ⟨hsubf, hinnerf⟩ :=
          bcForgettable_mutBorrow_inv (ForgettablePol.deadMutBorrow_inv hf)
        exact .deadMutBorrow rfl
          (.mutBorrow rfl (hsubf.monoM (BC.MLe.kill_dead hdead)) hinnerf)
      have hnewEnd :
          (Value.deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c).Endable
            D Δ (Γ.killSet Alpha) →
          (Value.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c).Endable
            D Δ (Γ.killSet Alpha) := by
        /- As for `cyclicMutBorrowKeep`: dropping the (pending) lifetime to `∅`
           makes the give-back check unconditional, and it is available because
           the old lifetime was pending. -/
        intro holdEnd
        simp only [Value.Endable, BC.LftVar.monadLift_eq_ofOpt] at holdEnd ⊢
        obtain ⟨hdβ, hc⟩ := BC.Value.Endable_mutBorrow.mp holdEnd
        exact BC.Value.Endable_mutBorrow.mpr ⟨fun _ => hdβ hdead, hc⟩
      have hsub : ∀ {Α : BC.LftSet},
          (Value.deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c).WellFormed
              D Δ (Γ.killSet Alpha) Α true →
            Subtype D Δ (Γ.killSet Alpha) Α Ω.loanSet
              (.deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c)
              (.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c) :=
        fun _ => .deadMutBorrow rfl rfl (.deadLe .empty)
          (.refl rfl) (.refl rfl)
      have hnewFrozen :
          (Value.deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c).Frozen
              (Γ.killSet Alpha) →
            (Value.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c).Frozen
              (Γ.killSet Alpha) := by
        intro hfrozen
        simp only [Value.Frozen] at hfrozen
        exact (frozenOpt_not_dead hfrozen.1 hdead).elim
      have hback :
          BC.Subtype D Δ.toBC (Γ.killSet Alpha) ∅
            (Value.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c).toBC
            (Value.deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c).toBC := by
        simpa only [Value.toBC] using
          BC.Subtype.mutBorrow rfl rfl (.deadLe hdead)
            (.refl rfl) (.refl rfl)
      exact hinv.preserve_simple_write hnosb hread hwrite
        (.deadMutBorrow hread hmem hwrite)
        hnewWf hnewForget hnewEnd (fun h => h)
          (fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl) hnewFrozen hsub hback
          (Value.CyclicLinks.of_childAt_eq (fun e => by
            cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl) trivial trivial)
  | deadShrBorrow hread hmem hwrite =>
      rename_i π α τ₀ τ
      have hdead : BC.LftDead (Γ.killSet Alpha) α := by
        cases α with
        | none => exact .empty
        | some a => exact .mem hmem
      have hnewWf : ∀ {Α : BC.LftSet},
          (Value.deadShrBorrow α τ₀ τ).WellFormed
              D Δ (Γ.killSet Alpha) Α true →
            (Value.deadShrBorrow none τ₀ τ).WellFormed
              D Δ (Γ.killSet Alpha) Α true := by
        intro Α holdWf
        exact ⟨.empty, holdWf.2⟩
      have hnewForget : ∀ {ε : Polarity} {Α : BC.LftSet} {inside : Bool},
          (ε = .circ ∨ ε = .pm (Γ.killSet Alpha)) →
          ForgettablePol D Δ (Γ.killSet Alpha) ε Α inside
              (.deadShrBorrow α τ₀ τ) →
            ForgettablePol D Δ (Γ.killSet Alpha) ε Α inside
              (.deadShrBorrow none τ₀ τ) :=
        fun _ _ => .deadShrBorrow rfl
      have hnewEnd :
          (Value.deadShrBorrow α τ₀ τ).Endable
            D Δ (Γ.killSet Alpha) →
          (Value.deadShrBorrow none τ₀ τ).Endable
            D Δ (Γ.killSet Alpha) := by
        intro _
        simp only [Value.Endable]
      have hsub : ∀ {Α : BC.LftSet},
          (Value.deadShrBorrow α τ₀ τ).WellFormed
              D Δ (Γ.killSet Alpha) Α true →
            Subtype D Δ (Γ.killSet Alpha) Α Ω.loanSet
              (.deadShrBorrow α τ₀ τ)
              (.deadShrBorrow none τ₀ τ) :=
        fun _ => .deadShrBorrow rfl rfl (.deadLe .empty)
          (.refl rfl)
      have hnewFrozen :
          (Value.deadShrBorrow α τ₀ τ).Frozen
              (Γ.killSet Alpha) →
            (Value.deadShrBorrow none τ₀ τ).Frozen
              (Γ.killSet Alpha) := by
        intro hfrozen
        simp only [Value.Frozen] at hfrozen
        exact (frozenOpt_not_dead hfrozen.1 hdead).elim
      have hback :
          BC.Subtype D Δ.toBC (Γ.killSet Alpha) ∅
            (Value.deadShrBorrow none τ₀ τ).toBC
            (Value.deadShrBorrow α τ₀ τ).toBC := by
        simpa only [Value.toBC] using
          BC.Subtype.shrBorrow rfl rfl (.deadLe hdead) (.refl rfl)
      exact hinv.preserve_simple_write hnosb hread hwrite
        (.deadShrBorrow hread hmem hwrite)
        hnewWf hnewForget hnewEnd (fun h => h)
          (fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl) hnewFrozen hsub hback
          (Value.CyclicLinks.of_childAt_eq (fun e => by
            cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl) trivial trivial)
  | shrBorrowKeep hread hmem hdead hlive hwrite =>
      rename_i π ℓ α₀ τ₀ α τ
      have hnewWf : ∀ {Α : BC.LftSet},
          (Value.shrBorrow ℓ α₀ τ₀ α τ).WellFormed
              D Δ (Γ.killSet Alpha) Α true →
            (Value.shrBorrow ℓ α₀ τ₀ none τ).WellFormed
              D Δ (Γ.killSet Alpha) Α true :=
        fun holdWf => ⟨.deadLe .empty, holdWf.2⟩
      have hnewForget : ∀ {ε : Polarity} {Α : BC.LftSet} {inside : Bool},
          (ε = .circ ∨ ε = .pm (Γ.killSet Alpha)) →
          ForgettablePol D Δ (Γ.killSet Alpha) ε Α inside
              (.shrBorrow ℓ α₀ τ₀ α τ) →
            ForgettablePol D Δ (Γ.killSet Alpha) ε Α inside
              (.shrBorrow ℓ α₀ τ₀ none τ) :=
        fun _ _ => .shrBorrow rfl
      have hnewEnd :
          (Value.shrBorrow ℓ α₀ τ₀ α τ).Endable
            D Δ (Γ.killSet Alpha) →
          (Value.shrBorrow ℓ α₀ τ₀ none τ).Endable
            D Δ (Γ.killSet Alpha) := by
        intro _
        simp [Value.Endable]
      have hsub : ∀ {Α : BC.LftSet},
          (Value.shrBorrow ℓ α₀ τ₀ α τ).WellFormed
              D Δ (Γ.killSet Alpha) Α true →
            Subtype D Δ (Γ.killSet Alpha) Α Ω.loanSet
              (.shrBorrow ℓ α₀ τ₀ α τ)
              (.shrBorrow ℓ α₀ τ₀ none τ) :=
        fun _ => .shrBorrow rfl rfl (.deadLe .empty) (.refl rfl)
      have hback :
          BC.Subtype D Δ.toBC (Γ.killSet Alpha) ∅
            (Value.shrBorrow ℓ α₀ τ₀ none τ).toBC
            (Value.shrBorrow ℓ α₀ τ₀ α τ).toBC := by
        simpa only [Value.toBC] using
          BC.Subtype.shrBorrow rfl rfl (.deadLe hdead) (.refl rfl)
      have hnewFrozen :
          (Value.shrBorrow ℓ α₀ τ₀ α τ).Frozen
              (Γ.killSet Alpha) →
            (Value.shrBorrow ℓ α₀ τ₀ none τ).Frozen
              (Γ.killSet Alpha) := by
        intro hfrozen
        simp only [Value.Frozen] at hfrozen
        exact (frozenOpt_not_dead
          hfrozen.2.2.1 hdead).elim
      exact hinv.preserve_simple_write hnosb hread hwrite
        (.shrBorrowKeep hread hmem hdead hlive hwrite)
        hnewWf hnewForget hnewEnd (fun h => h)
          (fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl) hnewFrozen hsub hback
          (Value.CyclicLinks.of_childAt_eq (fun e => by
            cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl) trivial trivial)
  | shrLoan hread hmem hdead hwrite =>
      rename_i π vis ℓ α inner
      /- The payload moves from `insert α Α` to `insert none Α`; the extra
         lifetime `α` is dead, which is exactly what
         `Value.WellFormed.change_alpha` asks of it. -/
      have hnewWf : ∀ {Α : BC.LftSet},
          (Value.shrLoan vis ℓ α inner).WellFormed
              D Δ (Γ.killSet Alpha) Α true →
            (Value.shrLoan vis ℓ none inner).WellFormed
              D Δ (Γ.killSet Alpha) Α true := by
        intro Α holdWf
        refine ⟨fun _ => Or.inl ⟨rfl, BC.LftDead.empty⟩, ?_⟩
        have hpayload := holdWf.2
        cases vis with
        | false => simpa using hpayload
        | true =>
            refine hpayload.change_alpha ?_
            intro β hβ
            rcases Finset.mem_insert.mp hβ with rfl | hβ
            · exact Or.inl (by simpa only [BC.LftVar.monadLift_eq_ofOpt] using hdead)
            · exact Or.inr ⟨β, Finset.mem_insert_of_mem hβ,
                BC.LftLe.refl rfl⟩
      have hnewForget : ∀ {ε : Polarity} {Α : BC.LftSet} {inside : Bool},
          (ε = .circ ∨ ε = .pm (Γ.killSet Alpha)) →
          ForgettablePol D Δ (Γ.killSet Alpha) ε Α inside
              (.shrLoan vis ℓ α inner) →
            ForgettablePol D Δ (Γ.killSet Alpha) ε Α inside
              (.shrLoan vis ℓ none inner) :=
        fun _ hf =>
          .shrLoan rfl (fun _ => Or.inr (Or.inl BC.LftDead.empty))
            (ForgettablePol.shrLoan_inv hf).2
      have hnewEnd :
          (Value.shrLoan vis ℓ α inner).Endable
            D Δ (Γ.killSet Alpha) →
          (Value.shrLoan vis ℓ none inner).Endable
            D Δ (Γ.killSet Alpha) := by
        intro holdEnd
        simpa only [Value.Endable] using holdEnd
      have hsub : ∀ {Α : BC.LftSet},
          (Value.shrLoan vis ℓ α inner).WellFormed
              D Δ (Γ.killSet Alpha) Α true →
            Subtype D Δ (Γ.killSet Alpha) Α Ω.loanSet
              (.shrLoan vis ℓ α inner) (.shrLoan vis ℓ none inner) :=
        fun _ =>
          .shrLoan rfl rfl (.deadLe hdead)
            (fun _ => Or.inl BC.LftDead.empty) (.refl rfl)
      have hback :
          BC.Subtype D Δ.toBC (Γ.killSet Alpha) ∅
            (Value.shrLoan vis ℓ none inner).toBC
            (Value.shrLoan vis ℓ α inner).toBC := by
        -- `Value.toBC` does not reduce at a shared loan until `vis` is literal.
        cases vis with
        | false =>
            simp only [Value.toBC]
            exact .refl rfl
        | true =>
            simpa only [Value.toBC, BC.LftVar.monadLift_eq_ofOpt, BC.LftVar.ofOpt_none] using
              BC.Subtype.shrLoan rfl rfl (.deadLe .empty) (.refl rfl)
      have hnewFrozen :
          (Value.shrLoan vis ℓ α inner).Frozen (Γ.killSet Alpha) →
            (Value.shrLoan vis ℓ none inner).Frozen
              (Γ.killSet Alpha) := by
        intro hfrozen
        simp only [Value.Frozen] at hfrozen ⊢
        rcases hfrozen.1 with hvis | hα
        · exact ⟨Or.inl hvis, hfrozen.2⟩
        · exact (frozenOpt_not_dead hα hdead).elim
      exact hinv.preserve_simple_write hnosb hread hwrite
        (.shrLoan hread hmem hdead hwrite)
        hnewWf hnewForget hnewEnd (fun h => h)
          (fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl) hnewFrozen hsub hback
          (Value.CyclicLinks.of_childAt_eq (fun e => by
            cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl) trivial trivial)
  | mutBorrowKeep hread hmem hdead hlive hwrite =>
      rename_i π ℓ α₀ α τ_p_0 τ_p current
      have hnewWf : ∀ {Α : BC.LftSet},
          (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p current).WellFormed
              D Δ (Γ.killSet Alpha) Α true →
            (Value.mutBorrow ℓ α₀ none τ_p_0 τ_p current).WellFormed
              D Δ (Γ.killSet Alpha) Α true :=
        fun holdWf => ⟨.deadLe .empty, holdWf.2⟩
      /- `Forgettable-MutableBorrow` states the give-back check in `Γ ∖ β`;
         killing the already-dead `α` is a no-op in the `Ctx.Le` order
         (`Ctx.Le.kill_dead`), so the check transfers to `Γ ∖ ∅ = Γ`. -/
      have hnewForget : ∀ {ε : Polarity} {Α : BC.LftSet} {inside : Bool},
          (ε = .circ ∨ ε = .pm (Γ.killSet Alpha)) →
          ForgettablePol D Δ (Γ.killSet Alpha) ε Α inside
              (.mutBorrow ℓ α₀ α τ_p_0 τ_p current) →
            ForgettablePol D Δ (Γ.killSet Alpha) ε Α inside
              (.mutBorrow ℓ α₀ none τ_p_0 τ_p current) := by
        intro ε Α inside hε hf
        obtain ⟨hsub_cf, hinner_cf⟩ :=
          ForgettablePol.mutBorrow_inv hf
        exact .mutBorrow rfl
          (hsub_cf.monoM (BC.MLe.kill_dead hdead)) hinner_cf
      have hnewEnd :
          (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p current).Endable
            D Δ (Γ.killSet Alpha) →
          (Value.mutBorrow ℓ α₀ none τ_p_0 τ_p current).Endable
            D Δ (Γ.killSet Alpha) := by
        intro holdEnd
        simp only [Value.Endable] at holdEnd ⊢
        exact ⟨fun _ => holdEnd.1 hdead, holdEnd.2⟩
      have hsub : ∀ {Α : BC.LftSet},
          (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p current).WellFormed
              D Δ (Γ.killSet Alpha) Α true →
            Subtype D Δ (Γ.killSet Alpha) Α Ω.loanSet
              (.mutBorrow ℓ α₀ α τ_p_0 τ_p current)
              (.mutBorrow ℓ α₀ none τ_p_0 τ_p current) :=
        fun _ => .mutBorrow rfl rfl (.deadLe .empty)
          (.refl rfl) (.refl rfl)
      have hback :
          BC.Subtype D Δ.toBC (Γ.killSet Alpha) ∅
            (Value.mutBorrow ℓ α₀ none τ_p_0 τ_p current).toBC
            (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p current).toBC := by
        simpa only [Value.toBC] using
          BC.Subtype.mutBorrow rfl rfl (.deadLe hdead)
            (.refl rfl) (.refl rfl)
      have hnewFrozen :
          (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p current).Frozen
              (Γ.killSet Alpha) →
            (Value.mutBorrow ℓ α₀ none τ_p_0 τ_p current).Frozen
              (Γ.killSet Alpha) := by
        intro hfrozen
        simp only [Value.Frozen] at hfrozen
        exact (frozenOpt_not_dead hfrozen.2.1 hdead).elim
      exact hinv.preserve_simple_write hnosb hread hwrite
        (.mutBorrowKeep hread hmem hdead hlive hwrite)
        hnewWf hnewForget hnewEnd (fun h => h)
          (fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl) hnewFrozen hsub hback
          (Value.CyclicLinks.of_childAt_eq (fun e => by
            cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl) trivial trivial)
  | cyclicMutBorrowKeep hread hmem hwrite =>
      rename_i π ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c current
      have hdead : BC.LftDead (Γ.killSet Alpha) β := by
        cases β with
        | none => exact .empty
        | some b => exact .mem hmem
      have hnewWf : ∀ {Α : BC.LftSet},
          (Value.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c current).WellFormed
              D Δ (Γ.killSet Alpha) Α true →
            (Value.cyclicMutBorrow ℓ Α_c none τ_p_0 τ_p τ_c_0 τ_c current).WellFormed
              D Δ (Γ.killSet Alpha) Α true :=
        fun holdWf => ⟨holdWf.1, .empty, holdWf.2.2⟩
      have hnewForget : ∀ {ε : Polarity} {Α : BC.LftSet} {inside : Bool},
          (ε = .circ ∨ ε = .pm (Γ.killSet Alpha)) →
          ForgettablePol D Δ (Γ.killSet Alpha) ε Α inside
              (.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c current) →
            ForgettablePol D Δ (Γ.killSet Alpha) ε Α inside
              (.cyclicMutBorrow ℓ Α_c none τ_p_0 τ_p τ_c_0 τ_c current) := by
        intro ε Α inside hε hf
        obtain ⟨hsub_cf, hbc_cf⟩ := ForgettablePol.cyclicMutBorrow_inv hf
        exact .cyclicMutBorrow rfl hsub_cf hbc_cf
      have hnewEnd :
          (Value.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c current).Endable
            D Δ (Γ.killSet Alpha) →
          (Value.cyclicMutBorrow ℓ Α_c none τ_p_0 τ_p τ_c_0 τ_c current).Endable
            D Δ (Γ.killSet Alpha) := by
        intro holdEnd
        simp only [Value.Endable, BC.LftVar.monadLift_eq_ofOpt] at holdEnd ⊢
        obtain ⟨hdβ, hc⟩ := BC.Value.Endable_mutBorrow.mp holdEnd
        exact BC.Value.Endable_mutBorrow.mpr ⟨fun _ => hdβ hdead, hc⟩
      have hsub : ∀ {Α : BC.LftSet},
          (Value.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c current).WellFormed
              D Δ (Γ.killSet Alpha) Α true →
            Subtype D Δ (Γ.killSet Alpha) Α Ω.loanSet
              (.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c current)
              (.cyclicMutBorrow ℓ Α_c none τ_p_0 τ_p τ_c_0 τ_c current) :=
        fun hwf => .cyclicMutBorrow rfl rfl (.deadLe .empty)
          (.refl rfl) (.refl rfl) (.refl rfl) hwf.2.2.1
      have hback :
          BC.Subtype D Δ.toBC (Γ.killSet Alpha) ∅
            (Value.cyclicMutBorrow ℓ Α_c none τ_p_0 τ_p τ_c_0 τ_c current).toBC
            (Value.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c current).toBC := by
        simpa only [Value.toBC] using
          BC.Subtype.mutBorrow rfl rfl (.deadLe hdead)
            (.refl rfl) (.refl rfl)
      have hnewFrozen :
          (Value.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c current).Frozen
              (Γ.killSet Alpha) →
            (Value.cyclicMutBorrow ℓ Α_c none τ_p_0 τ_p τ_c_0 τ_c current).Frozen
              (Γ.killSet Alpha) := by
        intro hfrozen
        simp only [Value.Frozen] at hfrozen
        exact (frozenOpt_not_dead hfrozen.1 hdead).elim
      exact hinv.preserve_simple_write hnosb hread hwrite
        (.cyclicMutBorrowKeep hread hmem hwrite)
        hnewWf hnewForget hnewEnd (fun h => h)
          (fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl) hnewFrozen hsub hback
          (Value.CyclicLinksR.cyclicMutBorrow rfl Value.CyclicLinks.refl)
  | fakeMutLoan hread hmem hdead hwrite =>
      rename_i π α inner
      have hnewWf : ∀ {Α : BC.LftSet},
          (Value.fakeMutLoan α inner).WellFormed
              D Δ (Γ.killSet Alpha) Α true →
            (Value.fakeMutLoan none inner).WellFormed
              D Δ (Γ.killSet Alpha) Α true :=
        fun holdWf => holdWf
      have hnewForget : ∀ {ε : Polarity} {Α : BC.LftSet} {inside : Bool},
          (ε = .circ ∨ ε = .pm (Γ.killSet Alpha)) →
          ForgettablePol D Δ (Γ.killSet Alpha) ε Α inside
              (.fakeMutLoan α inner) →
            ForgettablePol D Δ (Γ.killSet Alpha) ε Α inside
              (.fakeMutLoan none inner) :=
        fun _ hf =>
          .fakeMutLoan rfl (Or.inr BC.LftDead.empty)
            (ForgettablePol.fakeMutLoan_inv hf).2
      have hnewEnd :
          (Value.fakeMutLoan α inner).Endable
            D Δ (Γ.killSet Alpha) →
          (Value.fakeMutLoan none inner).Endable
            D Δ (Γ.killSet Alpha) := by
        intro holdEnd
        simpa only [Value.Endable] using holdEnd
      have hsub : ∀ {Α : BC.LftSet},
          (Value.fakeMutLoan α inner).WellFormed
              D Δ (Γ.killSet Alpha) Α true →
            Subtype D Δ (Γ.killSet Alpha) Α Ω.loanSet
              (.fakeMutLoan α inner) (.fakeMutLoan none inner) :=
        fun _ => .fakeMutLoan rfl rfl (.deadLe hdead) (.refl rfl)
      have hback :
          BC.Subtype D Δ.toBC (Γ.killSet Alpha) ∅
            (Value.fakeMutLoan none inner).toBC
            (Value.fakeMutLoan α inner).toBC := by
        simpa only [Value.toBC, BC.LftVar.monadLift_eq_ofOpt, BC.LftVar.ofOpt_none] using
          BC.Subtype.mutLoan rfl rfl (.deadLe .empty) (.refl rfl)
      have hnewFrozen :
          (Value.fakeMutLoan α inner).Frozen (Γ.killSet Alpha) →
            (Value.fakeMutLoan none inner).Frozen
              (Γ.killSet Alpha) := by
        intro hfrozen
        simp only [Value.Frozen] at hfrozen
        exact (frozenOpt_not_dead hfrozen.1 hdead).elim
      exact hinv.preserve_simple_write hnosb hread hwrite
        (.fakeMutLoan hread hmem hdead hwrite)
        hnewWf hnewForget hnewEnd (fun h => h)
          (fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl) hnewFrozen hsub hback
          (Value.CyclicLinks.of_childAt_eq (fun e => by
            cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl) trivial trivial)
  | cyclicMutLoan hread hmem hdead hwrite =>
      rename_i π vis ℓ Α_c α τ_f τs
      have hnewWf : ∀ {Α : BC.LftSet},
          (Value.cyclicMutLoan vis ℓ Α_c α τ_f τs).WellFormed
              D Δ (Γ.killSet Alpha) Α true →
            (Value.cyclicMutLoan vis ℓ Α_c none τ_f τs).WellFormed
              D Δ (Γ.killSet Alpha) Α true :=
        fun holdWf =>
          ⟨fun _ => .empty, holdWf.2.1, holdWf.2.2.1, holdWf.2.2.2⟩
      have hnewForget : ∀ {ε : Polarity} {Α : BC.LftSet} {inside : Bool},
          (ε = .circ ∨ ε = .pm (Γ.killSet Alpha)) →
          ForgettablePol D Δ (Γ.killSet Alpha) ε Α inside
              (.cyclicMutLoan vis ℓ Α_c α τ_f τs) →
            ForgettablePol D Δ (Γ.killSet Alpha) ε Α inside
              (.cyclicMutLoan vis ℓ Α_c none τ_f τs) :=
        fun _ hf =>
          .cyclicMutLoan rfl
            (.mutLoan rfl
              (bcForgettable_mutLoan_inv (Forgettable.cyclicMutLoan_inv hf))
              (Or.inr BC.LftDead.empty))
      have hnewEnd :
          (Value.cyclicMutLoan vis ℓ Α_c α τ_f τs).Endable
            D Δ (Γ.killSet Alpha) →
          (Value.cyclicMutLoan vis ℓ Α_c none τ_f τs).Endable
            D Δ (Γ.killSet Alpha) := by
        intro holdEnd
        simpa only [Value.Endable] using holdEnd
      have hsub : ∀ {Α : BC.LftSet},
          (Value.cyclicMutLoan vis ℓ Α_c α τ_f τs).WellFormed
              D Δ (Γ.killSet Alpha) Α true →
            Subtype D Δ (Γ.killSet Alpha) Α Ω.loanSet
              (.cyclicMutLoan vis ℓ Α_c α τ_f τs)
              (.cyclicMutLoan vis ℓ Α_c none τ_f τs) :=
        fun holdWf => .cyclicMutLoan rfl rfl (.deadLe hdead)
          (List.prefix_refl τs) holdWf.2.2.1 (fun _ => .empty)
      have hback :
          BC.Subtype D Δ.toBC (Γ.killSet Alpha) ∅
            (Value.cyclicMutLoan vis ℓ Α_c none τ_f τs).toBC
            (Value.cyclicMutLoan vis ℓ Α_c α τ_f τs).toBC := by
        cases vis with
        | false =>
            simp only [Value.toBC]
            exact .refl rfl
        | true =>
            simpa only [Value.toBC, BC.LftVar.monadLift_eq_ofOpt, BC.LftVar.ofOpt_none] using
              BC.Subtype.mutLoan rfl rfl (.deadLe .empty) (.refl rfl)
      have hnewFrozen :
          (Value.cyclicMutLoan vis ℓ Α_c α τ_f τs).Frozen
              (Γ.killSet Alpha) →
            (Value.cyclicMutLoan vis ℓ Α_c none τ_f τs).Frozen
              (Γ.killSet Alpha) := by
        intro hfrozen
        -- `Value.Frozen` of a cyclic mutable loan is `False`.
        simp only [Value.Frozen] at hfrozen
      exact hinv.preserve_simple_write hnosb hread hwrite
        (.cyclicMutLoan hread hmem hdead hwrite)
        hnewWf hnewForget hnewEnd
        (fun _ => by simp only [Value.HeadLive, BC.LftLiveOpt])
          (fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl) hnewFrozen hsub hback
          Value.CyclicLinksR.cyclicMutLoan

theorem SimpleReorgEnd.preserve {Δ : TyVarCtx}
    {Γ : LLBCA.LftCtx} {Alpha : Finset Lifetime}
    {Ω Ω' : Env} {Ω'_r : BC.Env}
    (hsteps : SimpleReorgEnd
      (Γ.killSet Alpha) Ω Ω')
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω)
    (hnosb : Ω.NoHardShrBorrow (Γ.killSet Alpha)) :
    Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω' ∧
      Ω'.NoHardShrBorrow (Γ.killSet Alpha) := by
  induction hsteps with
  | refl =>
      exact ⟨hinv, hnosb⟩
  | tail hprefix hlast ih =>
      obtain ⟨hinv₁, hnosb₁⟩ := ih
      exact hinv₁.preserve_simple hnosb₁ hlast

end BorrowCheck.LLBCA

end
