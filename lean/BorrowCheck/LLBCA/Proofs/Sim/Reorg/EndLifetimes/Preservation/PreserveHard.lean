module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Core.HiddenEnd
public import BorrowCheck.LLBCA.Proofs.Endable
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Preservation.PreserveSimple

@[expose] public section

namespace BorrowCheck.LLBCA

/-- TODO(selfref): Q5 (`reports/bc3-fallout.md`, checkpoints 10–11). A `ReorgEnd` step deciding
    deadness in `Ξ = kill(Γ, Α) ∪ {hidden(Ω), ∅}` keeps the endability of the environment in
    `kill(Γ, Α)` and its droppability in `kill(Γ, Α) ∪ {hidden(Ω'), ∅}`. Mechanical: the local
    facts of the step hold in `kill(Γ, Α)` as in `Ξ`, every lifetime dead in `Ξ` being dead in
    `kill(Γ, Α)`; `Env.ReorgInvariant.preserve_simple` proves it for the simple steps
    (`SimpleLocal`), while the give-back, dissolve and hard steps state their local facts in `Ξ`
    only. -/
theorem Env.ReorgInvariant.killSide_selfref {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω Ω' : Env} {Ω'_r : BC.Env}
    (_hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω)
    (_hstep : DirectReorgEnd D Δ ((Γ.killSet Alpha).extend Ω.hidden []) Ω Ω') :
    Env.EndableOrNoHard D Δ (Γ.killSet Alpha) ((Γ.killSet Alpha).extend Ω'.hidden []) Ω' ∧
      Env.AnonDroppable D Δ ((Γ.killSet Alpha).extend Ω'.hidden []) Ω' := by
  sorry

/-- One `ReorgEnd` step that rewrites a single value in place, deciding deadness in
    `Ξ = kill(Γ, Α) ∪ {hidden(Ω), ∅}`: the local facts of the replacement are given in `Ξ`,
    the BC ending of the target in `kill(Γ, Α)`. -/
theorem Env.ReorgInvariant.preserve_end_write {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω Ω' : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω)
    (hnosb : Ω.NoHardShrBorrow ((Γ.killSet Alpha).extend Ω.hidden []))
    {π : Path} {old new : Value}
    (hread : EnvRead Ω π old)
    (hwrite : EnvWrite Ω π new Ω')
    (hstep : DirectReorgEnd D Δ ((Γ.killSet Alpha).extend Ω.hidden []) Ω Ω')
    (htransform :
      old.WellFormed D Δ ((Γ.killSet Alpha).extend Ω.hidden [])
          (Ω.alphaAt ((Γ.killSet Alpha).extend Ω.hidden []) π) true →
      Value.EndTransform D Δ ((Γ.killSet Alpha).extend Ω.hidden [])
        (Ω.alphaAt ((Γ.killSet Alpha).extend Ω.hidden []) π) Ω.loanSet old new)
    /- The `ForgetSide`-guarded form of the forgettability transport (z15): the
       caller may assume that the write position's own index and the index `Α` at
       which forgettability is asked are reconciled. The unguarded form implies it. -/
    (hnewForget : ∀ {Γe : BC.LftCtx},
      EndFieldCtx (((Γ.killSet Alpha).extend Ω.hidden []).killSet ∅)
        (((Γ.killSet Alpha).extend Ω.hidden []).killSet ∅) Γe →
      ∀ {Α : BC.LftSet} {inside : Bool},
      ForgetSide ((Γ.killSet Alpha).extend Ω.hidden []) ∅
          (Ω.alphaAt ((Γ.killSet Alpha).extend Ω.hidden []) π) Α inside old →
      Forgettable D Δ Γe Α inside old →
      Forgettable D Δ Γe Α inside new)
    (hback : ∀ {Γe : BC.LftCtx},
      EndFieldCtx (((Γ.killSet Alpha).extend Ω.hidden []).killSet ∅)
        (((Γ.killSet Alpha).extend Ω.hidden []).killSet ∅) Γe →
      BC.Subtype D Δ.toBC Γe ∅ new.toBC old.toBC)
    (hnewEndable :
      old.Endable D Δ ((Γ.killSet Alpha).extend Ω.hidden []) →
      new.Endable D Δ ((Γ.killSet Alpha).extend Ω.hidden []))
    (hnewFrozen :
      old.Frozen ((Γ.killSet Alpha).extend Ω.hidden []) →
      new.Frozen ((Γ.killSet Alpha).extend Ω.hidden []))
    (hvalid' : Env.AllValidLifetimes Γ Ω')
    (hend' : BC.Env.EndLifetimes D (Γ.killSet Alpha) Ω'.toBC Ω'_r)
    (hnoVar : PathElem.var ∉ π.projs)
    (hpayloads : Call.varPayloads new = Call.varPayloads old) :
    Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω' ∧
      Ω'.NoHardShrBorrow ((Γ.killSet Alpha).extend Ω'.hidden []) := by
  have hD := hinv.wellFormed.declsWf
  obtain ⟨hhidMem, hhw'⟩ := Env.HiddenWfEnd.reorgEnd_selfref (.single hstep) hinv.hiddenWf
  have hX := Env.HiddenWfEnd.not_live_killSet hinv.hiddenWf Alpha
  have hX' : ∀ x ∈ Ω'.hidden, x ∉ (Γ.killSet Alpha).live :=
    fun x hx => hX x ((hhidMem x).1 hx)
  have hctx : (Γ.killSet Alpha).extend Ω'.hidden [] = (Γ.killSet Alpha).extend Ω.hidden [] :=
    BC.LftCtx.extend_nil_congr _ hhidMem
  have hk0 := BC.LftCtx.killSet_empty ((Γ.killSet Alpha).extend Ω.hidden [])
  have hliveΞ : ∀ x ∈ Ω.hidden, x ∈ ((Γ.killSet Alpha).extend Ω.hidden []).live :=
    fun x hx => (BC.LftCtx.extend_nil_live _ _ x).2 (Or.inr hx)
  have hwfΞ : Env.WellFormed D Δ ((Γ.killSet Alpha).extend Ω.hidden []) Ω true :=
    (Env.WellFormed.extend_hidden_iff hX).mpr hinv.wellFormed
  have hnewVal : new.AllValidLifetimes (Γ.extend Ω.hidden []) := by
    have h := hvalid'.read hwrite.read_written
    rwa [BC.LftCtx.extend_nil_congr Γ hhidMem] at h
  have hnewWf : ∀ {mode : Bool}, (true = true → mode = true) →
      old.WellFormed D Δ ((Γ.killSet Alpha).extend Ω.hidden [])
        (Ω.alphaAt ((Γ.killSet Alpha).extend Ω.hidden []) π) mode →
      new.WellFormed D Δ ((Γ.killSet Alpha).extend Ω.hidden [])
        (Ω.alphaAt ((Γ.killSet Alpha).extend Ω.hidden []) π) mode := by
    intro mode hm
    have hmt : mode = true := hm rfl
    subst hmt
    exact fun hwf => (htransform hwf).targetWf
  have htargetRootWf : ∀ {root target : Value},
      Ω.lookup π.pos = some root →
      Write root π.projs new target →
      target.WellFormed D Δ (((Γ.killSet Alpha).extend Ω.hidden []).killSet ∅) ∅ true := by
    intro root target hlook hwriteValue
    /- At the root the environment-level descent index is the value-level one. -/
    simp only [Env.alphaAt, hlook] at hnewWf hnewForget
    obtain ⟨⟨binder, root₀⟩, hget, hvalue⟩ :=
      Option.map_eq_some_iff.mp hlook
    simp only at hvalue
    subst root₀
    have hrootWf :=
      hinv.wellFormed.bindingsWf (binder, root) (List.mem_of_getElem? hget)
    rw [← hk0] at hrootWf
    refine (Value.endWrite_preserves_transport_side (hidden := true) hD (EndFieldCtx.self _)
      hrootWf (fun hhidden => by simp at hhidden)
      (by
        cases hread with
        | base hlook' hreadValue =>
            have hrootEq :=
              Option.some.inj (hlook.symm.trans hlook')
            subst root
            exact hreadValue)
      hwriteValue (fun {mode} hm => by rw [hk0]; exact hnewWf (fun _ => hm rfl))
      (fun {_} hΓe {_} {_} hs hf => hnewForget hΓe (by simp only [ForgetSide, hk0] at hs ⊢; exact hs) hf) ?_ ?_
      (fun {_} hΓe => hback hΓe) (hinv.allValid (binder, root) (List.mem_of_getElem? hget)) hnewVal
      (fun η h => by rw [hk0]; exact hliveΞ η (Env.mem_hidden_of_lookup hlook η h))).wellFormed
    · rw [hk0]
      exact hnewEndable
    · rw [hk0]
      exact hnewFrozen
  have hrootPres := hwrite.endWrite_rootPreserves
    (by rw [hk0]; exact hwfΞ) (by rw [hk0]; exact hnosb) hread
    (by rw [hk0]; exact htransform) htargetRootWf
    hstep.symbolicOrigin hstep.conditionalOrigin
    (by rw [hk0]; exact hliveΞ) (by rw [hk0]; exact fun x hx => hliveΞ x ((hhidMem x).1 hx))
  rw [hk0] at hrootPres
  obtain ⟨hwf'Ξ, hnosb'⟩ := hrootPres
  have hwf' : Env.WellFormed D Δ (Γ.killSet Alpha) Ω' true := by
    rw [← hctx] at hwf'Ξ
    exact (Env.WellFormed.extend_hidden_iff hX').mp hwf'Ξ
  have hpinLinks' : Env.PinnedLinks D Δ (Γ.killSet Alpha) Ω' := by
    have h := hwrite.endWrite_pinnedLinksAt
      (by rw [hk0]; exact hwfΞ) hread (by rw [hk0]; exact htransform) htargetRootWf
      (by rw [hk0]; exact hliveΞ) hwf'.borrowUnique (by rw [hk0]; exact hinv.pinnedLinks.at)
    rw [hk0] at h
    exact h.toPinnedLinks_of_hidden hhidMem
  obtain ⟨hendable', hdrop'⟩ := hinv.killSide_selfref hstep
  rw [hctx]
  exact ⟨⟨hinv.group, hendable',
    hvalid', ⟨Ω'.toBC, rfl, hend'⟩,
    hwf', hdrop',
    Env.CyclicResPairsUnderVar.envWrite_no_var hinv.cyclicResPairsUnderVar hinv.wellFormed hwf'
      hread hwrite hnoVar hpayloads,
    hstep.borrowDepAcyclic hinv.borrowDepAcyclic,
    hhw', hpinLinks'⟩,
    hnosb'⟩

end BorrowCheck.LLBCA

end
