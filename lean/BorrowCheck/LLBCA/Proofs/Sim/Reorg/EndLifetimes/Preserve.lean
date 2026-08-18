import BorrowCheck.LLBCA.Proofs.Sim.Acyclic
import BorrowCheck.LLBCA.Proofs.Sim.MoveReloc
import BorrowCheck.LLBCA.Proofs.Sim.Reorg.Subtype
import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.SequenceLinks
import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Endable
import BorrowCheck.LLBCA.Proofs.Typing.ForgettableToBC
import BorrowCheck.LLBCA.Proofs.Typing.SharedViewPreservation
import BorrowCheck.LLBCA.Proofs.Typing.SubtypeTrans

namespace BorrowCheck.LLBCA

structure Value.EndWritePreserves
    (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Alpha : Finset Lifetime)
    (hidden : Bool) (source target : Value) : Prop where
  wellFormed : target.WellFormed D Δ (Γ.killSet Alpha)
  endable : hidden = false → target.Endable D Δ Γ Alpha
  subtype : BC.Subtype D Δ.toBC (Γ.killSet Alpha) target.toBC source.toBC

private theorem Values.Endable.get {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {vs : List Value} (h : Values.Endable D Δ Γ Alpha vs)
    (i : Nat) (hi : i < vs.length) :
    vs[i].Endable D Δ Γ Alpha := by
  simp only [Values.Endable] at h
  exact h vs[i] (List.getElem_mem hi)

private theorem Values.Endable.set {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {vs : List Value} {i : Nat} {v : Value}
    (h : Values.Endable D Δ Γ Alpha vs)
    (hi : i < vs.length)
    (hv : v.Endable D Δ Γ Alpha) :
    Values.Endable D Δ Γ Alpha (vs.set i v) := by
  simp only [Values.Endable] at h ⊢
  intro component hcomponent
  obtain ⟨j, hj, hget⟩ :=
    List.mem_iff_getElem.mp hcomponent
  rw [← hget]
  by_cases hji : j = i
  · subst j
    have hiSet : i < (vs.set i v).length := by simpa using hi
    rw [List.getElem_set hiSet]
    simpa using hv
  · have hjSource : j < vs.length := by simpa using hj
    have hsource :=
      h vs[j] (List.getElem_mem hjSource)
    simpa [List.getElem_set_ne (fun heq => hji heq.symm)] using
      hsource

private theorem Values.Frozen.set
    {Γ : BC.LftCtx} {vs : List Value} {i : Nat} {v : Value}
    (h : Values.Frozen Γ vs) (hi : i < vs.length)
    (hv : v.Frozen Γ) :
    Values.Frozen Γ (vs.set i v) := by
  induction vs generalizing i with
  | nil => simp at hi
  | cons head tail ih =>
      cases i with
      | zero => exact ⟨hv, h.2⟩
      | succ i =>
          exact ⟨h.1, ih h.2 (by simpa using hi)⟩

private theorem Values.Frozen.get
    {Γ : BC.LftCtx} {vs : List Value}
    (h : Values.Frozen Γ vs) (i : Nat) (hi : i < vs.length) :
    vs[i].Frozen Γ := by
  induction vs generalizing i with
  | nil => simp at hi
  | cons v vs ih =>
      cases i with
      | zero => exact h.1
      | succ i => exact ih h.2 i (by simpa using hi)

private theorem Value.Frozen.write
    {Γ : BC.LftCtx} {source old new target : Value}
    {P : BC.PathElems}
    (hsource : source.Frozen Γ)
    (hread : Read source P old)
    (hwrite : Write source P new target)
    (hnew : old.Frozen Γ → new.Frozen Γ) :
    target.Frozen Γ := by
  induction hwrite generalizing old with
  | base hP htarget =>
      subst htarget
      have hold := Read.det hread (.base hP rfl)
      subst old
      exact hnew hsource
  | var hsourceEq hP htarget hinner ih =>
      subst hsourceEq
      subst hP
      subst htarget
      obtain ⟨child, hchild, hreadInner⟩ :=
        Read.cons_iff.mp hread
      simp only [Value.childAt, Option.some.injEq] at hchild
      subst child
      exact ih hsource hreadInner hnew
  | derefBox hsourceEq hP htarget hinner ih =>
      subst hsourceEq
      subst hP
      subst htarget
      obtain ⟨child, hchild, hreadInner⟩ :=
        Read.cons_iff.mp hread
      simp only [Value.childAt, Option.some.injEq] at hchild
      subst child
      exact ih hsource hreadInner hnew
  | derefMutBorrow hsourceEq hP htarget hinner ih =>
      subst hsourceEq
      subst hP
      subst htarget
      obtain ⟨child, hchild, hreadInner⟩ :=
        Read.cons_iff.mp hread
      simp only [Value.childAt, Option.some.injEq] at hchild
      subst child
      exact ⟨hsource.1, hsource.2.1, hsource.2.2.1,
        ih hsource.2.2.2 hreadInner hnew⟩
  | deadMutBorrow hsourceEq hP htarget hinner ih =>
      subst hsourceEq
      subst hP
      subst htarget
      obtain ⟨child, hchild, hreadInner⟩ :=
        Read.cons_iff.mp hread
      simp only [Value.childAt, Option.some.injEq] at hchild
      subst child
      exact ⟨hsource.1, hsource.2.1, hsource.2.2.1,
        ih hsource.2.2.2 hreadInner hnew⟩
  | deadShrBorrow hsourceEq hP htarget hinner ih =>
      subst hsourceEq
      subst hP
      subst htarget
      obtain ⟨child, hchild, hreadInner⟩ :=
        Read.cons_iff.mp hread
      simp only [Value.childAt, Option.some.injEq] at hchild
      subst child
      exact ⟨hsource.1, hsource.2.1,
        ih hsource.2.2 hreadInner hnew⟩
  | virtualMutLoan hsourceEq hP htarget hinner ih =>
      subst hsourceEq
      subst hP
      subst htarget
      obtain ⟨child, hchild, hreadInner⟩ :=
        Read.cons_iff.mp hread
      simp only [Value.childAt, Option.some.injEq] at hchild
      subst child
      exact ⟨hsource.1, hsource.2.1,
        ih hsource.2.2.1 hreadInner hnew,
        hsource.2.2.2.1, hsource.2.2.2.2⟩
  | fakeMutLoan hsourceEq hP htarget hinner ih
  | shrLoan hsourceEq hP htarget hinner ih =>
      subst hsourceEq
      subst hP
      subst htarget
      obtain ⟨child, hchild, hreadInner⟩ :=
        Read.cons_iff.mp hread
      simp only [Value.childAt, Option.some.injEq] at hchild
      subst child
      exact ⟨hsource.1, ih hsource.2 hreadInner hnew⟩
  | bot hsourceEq hP htarget hinner ih =>
      subst hsourceEq
      subst hP
      subst htarget
      obtain ⟨child, hchild, hreadInner⟩ :=
        Read.cons_iff.mp hread
      simp only [Value.childAt, Option.some.injEq] at hchild
      subst child
      exact ih hsource hreadInner hnew
  | @fieldTuple _ _ _ _ _ vs index _ _
      hsourceEq hlookup hP htarget hinner ih =>
      subst hsourceEq
      subst hP
      subst htarget
      obtain ⟨child, hchild, hreadInner⟩ :=
        Read.cons_iff.mp hread
      simp only [Value.childAt] at hchild
      rw [hlookup] at hchild
      injection hchild
      subst child
      obtain ⟨hi, hget⟩ := List.getElem?_eq_some_iff.mp hlookup
      exact Values.Frozen.set hsource hi
        (ih (by
          have hcomponent := Values.Frozen.get hsource index hi
          rw [hget] at hcomponent
          exact hcomponent) hreadInner hnew)

  | @fieldAdt _ _ _ _ _ _ _ _ _ _ _ _ vs index _ _
      hsourceEq hlookup hP htarget hinner ih =>
      subst hsourceEq
      subst hP
      subst htarget
      obtain ⟨child, hchild, hreadInner⟩ :=
        Read.cons_iff.mp hread
      simp only [Value.childAt] at hchild
      rw [hlookup] at hchild
      injection hchild
      subst child
      obtain ⟨hi, hget⟩ := List.getElem?_eq_some_iff.mp hlookup
      simp only [Value.Frozen] at hsource ⊢
      obtain ⟨hα, hτ, hβ, hτ', hvs⟩ := hsource
      refine ⟨hα, hτ, hβ, hτ', Values.Frozen.set hvs hi ?_⟩
      refine ih ?_ hreadInner hnew
      have hcomponent := Values.Frozen.get hvs index hi
      rw [hget] at hcomponent
      exact hcomponent

theorem Value.endWrite_preserves {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {hidden : Bool} {source target old new : Value}
    {P : BC.PathElems}
    (hD : D.WellFormed)
    (hsourceWf : source.WellFormed D Δ (Γ.killSet Alpha))
    (hsourceEndable :
      hidden = false → source.Endable D Δ Γ Alpha)
    (hread : Read source P old)
    (hwrite : Write source P new target)
    (hnewWf : new.WellFormed D Δ (Γ.killSet Alpha))
    (hnewEndable :
      old.Endable D Δ Γ Alpha →
      new.Endable D Δ Γ Alpha)
    (hnewFrozen :
      old.Frozen (Γ.killSet Alpha) →
      new.Frozen (Γ.killSet Alpha))
    (hnewSubtype :
      BC.Subtype D Δ.toBC (Γ.killSet Alpha) new.toBC old.toBC) :
    Value.EndWritePreserves D Δ Γ Alpha hidden source target := by
  revert hsourceWf hsourceEndable hread hnewWf
    hnewEndable hnewFrozen hnewSubtype
  induction hwrite generalizing old hidden with
  | @base value replacement out projs hP htarget =>
      intro hsourceWf hsourceEndable hread hnewWf
        hnewEndable hnewFrozen hnewSubtype
      subst_vars
      have hold : old = value :=
        Read.det hread (.base rfl rfl)
      subst old
      exact ⟨hnewWf,
        fun hvisible => hnewEndable (hsourceEndable hvisible),
        hnewSubtype⟩
  | @var source new target inner out name P Q
      hsource hP htarget hinner ih =>
      intro hsourceWf hsourceEndable hread hnewWf
        hnewEndable hnewFrozen hnewSubtype
      subst source
      subst P
      subst target
      obtain ⟨child, hchild, hreadInner⟩ :=
        Read.cons_iff.mp hread
      simp only [Value.childAt, Option.some.injEq] at hchild
      subst child
      obtain ⟨τ, hlookup, hwfInner, htype, hfrozen, hwfτ⟩ :=
        hsourceWf
      simp only [Value.Endable] at hsourceEndable
      have hpres := ih hwfInner hsourceEndable
        hreadInner hnewWf hnewEndable hnewFrozen hnewSubtype
      obtain ⟨τInner, htoInner, hsubInner⟩ := htype
      have hsubInner' :
          BC.Subtype D Δ.toBC (Γ.killSet Alpha) inner.toBC τ := by
        simpa [htoInner.toBC_eq] using hsubInner
      have houtType :
          HasType D Δ (Γ.killSet Alpha) out τ :=
        ⟨out.toBC,
          ToBC.total (v := out)
            (Value.WellFormed.consIndexed _ hpres.wellFormed),
          BC.Subtype.trans hD hpres.wellFormed.toBC
            hpres.subtype hsubInner'⟩
      have houtFrozen :
          out.Frozen (Γ.killSet Alpha) :=
        Value.Frozen.write hfrozen hreadInner hinner hnewFrozen
      have houtForget : ∀ inside : Bool, TyVarForget Δ name inside →
          Forgettable D Δ (Γ.killSet Alpha) inside out := by
        intro inside hinside
        exact Forgettable.of_toBC hD hpres.wellFormed
          (ToBC.total (v := out)
            (Value.WellFormed.consIndexed _ hpres.wellFormed))
          (BC.Subtype.forgettable_left hD hpres.wellFormed.toBC hpres.subtype
            ((hwfτ.2 inside hinside).toBC))
      exact ⟨⟨τ, hlookup, hpres.wellFormed, houtType, houtFrozen, hwfτ.1,
          houtForget⟩,
        by simpa only [Value.Endable] using hpres.endable,
        .refl (by simp only [Value.toBC])⟩
  | @derefBox source new target inner out P Q
      hsource hP htarget hinner ih =>
      intro hsourceWf hsourceEndable hread hnewWf
        hnewEndable hnewFrozen hnewSubtype
      subst source
      subst P
      subst target
      obtain ⟨child, hchild, hreadInner⟩ :=
        Read.cons_iff.mp hread
      simp only [Value.childAt, Option.some.injEq] at hchild
      subst child
      simp only [Value.Endable] at hsourceEndable
      have hpres := ih hsourceWf hsourceEndable
        hreadInner hnewWf hnewEndable hnewFrozen hnewSubtype
      exact ⟨hpres.wellFormed,
        by simpa only [Value.Endable] using hpres.endable, by
        simpa only [Value.toBC] using
          BC.Subtype.box rfl rfl hpres.subtype⟩
  | @derefMutBorrow source new target ℓ α₀ α τ_p
      current out P Q hsource hP htarget hinner ih =>
      intro hsourceWf hsourceEndable hread hnewWf
        hnewEndable hnewFrozen hnewSubtype
      subst source
      subst P
      subst target
      obtain ⟨child, hchild, hreadInner⟩ :=
        Read.cons_iff.mp hread
      simp only [Value.childAt, Option.some.injEq] at hchild
      subst child
      have hpres := ih (hidden := true) hsourceWf.2.2.1
        (fun hhidden => by simp at hhidden)
        hreadInner hnewWf hnewEndable hnewFrozen hnewSubtype
      have hsub :
          BC.Subtype D Δ.toBC (Γ.killSet Alpha)
            (.mutBorrow α τ_p out.toBC)
            (.mutBorrow α τ_p current.toBC) :=
        .mutBorrow rfl rfl (.refl rfl) (.refl rfl)
          hpres.subtype
      obtain ⟨τ_c, hto_c, hcompat⟩ := hsourceWf.2.1
      have hshape :
          out.toBC.shape = τ_p.shape :=
        (hpres.subtype.toCompat hD hpres.wellFormed.toBC).toShape.trans
          ((congrArg BC.Value.shape hto_c.toBC_eq).trans
            hcompat.toShape)
      have houtCompat : CompatType D out τ_p :=
        ⟨out.toBC, ToBC.total (v := out) (by
        have h' := Value.WellFormed.consIndexed _ hpres.wellFormed; exact h'),
          BC.Compat.ofShape hpres.wellFormed.toBC hsourceWf.2.2.2 hshape⟩
      have houtEndable :
          hidden = false →
            (Value.mutBorrow ℓ α₀ α τ_p out).Endable
              D Δ Γ Alpha := by
        cases hidden with
        | true =>
            intro hhidden
            simp at hhidden
        | false =>
            intro _
            by_cases hpending :
                α = none ∨ BC.LftMem α Alpha
            · have hsourceTyped :
                  HasType D Δ (Γ.killSet Alpha) current τ_p := by
                simpa [Value.Endable, hpending] using
                  hsourceEndable rfl
              obtain ⟨τ_c, hto_c, hcurrent⟩ := hsourceTyped
              have hback :
                  BC.Subtype D Δ.toBC (Γ.killSet Alpha)
                    out.toBC τ_c := by
                simpa [hto_c.toBC_eq] using hpres.subtype
              have houtTyped :
                  HasType D Δ (Γ.killSet Alpha) out τ_p :=
                ⟨out.toBC, ToBC.total (v := out) (by
        have h' := Value.WellFormed.consIndexed _ hpres.wellFormed; exact h'),
                  BC.Subtype.trans hD hpres.wellFormed.toBC
                    hback hcurrent⟩
              simpa [Value.Endable, hpending] using houtTyped
            · have hcurrentEndable :
                  current.Endable D Δ Γ Alpha := by
                simpa [Value.Endable, hpending] using
                  hsourceEndable rfl
              have hpresEndable := ih (hidden := false) hsourceWf.2.2.1
                (fun _ => hcurrentEndable) hreadInner hnewWf
                hnewEndable hnewFrozen hnewSubtype
              simpa [Value.Endable, hpending] using
                hpresEndable.endable rfl
      exact
        ⟨⟨hsourceWf.1, houtCompat, hpres.wellFormed, hsourceWf.2.2.2⟩,
          houtEndable, by simpa only [Value.toBC] using hsub⟩
  | @deadMutBorrow source new target inner out α τ_p τ_c
      P Q hsource hP htarget hinner ih =>
      intro hsourceWf hsourceEndable hread hnewWf
        hnewEndable hnewFrozen hnewSubtype
      subst source
      subst P
      subst target
      obtain ⟨child, hchild, hreadInner⟩ :=
        Read.cons_iff.mp hread
      simp only [Value.childAt, Option.some.injEq] at hchild
      subst child
      simp only [Value.Endable] at hsourceEndable
      have hpres := ih (hidden := true) hsourceWf.2.2.2.2.1
        (fun hhidden => by simp at hhidden)
        hreadInner hnewWf hnewEndable hnewFrozen hnewSubtype
      obtain ⟨τ_v, hto_v, hcompat⟩ := hsourceWf.2.2.1
      have hshape :
          out.toBC.shape =
            (BC.Value.mutBorrow α τ_p τ_c).shape :=
        (hpres.subtype.toCompat hD hpres.wellFormed.toBC).toShape.trans
          ((congrArg BC.Value.shape hto_v.toBC_eq).trans
            hcompat.toShape)
      have houtCompat :
          CompatType D out (.mutBorrow α τ_p τ_c) :=
        ⟨out.toBC, ToBC.total (v := out) (by
        have h' := Value.WellFormed.consIndexed _ hpres.wellFormed; exact h'),
          BC.Compat.ofShape hpres.wellFormed.toBC
            (BC.Value.WellFormed.mutBorrow_iff.mpr
              ⟨hsourceWf.1, hsourceWf.2.2.2.2.2.1,
                hsourceWf.2.2.2.2.2.2⟩)
            hshape⟩
      have houtForget : Forgettable D Δ
          (Γ.killSet Alpha) false out :=
        transportForgettableBackward hD hpres.wellFormed
          (ToBC.total (v := out) (by
        have h' := Value.WellFormed.consIndexed _ hpres.wellFormed; exact h'))
          (hpres.subtype.forgettable_left hD hpres.wellFormed.toBC
            hsourceWf.2.2.2.1.toBC)
      exact
        ⟨⟨hsourceWf.1, hsourceWf.2.1, houtCompat,
            houtForget, hpres.wellFormed,
            hsourceWf.2.2.2.2.2.1, hsourceWf.2.2.2.2.2.2⟩,
          fun _ => by simp only [Value.Endable],
          .refl (by simp [Value.toBC])⟩
  | @deadShrBorrow source new target inner out α τ
      P Q hsource hP htarget hinner ih =>
      intro hsourceWf hsourceEndable hread hnewWf
        hnewEndable hnewFrozen hnewSubtype
      subst source
      subst P
      subst target
      obtain ⟨child, hchild, hreadInner⟩ :=
        Read.cons_iff.mp hread
      simp only [Value.childAt, Option.some.injEq] at hchild
      subst child
      simp only [Value.Endable] at hsourceEndable
      have hpres := ih (hidden := true) hsourceWf.2.2.2.1
        (fun hhidden => by simp at hhidden)
        hreadInner hnewWf hnewEndable hnewFrozen hnewSubtype
      obtain ⟨τ_v, hto_v, hcompat⟩ := hsourceWf.2.1
      have hshape :
          out.toBC.shape =
            (BC.Value.shrBorrow α τ).shape :=
        (hpres.subtype.toCompat hD hpres.wellFormed.toBC).toShape.trans
          ((congrArg BC.Value.shape hto_v.toBC_eq).trans
            hcompat.toShape)
      have houtCompat : CompatType D out (.shrBorrow α τ) :=
        ⟨out.toBC, ToBC.total (v := out) (by
        have h' := Value.WellFormed.consIndexed _ hpres.wellFormed; exact h'),
          BC.Compat.ofShape hpres.wellFormed.toBC
            (BC.Value.WellFormed.shrBorrow_iff.mpr hsourceWf.2.2.2.2)
            hshape⟩
      have houtForget : Forgettable D Δ
          (Γ.killSet Alpha) false out :=
        transportForgettableBackward hD hpres.wellFormed
          (ToBC.total (v := out) (by
        have h' := Value.WellFormed.consIndexed _ hpres.wellFormed; exact h'))
          (hpres.subtype.forgettable_left hD hpres.wellFormed.toBC
            hsourceWf.2.2.1.toBC)
      exact
        ⟨⟨hsourceWf.1, houtCompat, houtForget,
            hpres.wellFormed, hsourceWf.2.2.2.2⟩,
          fun _ => by simp only [Value.Endable],
          .refl (by simp [Value.toBC])⟩
  | @virtualMutLoan source new target inner out α₀ α
      τ_f τs P Q hsource hP htarget hinner ih =>
      intro hsourceWf hsourceEndable hread hnewWf
        hnewEndable hnewFrozen hnewSubtype
      subst source
      subst P
      subst target
      obtain ⟨child, hchild, hreadInner⟩ :=
        Read.cons_iff.mp hread
      simp only [Value.childAt, Option.some.injEq] at hchild
      subst child
      simp only [Value.Endable] at hsourceEndable
      have hpres := ih (hidden := true) hsourceWf.1
        (fun hhidden => by simp at hhidden)
        hreadInner hnewWf hnewEndable hnewFrozen hnewSubtype
      obtain ⟨τ_v, hto_v, htyped⟩ := hsourceWf.2.2.1
      rw [← hto_v.toBC_eq] at htyped
      have houtTyped :
          HasType D Δ ((Γ.killSet Alpha).kill (some α₀))
            out τ_f :=
        ⟨out.toBC, ToBC.total (v := out) (by
        have h' := Value.WellFormed.consIndexed _ hpres.wellFormed; exact h'),
          BC.Subtype.trans hD hpres.wellFormed.toBC
            (hpres.subtype.mono
              (BC.Ctx.Le.kill_self
                (Γ.killSet Alpha) (some α₀)))
            htyped⟩
      have houtForget :
          Forgettable D Δ (Γ.killSet Alpha) true out :=
        transportForgettableBackward hD hpres.wellFormed
          (ToBC.total (v := out) (by
        have h' := Value.WellFormed.consIndexed _ hpres.wellFormed; exact h'))
          (hpres.subtype.forgettable_left hD hpres.wellFormed.toBC
            hsourceWf.2.2.2.2.1.toBC)
      exact
        ⟨⟨hpres.wellFormed, hsourceWf.2.1, houtTyped,
            hsourceWf.2.2.2.1, houtForget,
            hsourceWf.2.2.2.2.2.1, hsourceWf.2.2.2.2.2.2⟩,
          fun hvisible => by
            simpa only [Value.Endable] using hsourceEndable hvisible,
          .refl (by simp [Value.toBC])⟩
  | @fakeMutLoan source new target inner out α
      P Q hsource hP htarget hinner ih =>
      intro hsourceWf hsourceEndable hread hnewWf
        hnewEndable hnewFrozen hnewSubtype
      subst source
      subst P
      subst target
      obtain ⟨child, hchild, hreadInner⟩ :=
        Read.cons_iff.mp hread
      simp only [Value.childAt, Option.some.injEq] at hchild
      subst child
      simp only [Value.Endable] at hsourceEndable
      have hpres := ih hsourceWf hsourceEndable
        hreadInner hnewWf hnewEndable hnewFrozen hnewSubtype
      exact ⟨hpres.wellFormed,
        by simpa only [Value.Endable] using hpres.endable, by
        simpa only [Value.toBC] using
          BC.Subtype.mutLoan rfl rfl (.refl rfl) hpres.subtype⟩
  | @bot source new target inner out τ
      P Q hsource hP htarget hinner ih =>
      intro hsourceWf hsourceEndable hread hnewWf
        hnewEndable hnewFrozen hnewSubtype
      subst source
      subst P
      subst target
      obtain ⟨child, hchild, hreadInner⟩ :=
        Read.cons_iff.mp hread
      simp only [Value.childAt, Option.some.injEq] at hchild
      subst child
      simp only [Value.Endable] at hsourceEndable
      have hpres := ih (hidden := true) hsourceWf.2.2.1
        (fun hhidden => by simp at hhidden)
        hreadInner hnewWf hnewEndable hnewFrozen hnewSubtype
      obtain ⟨τ_v, hto_v, hcompat⟩ := hsourceWf.2.1
      have hshape : out.toBC.shape = τ.shape :=
        (hpres.subtype.toCompat hD hpres.wellFormed.toBC).toShape.trans
          ((congrArg BC.Value.shape hto_v.toBC_eq).trans
            hcompat.toShape)
      have houtCompat : CompatType D out τ :=
        ⟨out.toBC, ToBC.total (v := out) (by
        have h' := Value.WellFormed.consIndexed _ hpres.wellFormed; exact h'),
          BC.Compat.ofShape hpres.wellFormed.toBC hsourceWf.2.2.2 hshape⟩
      have houtForget :
          Forgettable D Δ (Γ.killSet Alpha) false out :=
        transportForgettableBackward hD hpres.wellFormed
          (ToBC.total (v := out) (by
        have h' := Value.WellFormed.consIndexed _ hpres.wellFormed; exact h'))
          (hpres.subtype.forgettable_left hD hpres.wellFormed.toBC
            hsourceWf.1.toBC)
      exact
        ⟨⟨houtForget, houtCompat, hpres.wellFormed, hsourceWf.2.2.2⟩,
          fun _ => by simp only [Value.Endable],
          .refl (by simp [Value.toBC])⟩
  | @shrLoan source new target inner out ℓ α
      P Q hsource hP htarget hinner ih =>
      intro hsourceWf hsourceEndable hread hnewWf
        hnewEndable hnewFrozen hnewSubtype
      subst source
      subst P
      subst target
      obtain ⟨child, hchild, hreadInner⟩ :=
        Read.cons_iff.mp hread
      simp only [Value.childAt, Option.some.injEq] at hchild
      subst child
      simp only [Value.Endable] at hsourceEndable
      have hpres := ih hsourceWf hsourceEndable
        hreadInner hnewWf hnewEndable hnewFrozen hnewSubtype
      exact ⟨hpres.wellFormed,
        by simpa only [Value.Endable] using hpres.endable, by
        simpa only [Value.toBC] using
          BC.Subtype.shrLoan rfl rfl (.refl rfl) hpres.subtype⟩
  | @fieldTuple source new target component out vs index
      P Q hsource hlookup hP htarget hinner ih =>
      intro hsourceWf hsourceEndable hread hnewWf
        hnewEndable hnewFrozen hnewSubtype
      subst source
      subst P
      subst target
      obtain ⟨child, hchild, hreadInner⟩ :=
        Read.cons_iff.mp hread
      simp only [Value.childAt] at hchild
      have hcomponent :=
        Option.some.inj (hlookup.symm.trans hchild)
      subst child
      obtain ⟨hi, hget⟩ :=
        List.getElem?_eq_some_iff.mp hlookup
      simp only [Value.Endable] at hsourceEndable
      have hwf_i := Values.WellFormed.get hsourceWf index hi
      have hend_i :=
        fun hvisible =>
          Values.Endable.get (hsourceEndable hvisible) index hi
      rw [hget] at hwf_i hend_i
      have hpres := ih hwf_i hend_i
        hreadInner hnewWf hnewEndable hnewFrozen hnewSubtype
      exact
        ⟨Values.WellFormed.set hsourceWf hi hpres.wellFormed,
          fun hvisible => by
            simpa only [Value.Endable] using
              Values.Endable.set (hsourceEndable hvisible) hi
                (hpres.endable hvisible),
          by
            simp only [Value.toBC]
            exact .tuple rfl rfl (by simp) (fun j hj => by
              by_cases hji : j = index
              · subst j
                simpa [List.getElem_map, List.getElem_set, hi, hget] using
                  hpres.subtype
              · exact .refl (by
                  simp [List.getElem_map,
                    List.getElem_set_ne (fun h => hji h.symm)]))⟩

  | @fieldAdt source new target component out T n? cons αs βs τs τs' vs index
      P Q hsource hlookup hP htarget hinner ih =>
      intro hsourceWf hsourceEndable hread hnewWf
        hnewEndable hnewFrozen hnewSubtype
      subst source
      subst P
      subst target
      obtain ⟨child, hchild, hreadInner⟩ :=
        Read.cons_iff.mp hread
      simp only [Value.childAt] at hchild
      have hcomponent :=
        Option.some.inj (hlookup.symm.trans hchild)
      subst child
      obtain ⟨hi, hget⟩ :=
        List.getElem?_eq_some_iff.mp hlookup
      obtain ⟨⟨hlookupT, hlenβ, hlenτ', hshared,
        nn, hnn, hnnlt, hctor⟩, hfieldsWf⟩ := hsourceWf
      simp only [Value.Endable] at hsourceEndable
      have hwf_i := Values.WellFormed.get hfieldsWf.1 index hi
      let childHidden := if cons then hidden else true
      have hend_i :
          childHidden = false →
            vs[index].Endable D Δ Γ Alpha := by
        intro hchildVisible
        cases cons with
        | false =>
            simp [childHidden] at hchildVisible
        | true =>
            have hrootEndable := hsourceEndable (by
              simpa [childHidden] using hchildVisible)
            exact Values.Endable.get hrootEndable index hi
      rw [hget] at hwf_i hend_i
      have hpres := ih hwf_i hend_i
        hreadInner hnewWf hnewEndable hnewFrozen hnewSubtype
      have hfieldsWf' :=
        Values.WellFormed.set hfieldsWf.1 hi hpres.wellFormed
      -- The declared-field obligations transfer along the subtyping the
      -- recursive call provides: `out.toBC ≤ vs[index].toBC`.
      have houtToBC := ToBC.total (v := out) (by
        have h' := Value.WellFormed.consIndexed _ hpres.wellFormed
        exact h')
      have hsetIndex : (vs.set index out)[index]'(by simpa using hi) = out := by
        simp
      have hwfTarget :
          (Value.adt T n? cons αs τs βs τs'
            (vs.set index out)).WellFormed D Δ (Γ.killSet Alpha) := by
        simp only [Value.WellFormed]
        refine ⟨⟨hlookupT, hlenβ, hlenτ', hshared, nn, hnn, hnnlt, ?_⟩,
          hfieldsWf', hfieldsWf.2.1, hfieldsWf.2.2⟩
        · intro τf hτf
          obtain ⟨hlenvs, hcompat, htyped⟩ := hctor τf hτf
          refine ⟨by simpa using hlenvs, fun k hk hk' => ?_,
            fun hconsFalse k hk hk' => ?_⟩
          · by_cases hki : k = index
            · subst k
              obtain ⟨τ_v, hto_v, hcompat_v⟩ :=
                hcompat index (by simpa using hi) hk'
              rw [hget] at hto_v
              have hshape :
                  out.toBC.shape = τf[index].shape :=
                (hpres.subtype.toCompat hD hpres.wellFormed.toBC).toShape.trans
                  ((congrArg BC.Value.shape hto_v.toBC_eq).trans
                    hcompat_v.toShape)
              rw [hsetIndex]
              exact ⟨out.toBC, houtToBC,
                BC.Compat.ofShape hpres.wellFormed.toBC
                  (by
                    subst hτf
                    exact BC.TypeDecl.fieldTypes_wellFormed hD
                      hfieldsWf.2.2 (n := nn) index hk')
                  hshape⟩
            · simpa [List.getElem_set_ne
                (fun h => hki h.symm)] using
                hcompat k (by simpa using hk) hk'
          · by_cases hki : k = index
            · subst k
              obtain ⟨τ_v, hto_v, hsub_v⟩ :=
                htyped hconsFalse index (by simpa using hi) hk'
              rw [hget] at hto_v
              have hback :
                  BC.Subtype D Δ.toBC (Γ.killSet Alpha)
                    out.toBC τ_v := by
                simpa [hto_v.toBC_eq] using hpres.subtype
              rw [hsetIndex]
              exact ⟨out.toBC, houtToBC,
                BC.Subtype.trans hD hpres.wellFormed.toBC hback hsub_v⟩
            · simpa [List.getElem_set_ne
                (fun h => hki h.symm)] using
                htyped hconsFalse k (by simpa using hk) hk'
      refine ⟨hwfTarget,
        fun hvisible => by
          cases cons with
          | false =>
              simpa [Value.Endable] using hsourceEndable hvisible
          | true =>
              simpa [Value.Endable] using
                Values.Endable.set (hsourceEndable hvisible) hi
                  (hpres.endable hvisible),
        ?_⟩
      -- `ToBc-Adt` ignores the fields, so only the constructor-application
      -- conversion has anything to check.
      cases n? with
      | none => exact .refl (by simp [Value.toBC])
      | some n =>
          cases cons with
          | false => exact .refl (by simp [Value.toBC])
          | true =>
              simp only [Value.toBC]
              refine BC.Subtype.cons rfl rfl (.refl rfl) (by simp)
                (fun k hk => ?_)
              by_cases hki : k = index
              · subst k
                simpa [List.getElem_map, List.getElem_set, hi, hget] using
                  hpres.subtype
              · exact .refl (by
                  simp [List.getElem_map,
                    List.getElem_set_ne (fun h => hki h.symm)])
structure Env.EndWritePreserves
    (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Alpha : Finset Lifetime)
    (Ω : Env) : Prop where
  bindingsWf :
    ∀ p ∈ Ω.bindings, p.2.WellFormed D Δ (Γ.killSet Alpha)
  endable : Endable D Δ Γ Alpha Ω
  anonDroppable :
    Env.AnonDroppable D Δ (Γ.killSet Alpha) Ω

theorem EnvWrite.endWrite_preserves {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω Ω' : Env} {π : BC.Path} {old new : Value}
    (hD : D.WellFormed)
    (hbindingsWf :
      ∀ p ∈ Ω.bindings,
        p.2.WellFormed D Δ (Γ.killSet Alpha))
    (hall : Endable D Δ Γ Alpha Ω)
    (hdrop : Env.AnonDroppable D Δ (Γ.killSet Alpha) Ω)
    (hread : EnvRead Ω π old)
    (hwrite : EnvWrite Ω π new Ω')
    (hnewWf : new.WellFormed D Δ (Γ.killSet Alpha))
    (hnewEndable :
      old.Endable D Δ Γ Alpha →
      new.Endable D Δ Γ Alpha)
    (hnewFrozen :
      old.Frozen (Γ.killSet Alpha) →
      new.Frozen (Γ.killSet Alpha))
    (hnewSubtype :
      BC.Subtype D Δ.toBC (Γ.killSet Alpha) new.toBC old.toBC) :
    Env.EndWritePreserves D Δ Γ Alpha Ω' := by
  cases hread with
  | @base root hlook hreadValue =>
      cases hwrite with
      | @base root' out hlook' hwriteValue hΩ =>
          have hroot : root' = root :=
            Option.some.inj (hlook'.symm.trans hlook)
          subst root'
          subst Ω'
          obtain ⟨⟨b, root₀⟩, hget, hvalue⟩ :=
            Option.map_eq_some_iff.mp hlook
          simp only at hvalue
          subst root₀
          let hidden :=
            match b.binder with
            | .anon => true
            | .named _ => false
          have hsourceWf :=
            hbindingsWf (b, root)
              (List.mem_of_getElem? hget)
          have hsourceEndable :
              hidden = false → root.Endable D Δ Γ Alpha := by
            cases hb : b.binder with
            | anon =>
                intro hhidden
                simp [hidden, hb] at hhidden
            | named x =>
                intro _
                have hend := hall (b, root) (List.mem_of_getElem? hget)
                simpa [hb] using hend
          have hpres :=
            Value.endWrite_preserves hD
              hsourceWf hsourceEndable hreadValue
              hwriteValue hnewWf hnewEndable hnewFrozen hnewSubtype
          refine {
            bindingsWf :=
              update_forall hget hbindingsWf
                hpres.wellFormed
            endable := ?_
            anonDroppable := ?_
          }
          · intro p hp
            unfold Env.update at hp
            rw [hget] at hp
            rcases List.mem_or_eq_of_mem_set hp with hp | rfl
            · exact hall p hp
            · cases hb : b.binder with
              | anon => trivial
              | named x =>
                  exact hpres.endable (by simp [hidden, hb])
          · intro b' v' hp hb'
            unfold Env.update at hp
            rw [hget] at hp
            rcases List.mem_or_eq_of_mem_set hp with hp | heq
            · exact hdrop hp hb'
            · injection heq with hbinder hvalue
              subst b'
              subst v'
              have hb : b.binder = .anon := hb'
              have hsourceForget :
                  Forgettable D Δ (Γ.killSet Alpha)
                    false root :=
                hdrop (List.mem_of_getElem? hget) hb
              exact transportForgettableBackward hD
                hpres.wellFormed (ToBC.total (v := out) (by
        have h' := Value.WellFormed.consIndexed _ hpres.wellFormed; exact h'))
                (hpres.subtype.forgettable_left hD
                  hpres.wellFormed.toBC hsourceForget.toBC)

private theorem Read.virtualMutLoan_inner
    {α₀ α : Lifetime} {v : Value}
    {τ_f : BC.Value} {τs : List BC.Value}
    {Q : BC.PathElems} {r : Value}
    (hread : Read (.virtualMutLoan α₀ α v τ_f τs) Q r)
    (hroot :
      r ≠ .virtualMutLoan α₀ α v τ_f τs) :
    ∃ R, Q = .loan :: R ∧ Read v R r := by
  cases Q with
  | nil =>
      have heq :=
        Read.det hread (Read.base rfl rfl)
      exact (hroot heq).elim
  | cons e R =>
      obtain ⟨child, hchild, hinner⟩ :=
        Read.cons_iff.mp hread
      cases e with
      | var => simp [Value.childAt] at hchild
      | deref => simp [Value.childAt] at hchild
      | loan =>
          simp only [Value.childAt,
            Option.some.injEq] at hchild
          subst child
          exact ⟨R, rfl, hinner⟩
      | bot => simp [Value.childAt] at hchild
      | field i => simp [Value.childAt] at hchild

private theorem Read.fakeMutLoan_inner
    {α : Option Lifetime} {v : Value}
    {Q : BC.PathElems} {r : Value}
    (hread : Read (.fakeMutLoan α v) Q r)
    (hroot : r ≠ .fakeMutLoan α v) :
    ∃ R, Q = .loan :: R ∧ Read v R r := by
  cases Q with
  | nil =>
      have heq :=
        Read.det hread (Read.base rfl rfl)
      exact (hroot heq).elim
  | cons e R =>
      obtain ⟨child, hchild, hinner⟩ :=
        Read.cons_iff.mp hread
      cases e with
      | var => simp [Value.childAt] at hchild
      | deref => simp [Value.childAt] at hchild
      | loan =>
          simp only [Value.childAt,
            Option.some.injEq] at hchild
          subst child
          exact ⟨R, rfl, hinner⟩
      | bot => simp [Value.childAt] at hchild
      | field i => simp [Value.childAt] at hchild

theorem SequenceLinks.virtualMutLoan_fakeMutLoan {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Λ : Finset LoanId}
    {source target : Value}
    (hlinks : SequenceLinks D Δ Γ Λ source target)
    (α₀ α : Lifetime) (β : Option Lifetime)
    (τ_f : BC.Value) (τs : List BC.Value) :
    SequenceLinks D Δ Γ Λ
      (.virtualMutLoan α₀ α source τ_f τs)
      (.fakeMutLoan β target) := by
  refine {
    mutLoanTargets := ?_
    mutLoanOrigins := ?_
    mutBorrowTargets := ?_
    mutBorrowOrigins := ?_
    sharedLoanTargets := ?_
    sharedLoanOriginsOrFresh := ?_
    sharedBorrowOrigins := ?_
  }
  · constructor
    intro Q ℓ γ₀ γ σ_f σs hread
    obtain ⟨R, rfl, hinner⟩ :=
      hread.virtualMutLoan_inner (by simp)
    obtain ⟨R', δ, σs', htarget, hbranches,
        hle, hsub⟩ :=
      hlinks.mutLoanTargets.read hinner
    exact ⟨.loan :: R', δ, σs',
      .fakeMutLoan rfl rfl htarget,
      by simpa using hbranches, hle, hsub⟩
  · constructor
    intro Q ℓ γ₀ γ σ_f σs hread
    obtain ⟨R, rfl, hinner⟩ :=
      hread.fakeMutLoan_inner (by simp)
    obtain ⟨R₀, δ, σs₀, hsource, hbranches,
        hle, hsub⟩ :=
      hlinks.mutLoanOrigins.read hinner
    exact ⟨.loan :: R₀, δ, σs₀,
      .virtualMutLoan rfl rfl hsource,
      by simpa using hbranches, hle, hsub⟩
  · constructor
    intro Q ℓ γ₀ γ σ_p current hread
    obtain ⟨R, rfl, hinner⟩ :=
      hread.virtualMutLoan_inner (by simp)
    obtain ⟨R', δ, σ'_p, current',
        htarget, htrace, hle, hpromise, hsteps⟩ :=
      hlinks.mutBorrowTargets.read hinner
    exact ⟨.loan :: R', δ, σ'_p, current',
      .fakeMutLoan rfl rfl htarget,
      by simpa using htrace, hle, hpromise, hsteps⟩
  · constructor
    intro Q ℓ γ₀ γ σ_p current hread
    obtain ⟨R, rfl, hinner⟩ :=
      hread.fakeMutLoan_inner (by simp)
    obtain ⟨R₀, δ₀, δ, σ'_p, current',
        hsource, htrace⟩ :=
      hlinks.mutBorrowOrigins.read hinner
    exact ⟨.loan :: R₀, δ₀, δ, σ'_p, current',
      .virtualMutLoan rfl rfl hsource,
      by simpa using htrace⟩
  · constructor
    intro Q ℓ γ inner hread husable
    obtain ⟨R, rfl, hinner⟩ :=
      hread.virtualMutLoan_inner (by simp)
    obtain ⟨R', δ, inner', htarget, hbranches,
        hle, hsteps⟩ :=
      hlinks.sharedLoanTargets.read hinner husable
    exact ⟨.loan :: R', δ, inner',
      .fakeMutLoan rfl rfl htarget,
      by simpa using hbranches, hle, hsteps⟩
  · constructor
    intro Q ℓ γ inner hread
    obtain ⟨R, rfl, hinner⟩ :=
      hread.fakeMutLoan_inner (by simp)
    rcases hlinks.sharedLoanOriginsOrFresh.read hinner with
      ⟨R₀, δ, sourceInner, hsource, hbranches⟩ | hfresh
    · exact Or.inl ⟨.loan :: R₀, δ, sourceInner,
        .virtualMutLoan rfl rfl hsource,
        by simpa using hbranches⟩
    · exact Or.inr hfresh
  · constructor
    intro Q ℓ P γ₀ τ₀ γ τ hread
    obtain ⟨R, rfl, hinner⟩ :=
      hread.fakeMutLoan_inner (by simp)
    obtain ⟨R₀, δ, σ, hsource, hbranches,
        hle, hsub⟩ :=
      hlinks.sharedBorrowOrigins.read hinner
    exact ⟨.loan :: R₀, δ, σ,
      .virtualMutLoan rfl rfl hsource,
      by simpa using hbranches, hle, hsub⟩

structure Value.MutBorrowEndTargets
    (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (source target : Value) : Prop where
  read : ∀ {Q : BC.PathElems} {ℓ : LoanId}
    {α₀ : Lifetime} {α : Option Lifetime}
    {τ_p : BC.Value} {v_c : Value},
    Read source Q (.mutBorrow ℓ α₀ α τ_p v_c) →
    ∃ (Q' : BC.PathElems) (β : Option Lifetime)
      (τ'_p : BC.Value) (v'_c : Value),
      Read target Q' (.mutBorrow ℓ α₀ β τ'_p v'_c) ∧
      PathElems.borrowTrace Q' =
        PathElems.borrowTrace Q ∧
      BC.LftGe Γ α β ∧ BC.Subtype D Δ.toBC Γ τ'_p τ_p

structure Value.SharedLoanEndTargets
    (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (source target : Value) : Prop where
  read : ∀ {Q : BC.PathElems} {ℓ : LoanId}
    {α : Option Lifetime} {v_inner : Value},
    Read source Q (.shrLoan ℓ α v_inner) →
    UsableSharedLifetime Γ α →
    ∃ (Q' : BC.PathElems) (β : Option Lifetime)
      (v'_inner : Value),
      Read target Q' (.shrLoan ℓ β v'_inner) ∧
      PathElems.branches Q' = PathElems.branches Q ∧
      BC.LftLe Γ α β ∧
      (∀ {τ : BC.Value},
        SharedSubtypeVT D Δ Γ v_inner τ →
        SharedSubtypeVT D Δ Γ v'_inner τ) ∧
      (∀ {Ω : Env} {π π_out : BC.Path}
        {P : Projs} {capa : Capa} {out : Value},
        PlaceEval Γ Ω π v_inner P capa out π_out →
        (capa = .immut ∨ ∃ α, capa = .deref α) →
        ∃ out' π',
          PlaceEval Γ Ω π v'_inner P capa out' π' ∧
          (out.WellFormed D Δ Γ →
            out'.WellFormed D Δ Γ ∧
            ∀ {τ : BC.Value},
              SharedSubtypeVT D Δ Γ out τ →
              SharedSubtypeVT D Δ Γ out' τ))

inductive Value.BorrowEdge
    (v : Value) (source target : LoanId) : Prop where
  | mutLoan : ∀ {Q R : BC.PathElems}
      {α₀ : Lifetime} {α : Option Lifetime}
      {τ_p : BC.Value} {current : Value}
      {α'₀ α' : Lifetime} {τ'_f : BC.Value}
      {τs' : List BC.Value},
      Read v Q (.mutBorrow source α₀ α τ_p current) →
      Read current R
        (.mutLoan target α'₀ α' τ'_f τs') →
      Value.BorrowEdge v source target
  | mutBorrow : ∀ {Q R : BC.PathElems}
      {α₀ β₀ : Lifetime} {α β : Option Lifetime}
      {τ_p τ'_p : BC.Value} {current inner : Value},
      Read v Q (.mutBorrow source α₀ α τ_p current) →
      Read current R
        (.mutBorrow target β₀ β τ'_p inner) →
      Value.BorrowEdge v source target

def Value.MutBorrowUnique (v : Value) : Prop :=
  ∀ {Q Q' : BC.PathElems} {ℓ : LoanId}
    {α₀ α'₀ : Lifetime} {α α' : Option Lifetime}
    {τ_p τ'_p : BC.Value} {current current' : Value},
    Read v Q (.mutBorrow ℓ α₀ α τ_p current) →
    Read v Q' (.mutBorrow ℓ α'₀ α' τ'_p current') →
    Q' = Q

structure Value.EndTransform
    (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Λ : Finset LoanId)
    (source target : Value) : Prop where
  sourceWf : source.WellFormed D Δ Γ
  targetWf : target.WellFormed D Δ Γ
  subtypeBack : BC.Subtype D Δ.toBC Γ target.toBC source.toBC
  sharedView : ∀ {Γ' : BC.LftCtx} {τ : BC.Value},
    BC.Ctx.Le Γ Γ' →
    SharedSubtypeVT D Δ Γ' source τ →
    SharedSubtypeVT D Δ Γ' target τ
  placeEval : ∀ {Ω : Env} {π π_out : BC.Path}
    {P : Projs} {capa : Capa} {out : Value},
    PlaceEval Γ Ω π source P capa out π_out →
    (capa = .immut ∨ ∃ α, capa = .deref α) →
    ∃ out' π',
      PlaceEval Γ Ω π target P capa out' π' ∧
      (out.WellFormed D Δ Γ →
        out'.WellFormed D Δ Γ ∧
        ∀ {τ : BC.Value},
          SharedSubtypeVT D Δ Γ out τ →
          SharedSubtypeVT D Δ Γ out' τ)
  mutLoanTargets : source.MutLoanTargets D Δ Γ target
  mutLoanOrigins : source.MutLoanOrigins D Δ Γ target
  mutBorrowTargets : source.MutBorrowEndTargets D Δ Γ target
  mutBorrowOrigins : source.MutBorrowOrigins target
  sharedLoanTargets : source.SharedLoanEndTargets D Δ Γ target
  sharedLoanOriginsOrFresh :
    source.SharedLoanOriginsOrFresh Λ target
  sharedBorrowOrigins : source.SharedBorrowOrigins D Δ Γ target
  sharedLoanUnique :
    source.SharedLoanUnique → target.SharedLoanUnique
  borrowEdgeOrigin :
    source.MutBorrowUnique →
    ∀ {ℓ ℓ' : LoanId},
      target.BorrowEdge ℓ ℓ' →
      source.BorrowEdge ℓ ℓ'
theorem Value.EndTransform.compatType {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Λ : Finset LoanId}
    {source target : Value} (hD : D.WellFormed)
    (h : Value.EndTransform D Δ Γ Λ source target)
    {τ : BC.Value} (hcompat : CompatType D source τ) :
    CompatType D target τ := by
  have hwfτ : BC.Value.WellFormed D Δ.toBC τ :=
    CompatType.wellFormed_target hD h.sourceWf hcompat
  obtain ⟨σ, hto, hcompat⟩ := hcompat
  have hshape :
      target.toBC.shape = τ.shape :=
    (h.subtypeBack.toCompat hD h.targetWf.toBC).toShape.trans
      ((congrArg BC.Value.shape hto.toBC_eq).trans
        hcompat.toShape)
  exact ⟨target.toBC, ToBC.total (v := target) (by
        have h' := Value.WellFormed.consIndexed _ h.targetWf; exact h'),
    BC.Compat.ofShape h.targetWf.toBC hwfτ hshape⟩

theorem Subtype.toEndTransform {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Λ : Finset LoanId}
    {source target : Value}
    (hD : D.WellFormed)
    (hΓ : LftCtxWellFormed Γ)
    (hsourceWf : source.WellFormed D Δ Γ)
    (hsub : Subtype D Δ Γ Λ source target)
    (hback : BC.Subtype D Δ.toBC Γ target.toBC source.toBC) :
    Value.EndTransform D Δ Γ Λ source target := by
  refine {
    sourceWf := hsourceWf
    targetWf := hsourceWf.subtype hD hsub
    subtypeBack := hback
    sharedView := fun hΓΔ hview =>
      hview.subtype_of_le hD hΓΔ (BC.Ctx.Le.refl Γ) hΓΔ
        hsourceWf hsub
    placeEval := fun hpe hcap => by
      obtain ⟨out', π', hpe', hsteps⟩ :=
        hsub.placeEval_sameEnv hpe hcap _
      exact ⟨out', π', hpe', fun hwf =>
        ⟨hsteps.wellFormed hD hwf,
          fun hview => hsteps.sharedSubtype hD hwf hview⟩⟩
    mutLoanTargets := hsub.mutLoanTargets hD hsourceWf
    mutLoanOrigins := hsub.mutLoanOrigins hD hsourceWf
    mutBorrowTargets := ?_
    mutBorrowOrigins := hsub.mutBorrowOrigins
    sharedLoanTargets := ?_
    sharedLoanOriginsOrFresh :=
      hsub.sharedLoanOriginsOrFresh
    sharedBorrowOrigins := hsub.sharedBorrowOrigins hD hsourceWf
    sharedLoanUnique := fun huniq =>
      hsub.sharedLoanUnique_of_retarget huniq
    borrowEdgeOrigin := ?_
  }
  · constructor
    intro Q ℓ α₀ α τ_p v_c hread
    obtain ⟨Q', β, τ'_p, v'_c, htarget,
        htrace, hle, hpromise, hsteps⟩ :=
      (hsub.mutBorrowTargets hD hsourceWf).read hread
    exact ⟨Q', β, τ'_p, v'_c, htarget,
      htrace, hle, hpromise⟩
  · constructor
    intro Q ℓ α v_inner hread husable
    obtain ⟨Q', β, v'_inner, htarget,
        hbranches, hle, hsteps⟩ :=
      (hsub.sharedLoanTargets hΓ).read hread husable
    exact ⟨Q', β, v'_inner, htarget,
      hbranches, hle,
      fun hview => hsteps.sharedSubtype hD
        (hsourceWf.read
          (hread.append
            (.shrLoan rfl rfl (.base rfl rfl))))
        hview,
      fun hpe hcap => by
        obtain ⟨out', π', hpe', hsteps'⟩ :=
          hsteps.placeEval_sameEnv hpe hcap _
        exact ⟨out', π', hpe',
          fun hwf => ⟨hsteps'.wellFormed hD hwf,
            fun hview =>
              hsteps'.sharedSubtype hD hwf hview⟩⟩⟩
  · intro huniq ℓ ℓ' hedge
    cases hedge with
    | @mutLoan Q R α₀ α τ_p current
        α'₀ α' τ'_f τs' houter hinner =>
        obtain ⟨Q₀, β₀, β, σ_p, sourceCurrent,
            hsource, htrace⟩ :=
          hsub.mutBorrowOrigin houter
        obtain ⟨Q₁, γ, σ'_p, targetCurrent,
            htarget, htraceTarget, hle,
            hpromise, hsteps⟩ :=
          (hsub.mutBorrowTargets hD hsourceWf).read hsource
        have htargetUnique : target.MutBorrowUnique := by
          intro S S' k δ₀ δ'₀ δ δ' ρ_p ρ'_p
              w w' hread hread'
          obtain ⟨S₀, ε₀, ε, θ_p, u, hsource₀,
              htrace₀⟩ :=
            hsub.mutBorrowOrigin hread
          obtain ⟨S₁, ε'₀, ε', θ'_p, u', hsource₁,
              htrace₁⟩ :=
            hsub.mutBorrowOrigin hread'
          have hsourceEq := huniq hsource₀ hsource₁
          have hbranches :
              PathElems.branches S =
                PathElems.branches S' :=
            PathElems.branches_eq_of_borrowTrace_eq
              (htrace₀.symm.trans
                ((congrArg PathElems.borrowTrace
                  hsourceEq.symm).trans htrace₁))
          have hcomparable :=
            hread.comparable_of_branches_comparable hread'
              (Or.inl (by rw [hbranches]))
          exact Read.mutBorrow_paths_eq_of_comparable_trace
            hread hread' hcomparable
            (htrace₁.symm.trans
              ((congrArg PathElems.borrowTrace
                hsourceEq).trans htrace₀))
        have htargetPath := htargetUnique htarget houter
        subst Q
        have htargetValue := Read.det htarget houter
        injection htargetValue
        subst_vars
        obtain ⟨R₀, δ₀, δ, θ_f, θs, hinner₀⟩ :=
          hsteps.mutLoanOrigin hD
            (hsourceWf.read hsource).2.2.1 hinner
        exact .mutLoan hsource hinner₀
    | @mutBorrow Q R α₀ β₀ α β τ_p τ'_p
        current inner houter hinner =>
        obtain ⟨Q₀, γ₀, γ, σ_p, sourceCurrent,
            hsource, htrace⟩ :=
          hsub.mutBorrowOrigin houter
        obtain ⟨Q₁, δ, σ'_p, targetCurrent,
            htarget, htraceTarget, hle,
            hpromise, hsteps⟩ :=
          (hsub.mutBorrowTargets hD hsourceWf).read hsource
        have htargetUnique : target.MutBorrowUnique := by
          intro S S' k ε₀ ε'₀ ε ε' ρ_p ρ'_p
              w w' hread hread'
          obtain ⟨S₀, ζ₀, ζ, θ_p, u, hsource₀,
              htrace₀⟩ :=
            hsub.mutBorrowOrigin hread
          obtain ⟨S₁, ζ'₀, ζ', θ'_p, u', hsource₁,
              htrace₁⟩ :=
            hsub.mutBorrowOrigin hread'
          have hsourceEq := huniq hsource₀ hsource₁
          have htraceEq :
              PathElems.borrowTrace S' =
                PathElems.borrowTrace S :=
            htrace₁.symm.trans
              ((congrArg PathElems.borrowTrace
                hsourceEq).trans htrace₀)
          have hbranches :=
            PathElems.branches_eq_of_borrowTrace_eq htraceEq
          have hcomparable :=
            hread.comparable_of_branches_comparable hread'
              (Or.inl (by rw [hbranches]))
          exact Read.mutBorrow_paths_eq_of_comparable_trace
            hread hread' hcomparable htraceEq
        have htargetPath := htargetUnique htarget houter
        subst Q
        have htargetValue := Read.det htarget houter
        injection htargetValue
        subst_vars
        obtain ⟨R₀, δ₀, δ, θ_p, u, hinner₀⟩ :=
          hsteps.mutBorrowOrigin hinner
        exact .mutBorrow hsource hinner₀

theorem Value.EndTransform.virtualMutLoan_fakeMutLoan {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Λ : Finset LoanId}
    {source target : Value}
    {α₀ α : Lifetime} {β : Option Lifetime}
    {τ_f : BC.Value} {τs : List BC.Value}
    (hD : D.WellFormed)
    (hΓ : LftCtxWellFormed Γ)
    (hsourceWf :
      (Value.virtualMutLoan α₀ α source τ_f τs).WellFormed D Δ Γ)
    (hsourceLoans : source.loanSet ⊆ Λ)
    (hdead : BC.LftDead Γ (some α))
    (hsequence :
      subtypedValSequence D Δ Γ Λ source (τ_f :: τs) target)
    (hto : ToBC target (latestFuture τ_f τs))
    (hβ : BC.LftLe Γ β (some α)) :
    Value.EndTransform D Δ Γ Λ
      (.virtualMutLoan α₀ α source τ_f τs)
      (.fakeMutLoan β target) := by
  have hexpose :
      Subtype D Δ Γ Λ
        (.virtualMutLoan α₀ α source τ_f τs) target :=
    Subtype.virtualMutLoanDeadLeftRule rfl hdead hsequence
  have hwrap :
      Subtype D Δ Γ Λ target (.fakeMutLoan β target) :=
    .fakeMutLoanRight rfl rfl (.refl rfl)
  have hsourceLoans' :
      (Value.virtualMutLoan α₀ α source τ_f τs).loanSet ⊆ Λ := by
    simpa [Value.loanSet, Value.loans] using hsourceLoans
  have hsub :
      Subtype D Δ Γ Λ
        (.virtualMutLoan α₀ α source τ_f τs)
        (.fakeMutLoan β target) :=
    Subtype.trans hexpose hwrap
      (Finset.union_subset Finset.Subset.rfl hsourceLoans')
  have hback :
      BC.Subtype D Δ.toBC Γ
        (Value.fakeMutLoan β target).toBC
        (Value.virtualMutLoan α₀ α source τ_f τs).toBC := by
    simp only [Value.toBC]
    rw [hto.toBC_eq]
    exact .mutLoan rfl rfl hβ (.refl rfl)
  exact hsub.toEndTransform hD hΓ hsourceWf hback

private theorem Read.deadMutBorrow_inner
    {α : Option Lifetime} {τ_p τ_c : BC.Value}
    {v : Value} {Q : BC.PathElems} {r : Value}
    (hread : Read (.deadMutBorrow α τ_p τ_c (some v)) Q r)
    (hroot : r ≠ .deadMutBorrow α τ_p τ_c (some v)) :
    ∃ R, Q = .bot :: R ∧ Read v R r := by
  cases Q with
  | nil =>
      have heq := Read.det hread (.base rfl rfl)
      exact (hroot heq).elim
  | cons e R =>
      obtain ⟨child, hchild, hinner⟩ :=
        Read.cons_iff.mp hread
      cases e with
      | var => simp [Value.childAt] at hchild
      | deref => simp [Value.childAt] at hchild
      | loan => simp [Value.childAt] at hchild
      | bot =>
          simp only [Value.childAt,
            Option.some.injEq] at hchild
          subst child
          exact ⟨R, rfl, hinner⟩
      | field i => simp [Value.childAt] at hchild

private theorem Value.EndTransform.deadMutBorrow_sharedView {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Λ : Finset LoanId}
    {source target : Value}
    (h : Value.EndTransform D Δ Γ Λ source target)
    (α : Option Lifetime) (τ_p τ_c : BC.Value) :
    ∀ {Γ' : BC.LftCtx} {τ : BC.Value},
      BC.Ctx.Le Γ Γ' →
      SharedSubtypeVT D Δ Γ'
        (.deadMutBorrow α τ_p τ_c (some source)) τ →
      SharedSubtypeVT D Δ Γ'
        (.deadMutBorrow α τ_p τ_c (some target)) τ := by
  intro Γ' τ hΓΓ' hview
  have hcompatTarget : ∀ {σ : BC.Value},
      CompatType D
        (.deadMutBorrow α τ_p τ_c (some source)) σ →
      CompatType D
        (.deadMutBorrow α τ_p τ_c (some target)) σ := by
    intro σ hsourceCompat
    obtain ⟨σ_v, hto, hc⟩ := hsourceCompat
    have hc' :
        BC.Compat D
          (Value.deadMutBorrow α τ_p τ_c
            (some source)).toBC σ := by
      rw [hto.toBC_eq]
      exact hc
    exact ⟨_, ToBC.total (v := _) (by
        trivial), by
      simpa [Value.toBC] using hc'⟩
  cases hview with
  | var hv hτ hcontains => cases hv
  | deadMutBorrow hv hτ hle hpromise hcurrent =>
      injection hv
      subst_vars
      exact .deadMutBorrow rfl rfl hle hpromise hcurrent
  | deadMutBorrowSkip hv hinner =>
      rename_i α' τ'_p τ'_c source'
      injection hv with hα hτp hτc hsome
      injection hsome with hsource
      subst α'
      subst τ'_p
      subst τ'_c
      subst source'
      exact .deadMutBorrowSkip rfl
        (h.sharedView hΓΓ' hinner)
  | bot hτ hcompat =>
      exact .bot hτ (hcompatTarget hcompat)
  | mutLoanRight hτ hinner =>
      exact .mutLoanRight hτ
        (h.deadMutBorrow_sharedView α τ_p τ_c
          (BC.Ctx.Le.trans hΓΓ'
            (BC.Ctx.Le.kill_self Γ' _))
          hinner)
  | shrLoanRight hτ hinner =>
      exact .shrLoanRight hτ
        (h.deadMutBorrow_sharedView α τ_p τ_c
          hΓΓ' hinner)
  | mutBorrowDeadRight hτ hdead hcompat =>
      exact .mutBorrowDeadRight hτ hdead
        (hcompatTarget hcompat)
  | shrBorrowDeadRight hτ hdead hcompat =>
      exact .shrBorrowDeadRight hτ hdead
        (hcompatTarget hcompat)
  | lit hv hτ => cases hv
  | tuple hv hτ hlen hcomponents => cases hv
  | mutBorrow hv hτ hle hp hinner => cases hv
  | shrBorrow hv hτ hle hshared => cases hv
  | mutLoan hv hle hmem hshared => cases hv
  | virtualMutLoan hv hle hmem hshared => cases hv
  | fakeMutLoan hv hτ hle hinner => cases hv
  | virtualMutLoanSkip hv hinner => cases hv
  | fakeMutLoanSkip hv hinner => cases hv
  | shrLoan hv hτ hinner => cases hv
  | box hv hτ hinner => cases hv
  | botBot hv hτ hc => cases hv
  | botEnter hv hinner => cases hv
  | shrLoanLeft hv hinner => cases hv
  | deadShrBorrow hv hτ hle hshared => cases hv
  | deadShrBorrowSkip hv hinner => cases hv
  | adt hv hτ hshared => cases hv
  | cons hv hτ hshared hlen hfields => cases hv
termination_by Γ' τ _ _ => sizeOf τ
theorem Value.EndTransform.deadMutBorrow {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Λ : Finset LoanId}
    {source target : Value}
    (h : Value.EndTransform D Δ Γ Λ source target)
    (α : Option Lifetime) (τ_p τ_c : BC.Value)
    (hsourceWf :
      (Value.deadMutBorrow α τ_p τ_c
        (some source)).WellFormed D Δ Γ)
    (htargetWf :
      (Value.deadMutBorrow α τ_p τ_c
        (some target)).WellFormed D Δ Γ) :
    Value.EndTransform D Δ Γ Λ
      (.deadMutBorrow α τ_p τ_c (some source))
      (.deadMutBorrow α τ_p τ_c (some target)) := by
  refine {
    sourceWf := hsourceWf
    targetWf := htargetWf
    subtypeBack := .refl (by simp [Value.toBC])
    sharedView := ?_
    placeEval := ?_
    mutLoanTargets := ?_
    mutLoanOrigins := ?_
    mutBorrowTargets := ?_
    mutBorrowOrigins := ?_
    sharedLoanTargets := ?_
    sharedLoanOriginsOrFresh := ?_
    sharedBorrowOrigins := ?_
    sharedLoanUnique := ?_
    borrowEdgeOrigin := ?_
  }
  · exact h.deadMutBorrow_sharedView α τ_p τ_c
  · intro Ω π π_out P capa out hpe hcap
    cases hpe with
    | base hP hout =>
        subst out
        exact ⟨.deadMutBorrow α τ_p τ_c (some target),
          π, .base hP rfl,
          fun hwf => ⟨htargetWf,
            fun hview =>
              h.deadMutBorrow_sharedView α τ_p τ_c
                  (BC.Ctx.Le.refl Γ) hview⟩⟩
    | enterDeadMutBorrow hv hallow hinner =>
        rename_i α' τ'_p τ'_c source'
        injection hv with hα hτp hτc hsome
        injection hsome with hsource
        subst α'
        subst τ'_p
        subst τ'_c
        subst source'
        obtain ⟨out', π', hinner', hview⟩ :=
          h.placeEval hinner hcap
        exact ⟨out', π',
          .enterDeadMutBorrow rfl hallow hinner',
          hview⟩
    | derefBox hv hP hinner => cases hv
    | derefMutBorrow hv hP hallow hinner => cases hv
    | derefMutBorrowDerefCapa hv hP hk hle hinner =>
        cases hv
    | derefShrBorrow hv hloan hPk hallow hinner => cases hv
    | enterDeadShrBorrow hv hallow hinner => cases hv
    | enterSharedLoan hv hk hinner => cases hv
    | enterVirtualMutLoan hv hallow hinner => cases hv
    | enterFakeMutLoan hv hinner => cases hv
    | enterVirtualBottom hv hinner => cases hv
    | fieldTuple hv hlookup hP hinner => cases hv
    | fieldAdt hv hlookup hP hinner => cases hv
  · constructor
    intro Q ℓ β₀ β σ_f σs hread
    obtain ⟨R, rfl, hinner⟩ :=
      hread.deadMutBorrow_inner (by simp)
    obtain ⟨R', γ, σs', htarget, hbranches,
        hle, hsub⟩ :=
      h.mutLoanTargets.read hinner
    exact ⟨.bot :: R', γ, σs',
      .deadMutBorrow rfl rfl htarget,
      by simpa using hbranches, hle, hsub⟩
  · constructor
    intro Q ℓ β₀ β σ_f σs hread
    obtain ⟨R, rfl, hinner⟩ :=
      hread.deadMutBorrow_inner (by simp)
    obtain ⟨R₀, γ, σs₀, hsource, hbranches,
        hle, hsub⟩ :=
      h.mutLoanOrigins.read hinner
    exact ⟨.bot :: R₀, γ, σs₀,
      .deadMutBorrow rfl rfl hsource,
      by simpa using hbranches, hle, hsub⟩
  · constructor
    intro Q ℓ β₀ β σ_p current hread
    obtain ⟨R, rfl, hinner⟩ :=
      hread.deadMutBorrow_inner (by simp)
    obtain ⟨R', γ, σ'_p, current', htarget,
        htrace, hle, hpromise⟩ :=
      h.mutBorrowTargets.read hinner
    exact ⟨.bot :: R', γ, σ'_p, current',
      .deadMutBorrow rfl rfl htarget,
      by simpa using htrace, hle, hpromise⟩
  · constructor
    intro Q ℓ β₀ β σ_p current hread
    obtain ⟨R, rfl, hinner⟩ :=
      hread.deadMutBorrow_inner (by simp)
    obtain ⟨R₀, γ₀, γ, σ'_p, current',
        hsource, htrace⟩ :=
      h.mutBorrowOrigins.read hinner
    exact ⟨.bot :: R₀, γ₀, γ, σ'_p, current',
      .deadMutBorrow rfl rfl hsource,
      by simpa using htrace⟩
  · constructor
    intro Q ℓ β inner hread husable
    obtain ⟨R, rfl, hinner⟩ :=
      hread.deadMutBorrow_inner (by simp)
    obtain ⟨R', γ, inner', htarget, hbranches,
        hle, hview, hplace⟩ :=
      h.sharedLoanTargets.read hinner husable
    exact ⟨.bot :: R', γ, inner',
      .deadMutBorrow rfl rfl htarget,
      by simpa using hbranches, hle, hview, hplace⟩
  · constructor
    intro Q ℓ β inner hread
    obtain ⟨R, rfl, hinner⟩ :=
      hread.deadMutBorrow_inner (by simp)
    rcases h.sharedLoanOriginsOrFresh.read hinner with
      ⟨R₀, γ, sourceInner, hsource, hbranches⟩ | hfresh
    · exact Or.inl ⟨.bot :: R₀, γ, sourceInner,
        .deadMutBorrow rfl rfl hsource,
        by simpa using hbranches⟩
    · exact Or.inr hfresh
  · constructor
    intro Q ℓ P β₀ τ₀ β τ hread
    obtain ⟨R, rfl, hinner⟩ :=
      hread.deadMutBorrow_inner (by simp)
    obtain ⟨R₀, γ, σ, hsource, hbranches,
        hle, hsub⟩ :=
      h.sharedBorrowOrigins.read hinner
    exact ⟨.bot :: R₀, γ, σ,
      .deadMutBorrow rfl rfl hsource,
      by simpa using hbranches, hle, hsub⟩
  · intro huniq Q Q' ℓ β β' inner inner'
      hread hread'
    obtain ⟨R, rfl, hinner⟩ :=
      hread.deadMutBorrow_inner (by simp)
    obtain ⟨R', rfl, hinner'⟩ :=
      hread'.deadMutBorrow_inner (by simp)
    have hsourceInnerUnique : source.SharedLoanUnique := by
      intro S S' k γ γ' v v' hs hs'
      have hsourceEq :=
        huniq
          (.deadMutBorrow rfl rfl hs)
          (.deadMutBorrow rfl rfl hs')
      injection hsourceEq
    have htargetUnique : target.SharedLoanUnique :=
      h.sharedLoanUnique hsourceInnerUnique
    exact congrArg (fun S => .bot :: S)
      (htargetUnique hinner hinner')
  · intro huniq ℓ ℓ' hedge
    have hsourceUnique : source.MutBorrowUnique := by
      intro Q Q' k α₀ α'₀ α' α''
          σ_p σ'_p current current' hread hread'
      have hpath :=
        huniq
          (.deadMutBorrow rfl rfl hread)
          (.deadMutBorrow rfl rfl hread')
      injection hpath
    cases hedge with
    | @mutLoan Q R α₀ α' τ'_p current
        β₀ β τ_f τs houter hinner =>
        obtain ⟨Q₀, rfl, houterInner⟩ :=
          houter.deadMutBorrow_inner (by simp)
        have hedgeInner :
            target.BorrowEdge ℓ ℓ' :=
          .mutLoan houterInner hinner
        cases h.borrowEdgeOrigin hsourceUnique hedgeInner with
        | @mutLoan S T γ₀ γ σ_p sourceCurrent
            δ₀ δ σ_f σs hsourceOuter hsourceInner =>
            exact .mutLoan
              (.deadMutBorrow rfl rfl hsourceOuter)
              hsourceInner
        | @mutBorrow S T γ₀ δ₀ γ δ σ_p θ_p
            sourceCurrent sourceInner
            hsourceOuter hsourceInner =>
            exact .mutBorrow
              (.deadMutBorrow rfl rfl hsourceOuter)
              hsourceInner
    | @mutBorrow Q R α₀ β₀ α' β τ'_p σ'_p
        current inner houter hinner =>
        obtain ⟨Q₀, rfl, houterInner⟩ :=
          houter.deadMutBorrow_inner (by simp)
        have hedgeInner :
            target.BorrowEdge ℓ ℓ' :=
          .mutBorrow houterInner hinner
        cases h.borrowEdgeOrigin hsourceUnique hedgeInner with
        | @mutLoan S T γ₀ γ σ_p sourceCurrent
            δ₀ δ σ_f σs hsourceOuter hsourceInner =>
            exact .mutLoan
              (.deadMutBorrow rfl rfl hsourceOuter)
              hsourceInner
        | @mutBorrow S T γ₀ δ₀ γ δ σ_p θ_p
            sourceCurrent sourceInner
            hsourceOuter hsourceInner =>
            exact .mutBorrow
              (.deadMutBorrow rfl rfl hsourceOuter)
              hsourceInner

structure Env.RootEndTransform
    (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω Ω' : Env)
    (pos : Nat) (binder : TypedBinder)
    (source target : Value) : Prop where
  get : Ω.bindings[pos]? = some (binder, source)
  output : Ω' = Ω.update pos target
  transform :
    Value.EndTransform D Δ Γ Ω.loanSet source target

theorem Env.RootEndTransform.sourceLookup {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω Ω' : Env} {pos : Nat}
    {binder : TypedBinder} {source target : Value}
    (h : Env.RootEndTransform D Δ Γ Ω Ω'
      pos binder source target) :
    Ω.lookup pos = some source := by
  unfold Env.lookup
  rw [h.get]
  rfl

theorem Env.RootEndTransform.targetLookup {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω Ω' : Env} {pos : Nat}
    {binder : TypedBinder} {source target : Value}
    (h : Env.RootEndTransform D Δ Γ Ω Ω'
      pos binder source target) :
    Ω'.lookup pos = some target := by
  rw [h.output]
  exact Env.lookup_update_self h.sourceLookup

theorem Env.RootEndTransform.lookup_ne {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω Ω' : Env} {changed pos : Nat}
    {binder : TypedBinder} {source target : Value}
    (h : Env.RootEndTransform D Δ Γ Ω Ω'
      changed binder source target)
    (hne : pos ≠ changed) :
    Ω'.lookup pos = Ω.lookup pos := by
  rw [h.output]
  exact Env.lookup_update_ne hne.symm

theorem Env.RootEndTransform.mutLoanTarget {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω Ω' : Env} {changed : Nat}
    {binder : TypedBinder} {source target : Value}
    (h : Env.RootEndTransform D Δ Γ Ω Ω'
      changed binder source target)
    {π : BC.Path} {ℓ : LoanId} {α₀ α : Lifetime}
    {τ_f : BC.Value} {τs : List BC.Value}
    (hread : EnvRead Ω π (.mutLoan ℓ α₀ α τ_f τs)) :
    ∃ (π' : BC.Path) (β : Lifetime) (τs' : List BC.Value),
      EnvRead Ω' π' (.mutLoan ℓ α₀ β τ_f τs') ∧
      π'.pos = π.pos ∧
      PathElems.branches π'.projs =
        PathElems.branches π.projs ∧
      BC.LftLe Γ (some α) (some β) ∧
      BC.Subtype D Δ.toBC Γ (latestFuture τ_f τs)
        (latestFuture τ_f τs') := by
  cases hread with
  | @base root hlook hinner =>
      by_cases hpos : π.pos = changed
      · cases hpos
        have hroot : root = source :=
          Option.some.inj
            (hlook.symm.trans h.sourceLookup)
        subst root
        obtain ⟨Q', β, τs', htarget, hbranches,
            hle, hsub⟩ :=
          h.transform.mutLoanTargets.read hinner
        exact ⟨⟨π.pos, Q'⟩, β, τs',
          .base h.targetLookup htarget, rfl,
          hbranches, hle, hsub⟩
      · exact ⟨π, α, τs,
          .base (by
            rw [h.lookup_ne hpos]
            exact hlook)
            hinner,
          rfl, rfl, .refl rfl, .refl rfl⟩

theorem Env.RootEndTransform.mutLoanOrigin {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω Ω' : Env} {changed : Nat}
    {binder : TypedBinder} {source target : Value}
    (h : Env.RootEndTransform D Δ Γ Ω Ω'
      changed binder source target)
    {π : BC.Path} {ℓ : LoanId} {α₀ β : Lifetime}
    {τ_f : BC.Value} {τs' : List BC.Value}
    (hread : EnvRead Ω' π (.mutLoan ℓ α₀ β τ_f τs')) :
    ∃ (π₀ : BC.Path) (α : Lifetime) (τs : List BC.Value),
      EnvRead Ω π₀ (.mutLoan ℓ α₀ α τ_f τs) ∧
      π₀.pos = π.pos ∧
      PathElems.branches π₀.projs =
        PathElems.branches π.projs ∧
      BC.LftLe Γ (some α) (some β) ∧
      BC.Subtype D Δ.toBC Γ (latestFuture τ_f τs)
        (latestFuture τ_f τs') := by
  cases hread with
  | @base root hlook hinner =>
      by_cases hpos : π.pos = changed
      · cases hpos
        have hroot : root = target :=
          Option.some.inj
            (hlook.symm.trans h.targetLookup)
        subst root
        obtain ⟨Q₀, α, τs, hsource, hbranches,
            hle, hsub⟩ :=
          h.transform.mutLoanOrigins.read hinner
        exact ⟨⟨π.pos, Q₀⟩, α, τs,
          .base h.sourceLookup hsource, rfl,
          hbranches, hle, hsub⟩
      · exact ⟨π, β, τs',
          .base (by
            rw [← h.lookup_ne hpos]
            exact hlook)
            hinner,
          rfl, rfl, .refl rfl, .refl rfl⟩

theorem Env.RootEndTransform.mutBorrowTarget {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω Ω' : Env} {changed : Nat}
    {binder : TypedBinder} {source target : Value}
    (h : Env.RootEndTransform D Δ Γ Ω Ω'
      changed binder source target)
    {π : BC.Path} {ℓ : LoanId} {α₀ : Lifetime}
    {α : Option Lifetime} {τ_p : BC.Value} {v_c : Value}
    (hread : EnvRead Ω π (.mutBorrow ℓ α₀ α τ_p v_c)) :
    ∃ (π' : BC.Path) (β : Option Lifetime)
      (τ'_p : BC.Value) (v'_c : Value),
      EnvRead Ω' π' (.mutBorrow ℓ α₀ β τ'_p v'_c) ∧
      π'.pos = π.pos ∧
      PathElems.borrowTrace π'.projs =
        PathElems.borrowTrace π.projs ∧
      PathElems.branches π'.projs =
        PathElems.branches π.projs ∧
      BC.LftGe Γ α β ∧ BC.Subtype D Δ.toBC Γ τ'_p τ_p := by
  cases hread with
  | @base root hlook hinner =>
      by_cases hpos : π.pos = changed
      · cases hpos
        have hroot : root = source :=
          Option.some.inj
            (hlook.symm.trans h.sourceLookup)
        subst root
        obtain ⟨Q', β, τ'_p, v'_c, htarget,
            htrace, hle, hpromise⟩ :=
          h.transform.mutBorrowTargets.read hinner
        exact ⟨⟨π.pos, Q'⟩, β, τ'_p, v'_c,
          .base h.targetLookup htarget, rfl,
          htrace,
          PathElems.branches_eq_of_borrowTrace_eq htrace,
          hle, hpromise⟩
      · exact ⟨π, α, τ_p, v_c,
          .base (by
            rw [h.lookup_ne hpos]
            exact hlook)
            hinner,
          rfl, rfl, rfl, .refl rfl, .refl rfl⟩

theorem Env.RootEndTransform.mutBorrowOrigin {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω Ω' : Env} {changed : Nat}
    {binder : TypedBinder} {source target : Value}
    (h : Env.RootEndTransform D Δ Γ Ω Ω'
      changed binder source target)
    {π : BC.Path} {ℓ : LoanId} {α₀ : Lifetime}
    {α : Option Lifetime} {τ_p : BC.Value} {v_c : Value}
    (hread : EnvRead Ω' π (.mutBorrow ℓ α₀ α τ_p v_c)) :
    ∃ (π₀ : BC.Path) (β₀ : Lifetime)
      (β : Option Lifetime) (σ_p : BC.Value) (w_c : Value),
      EnvRead Ω π₀ (.mutBorrow ℓ β₀ β σ_p w_c) ∧
      π₀.pos = π.pos ∧
      PathElems.borrowTrace π₀.projs =
        PathElems.borrowTrace π.projs ∧
      PathElems.branches π₀.projs =
        PathElems.branches π.projs := by
  cases hread with
  | @base root hlook hinner =>
      by_cases hpos : π.pos = changed
      · cases hpos
        have hroot : root = target :=
          Option.some.inj
            (hlook.symm.trans h.targetLookup)
        subst root
        obtain ⟨Q₀, β₀, β, σ_p, w_c, hsource,
            htrace⟩ :=
          h.transform.mutBorrowOrigins.read hinner
        exact ⟨⟨π.pos, Q₀⟩, β₀, β, σ_p, w_c,
          .base h.sourceLookup hsource, rfl,
          htrace,
          PathElems.branches_eq_of_borrowTrace_eq htrace⟩
      · exact ⟨π, α₀, α, τ_p, v_c,
          .base (by
            rw [← h.lookup_ne hpos]
            exact hlook)
            hinner,
          rfl, rfl, rfl⟩

theorem Env.RootEndTransform.sharedLoanTarget {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω Ω' : Env} {changed : Nat}
    {binder : TypedBinder} {source target : Value}
    (h : Env.RootEndTransform D Δ Γ Ω Ω'
      changed binder source target)
    {π : BC.Path} {ℓ : LoanId} {α : Option Lifetime}
    {v_inner : Value}
    (hread : EnvRead Ω π (.shrLoan ℓ α v_inner))
    (husable : UsableSharedLifetime Γ α) :
    ∃ (π' : BC.Path) (β : Option Lifetime)
      (v'_inner : Value),
      EnvRead Ω' π' (.shrLoan ℓ β v'_inner) ∧
      π'.pos = π.pos ∧
      PathElems.branches π'.projs =
        PathElems.branches π.projs ∧
      BC.LftLe Γ α β ∧
      (∀ {τ : BC.Value},
        SharedSubtypeVT D Δ Γ v_inner τ →
        SharedSubtypeVT D Δ Γ v'_inner τ) ∧
      (∀ {Ω'' : Env} {ρ ρ_out : BC.Path}
        {P : Projs} {capa : Capa} {out : Value},
        PlaceEval Γ Ω'' ρ v_inner P capa out ρ_out →
        (capa = .immut ∨ ∃ α, capa = .deref α) →
        ∃ out' ρ',
          PlaceEval Γ Ω'' ρ v'_inner P capa out' ρ' ∧
          (out.WellFormed D Δ Γ →
            out'.WellFormed D Δ Γ ∧
            ∀ {τ : BC.Value},
              SharedSubtypeVT D Δ Γ out τ →
              SharedSubtypeVT D Δ Γ out' τ)) := by
  cases hread with
  | @base root hlook hinner =>
      by_cases hpos : π.pos = changed
      · cases hpos
        have hroot : root = source :=
          Option.some.inj
            (hlook.symm.trans h.sourceLookup)
        subst root
        obtain ⟨Q', β, v'_inner, htarget, hbranches,
            hle, hview, hplace⟩ :=
          h.transform.sharedLoanTargets.read hinner husable
        exact ⟨⟨π.pos, Q'⟩, β, v'_inner,
          .base h.targetLookup htarget, rfl,
          hbranches, hle, hview, hplace⟩
      · exact ⟨π, α, v_inner,
          .base (by
            rw [h.lookup_ne hpos]
            exact hlook)
            hinner,
          rfl, rfl, .refl rfl, fun hview => hview,
          fun hpe hcap => ⟨_, _, hpe,
            fun hwf => ⟨hwf, fun hview => hview⟩⟩⟩

theorem Env.RootEndTransform.sharedBorrowOrigin {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω Ω' : Env} {changed : Nat}
    {binder : TypedBinder} {source target : Value}
    (h : Env.RootEndTransform D Δ Γ Ω Ω'
      changed binder source target)
    {π : BC.Path} {ℓ : LoanId} {P : Projs}
    {α₀ : Lifetime} {τ₀ : BC.Value}
    {β : Option Lifetime} {τ' : BC.Value}
    (hread : EnvRead Ω' π
      (.shrBorrow ℓ P α₀ τ₀ β τ')) :
    ∃ (π₀ : BC.Path) (α : Option Lifetime) (τ : BC.Value),
      EnvRead Ω π₀ (.shrBorrow ℓ P α₀ τ₀ α τ) ∧
      π₀.pos = π.pos ∧
      PathElems.branches π₀.projs =
        PathElems.branches π.projs ∧
      BC.LftLe Γ β α ∧
      BC.SharedSubtype D Δ.toBC Γ τ τ' := by
  cases hread with
  | @base root hlook hinner =>
      by_cases hpos : π.pos = changed
      · cases hpos
        have hroot : root = target :=
          Option.some.inj
            (hlook.symm.trans h.targetLookup)
        subst root
        obtain ⟨Q₀, α, τ, hsource, hbranches,
            hle, hsub⟩ :=
          h.transform.sharedBorrowOrigins.read hinner
        exact ⟨⟨π.pos, Q₀⟩, α, τ,
          .base h.sourceLookup hsource, rfl,
          hbranches, hle, hsub⟩
      · exact ⟨π, β, τ',
          .base (by
            rw [← h.lookup_ne hpos]
            exact hlook)
            hinner,
          rfl, rfl, .refl rfl, .refl rfl⟩

theorem Env.RootEndTransform.sharedLoanOriginOrFresh {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω Ω' : Env} {changed : Nat}
    {binder : TypedBinder} {source target : Value}
    (h : Env.RootEndTransform D Δ Γ Ω Ω'
      changed binder source target)
    {π : BC.Path} {ℓ : LoanId} {α : Option Lifetime}
    {v_inner : Value}
    (hread : EnvRead Ω' π (.shrLoan ℓ α v_inner)) :
    (∃ (π₀ : BC.Path) (β : Option Lifetime)
      (w_inner : Value),
      EnvRead Ω π₀ (.shrLoan ℓ β w_inner) ∧
      π₀.pos = π.pos ∧
      PathElems.branches π₀.projs =
        PathElems.branches π.projs) ∨
    ℓ ∉ Ω.loanSet := by
  cases hread with
  | @base root hlook hinner =>
      by_cases hpos : π.pos = changed
      · cases hpos
        have hroot : root = target :=
          Option.some.inj
            (hlook.symm.trans h.targetLookup)
        subst root
        rcases h.transform.sharedLoanOriginsOrFresh.read hinner with
          ⟨Q₀, β, w_inner, hsource, hbranches⟩ | hfresh
        · exact Or.inl ⟨⟨π.pos, Q₀⟩, β, w_inner,
            .base h.sourceLookup hsource, rfl, hbranches⟩
        · exact Or.inr hfresh
      · exact Or.inl ⟨π, α, v_inner,
          .base (by
            rw [← h.lookup_ne hpos]
            exact hlook)
            hinner,
          rfl, rfl⟩

theorem Env.RootEndTransform.sourceRootSharedLoanUnique {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω Ω' : Env} {changed : Nat}
    {binder : TypedBinder} {source target : Value}
    (h : Env.RootEndTransform D Δ Γ Ω Ω'
      changed binder source target)
    (hwf : Env.WellFormed D Δ Γ Ω) :
    source.SharedLoanUnique := by
  intro Q Q' ℓ α α' inner inner' hread hread'
  have hreadEnv : EnvRead Ω ⟨changed, Q⟩
      (.shrLoan ℓ α inner) :=
    .base h.sourceLookup hread
  have hreadEnv' : EnvRead Ω ⟨changed, Q'⟩
      (.shrLoan ℓ α' inner') :=
    .base h.sourceLookup hread'
  have hpath :=
    hwf.slUnique hreadEnv hreadEnv'
  injection hpath

theorem Env.RootEndTransform.targetRootSharedLoanUnique {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω Ω' : Env} {changed : Nat}
    {binder : TypedBinder} {source target : Value}
    (h : Env.RootEndTransform D Δ Γ Ω Ω'
      changed binder source target)
    (hwf : Env.WellFormed D Δ Γ Ω) :
    target.SharedLoanUnique :=
  h.transform.sharedLoanUnique
    (h.sourceRootSharedLoanUnique hwf)

theorem Env.RootEndTransform.slUnique {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω Ω' : Env} {changed : Nat}
    {binder : TypedBinder} {source target : Value}
    (h : Env.RootEndTransform D Δ Γ Ω Ω'
      changed binder source target)
    (hwf : Env.WellFormed D Δ Γ Ω) :
    ∀ {π π' : BC.Path} {ℓ : LoanId}
      {α α' : Option Lifetime} {v v' : Value},
      EnvRead Ω' π (.shrLoan ℓ α v) →
      EnvRead Ω' π' (.shrLoan ℓ α' v') →
      π' = π := by
  intro π π' ℓ α α' v v' hread hread'
  cases hread with
  | @base root hlook hinner =>
      cases hread' with
      | @base root' hlook' hinner' =>
          by_cases hpos : π.pos = changed
          · cases hpos
            have hroot : root = target :=
              Option.some.inj
                (hlook.symm.trans h.targetLookup)
            subst root
            by_cases hpos' : π'.pos = π.pos
            · have htargetLook :
                  Ω'.lookup π'.pos = some target := by
                rw [hpos']
                exact h.targetLookup
              have hroot' : root' = target :=
                Option.some.inj
                  (hlook'.symm.trans htargetLook)
              subst root'
              have hprojs :=
                h.targetRootSharedLoanUnique hwf
                  hinner hinner'
              cases π
              cases π'
              simp only [BC.Path.mk.injEq]
              exact ⟨hpos', hprojs⟩
            · rcases h.transform.sharedLoanOriginsOrFresh.read
                  hinner with
                ⟨Q₀, β, w, hsource, hbranches⟩ | hfresh
              · have houtside : EnvRead Ω π'
                    (.shrLoan ℓ α' v') :=
                  .base (by
                    rw [← h.lookup_ne hpos']
                    exact hlook')
                    hinner'
                have hsourcePath :=
                  hwf.slUnique
                    (EnvRead.base
                      (π := ⟨π.pos, Q₀⟩)
                      h.sourceLookup hsource)
                    houtside
                have hposEq :=
                  congrArg BC.Path.pos hsourcePath
                exact (hpos' hposEq).elim
              · have hmem : ℓ ∈ Ω.loanSet :=
                  (EnvRead.base (by
                    rw [← h.lookup_ne hpos']
                    exact hlook') hinner').loanSet_subset
                    (by simp [Value.loanSet, Value.loans])
                exact (hfresh hmem).elim
          · by_cases hpos' : π'.pos = changed
            · cases hpos'
              have hroot' : root' = target :=
                Option.some.inj
                  (hlook'.symm.trans h.targetLookup)
              subst root'
              rcases h.transform.sharedLoanOriginsOrFresh.read
                    hinner' with
                  ⟨Q₀, β, w, hsource, hbranches⟩ | hfresh
              · have houtside : EnvRead Ω π
                    (.shrLoan ℓ α v) :=
                  .base (by
                    rw [← h.lookup_ne hpos]
                    exact hlook)
                    hinner
                have hsourcePath :=
                  hwf.slUnique houtside
                    (EnvRead.base
                      (π := ⟨π'.pos, Q₀⟩)
                      h.sourceLookup hsource)
                have hposEq :=
                  congrArg BC.Path.pos hsourcePath
                exact (hpos hposEq.symm).elim
              · have hmem : ℓ ∈ Ω.loanSet :=
                  (EnvRead.base (by
                    rw [← h.lookup_ne hpos]
                    exact hlook) hinner).loanSet_subset
                    (by simp [Value.loanSet, Value.loans])
                exact (hfresh hmem).elim
            · have hreadSource : EnvRead Ω π
                  (.shrLoan ℓ α v) :=
                .base (by
                  rw [← h.lookup_ne hpos]
                  exact hlook)
                  hinner
              have hreadSource' : EnvRead Ω π'
                  (.shrLoan ℓ α' v') :=
                .base (by
                  rw [← h.lookup_ne hpos']
                  exact hlook')
                  hinner'
              exact hwf.slUnique hreadSource hreadSource'

theorem Env.RootEndTransform.mlUnique {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω Ω' : Env} {changed : Nat}
    {binder : TypedBinder} {source target : Value}
    (h : Env.RootEndTransform D Δ Γ Ω Ω'
      changed binder source target)
    (hwf : Env.WellFormed D Δ Γ Ω) :
    ∀ {π π' : BC.Path} {ℓ : LoanId}
      {α₀ α α'₀ α' : Lifetime} {τ_f τ'_f : BC.Value}
      {τs τs' : List BC.Value},
      EnvRead Ω' π (.mutLoan ℓ α₀ α τ_f τs) →
      EnvRead Ω' π' (.mutLoan ℓ α'₀ α' τ'_f τs') →
      π' = π := by
  intro π π' ℓ α₀ α α'₀ α' τ_f τ'_f τs τs'
    hread hread'
  obtain ⟨π₀, β, σs, hsource, hpos,
      hbranches, hle, hsub⟩ :=
    h.mutLoanOrigin hread
  obtain ⟨π₁, β', σs', hsource', hpos',
      hbranches', hle', hsub'⟩ :=
    h.mutLoanOrigin hread'
  have hsourceEq : π₁ = π₀ :=
    hwf.mlUnique hsource hsource'
  have htargetPos : π.pos = π'.pos := by
    rw [← hpos, ← hpos']
    exact congrArg BC.Path.pos hsourceEq |>.symm
  have htargetBranches :
      PathElems.branches π.projs =
        PathElems.branches π'.projs := by
    rw [← hbranches, ← hbranches']
    exact congrArg
      (fun path => PathElems.branches path.projs)
      hsourceEq |>.symm
  exact EnvRead.mutLoan_paths_eq_of_branches
    hread hread' htargetPos htargetBranches

theorem Env.RootEndTransform.mbUnique {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω Ω' : Env} {changed : Nat}
    {binder : TypedBinder} {source target : Value}
    (h : Env.RootEndTransform D Δ Γ Ω Ω'
      changed binder source target)
    (hwf : Env.WellFormed D Δ Γ Ω) :
    ∀ {π π' : BC.Path} {ℓ : LoanId}
      {α₀ α'₀ : Lifetime} {α α' : Option Lifetime}
      {τ_p τ'_p : BC.Value} {v v' : Value},
      EnvRead Ω' π (.mutBorrow ℓ α₀ α τ_p v) →
      EnvRead Ω' π' (.mutBorrow ℓ α'₀ α' τ'_p v') →
      π' = π := by
  intro π π' ℓ α₀ α'₀ α α' τ_p τ'_p v v'
    hread hread'
  obtain ⟨π₀, β₀, β, σ_p, w, hsource, hpos,
      htrace, hbranches⟩ :=
    h.mutBorrowOrigin hread
  obtain ⟨π₁, β'₀, β', σ'_p, w', hsource', hpos',
      htrace', hbranches'⟩ :=
    h.mutBorrowOrigin hread'
  have hsourceEq : π₁ = π₀ :=
    hwf.mbUnique hsource hsource'
  have htargetPos : π.pos = π'.pos := by
    rw [← hpos, ← hpos']
    exact congrArg BC.Path.pos hsourceEq |>.symm
  have htargetTrace :
      PathElems.borrowTrace π'.projs =
        PathElems.borrowTrace π.projs := by
    calc
      PathElems.borrowTrace π'.projs =
          PathElems.borrowTrace π₁.projs := htrace'.symm
      _ = PathElems.borrowTrace π₀.projs :=
        congrArg
          (fun path => PathElems.borrowTrace path.projs)
          hsourceEq
      _ = PathElems.borrowTrace π.projs := htrace
  exact EnvRead.mutBorrow_paths_eq_of_trace
    hread hread' htargetPos htargetTrace

theorem Env.RootEndTransform.mlToMb (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω Ω' : Env} {changed : Nat}
    {binder : TypedBinder} {source target : Value}
    (h : Env.RootEndTransform D Δ Γ Ω Ω'
      changed binder source target)
    (hwf : Env.WellFormed D Δ Γ Ω) :
    ∀ {π_l' : BC.Path} {ℓ : LoanId}
      {α_l₀ α_l' : Lifetime} {τ_f : BC.Value}
      {τs' : List BC.Value},
      EnvRead Ω' π_l'
        (.mutLoan ℓ α_l₀ α_l' τ_f τs') →
      ∃ (π_b' : BC.Path) (α_b₀ : Lifetime)
        (α_b' : Option Lifetime) (τ_p' : BC.Value)
        (v_c' : Value),
        EnvRead Ω' π_b'
          (.mutBorrow ℓ α_b₀ α_b' τ_p' v_c') ∧
        BC.Path.Disjoint π_l' π_b' ∧
        relatedMutb D Δ Γ α_l₀ α_b₀ τ_f τ_p' := by
  intro π_l' ℓ α_l₀ α_l' τ_f τs' hloan'
  obtain ⟨π_l, α_l, τs, hloan, hposLoan,
      hbranchesLoan, hleLoan, hfuture⟩ :=
    h.mutLoanOrigin hloan'
  obtain ⟨π_b, α_b₀, α_b, τ_p, v_c,
      hborrow, hdisjoint, hrelated⟩ :=
    hwf.mlToMb hloan
  obtain ⟨π_b', α_b', τ_p', v_c',
      hborrow', hposBorrow, htraceBorrow,
      hbranchesBorrow, hleBorrow, hpromise⟩ :=
    h.mutBorrowTarget hborrow
  have hdisjoint' : BC.Path.Disjoint π_l' π_b' :=
    BC.Path.disjoint_of_transport hdisjoint hloan hborrow
      hposLoan.symm hposBorrow
      hbranchesLoan.symm hbranchesBorrow
  exact ⟨π_b', α_b₀, α_b', τ_p', v_c', hborrow',
    hdisjoint', hrelated.1,
    BC.Subtype.trans hD
      ((BC.Subtype.wellFormed_compat hD hpromise).1.mpr
        (hwf.readValue hborrow).2.2.2)
      hpromise hrelated.2⟩

theorem Env.RootEndTransform.mbToMl (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω Ω' : Env} {changed : Nat}
    {binder : TypedBinder} {source target : Value}
    (h : Env.RootEndTransform D Δ Γ Ω Ω'
      changed binder source target)
    (hwf : Env.WellFormed D Δ Γ Ω) :
    ∀ {π_b' : BC.Path} {ℓ : LoanId}
      {α_b₀ : Lifetime} {α_b' : Option Lifetime}
      {τ_p' : BC.Value} {v_c' : Value},
      EnvRead Ω' π_b'
        (.mutBorrow ℓ α_b₀ α_b' τ_p' v_c') →
      ∃ (π_l' : BC.Path) (α_l₀ α_l' : Lifetime)
        (τ_f : BC.Value) (τs' : List BC.Value),
        EnvRead Ω' π_l'
          (.mutLoan ℓ α_l₀ α_l' τ_f τs') ∧
        BC.Path.Disjoint π_l' π_b' ∧
        relatedMutb D Δ Γ α_l₀ α_b₀ τ_f τ_p' := by
  intro π_b' ℓ α_b₀ α_b' τ_p' v_c' hborrow'
  obtain ⟨π_b, β₀, β, σ_p, w_c, hborrow,
      hposBorrow, htraceBorrow, hbranchesBorrow⟩ :=
    h.mutBorrowOrigin hborrow'
  obtain ⟨π_l, α_l₀, α_l, τ_f, τs,
      hloan, hdisjoint, hrelated⟩ :=
    hwf.mbToMl hborrow
  obtain ⟨π_b'', β', σ'_p, w'_c, hborrow'',
      hposBorrow', htraceBorrow', hbranchesBorrow',
      hleBorrow, hpromise⟩ :=
    h.mutBorrowTarget hborrow
  have hborrowEq : π_b' = π_b'' :=
    h.mbUnique hwf hborrow'' hborrow'
  subst π_b''
  have hborrowValue := EnvRead.det hborrow'' hborrow'
  injection hborrowValue
  subst_vars
  obtain ⟨π_l', α_l', τs', hloan',
      hposLoan, hbranchesLoan, hleLoan, hfuture⟩ :=
    h.mutLoanTarget hloan
  have hdisjoint' : BC.Path.Disjoint π_l' π_b' :=
    BC.Path.disjoint_of_transport hdisjoint hloan hborrow
      hposLoan hposBorrow.symm
      hbranchesLoan hbranchesBorrow.symm
  exact ⟨π_l', α_l₀, α_l', τ_f, τs', hloan',
    hdisjoint', hrelated.1,
    BC.Subtype.trans hD
      ((BC.Subtype.wellFormed_compat hD hpromise).1.mpr
        (hwf.readValue hborrow).2.2.2)
      hpromise hrelated.2⟩


end BorrowCheck.LLBCA
