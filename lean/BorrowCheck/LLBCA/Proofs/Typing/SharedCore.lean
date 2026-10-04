module

public import BorrowCheck.LLBCA.Proofs.Sim.Rvalue.SharedAccessHelpers

@[expose] public section

namespace BorrowCheck.LLBCA

/-- The strongest local shared view: initial lifetimes and base promises,
    with transparent retained values, actual literals and constructor information.
    Symbolic identities and conditional guards/bits/alternatives are retained. -/
def Value.sharedCore : Value → BC.Value
  | .lit none l => .lit (.val l.lit)
  | .lit (some (s, _)) l => .symbolic s (.val l.lit)
  | .var a _ => .var a
  | .tuple vs => .tuple (vs.map Value.sharedCore)
  | .box c => .box c.sharedCore
  | .mutBorrow _ a₀ _ p c => .mutBorrow (some a₀) p c.sharedCore
  | .cyclicMutBorrow _ α p c _ => .mutBorrow α p c
  | .shrBorrow _ _ a₀ initial _ _ => .shrBorrow (some a₀) initial
  | .deadMutBorrow α p c none => .mutBorrow α p c
  | .deadShrBorrow α τ none => .shrBorrow α τ
  | .deadMutBorrow _ _ _ (some c) | .deadShrBorrow _ _ (some c) => c.sharedCore
  | .mutLoan _ _ a₀ _ f _ => .mutLoan (some a₀) f
  | .virtualMutLoan _ _ c _ _ | .fakeMutLoan _ c | .shrLoan _ _ _ c => c.sharedCore
  | .cyclicMutLoan _ _ _ f _ => f
  | .resBorrow _ _ a₀ _ p _ b₀ _ f => .resBorrow (some a₀) p (some b₀) f
  | .resLoan _ _ a₀ _ p c _ b₀ _ f _ => .resLoan (some a₀) p c.sharedCore (some b₀) f
  | .cyclicResBorrow _ b₀ _ f p _ => .mutBorrow (some b₀) f p
  | .cyclicResLoan _ _ b₀ _ f _ _ => .mutLoan (some b₀) f
  | .activatedResLoan _ _ _ _ _ c | .activatedResBorrow _ _ _ _ c => c.sharedCore
  | .adt T n _ _ args vs => .cons T n args (vs.map Value.sharedCore)
  | .bot none τ => .bot τ
  | .bot (some c) _ => c.sharedCore
  | .ifThenElse s b c τ =>
      if b then .ifThenElse s c.sharedCore τ else .ifThenElse s τ c.sharedCore
termination_by v => sizeOf v

/-- Both sides of a compatibility from a well-formed type resolve compatibly. -/
private theorem compat_resolve_of_compat {D : BC.DeclCtx} (hD : D.WellFormed)
    {Δ : BC.TyVarCtx} (S : SymbolFacts) {τ τ' : BC.Value} (hw : τ.WellFormed D Δ)
    (hc : BC.Compat D τ τ') : BC.Compat D (S.resolve τ) (S.resolve τ') :=
  S.compat_resolve_both hw ((BC.Compat.wellFormed_iff hD hc).mp hw) hc

/-- A resolved shared comparison followed by a compatibility out of its
    well-formed target gives a compatibility between the resolved endpoints. -/
private theorem compat_resolve_chain {D : BC.DeclCtx} (hD : D.WellFormed)
    {Δ : BC.TyVarCtx} {Γ : BC.LftCtx} {S : SymbolFacts} {a b c : BC.Value}
    (h : ResolvedSharedSubtype D Δ Γ S a b) (hb : b.WellFormed D Δ)
    (hbc : BC.Compat D b c) : BC.Compat D (S.resolve a) (S.resolve c) :=
  (BC.SharedSubtype.toCompat_target hD h (S.wellFormed_resolve hD hb)).trans
    (compat_resolve_of_compat hD S hb hbc)

/-- The shared core lies below the BC view of a well-formed value once both
    sides are resolved by the value's symbol facts: a shared borrow's stored
    initial view is related to its current view only after resolution. -/
theorem Value.sharedCore_toBC
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {S : SymbolFacts} {Α : BC.LftSet}
    {allow : Bool} {v : Value}
    (hD : D.WellFormed) (hw : v.WellFormed D Δ Γ S Α allow) :
    ResolvedSharedSubtype D Δ.toBC Γ S v.sharedCore v.toBC := by
  cases v with
  | lit q lv =>
      refine .of_sharedSubtype_target hD ?_ hw.toBC
      have hscalar : BC.SharedSubtype D Δ.toBC Γ
          (.lit (.val lv.lit)) (.lit lv.toBC) := by
        obtain ⟨transparent, lit⟩ := lv
        cases transparent with
        | false => exact .literalValue rfl rfl
        | true => exact .refl rfl
      cases q with
      | none =>
          simp only [Value.sharedCore, Value.toBC]
          exact hscalar
      | some tag =>
          rcases tag with ⟨s, vis⟩
          cases vis with
          | false =>
              simp only [Value.sharedCore, Value.toBC]
              exact .transRule (.symbolicElim rfl rfl) hscalar
          | true =>
              simp only [Value.sharedCore, Value.toBC]
              exact .symbolicSubtype rfl rfl hscalar
  | var | cyclicMutBorrow =>
      simp only [Value.sharedCore, Value.toBC]
      exact .refl rfl
  | box c =>
      unfold ResolvedSharedSubtype
      simp only [Value.sharedCore, Value.toBC, SymbolFacts.resolve]
      exact .box rfl rfl (c.sharedCore_toBC hD hw)
  | tuple vs =>
      unfold ResolvedSharedSubtype
      simp only [Value.sharedCore, Value.toBC, SymbolFacts.resolve, List.map_map]
      refine .tuple rfl rfl (by simp) ?_
      intro i hi
      have hiv : i < vs.length := by simpa only [List.length_map] using hi
      simpa only [ResolvedSharedSubtype, List.getElem_map, Function.comp] using
        (vs[i].sharedCore_toBC hD (Values.WellFormed.get hw i hiv))
  | mutBorrow ℓ a₀ α p c =>
      unfold ResolvedSharedSubtype
      simp only [Value.sharedCore, Value.toBC, SymbolFacts.resolve]
      exact .mutBorrow rfl rfl hw.1 (.refl rfl) (c.sharedCore_toBC hD hw.2.2.1)
  | shrBorrow ℓ P a₀ initial α current =>
      unfold ResolvedSharedSubtype
      simp only [Value.sharedCore, Value.toBC, SymbolFacts.resolve]
      exact .shrBorrow rfl rfl hw.1 hw.2.1
  | deadMutBorrow α p c child =>
      cases child with
      | none =>
          simp only [Value.sharedCore, Value.toBC]
          exact .refl rfl
      | some child =>
          simp only [Value.sharedCore, Value.toBC]
          have hwc := hw.2.2.2.2.1.toBC
          have hi := child.sharedCore_toBC hD hw.2.2.2.2.1
          exact BC.SharedSubtype.transRule hi
            (ResolvedSharedSubtype.of_sharedSubtype hD S (hw.2.2.1.toShared hD hwc) hwc)
  | deadShrBorrow α τ child =>
      cases child with
      | none =>
          simp only [Value.sharedCore, Value.toBC]
          exact .refl rfl
      | some child =>
          simp only [Value.sharedCore, Value.toBC]
          have hwc := hw.2.2.2.1.toBC
          have hi := child.sharedCore_toBC hD hw.2.2.2.1
          have hc := compat_resolve_chain hD hi hwc hw.2.1
          unfold ResolvedSharedSubtype
          simp only [SymbolFacts.resolve] at hc ⊢
          exact .shrBorrowDeadRight rfl hw.1 hc
  | mutLoan vis ℓ a₀ a f ts =>
      refine .of_sharedSubtype_target hD ?_ hw.toBC
      have hf := (hw.2.2.1.mem_subtype (latestFuture_mem f ts)).toShared hD hw.2.2.2.1
      cases vis with
      | true =>
          simp only [Value.sharedCore, Value.toBC]
          exact .mutLoan rfl rfl hw.1 hf
      | false =>
          simp only [Value.sharedCore, Value.toBC]
          exact .mutLoanDeadLeft rfl rfl ((hw.2.1 rfl).leDead hw.1) hf
  | cyclicMutLoan vis ℓ α f ts =>
      refine .of_sharedSubtype_target hD ?_ hw.toBC
      have hf := (hw.2.1.mem_subtype (latestFuture_mem f ts)).toShared hD hw.2.2.1
      cases vis with
      | true =>
          simp only [Value.sharedCore, Value.toBC]
          exact .mutLoanRight rfl rfl (hf.mono (BC.Ctx.Le.kill_self Γ α))
      | false =>
          simp only [Value.sharedCore, Value.toBC]
          exact hf
  | virtualMutLoan a₀ a child f ts =>
      simp only [Value.sharedCore, Value.toBC]
      have hwc := hw.1.toBC
      have hi := child.sharedCore_toBC hD hw.1
      have hf := (hw.2.2.2.1.mem_subtype (latestFuture_mem f ts)).toShared hD hw.2.2.2.2.2.1
      have ht := hw.2.2.1.toShared hD hwc
      unfold ResolvedSharedSubtype
      simp only [SymbolFacts.resolve]
      exact .mutLoanRight rfl rfl
        (.transRule (hi.mono (BC.Ctx.Le.kill_self Γ (some a)))
          (ResolvedSharedSubtype.of_sharedSubtype hD S
            (.transRule (ht.mono (BC.Ctx.Le.kill_le hw.2.1))
              (hf.mono (BC.Ctx.Le.kill_self Γ (some a)))) hwc))
  | fakeMutLoan α child =>
      unfold ResolvedSharedSubtype
      simp only [Value.sharedCore, Value.toBC, SymbolFacts.resolve]
      exact .mutLoanRight rfl rfl
        ((child.sharedCore_toBC hD hw).mono (BC.Ctx.Le.kill_self Γ α))
  | shrLoan vis ℓ α child =>
      have hi := child.sharedCore_toBC hD hw.2
      cases vis with
      | false =>
          simp only [Value.sharedCore, Value.toBC]
          exact hi
      | true =>
          unfold ResolvedSharedSubtype
          simp only [Value.sharedCore, Value.toBC, SymbolFacts.resolve]
          exact .shrLoanRight rfl rfl hi
  | activatedResBorrow α p β f child =>
      simp only [Value.sharedCore, Value.toBC]
      have hwc := hw.2.1.toBC
      have hi := child.sharedCore_toBC hD hw.2.1
      have ht := hw.2.2.toShared hD hwc
      exact BC.SharedSubtype.transRule hi
        (ResolvedSharedSubtype.of_sharedSubtype hD S
          (.transRule ht
            (.transRule (.resBorrowDeadRight rfl rfl .empty)
              (.resBorrow rfl rfl (.deadLe .empty) (.refl rfl) (.refl rfl) (.refl rfl)))) hwc)
  | activatedResLoan α p c β f child =>
      simp only [Value.sharedCore, Value.toBC]
      have hwc := hw.2.2.1.toBC
      have hi := child.sharedCore_toBC hD hw.2.2.1
      have ht := hw.2.2.2.toShared hD hwc
      have hh := BC.Value.WellFormed.resLoan_iff.mp hw.2.1
      exact BC.SharedSubtype.transRule hi
        (ResolvedSharedSubtype.of_sharedSubtype hD S
          (.transRule ht (.resLoanDeadRight rfl rfl hw.1 hh.1 (hh.1.symm.trans hh.2.1))) hwc)
  | resBorrow res_b ℓ a₀ a p ts b₀ β f =>
      refine .of_sharedSubtype_target hD ?_ hw.toBC
      have hp := (hw.2.2.2.2.1.mem_subtype (latestFuture_mem p ts)).toShared hD
        hw.2.2.2.2.2.2.1
      cases res_b with
      | false =>
          simp only [Value.sharedCore, Value.toBC]
          exact .transRule (.resBorrow rfl rfl hw.1 hw.2.1 hp (.refl rfl))
            (.resBorrowActivate rfl rfl (hw.2.2.2.1 rfl))
      | true =>
          simp only [Value.sharedCore, Value.toBC]
          exact .resBorrow rfl rfl hw.1 hw.2.1 hp (.refl rfl)
  | cyclicResBorrow ℓ b₀ β f p ts =>
      refine .of_sharedSubtype_target hD ?_ hw.toBC
      simp only [Value.sharedCore, Value.toBC]
      have hp := (hw.2.2.1.mem_subtype (latestFuture_mem p ts)).toShared hD hw.2.2.2.2.1
      exact .mutBorrow rfl rfl hw.1 (.refl rfl) hp
  | resLoan res ℓ a₀ α p child vis b₀ β f ts =>
      have hwt := hw.toBC
      have hi := child.sharedCore_toBC hD hw.2.2.2.1
      have hwf := hw.2.2.2.2.2.2.2.2.2.2.1
      have hf := (hw.2.2.2.2.2.2.1.mem_subtype (latestFuture_mem f ts)).toShared hD hwf
      cases res with
      | true =>
          unfold ResolvedSharedSubtype
          simp only [Value.sharedCore, Value.toBC, SymbolFacts.resolve]
          exact .resLoan rfl rfl hw.1 hw.2.1 (.refl rfl) hi
            (ResolvedSharedSubtype.of_sharedSubtype hD S hf hwf)
      | false =>
          have hp := hw.2.2.2.2.1
          have hpf := hw.2.2.2.2.2.1
          have hhead : ResolvedSharedSubtype D Δ.toBC Γ S
              (.resLoan (some a₀) p child.sharedCore (some b₀) f)
              (.resLoan none p child.toBC (some b₀) f) := by
            unfold ResolvedSharedSubtype
            simp only [SymbolFacts.resolve]
            exact .resLoan rfl rfl (.deadLe .empty) (.refl rfl) (.refl rfl) hi (.refl rfl)
          have hloan : BC.SharedSubtype D Δ.toBC Γ
              (.resLoan none p child.toBC (some b₀) f)
              (.mutLoan β (latestFuture f ts)) :=
            .transRule (.resLoanActivate rfl rfl .empty hp.symm (hp.trans hpf))
              (.mutLoan rfl rfl hw.2.1 hf)
          cases vis with
          | true =>
              simp only [Value.sharedCore, Value.toBC] at hwt ⊢
              exact BC.SharedSubtype.transRule hhead
                (ResolvedSharedSubtype.of_sharedSubtype_target hD hloan hwt)
          | false =>
              simp only [Value.sharedCore, Value.toBC] at hwt ⊢
              exact BC.SharedSubtype.transRule hhead
                (ResolvedSharedSubtype.of_sharedSubtype_target hD
                  (.transRule hloan
                    (.mutLoanDeadLeft rfl rfl (hw.2.2.2.2.2.2.2.2.1 rfl) (.refl rfl))) hwt)
  | cyclicResLoan vis ℓ b₀ β f ts child =>
      refine .of_sharedSubtype_target hD ?_ hw.toBC
      have hf := (hw.2.2.1.mem_subtype (latestFuture_mem f ts)).toShared hD hw.2.2.2.2.2.1
      cases vis with
      | true =>
          simp only [Value.sharedCore, Value.toBC]
          exact .mutLoan rfl rfl hw.1 hf
      | false =>
          simp only [Value.sharedCore, Value.toBC]
          exact .mutLoanDeadLeft rfl rfl ((hw.2.1 rfl).leDead hw.1) hf
  | adt T n cons as args vs =>
      have hwt := hw.toBC
      have hcore : ResolvedSharedSubtype D Δ.toBC Γ S
          (.cons T n args (vs.map Value.sharedCore)) (.cons T n args (vs.map Value.toBC)) := by
        unfold ResolvedSharedSubtype
        simp only [SymbolFacts.resolve, List.map_map]
        refine .cons rfl rfl rfl (fun _ _ => .refl rfl) (by simp) ?_
        intro i hi
        have hiv : i < vs.length := by simpa only [List.length_map] using hi
        simpa only [ResolvedSharedSubtype, List.getElem_map, Function.comp] using
          (vs[i].sharedCore_toBC hD (Values.WellFormed.get hw.2.1 i hiv))
      cases cons with
      | true => simpa only [Value.sharedCore, Value.toBC] using hcore
      | false =>
          obtain ⟨⟨Td, hT, hshape, hαs, hτs, hc, hfields⟩, hvalues, hhead⟩ := hw
          cases as with
          | none => cases hshape.mpr rfl
          | some as =>
              obtain ⟨hlen, hcompat, htyped⟩ := hfields (Td.fieldTypes n as args) rfl
              simp only [Value.sharedCore, Value.toBC] at hwt ⊢
              have hraw : BC.SharedSubtype D Δ.toBC Γ
                  (.cons T n args (vs.map Value.toBC)) (.adt T as args) := by
                refine .consAdt rfl rfl hT (hαs _ rfl) rfl
                  (fun _ _ => .refl rfl) hc rfl (by simpa using hlen) ?_
                intro i hi
                have hiv : i < vs.length := by simpa only [List.length_map] using hi
                simpa only [List.getElem_map] using
                  (htyped rfl i hiv (by omega)).toShared hD
                    (Values.WellFormed.get hvalues i hiv).toBC
              exact BC.SharedSubtype.transRule hcore
                (ResolvedSharedSubtype.of_sharedSubtype_target hD hraw hwt)
  | bot child τ =>
      cases child with
      | none =>
          simp only [Value.sharedCore, Value.toBC]
          exact .refl rfl
      | some child =>
          simp only [Value.sharedCore, Value.toBC]
          have hwc := hw.2.2.1.toBC
          have hi := child.sharedCore_toBC hD hw.2.2.1
          unfold ResolvedSharedSubtype
          simp only [SymbolFacts.resolve]
          exact .bot rfl rfl
            ((BC.SharedSubtype.toCompat_target hD hi (S.wellFormed_resolve hD hwc)).trans
              ((S.compat_resolve hwc).symm.trans hw.2.1))
  | ifThenElse s b child τ =>
      have hi := child.sharedCore_toBC hD hw.1
      cases b with
      | false =>
          simp only [Value.sharedCore, Value.toBC, Bool.false_eq_true, if_false]
          unfold ResolvedSharedSubtype
          simp only [SymbolFacts.resolve]
          cases hg : SymbolFacts.guard S s with
          | none => exact .ifThenElse rfl rfl (.refl rfl) hi
          | some g =>
              cases g with
              | true => exact .refl rfl
              | false => exact hi
      | true =>
          simp only [Value.sharedCore, Value.toBC, if_true]
          unfold ResolvedSharedSubtype
          simp only [SymbolFacts.resolve]
          cases hg : SymbolFacts.guard S s with
          | none => exact .ifThenElse rfl rfl hi (.refl rfl)
          | some g =>
              cases g with
              | true => exact hi
              | false => exact .refl rfl
termination_by sizeOf v
decreasing_by
  all_goals
    remove_invImage_assumptions
    subst_vars
    simp_wf <;> first
    | omega
    | have hsize := List.sizeOf_lt_of_mem (List.getElem_mem hiv)
      omega

/-- The shared core of a value lies below every shared view of it, once both
    sides are resolved by the symbol facts the view is checked under. -/
theorem SharedSubtypeVT.sharedCore
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {S : SymbolFacts}
    {v : Value} {τ : BC.Value} (h : SharedSubtypeVT D Δ Γ S v τ)
    (hD : D.WellFormed) {Γ₀ : BC.LftCtx} {Α : BC.LftSet} {allow : Bool}
    (hw : v.WellFormed D Δ Γ₀ S Α allow) (hΓ : BC.Ctx.Le Γ₀ Γ) :
    ResolvedSharedSubtype D Δ.toBC Γ S v.sharedCore τ := by
  induction h generalizing Γ₀ Α allow with
  | lit hv ht hsub =>
      subst hv; subst ht
      simp only [Value.sharedCore]
      exact hsub
  | var hv ht =>
      subst hv; subst ht
      simp only [Value.sharedCore]
      exact .refl rfl
  | tuple hv ht hlen hs ih =>
      subst hv; subst ht
      unfold ResolvedSharedSubtype
      simp only [Value.sharedCore, SymbolFacts.resolve, List.map_map]
      refine .tuple rfl rfl (by simpa using hlen) ?_
      intro i hi
      have hiv := hi
      simp only [List.length_map] at hiv
      simpa only [ResolvedSharedSubtype, List.getElem_map, Function.comp] using
        ih i hiv (Values.WellFormed.get hw i hiv) hΓ
  | box hv ht hs ih =>
      subst hv; subst ht
      unfold ResolvedSharedSubtype
      simp only [Value.sharedCore, SymbolFacts.resolve]
      exact .box rfl rfl (ih hw hΓ)
  | mutBorrow hv ht hα hp hs ih =>
      subst hv; subst ht
      unfold ResolvedSharedSubtype
      simp only [Value.sharedCore, SymbolFacts.resolve]
      exact .mutBorrow rfl rfl hα (compat_resolve_of_compat hD _ hw.2.2.2 hp) (ih hw.2.2.1 hΓ)
  | cyclicMutBorrow hv ht hα hp hs _ =>
      subst hv; subst ht
      unfold ResolvedSharedSubtype
      simp only [Value.sharedCore, SymbolFacts.resolve]
      exact .mutBorrow rfl rfl hα (compat_resolve_of_compat hD _ hw.2.2.2.2.1 hp) hs
  | shrBorrow hv ht hα hs _ =>
      subst hv; subst ht
      unfold ResolvedSharedSubtype
      simp only [Value.sharedCore, SymbolFacts.resolve]
      exact .shrBorrow rfl rfl hα hs
  | deadMutBorrow hv ht hα hp hs hwt =>
      subst hv; subst ht
      have hwv := hw.toBC
      simp only [Value.toBC] at hwv
      have hwp := (BC.Value.WellFormed.mutBorrow_iff.mp hwv).2.1
      have hcore := (Value.sharedCore_toBC hD hw).mono hΓ
      simp only [Value.toBC] at hcore
      refine BC.SharedSubtype.transRule hcore ?_
      simp only [SymbolFacts.resolve]
      exact .mutBorrow rfl rfl hα (compat_resolve_of_compat hD _ hwp hp) hs
  | deadShrBorrow hv ht hα hs hwt =>
      subst hv; subst ht
      have hcore := (Value.sharedCore_toBC hD hw).mono hΓ
      simp only [Value.toBC] at hcore
      refine BC.SharedSubtype.transRule hcore ?_
      simp only [SymbolFacts.resolve]
      exact .shrBorrow rfl rfl hα hs
  | deadMutBorrowSkip hv hs ih =>
      subst hv
      simpa only [Value.sharedCore] using ih hw.2.2.2.2.1 hΓ
  | deadShrBorrowSkip hv hs ih =>
      subst hv
      simpa only [Value.sharedCore] using ih hw.2.2.2.1 hΓ
  | virtualMutLoanSkip hv hs ih =>
      subst hv
      simpa only [Value.sharedCore] using ih hw.1 hΓ
  | fakeMutLoanSkip hv hs ih =>
      subst hv
      simpa only [Value.sharedCore] using ih hw hΓ
  | shrLoanLeft hv hs ih =>
      subst hv
      simpa only [Value.sharedCore] using ih hw.2 hΓ
  | botEnter hv hs ih =>
      subst hv
      simpa only [Value.sharedCore] using ih hw.2.2.1 hΓ
  | activatedResLoanSkip hv hs ih =>
      subst hv
      simpa only [Value.sharedCore] using ih hw.2.2.1 hΓ
  | activatedResBorrowSkip hv hs ih =>
      subst hv
      simpa only [Value.sharedCore] using ih hw.2.1 hΓ
  | mutLoanRight ht hs ih =>
      subst ht
      unfold ResolvedSharedSubtype
      simp only [SymbolFacts.resolve]
      exact .mutLoanRight rfl rfl (ih hw (hΓ.trans (BC.Ctx.Le.kill_self _ _)))
  | shrLoanRight ht hs ih =>
      subst ht
      unfold ResolvedSharedSubtype
      simp only [SymbolFacts.resolve]
      exact .shrLoanRight rfl rfl (ih hw hΓ)
  | mutBorrowDeadRight ht hd hc =>
      subst ht
      have hc' := compat_resolve_chain hD (Value.sharedCore_toBC hD hw) hw.toBC hc
      unfold ResolvedSharedSubtype
      simp only [SymbolFacts.resolve] at hc' ⊢
      exact .mutBorrowDeadRight rfl hd hc'
  | shrBorrowDeadRight ht hd hc =>
      subst ht
      have hc' := compat_resolve_chain hD (Value.sharedCore_toBC hD hw) hw.toBC hc
      unfold ResolvedSharedSubtype
      simp only [SymbolFacts.resolve] at hc' ⊢
      exact .shrBorrowDeadRight rfl hd hc'
  | bot ht hc =>
      subst ht
      have hwv := hw.toBC
      have hc' := compat_resolve_chain hD (Value.sharedCore_toBC hD hw) hwv hc
      have hwb := (BC.Compat.wellFormed_iff hD hc).mp hwv
      unfold ResolvedSharedSubtype
      simp only [SymbolFacts.resolve]
      exact .bot rfl rfl (hc'.trans (SymbolFacts.compat_resolve _ hwb).symm)
  | resBorrowDeadRight ht hi ih =>
      subst ht
      refine BC.SharedSubtype.transRule (ih hw hΓ) ?_
      simp only [SymbolFacts.resolve]
      exact .transRule (.resBorrowDeadRight rfl rfl .empty)
        (.resBorrow rfl rfl (.deadLe .empty) (.refl rfl) (.refl rfl) (.refl rfl))
  | activatedResBorrow hv ht hi ih =>
      subst hv; subst ht
      simp only [Value.sharedCore]
      refine BC.SharedSubtype.transRule (ih hw.2.1 hΓ) ?_
      simp only [SymbolFacts.resolve]
      exact .transRule (.resBorrowDeadRight rfl rfl .empty)
        (.resBorrow rfl rfl (.deadLe .empty) (.refl rfl) (.refl rfl) (.refl rfl))
  | resLoanDeadRight ht hd hp hf hi ih =>
      subst ht
      have hwF := BC.Value.WellFormed.mutLoan_iff.mp (SharedSubtypeVT.wellFormed hD hw hi)
      have hwC := (BC.Compat.wellFormed_iff hD hf).mpr hwF
      have hwP := (BC.Compat.wellFormed_iff hD hp).mpr hwC
      refine BC.SharedSubtype.transRule (ih hw hΓ) ?_
      simp only [SymbolFacts.resolve]
      exact .resLoanDeadRight rfl rfl hd (compat_resolve_of_compat hD _ hwP hp)
        (compat_resolve_of_compat hD _ hwC hf)
  | mutLoan hv hα hm hs _ =>
      subst hv
      simp only [Value.sharedCore]
      have hf := (hw.2.2.1.mem_subtype hm).toShared hD hw.2.2.2.1
      refine BC.SharedSubtype.transRule ?_ hs
      exact ResolvedSharedSubtype.of_sharedSubtype hD _ (.mutLoan rfl rfl hα (hf.mono hΓ))
        (BC.Value.WellFormed.mutLoan_iff.mpr hw.2.2.2.1)
  | cyclicMutLoan hv hm hs _ =>
      subst hv
      simp only [Value.sharedCore]
      have hf := (hw.2.1.mem_subtype hm).toShared hD hw.2.2.1
      refine BC.SharedSubtype.transRule ?_ hs
      exact ResolvedSharedSubtype.of_sharedSubtype hD _
        (.mutLoanRight rfl rfl (hf.mono (hΓ.trans (BC.Ctx.Le.kill_self _ _)))) hw.2.2.1
  | cyclicResLoan hv hβ hm hs _ =>
      subst hv
      simp only [Value.sharedCore]
      have hf := (hw.2.2.1.mem_subtype hm).toShared hD hw.2.2.2.2.2.1
      refine BC.SharedSubtype.transRule ?_ hs
      exact ResolvedSharedSubtype.of_sharedSubtype hD _ (.mutLoan rfl rfl hβ (hf.mono hΓ))
        (BC.Value.WellFormed.mutLoan_iff.mpr hw.2.2.2.2.2.1)
  | resLoan hv hα hβ hp hc hm hs _ ih =>
      subst hv
      simp only [Value.sharedCore]
      have hwf := hw.2.2.2.2.2.2.2.2.2.2.1
      have hf := (hw.2.2.2.2.2.2.1.mem_subtype hm).toShared hD hwf
      refine BC.SharedSubtype.transRule ?_ hs
      simp only [SymbolFacts.resolve]
      exact .resLoan rfl rfl hα hβ (compat_resolve_of_compat hD _ hw.2.2.2.2.2.2.2.2.2.1 hp)
        (ih hw.2.2.2.1 hΓ) (ResolvedSharedSubtype.of_sharedSubtype hD _ (hf.mono hΓ) hwf)
  | resBorrow hv hα hβ hm hf hs _ =>
      subst hv
      simp only [Value.sharedCore]
      have hwp := hw.2.2.2.2.2.2.1
      have hp := (hw.2.2.2.2.1.mem_subtype hm).toShared hD hwp
      refine BC.SharedSubtype.transRule ?_ hs
      simp only [SymbolFacts.resolve]
      exact .resBorrow rfl rfl hα hβ (ResolvedSharedSubtype.of_sharedSubtype hD _ (hp.mono hΓ) hwp)
        (compat_resolve_of_compat hD _ hw.2.2.2.2.2.2.2.1 hf)
  | cyclicResBorrow hv ht hβ hm hf hs _ =>
      subst hv; subst ht
      have hwp := hw.2.2.2.2.1
      have hp := (hw.2.2.1.mem_subtype hm).toShared hD hwp
      unfold ResolvedSharedSubtype
      simp only [Value.sharedCore, SymbolFacts.resolve]
      exact .mutBorrow rfl rfl hβ (compat_resolve_of_compat hD _ hw.2.2.2.1 hf)
        (.transRule (ResolvedSharedSubtype.of_sharedSubtype hD _ (hp.mono hΓ) hwp) hs)
  | virtualMutLoan hv hα hm hs _ =>
      subst hv
      simp only [Value.sharedCore]
      have hwc := hw.1.toBC
      have hcore := Value.sharedCore_toBC hD hw.1
      have htyped := hw.2.2.1.toShared hD hwc
      have hfuture := (hw.2.2.2.1.mem_subtype hm).toShared hD hw.2.2.2.2.2.1
      refine BC.SharedSubtype.transRule ?_ hs
      simp only [SymbolFacts.resolve]
      exact .mutLoanRight rfl rfl
        (.transRule (hcore.mono (hΓ.trans (BC.Ctx.Le.kill_self _ _)))
          (ResolvedSharedSubtype.of_sharedSubtype hD _
            (.transRule (htyped.mono ((hΓ.kill _).trans (BC.Ctx.Le.kill_le hα)))
              (hfuture.mono (hΓ.trans (BC.Ctx.Le.kill_self _ _)))) hwc))
  | fakeMutLoan hv ht hα hs ih =>
      subst hv; subst ht
      unfold ResolvedSharedSubtype
      simp only [Value.sharedCore, SymbolFacts.resolve]
      exact .mutLoanRight rfl rfl ((ih hw hΓ).mono (BC.Ctx.Le.kill_self _ _))
  | shrLoan hv ht hs ih =>
      subst hv; subst ht
      unfold ResolvedSharedSubtype
      simp only [Value.sharedCore, SymbolFacts.resolve]
      exact .shrLoanRight rfl rfl (ih hw.2 hΓ)
  | activatedResLoan hv ht hd hp hc hwt hi ih =>
      subst hv; subst ht
      simp only [Value.sharedCore]
      have hh := BC.Value.WellFormed.resLoan_iff.mp hwt
      refine BC.SharedSubtype.transRule (ih hw.2.2.1 hΓ) ?_
      simp only [SymbolFacts.resolve]
      exact .resLoanDeadRight rfl rfl hd (compat_resolve_of_compat hD _ hh.2.2.1 hh.1)
        (compat_resolve_of_compat hD _ hh.2.2.2.1 (hh.1.symm.trans hh.2.1))
  | botBot hv ht hc =>
      subst hv; subst ht
      have hcore := Value.sharedCore_toBC hD hw
      have hwv := hw.toBC
      simp only [Value.toBC] at hcore hwv
      unfold ResolvedSharedSubtype at hcore ⊢
      simp only [SymbolFacts.resolve] at hcore ⊢
      exact .bot rfl rfl
        ((BC.SharedSubtype.toCompat_target hD hcore hwv).trans (.bot rfl hc))
  | adt hv ht hd hlenα hlenτ hcompat hn hfields hlen hs ih =>
      subst hv; subst ht
      subst hfields
      rename_i T T_d n _ _ τs αs' τs' vs
      have htw := SharedSubtypeVT.wellFormed hD hw
        (.adt rfl rfl hd hlenα hlenτ hcompat hn rfl hlen hs)
      refine BC.SharedSubtype.transRule
        (τ₁ := SymbolFacts.resolve _ (.cons T n τs' (T_d.fieldTypes n αs' τs'))) ?_
        (ResolvedSharedSubtype.of_sharedSubtype_target hD
          (.consAdt rfl rfl hd hlenα rfl (fun _ _ => .refl rfl) hn rfl rfl
            (fun _ _ => .refl rfl)) htw)
      simp only [Value.sharedCore, SymbolFacts.resolve, List.map_map]
      refine .cons rfl rfl hlenτ hcompat (by simpa using hlen) ?_
      intro i hi
      have hiv := hi
      simp only [List.length_map] at hiv
      simpa only [ResolvedSharedSubtype, List.getElem_map, Function.comp] using
        ih i hiv (by omega) (Values.WellFormed.get hw.2.1 i hiv) hΓ
  | cons hv ht hlenτ hcompat hlen hs ih =>
      subst hv; subst ht
      unfold ResolvedSharedSubtype
      simp only [Value.sharedCore, SymbolFacts.resolve, List.map_map]
      refine .cons rfl rfl hlenτ hcompat (by simpa using hlen) ?_
      intro i hi
      have hiv := hi
      simp only [List.length_map] at hiv
      simpa only [ResolvedSharedSubtype, List.getElem_map, Function.comp] using
        ih i hiv (Values.WellFormed.get hw.2.1 i hiv) hΓ
  | symbolicElim hv ht hs ih =>
      subst hv; subst ht
      have hi := ih (Α := Α) (allow := allow) (by trivial) hΓ
      unfold ResolvedSharedSubtype at hi ⊢
      simp only [Value.sharedCore, SymbolFacts.resolve] at hi ⊢
      exact .transRule (.symbolicElim rfl rfl) hi
  | symbolicSubtype hv ht hs ih =>
      subst hv; subst ht
      have hi := ih (Α := Α) (allow := allow) (by trivial) hΓ
      unfold ResolvedSharedSubtype at hi ⊢
      simp only [Value.sharedCore, SymbolFacts.resolve] at hi ⊢
      exact .symbolicSubtype rfl rfl hi
  | @ifThenElseTrue Γ S source inner target τ τ'₀ τ'₁ s hv ht hs hBC _ ih =>
      subst hv; subst ht
      have hi := ih hw.1 hΓ
      simp only [Value.sharedCore, if_true]
      unfold ResolvedSharedSubtype
      simp only [SymbolFacts.resolve]
      cases hg : SymbolFacts.guard S s with
      | none => exact .ifThenElse rfl rfl hi hBC
      | some g =>
          cases g with
          | true => exact hi
          | false => exact hBC
  | @ifThenElseFalse Γ S source inner target τ τ'₀ τ'₁ s hv ht hBC hs _ ih =>
      subst hv; subst ht
      have hi := ih hw.1 hΓ
      simp only [Value.sharedCore, Bool.false_eq_true, if_false]
      unfold ResolvedSharedSubtype
      simp only [SymbolFacts.resolve]
      cases hg : SymbolFacts.guard S s with
      | none => exact .ifThenElse rfl rfl hBC hi
      | some g =>
          cases g with
          | true => exact hBC
          | false => exact hi
  | @ifThenElseElim Γ S source inner τ τ' s b hv hs hBC ih =>
      subst hv
      have hi := ih hw.1 hΓ
      cases b with
      | false =>
          simp only [Value.sharedCore, Bool.false_eq_true, if_false]
          unfold ResolvedSharedSubtype
          simp only [SymbolFacts.resolve]
          cases hg : SymbolFacts.guard S s with
          | none => exact .ifThenElseElim rfl hBC hi
          | some g =>
              cases g with
              | true => exact hBC
              | false => exact hi
      | true =>
          simp only [Value.sharedCore, if_true]
          unfold ResolvedSharedSubtype
          simp only [SymbolFacts.resolve]
          cases hg : SymbolFacts.guard S s with
          | none => exact .ifThenElseElim rfl hi hBC
          | some g =>
              cases g with
              | true => exact hi
              | false => exact hBC
  | @ifThenElseKnownElim Γ S source inner τ τ' s b hv hg hs ih =>
      subst hv
      have hi := ih hw.1 hΓ
      cases b with
      | false =>
          simp only [Value.sharedCore, Bool.false_eq_true, if_false]
          unfold ResolvedSharedSubtype
          simp only [SymbolFacts.resolve, hg]
          exact hi
      | true =>
          simp only [Value.sharedCore, if_true]
          unfold ResolvedSharedSubtype
          simp only [SymbolFacts.resolve, hg]
          exact hi
  | ifThenElseKnownIntroTrue ht hg hs _ _ ih =>
      subst ht
      have hi := ih hw hΓ
      unfold ResolvedSharedSubtype
      simp only [SymbolFacts.resolve, hg]
      exact hi
  | ifThenElseKnownIntroFalse ht hg hs _ _ ih =>
      subst ht
      have hi := ih hw hΓ
      unfold ResolvedSharedSubtype
      simp only [SymbolFacts.resolve, hg]
      exact hi

/-- Raw compatibility between the shared core and the BC view, recovered from
    the resolved comparison once the shared core is known to be well formed. -/
private theorem sharedCore_compat_toBC
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {S : SymbolFacts} {Α : BC.LftSet}
    {allow : Bool} {v : Value}
    (hD : D.WellFormed) (hw : v.WellFormed D Δ Γ S Α allow)
    (hcore : v.sharedCore.WellFormed D Δ.toBC) :
    BC.Compat D v.sharedCore v.toBC :=
  (S.compat_resolve hcore).trans
    ((BC.SharedSubtype.toCompat_target hD (Value.sharedCore_toBC hD hw)
      (S.wellFormed_resolve hD hw.toBC)).trans (S.compat_resolve hw.toBC).symm)

/-- A base future is compatible with every latest future of its sequence. -/
private theorem compat_latestFuture
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Α : BC.LftSet}
    {τ_f : BC.Value} {τs : List BC.Value}
    (hD : D.WellFormed) (hwf : BC.Value.WellFormed D Δ.toBC τ_f)
    (h : subtypeSequence D Δ Γ Α τ_f τs) :
    BC.Compat D τ_f (latestFuture τ_f τs) :=
  BC.SharedSubtype.toCompat hD ((subtypeSequence.baseToLatest hD hwf h).toShared hD hwf) hwf

theorem Value.sharedCore_shared
    (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (v : Value)
    {Α : BC.LftSet} {allow : Bool} (hD : D.WellFormed) (hw : v.WellFormed D Δ Γ S Α allow) :
    SharedSubtypeVT D Δ Γ S v v.sharedCore := by
  cases v with
  | lit q l =>
      cases q with
      | none =>
          simp only [Value.sharedCore]
          exact .lit rfl rfl (.refl rfl)
      | some tag =>
          rcases tag with ⟨s, vis⟩
          simp only [Value.sharedCore]
          exact .symbolicSubtype rfl rfl (.lit rfl rfl (.refl rfl))
  | var a child =>
      simp only [Value.sharedCore]
      obtain ⟨τ, ht, hrest⟩ := hw
      exact .var rfl rfl ⟨τ, ht⟩
  | box child =>
      exact .box rfl (by simp only [Value.sharedCore]) (child.sharedCore_shared D Δ Γ hD hw)
  | tuple vs =>
      simp only [Value.sharedCore]
      refine .tuple rfl rfl (by simp) ?_
      intro i hi
      simpa only [List.getElem_map] using
        vs[i].sharedCore_shared D Δ Γ hD (Values.WellFormed.get hw i hi)
  | mutBorrow ℓ a₀ α p child =>
      exact .mutBorrow rfl (by simp only [Value.sharedCore]) (.refl rfl) (.refl rfl)
        (child.sharedCore_shared D Δ Γ hD hw.2.2.1)
  | cyclicMutBorrow ℓ α p c child =>
      simp only [Value.sharedCore]
      exact .cyclicMutBorrow rfl rfl (.refl rfl) (.refl rfl) (.refl rfl)
        (BC.Value.WellFormed.mutBorrow_iff.mpr ⟨hw.1, hw.2.2.2.2.1, hw.2.2.2.2.2⟩)
  | shrBorrow ℓ P a₀ initial α current =>
      simp only [Value.sharedCore]
      exact .shrBorrow rfl rfl (.refl rfl) (.refl rfl)
        (BC.Value.WellFormed.shrBorrow_iff.mpr hw.2.2.1)
  | deadMutBorrow α p c child =>
      cases child with
      | none =>
          simp only [Value.sharedCore]
          exact .deadMutBorrow rfl rfl (.refl rfl) (.refl rfl) (.refl rfl)
            (BC.Value.WellFormed.mutBorrow_iff.mpr ⟨hw.1, hw.2.2.1, hw.2.2.2⟩)
      | some child =>
          simpa only [Value.sharedCore] using
            SharedSubtypeVT.deadMutBorrowSkip rfl
              (child.sharedCore_shared D Δ Γ hD hw.2.2.2.2.1)
  | deadShrBorrow α τ child =>
      cases child with
      | none =>
          simp only [Value.sharedCore]
          exact .deadShrBorrow rfl rfl (.refl rfl) (.refl rfl)
            (BC.Value.WellFormed.shrBorrow_iff.mpr hw.2)
      | some child =>
          simpa only [Value.sharedCore] using
            SharedSubtypeVT.deadShrBorrowSkip rfl (child.sharedCore_shared D Δ Γ hD hw.2.2.2.1)
  | virtualMutLoan a₀ a child f ts =>
      simpa only [Value.sharedCore] using
        SharedSubtypeVT.virtualMutLoanSkip rfl (child.sharedCore_shared D Δ Γ hD hw.1)
  | fakeMutLoan α child =>
      simpa only [Value.sharedCore] using
        SharedSubtypeVT.fakeMutLoanSkip rfl (child.sharedCore_shared D Δ Γ hD hw)
  | shrLoan vis ℓ α child =>
      simpa only [Value.sharedCore] using
        SharedSubtypeVT.shrLoanLeft rfl (child.sharedCore_shared D Δ Γ hD hw.2)
  | mutLoan vis ℓ a₀ a f ts =>
      simp only [Value.sharedCore]
      exact .mutLoan rfl (.refl rfl) List.mem_cons_self (.refl rfl)
        (BC.Value.WellFormed.mutLoan_iff.mpr hw.2.2.2.1)
  | cyclicMutLoan vis ℓ α f ts =>
      simp only [Value.sharedCore]
      refine .cyclicMutLoan (β := none) rfl List.mem_cons_self ?_ hw.2.2.1
      unfold ResolvedSharedSubtype
      simp only [SymbolFacts.resolve]
      exact .mutLoanDeadLeft rfl rfl .empty (.refl rfl)
  | resBorrow res_b ℓ a₀ a p ts b₀ β f =>
      simp only [Value.sharedCore]
      have hwp := hw.2.2.2.2.2.2.1
      have hpf := (compat_latestFuture hD hwp hw.2.2.2.2.1).trans hw.2.2.2.2.2.1
      exact .resBorrow rfl (.refl rfl) (.refl rfl) List.mem_cons_self (.refl rfl) (.refl rfl)
        (BC.Value.WellFormed.resBorrow_iff.mpr ⟨hpf, hwp, hw.2.2.2.2.2.2.2.1⟩)
  | resLoan res ℓ a₀ α p child vis b₀ β f ts =>
      simp only [Value.sharedCore]
      have hchild := child.sharedCore_shared D Δ Γ hD hw.2.2.2.1
      have hwcore := SharedSubtypeVT.wellFormed hD hw.2.2.2.1 hchild
      have hcp := (sharedCore_compat_toBC hD hw.2.2.2.1 hwcore).trans hw.2.2.2.2.1
      exact .resLoan rfl (.refl rfl) (.refl rfl) (.refl rfl) hchild List.mem_cons_self
        (.refl rfl)
        (BC.Value.WellFormed.resLoan_iff.mpr
          ⟨hcp.symm, hw.2.2.2.2.2.1, hw.2.2.2.2.2.2.2.2.2.1, hwcore,
            hw.2.2.2.2.2.2.2.2.2.2.1⟩)
  | cyclicResBorrow ℓ b₀ β f p ts =>
      simp only [Value.sharedCore]
      have hwp := hw.2.2.2.2.1
      have hfp := hw.2.1.trans (compat_latestFuture hD hwp hw.2.2.1).symm
      exact .cyclicResBorrow rfl rfl (.refl rfl) List.mem_cons_self (.refl rfl) (.refl rfl)
        (BC.Value.WellFormed.mutBorrow_iff.mpr ⟨hfp, hw.2.2.2.1, hwp⟩)
  | cyclicResLoan vis ℓ b₀ β f ts child =>
      simp only [Value.sharedCore]
      exact .cyclicResLoan rfl (.refl rfl) List.mem_cons_self (.refl rfl)
        (BC.Value.WellFormed.mutLoan_iff.mpr hw.2.2.2.2.2.1)
  | activatedResLoan α p c β f child =>
      simpa only [Value.sharedCore] using
        SharedSubtypeVT.activatedResLoanSkip rfl (child.sharedCore_shared D Δ Γ hD hw.2.2.1)
  | activatedResBorrow α p β f child =>
      simpa only [Value.sharedCore] using
        SharedSubtypeVT.activatedResBorrowSkip rfl (child.sharedCore_shared D Δ Γ hD hw.2.1)
  | adt T n cons as args vs =>
      simp only [Value.sharedCore]
      refine .cons rfl rfl rfl (fun _ _ => .refl rfl) (by simp) ?_
      intro i hi
      simpa only [List.getElem_map] using
        vs[i].sharedCore_shared D Δ Γ hD (Values.WellFormed.get hw.2.1 i hi)
  | bot child τ =>
      cases child with
      | none => exact .botBot rfl (by simp only [Value.sharedCore]) (.refl rfl)
      | some child =>
          simpa only [Value.sharedCore] using
            SharedSubtypeVT.botEnter rfl (child.sharedCore_shared D Δ Γ hD hw.2.2.1)
  | ifThenElse s b child τ =>
      have hi := child.sharedCore_shared D Δ Γ hD hw.1
      have hwcore := SharedSubtypeVT.wellFormed hD hw.1 hi
      have hct := (sharedCore_compat_toBC hD hw.1 hwcore).trans hw.2.2
      cases b with
      | false =>
          simp only [Value.sharedCore, Bool.false_eq_true, if_false]
          exact .ifThenElseFalse rfl rfl (.refl rfl) hi
            (BC.Value.WellFormed.ifThenElse_iff.mpr ⟨hct.symm, hw.2.1, hwcore⟩)
      | true =>
          simp only [Value.sharedCore, if_true]
          exact .ifThenElseTrue rfl rfl hi (.refl rfl)
            (BC.Value.WellFormed.ifThenElse_iff.mpr ⟨hct, hwcore, hw.2.1⟩)
termination_by sizeOf v
decreasing_by
  all_goals
    remove_invImage_assumptions
    subst_vars
    simp_wf <;> first
    | omega
    | have hsize := List.sizeOf_lt_of_mem (List.getElem_mem hi)
      omega

private theorem sharedCore_map_live {Γ : BC.LftCtx} {vs : List Value}
    (h : ∀ i (hi : i < vs.length), vs[i].sharedCore.AllValidLifetimes Γ) :
    BC.Values.AllValidLifetimes Γ (vs.map Value.sharedCore) := by
  induction vs with
  | nil => trivial
  | cons v vs ih =>
      exact ⟨h 0 (by simp), ih (fun i hi => h (i + 1) (by simpa using hi))⟩

theorem Value.sharedCore_allLive {Γ : BC.LftCtx} {v : Value}
    (h : v.AllValidLifetimes Γ) : v.sharedCore.AllValidLifetimes Γ := by
  rw [Value.sharedCore.eq_def]
  cases v with
  | lit q lv =>
      cases q with
      | none => trivial
      | some tag => cases tag; trivial
  | var => trivial
  | box child => exact child.sharedCore_allLive h
  | tuple vs =>
      exact sharedCore_map_live (fun i hi =>
        (vs[i]).sharedCore_allLive (Values.AllValidLifetimes.get h i hi))
  | mutBorrow ℓ a₀ α p child => exact ⟨h.1, h.2.2.1, child.sharedCore_allLive h.2.2.2⟩
  | cyclicMutBorrow ℓ α p c child => exact ⟨h.1, h.2.1, h.2.2.1⟩
  | shrBorrow ℓ P a₀ initial α current => exact ⟨h.1, h.2.1⟩
  | mutLoan vis ℓ a₀ a f ts => exact ⟨h.1, h.2.2.1⟩
  | cyclicMutLoan vis ℓ α f ts => exact h.2.1
  | virtualMutLoan a₀ a child f ts => exact child.sharedCore_allLive h.2.2.1
  | fakeMutLoan α child | shrLoan vis ℓ α child => exact child.sharedCore_allLive h.2
  | deadMutBorrow α p c child =>
      cases child with
      | none => exact h
      | some child => exact child.sharedCore_allLive h.2.2.2
  | deadShrBorrow α τ child =>
      cases child with
      | none => exact h
      | some child => exact child.sharedCore_allLive h.2.2
  | resBorrow res_b ℓ a₀ a p ts b₀ β f =>
      exact ⟨h.1, h.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1⟩
  | resLoan res ℓ a₀ α p child vis b₀ β f ts =>
      exact ⟨h.1, h.2.2.1, h.2.2.2.2.2.1, child.sharedCore_allLive h.2.2.2.2.1,
        h.2.2.2.2.2.2.1⟩
  | cyclicResBorrow ℓ b₀ β f p ts => exact ⟨h.1, h.2.2.1, h.2.2.2.1⟩
  | cyclicResLoan vis ℓ b₀ β f ts child => exact ⟨h.1, h.2.2.2.1⟩
  | activatedResLoan α p c β f child | activatedResBorrow α p β f child =>
      exact child.sharedCore_allLive h.2.2.1
  | adt T n cons as args vs =>
      cases as with
      | none =>
          exact sharedCore_map_live (fun i hi =>
            (vs[i]).sharedCore_allLive (Values.AllValidLifetimes.get h i hi))
      | some as =>
          exact sharedCore_map_live (fun i hi =>
            (vs[i]).sharedCore_allLive (Values.AllValidLifetimes.get h.2.2 i hi))
  | bot child τ =>
      cases child with
      | none => trivial
      | some child => exact child.sharedCore_allLive h
  | ifThenElse s b child τ =>
      have hi := child.sharedCore_allLive h.1
      cases b with
      | false =>
          simp only [Bool.false_eq_true, if_false, BC.Value.AllValidLifetimes]
          exact ⟨h.2, hi⟩
      | true =>
          simp only [if_true, BC.Value.AllValidLifetimes]
          exact ⟨hi, h.2⟩
termination_by sizeOf v
decreasing_by
  all_goals
    remove_invImage_assumptions
    subst_vars
    simp_wf <;> first
    | omega
    | have hsize := List.sizeOf_lt_of_mem (List.getElem_mem hi)
      omega

end BorrowCheck.LLBCA

end
