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

theorem Value.sharedCore_toBC
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Α : BC.LftSet} {allow : Bool} {v : Value}
    (hD : D.WellFormed) (hw : v.WellFormed D Δ Γ Α allow) :
    BC.SharedSubtype D Δ.toBC Γ v.sharedCore v.toBC := by
  cases v with
  | lit q lv =>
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
      simp only [Value.sharedCore, Value.toBC]
      exact .box rfl rfl (c.sharedCore_toBC hD hw)
  | tuple vs =>
      simp only [Value.sharedCore, Value.toBC]
      refine .tuple rfl rfl (by simp) ?_
      intro i hi
      have hiv : i < vs.length := by simpa only [List.length_map] using hi
      simpa only [List.getElem_map] using
        (vs[i].sharedCore_toBC hD (Values.WellFormed.get hw i hiv))
  | mutBorrow ℓ a₀ α p c =>
      simp only [Value.sharedCore, Value.toBC]
      exact .mutBorrow rfl rfl hw.1 (.refl rfl) (c.sharedCore_toBC hD hw.2.2.1)
  | shrBorrow ℓ P a₀ initial α current =>
      simp only [Value.sharedCore, Value.toBC]
      exact .shrBorrow rfl rfl hw.1 hw.2.1
  | deadMutBorrow α p c child =>
      cases child with
      | none => simp only [Value.sharedCore, Value.toBC]; exact .refl rfl
      | some child =>
          simp only [Value.sharedCore, Value.toBC]
          have hi := child.sharedCore_toBC hD hw.2.2.2.2.1
          exact .transRule hi (hw.2.2.1.toShared hD hw.2.2.2.2.1.toBC)
  | deadShrBorrow α τ child =>
      cases child with
      | none => simp only [Value.sharedCore, Value.toBC]; exact .refl rfl
      | some child =>
          simp only [Value.sharedCore, Value.toBC]
          have hi := child.sharedCore_toBC hD hw.2.2.2.1
          have hc := hi.toCompat_target hD hw.2.2.2.1.toBC
          exact .shrBorrowDeadRight rfl hw.1 (hc.trans hw.2.1)
  | mutLoan vis ℓ a₀ a f ts =>
      have hf := (hw.2.2.1.mem_subtype (latestFuture_mem f ts)).toShared hD hw.2.2.2.1
      cases vis with
      | true =>
          simp only [Value.sharedCore, Value.toBC]
          exact .mutLoan rfl rfl hw.1 hf
      | false =>
          simp only [Value.sharedCore, Value.toBC]
          exact .mutLoanDeadLeft rfl rfl ((hw.2.1 rfl).leDead hw.1) hf
  | cyclicMutLoan vis ℓ α f ts =>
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
      have hi := child.sharedCore_toBC hD hw.1
      have hf := (hw.2.2.2.1.mem_subtype (latestFuture_mem f ts)).toShared hD hw.2.2.2.2.2.1
      have ht := hw.2.2.1.toShared hD hw.1.toBC
      exact .mutLoanRight rfl rfl
        (.transRule (hi.mono (BC.Ctx.Le.kill_self Γ (some a)))
          (.transRule (ht.mono (BC.Ctx.Le.kill_le hw.2.1)) (hf.mono (BC.Ctx.Le.kill_self Γ (some a)))))
  | fakeMutLoan α child =>
      simp only [Value.sharedCore, Value.toBC]
      exact .mutLoanRight rfl rfl
        ((child.sharedCore_toBC hD hw).mono (BC.Ctx.Le.kill_self Γ α))
  | shrLoan vis ℓ α child =>
      have hi := child.sharedCore_toBC hD hw.2
      cases vis with
      | false =>
          simp only [Value.sharedCore, Value.toBC]
          exact hi
      | true =>
          simp only [Value.sharedCore, Value.toBC]
          exact .shrLoanRight rfl rfl hi
  | activatedResBorrow α p β f child =>
      simp only [Value.sharedCore, Value.toBC]
      have hi := child.sharedCore_toBC hD hw.2.1
      have ht := hw.2.2.toShared hD hw.2.1.toBC
      exact .transRule (.transRule hi ht)
        (.transRule (.resBorrowDeadRight rfl rfl .empty)
          (.resBorrow rfl rfl (.deadLe .empty) (.refl rfl) (.refl rfl) (.refl rfl)))
  | activatedResLoan α p c β f child =>
      simp only [Value.sharedCore, Value.toBC]
      have hi := child.sharedCore_toBC hD hw.2.2.1
      have ht := hw.2.2.2.toShared hD hw.2.2.1.toBC
      have hh := BC.Value.WellFormed.resLoan_iff.mp hw.2.1
      exact .transRule (.transRule hi ht)
        (.resLoanDeadRight rfl rfl hw.1 hh.1 (hh.1.symm.trans hh.2.1))
  | resBorrow res_b ℓ a₀ a p ts b₀ β f =>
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
      simp only [Value.sharedCore, Value.toBC]
      have hp := (hw.2.2.1.mem_subtype (latestFuture_mem p ts)).toShared hD hw.2.2.2.2.1
      exact .mutBorrow rfl rfl hw.1 (.refl rfl) hp
  | resLoan res ℓ a₀ α p child vis b₀ β f ts =>
      have hi := child.sharedCore_toBC hD hw.2.2.2.1
      have hf := (hw.2.2.2.2.2.2.1.mem_subtype (latestFuture_mem f ts)).toShared hD hw.2.2.2.2.2.2.2.2.2.2.1
      cases res with
      | true =>
          simp only [Value.sharedCore, Value.toBC]
          exact .resLoan rfl rfl hw.1 hw.2.1 (.refl rfl) hi hf
      | false =>
          have hp := hw.2.2.2.2.1
          have hpf := hw.2.2.2.2.2.1
          have hloan : BC.SharedSubtype D Δ.toBC Γ
              (.resLoan (some a₀) p child.sharedCore (some b₀) f)
              (.mutLoan β (latestFuture f ts)) := .transRule
            (.resLoan rfl rfl (.deadLe .empty) (.refl rfl) (.refl rfl) hi (.refl rfl))
            (.transRule (.resLoanActivate rfl rfl .empty hp.symm (hp.trans hpf))
              (.mutLoan rfl rfl hw.2.1 hf))
          cases vis with
          | true => simpa only [Value.sharedCore, Value.toBC] using hloan
          | false =>
              simpa only [Value.sharedCore, Value.toBC] using
                BC.SharedSubtype.transRule hloan
                  (.mutLoanDeadLeft rfl rfl (hw.2.2.2.2.2.2.2.2.1 rfl) (.refl rfl))
  | cyclicResLoan vis ℓ b₀ β f ts child =>
      have hf := (hw.2.2.1.mem_subtype (latestFuture_mem f ts)).toShared hD hw.2.2.2.2.2.1
      cases vis with
      | true =>
          simp only [Value.sharedCore, Value.toBC]
          exact .mutLoan rfl rfl hw.1 hf
      | false =>
          simp only [Value.sharedCore, Value.toBC]
          exact .mutLoanDeadLeft rfl rfl ((hw.2.1 rfl).leDead hw.1) hf
  | adt T n cons as args vs =>
      have hcore : BC.SharedSubtype D Δ.toBC Γ
          (.cons T n args (vs.map Value.sharedCore)) (.cons T n args (vs.map Value.toBC)) := by
        refine .cons rfl rfl rfl (fun _ _ => .refl rfl) (by simp) ?_
        intro i hi
        have hiv : i < vs.length := by simpa only [List.length_map] using hi
        simpa only [List.getElem_map] using
          (vs[i].sharedCore_toBC hD (Values.WellFormed.get hw.2.1 i hiv))
      cases cons with
      | true => simpa only [Value.sharedCore, Value.toBC] using hcore
      | false =>
          obtain ⟨⟨Td, hT, hshape, hαs, hτs, hc, hfields⟩, hvalues, hhead⟩ := hw
          cases as with
          | none => cases hshape.mpr rfl
          | some as =>
              obtain ⟨hlen, hcompat, htyped⟩ := hfields (Td.fieldTypes n as args) rfl
              simp only [Value.sharedCore, Value.toBC]
              apply BC.SharedSubtype.transRule hcore
              refine .consAdt rfl rfl hT (hαs _ rfl) rfl
                (fun _ _ => .refl rfl) hc rfl (by simpa using hlen) ?_
              intro i hi
              have hiv : i < vs.length := by simpa only [List.length_map] using hi
              simpa only [List.getElem_map] using
                (htyped rfl i hiv (by omega)).toShared hD (Values.WellFormed.get hvalues i hiv).toBC
  | bot child τ =>
      cases child with
      | none => simp only [Value.sharedCore, Value.toBC]; exact .refl rfl
      | some child =>
          simp only [Value.sharedCore, Value.toBC]
          have hi := child.sharedCore_toBC hD hw.2.2.1
          exact .bot rfl rfl ((hi.toCompat_target hD hw.2.2.1.toBC).trans hw.2.1)
  | ifThenElse s b child τ =>
      have hi := child.sharedCore_toBC hD hw.1
      cases b with
      | false =>
          simp only [Value.sharedCore, Value.toBC, Bool.false_eq_true, if_false]
          exact .ifThenElse rfl rfl (.refl rfl) hi
      | true =>
          simp only [Value.sharedCore, Value.toBC, if_true]
          exact .ifThenElse rfl rfl hi (.refl rfl)
termination_by sizeOf v
decreasing_by
  all_goals
    remove_invImage_assumptions
    subst_vars
    simp_wf <;> first
    | omega
    | have hsize := List.sizeOf_lt_of_mem (List.getElem_mem hiv)
      omega

theorem SharedSubtypeVT.sharedCore
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {v : Value} {τ : BC.Value} (h : SharedSubtypeVT D Δ Γ v τ)
    (hD : D.WellFormed) {Γ₀ : BC.LftCtx} {Α : BC.LftSet} {allow : Bool}
    (hw : v.WellFormed D Δ Γ₀ Α allow) (hΓ : BC.Ctx.Le Γ₀ Γ) :
    BC.SharedSubtype D Δ.toBC Γ v.sharedCore τ := by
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
      simp only [Value.sharedCore]
      refine .tuple rfl rfl (by simpa using hlen) ?_
      intro i hi
      have hiv := hi
      simp only [List.length_map] at hiv
      simpa only [List.getElem_map] using ih i hiv (Values.WellFormed.get hw i hiv) hΓ
  | box hv ht hs ih =>
      subst hv; subst ht
      simp only [Value.sharedCore]
      exact .box rfl rfl (ih hw hΓ)
  | mutBorrow hv ht hα hp hs ih =>
      subst hv; subst ht
      simp only [Value.sharedCore]
      exact .mutBorrow rfl rfl hα hp (ih hw.2.2.1 hΓ)
  | cyclicMutBorrow hv ht hα hp hs =>
      subst hv; subst ht
      simp only [Value.sharedCore]
      exact .mutBorrow rfl rfl hα hp hs
  | shrBorrow hv ht hα hs =>
      subst hv; subst ht
      simp only [Value.sharedCore]
      exact .shrBorrow rfl rfl hα hs
  | deadMutBorrow hv ht hα hp hs =>
      subst hv; subst ht
      rename_i α β p p' c c' child
      have hheader : BC.SharedSubtype D Δ.toBC _ (.mutBorrow α p c) (.mutBorrow β p' c') :=
        .mutBorrow rfl rfl hα hp hs
      exact .transRule ((Value.sharedCore_toBC hD hw).mono hΓ) (by simpa only [Value.toBC] using hheader)
  | deadShrBorrow hv ht hα hs =>
      subst hv; subst ht
      rename_i α β t t' child
      have hheader : BC.SharedSubtype D Δ.toBC _ (.shrBorrow α t) (.shrBorrow β t') :=
        .shrBorrow rfl rfl hα hs
      exact .transRule ((Value.sharedCore_toBC hD hw).mono hΓ) (by simpa only [Value.toBC] using hheader)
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
      exact .mutLoanRight rfl rfl (ih hw (hΓ.trans (BC.Ctx.Le.kill_self _ _)))
  | shrLoanRight ht hs ih =>
      subst ht
      exact .shrLoanRight rfl rfl (ih hw hΓ)
  | mutBorrowDeadRight ht hd hc =>
      subst ht
      have hcore := Value.sharedCore_toBC hD hw
      exact .mutBorrowDeadRight rfl hd ((hcore.toCompat_target hD hw.toBC).trans hc)
  | shrBorrowDeadRight ht hd hc =>
      subst ht
      have hcore := Value.sharedCore_toBC hD hw
      exact .shrBorrowDeadRight rfl hd ((hcore.toCompat_target hD hw.toBC).trans hc)
  | bot ht hc =>
      subst ht
      have hcore := Value.sharedCore_toBC hD hw
      exact .bot rfl rfl ((hcore.toCompat_target hD hw.toBC).trans hc)
  | resBorrowDeadRight ht hi ih =>
      subst ht
      exact .transRule (ih hw hΓ)
        (.transRule (.resBorrowDeadRight rfl rfl .empty)
          (.resBorrow rfl rfl (.deadLe .empty) (.refl rfl) (.refl rfl) (.refl rfl)))
  | activatedResBorrow hv ht hi ih =>
      subst hv; subst ht
      simp only [Value.sharedCore]
      exact .transRule (ih hw.2.1 hΓ)
        (.transRule (.resBorrowDeadRight rfl rfl .empty)
          (.resBorrow rfl rfl (.deadLe .empty) (.refl rfl) (.refl rfl) (.refl rfl)))
  | resLoanDeadRight ht hd hp hf hi ih =>
      subst ht
      exact .transRule (ih hw hΓ) (.resLoanDeadRight rfl rfl hd hp hf)
  | mutLoan hv hα hm hs =>
      subst hv
      simp only [Value.sharedCore]
      have hf := (hw.2.2.1.mem_subtype hm).toShared hD hw.2.2.2.1
      exact .transRule (.mutLoan rfl rfl hα (hf.mono hΓ)) hs
  | cyclicMutLoan hv hm hs =>
      subst hv
      simp only [Value.sharedCore]
      have hf := (hw.2.1.mem_subtype hm).toShared hD hw.2.2.1
      exact .transRule (.mutLoanRight rfl rfl (hf.mono (hΓ.trans (BC.Ctx.Le.kill_self _ _)))) hs
  | cyclicResLoan hv hβ hm hs =>
      subst hv
      simp only [Value.sharedCore]
      have hf := (hw.2.2.1.mem_subtype hm).toShared hD hw.2.2.2.2.2.1
      exact .transRule (.mutLoan rfl rfl hβ (hf.mono hΓ)) hs
  | resLoan hv hα hβ hp hc hm hs ih =>
      subst hv
      simp only [Value.sharedCore]
      have hf := (hw.2.2.2.2.2.2.1.mem_subtype hm).toShared hD hw.2.2.2.2.2.2.2.2.2.2.1
      exact .transRule (.resLoan rfl rfl hα hβ hp (ih hw.2.2.2.1 hΓ) (hf.mono hΓ)) hs
  | resBorrow hv hα hβ hm hf hs =>
      subst hv
      simp only [Value.sharedCore]
      have hp := (hw.2.2.2.2.1.mem_subtype hm).toShared hD hw.2.2.2.2.2.2.1
      exact .transRule (.resBorrow rfl rfl hα hβ (hp.mono hΓ) hf) hs
  | cyclicResBorrow hv ht hβ hm hf hs =>
      subst hv; subst ht
      simp only [Value.sharedCore]
      have hp := (hw.2.2.1.mem_subtype hm).toShared hD hw.2.2.2.2.1
      exact .mutBorrow rfl rfl hβ hf (.transRule (hp.mono hΓ) hs)
  | virtualMutLoan hv hα hm hs =>
      subst hv
      simp only [Value.sharedCore]
      have hcore := Value.sharedCore_toBC hD hw.1
      have htyped := hw.2.2.1.toShared hD hw.1.toBC
      have hfuture := (hw.2.2.2.1.mem_subtype hm).toShared hD hw.2.2.2.2.2.1
      exact .transRule (.mutLoanRight rfl rfl
        (.transRule (hcore.mono (hΓ.trans (BC.Ctx.Le.kill_self _ _)))
          (.transRule (htyped.mono ((hΓ.kill _).trans (BC.Ctx.Le.kill_le hα)))
            (hfuture.mono (hΓ.trans (BC.Ctx.Le.kill_self _ _)))))) hs
  | fakeMutLoan hv ht hα hs ih =>
      subst hv; subst ht
      simp only [Value.sharedCore]
      exact .mutLoanRight rfl rfl ((ih hw hΓ).mono (BC.Ctx.Le.kill_self _ _))
  | shrLoan hv ht hs ih =>
      subst hv; subst ht
      simp only [Value.sharedCore]
      exact .shrLoanRight rfl rfl (ih hw.2 hΓ)
  | activatedResLoan hv ht hd hp hc hi ih =>
      subst hv; subst ht
      simp only [Value.sharedCore]
      have htarget := SharedSubtypeVT.wellFormed hD hw (.activatedResLoan rfl rfl hd hp hc hi)
      have hh := BC.Value.WellFormed.resLoan_iff.mp htarget
      exact .transRule (ih hw.2.2.1 hΓ)
        (.resLoanDeadRight rfl rfl hd hh.1 (hh.1.symm.trans hh.2.1))
  | botBot hv ht hc =>
      subst hv; subst ht
      have hcore := Value.sharedCore_toBC hD hw
      have hcompat := hcore.toCompat_target hD hw.toBC
      simp only [Value.toBC] at hcompat
      exact .bot rfl rfl (hcompat.trans (.bot rfl hc))
  | adt hv ht hd hlenα hlenτ hcompat hn hfields hlen hs ih =>
      subst hv; subst ht
      subst hfields
      simp only [Value.sharedCore]
      refine .consAdt rfl rfl hd hlenα hlenτ hcompat hn rfl (by simpa using hlen) ?_
      intro i hi
      have hiv := hi
      simp only [List.length_map] at hiv
      simpa only [List.getElem_map] using ih i hiv (by omega)
        (Values.WellFormed.get hw.2.1 i hiv) hΓ
  | cons hv ht hlenτ hcompat hlen hs ih =>
      subst hv; subst ht
      simp only [Value.sharedCore]
      refine .cons rfl rfl hlenτ hcompat (by simpa using hlen) ?_
      intro i hi
      have hiv := hi
      simp only [List.length_map] at hiv
      simpa only [List.getElem_map] using
        ih i hiv (Values.WellFormed.get hw.2.1 i hiv) hΓ
  | symbolicElim hv ht hs ih =>
      subst hv; subst ht
      simp only [Value.sharedCore]
      have hi := ih (Α := Α) (allow := allow) (by trivial) hΓ
      simp only [Value.sharedCore] at hi
      exact .transRule (.symbolicElim rfl rfl) hi
  | symbolicSubtype hv ht hs ih =>
      subst hv; subst ht
      simp only [Value.sharedCore]
      have hi := ih (Α := Α) (allow := allow) (by trivial) hΓ
      simp only [Value.sharedCore] at hi
      exact .symbolicSubtype rfl rfl hi
  | ifThenElseTrue hv ht hs hBC ih =>
      subst hv; subst ht
      simp only [Value.sharedCore, if_true]
      exact .ifThenElse rfl rfl (ih hw.1 hΓ) hBC
  | ifThenElseFalse hv ht hBC hs ih =>
      subst hv; subst ht
      simp only [Value.sharedCore, Bool.false_eq_true, if_false]
      exact .ifThenElse rfl rfl hBC (ih hw.1 hΓ)
  | @ifThenElseElim Γ source inner τ τ' s b hv hs hBC ih =>
      subst hv
      cases b with
      | false =>
          simp only [Value.sharedCore, Bool.false_eq_true, if_false]
          exact .ifThenElseElim rfl hBC (ih hw.1 hΓ)
      | true =>
          simp only [Value.sharedCore, if_true]
          exact .ifThenElseElim rfl (ih hw.1 hΓ) hBC

theorem Value.sharedCore_shared
    (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (v : Value)
    {Α : BC.LftSet} {allow : Bool} (hw : v.WellFormed D Δ Γ Α allow) :
    SharedSubtypeVT D Δ Γ v v.sharedCore := by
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
      exact .box rfl (by simp only [Value.sharedCore]) (child.sharedCore_shared D Δ Γ hw)
  | tuple vs =>
      simp only [Value.sharedCore]
      refine .tuple rfl rfl (by simp) ?_
      intro i hi
      simpa only [List.getElem_map] using
        vs[i].sharedCore_shared D Δ Γ (Values.WellFormed.get hw i hi)
  | mutBorrow ℓ a₀ α p child =>
      exact .mutBorrow rfl (by simp only [Value.sharedCore]) (.refl rfl) (.refl rfl)
        (child.sharedCore_shared D Δ Γ hw.2.2.1)
  | cyclicMutBorrow ℓ α p c child =>
      exact .cyclicMutBorrow rfl (by simp only [Value.sharedCore]) (.refl rfl) (.refl rfl) (.refl rfl)
  | shrBorrow ℓ P a₀ initial α current =>
      exact .shrBorrow rfl (by simp only [Value.sharedCore]) (.refl rfl) (.refl rfl)
  | deadMutBorrow α p c child =>
      cases child with
      | none =>
          exact .deadMutBorrow rfl (by simp only [Value.sharedCore]) (.refl rfl) (.refl rfl) (.refl rfl)
      | some child =>
          simpa only [Value.sharedCore] using
            SharedSubtypeVT.deadMutBorrowSkip rfl (child.sharedCore_shared D Δ Γ hw.2.2.2.2.1)
  | deadShrBorrow α τ child =>
      cases child with
      | none =>
          exact .deadShrBorrow rfl (by simp only [Value.sharedCore]) (.refl rfl) (.refl rfl)
      | some child =>
          simpa only [Value.sharedCore] using
            SharedSubtypeVT.deadShrBorrowSkip rfl (child.sharedCore_shared D Δ Γ hw.2.2.2.1)
  | virtualMutLoan a₀ a child f ts =>
      simpa only [Value.sharedCore] using
        SharedSubtypeVT.virtualMutLoanSkip rfl (child.sharedCore_shared D Δ Γ hw.1)
  | fakeMutLoan α child =>
      simpa only [Value.sharedCore] using
        SharedSubtypeVT.fakeMutLoanSkip rfl (child.sharedCore_shared D Δ Γ hw)
  | shrLoan vis ℓ α child =>
      simpa only [Value.sharedCore] using
        SharedSubtypeVT.shrLoanLeft rfl (child.sharedCore_shared D Δ Γ hw.2)
  | mutLoan vis ℓ a₀ a f ts =>
      exact .mutLoan rfl (.refl rfl) List.mem_cons_self
        (.refl (by simp only [Value.sharedCore]))
  | cyclicMutLoan vis ℓ α f ts =>
      exact .cyclicMutLoan (β := none) rfl List.mem_cons_self
        (.mutLoanDeadLeft rfl (by simp only [Value.sharedCore]) .empty (.refl rfl))
  | resBorrow res_b ℓ a₀ a p ts b₀ β f =>
      exact .resBorrow rfl (.refl rfl) (.refl rfl) List.mem_cons_self (.refl rfl)
        (.refl (by simp only [Value.sharedCore]))
  | resLoan res ℓ a₀ α p child vis b₀ β f ts =>
      exact .resLoan rfl (.refl rfl) (.refl rfl) (.refl rfl)
        (child.sharedCore_shared D Δ Γ hw.2.2.2.1) List.mem_cons_self
        (.refl (by simp only [Value.sharedCore]))
  | cyclicResBorrow ℓ b₀ β f p ts =>
      exact .cyclicResBorrow rfl (by simp only [Value.sharedCore]) (.refl rfl)
        List.mem_cons_self (.refl rfl) (.refl rfl)
  | cyclicResLoan vis ℓ b₀ β f ts child =>
      exact .cyclicResLoan rfl (.refl rfl) List.mem_cons_self
        (.refl (by simp only [Value.sharedCore]))
  | activatedResLoan α p c β f child =>
      simpa only [Value.sharedCore] using
        SharedSubtypeVT.activatedResLoanSkip rfl (child.sharedCore_shared D Δ Γ hw.2.2.1)
  | activatedResBorrow α p β f child =>
      simpa only [Value.sharedCore] using
        SharedSubtypeVT.activatedResBorrowSkip rfl (child.sharedCore_shared D Δ Γ hw.2.1)
  | adt T n cons as args vs =>
      simp only [Value.sharedCore]
      refine .cons rfl rfl rfl (fun _ _ => .refl rfl) (by simp) ?_
      intro i hi
      simpa only [List.getElem_map] using
        vs[i].sharedCore_shared D Δ Γ (Values.WellFormed.get hw.2.1 i hi)
  | bot child τ =>
      cases child with
      | none => exact .botBot rfl (by simp only [Value.sharedCore]) (.refl rfl)
      | some child =>
          simpa only [Value.sharedCore] using
            SharedSubtypeVT.botEnter rfl (child.sharedCore_shared D Δ Γ hw.2.2.1)
  | ifThenElse s b child τ =>
      have hi := child.sharedCore_shared D Δ Γ hw.1
      cases b with
      | false =>
          simp only [Value.sharedCore, Bool.false_eq_true, if_false]
          exact .ifThenElseFalse rfl rfl (.refl rfl) hi
      | true =>
          simp only [Value.sharedCore, if_true]
          exact .ifThenElseTrue rfl rfl hi (.refl rfl)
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
