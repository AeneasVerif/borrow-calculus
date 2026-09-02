module

public import BorrowCheck.LLBCA.Proofs.WellFormed
public import BorrowCheck.LLBCA.Reorganization
public import BorrowCheck.LLBCA.Proofs.Reorganization
public import BorrowCheck.BC.Proofs.Reorganization
public import BorrowCheck.BC.Proofs.StrongEnd.Transport

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

private theorem BC.LftLe.toEnded
    {Γ : LftCtx} {Alpha : Finset Lifetime}
    (α : Option Lifetime) :
    BC.LftLe (Γ.killSet Alpha) α (BC.endLifetime Alpha α) := by
  cases α with
  | none => exact .refl rfl
  | some α =>
      by_cases hα : α ∈ Alpha
      · exact .deadLe (.mem (by
          simp [BC.LftLive, BC.LftCtx.killSet, hα]))
      · simpa [BC.endLifetime, BC.LftMem, hα] using
          (BC.LftLe.refl rfl :
            BC.LftLe (Γ.killSet Alpha) (some α) (some α))

private theorem BC.LftLe.fromEnded
    {Γ : LftCtx} {Alpha : Finset Lifetime}
    (α : Option Lifetime) :
    BC.LftLe (Γ.killSet Alpha) (BC.endLifetime Alpha α) α := by
  cases α with
  | none => exact .refl rfl
  | some α =>
      by_cases hα : α ∈ Alpha
      · simpa [BC.endLifetime, BC.LftMem, hα] using
          (BC.LftLe.deadLe BC.LftDead.empty :
            BC.LftLe (Γ.killSet Alpha) none (some α))
      · simpa [BC.endLifetime, BC.LftMem, hα] using
          (BC.LftLe.refl rfl :
            BC.LftLe (Γ.killSet Alpha) (some α) (some α))

theorem latestFuture.endLifetimes
    {Alpha : Finset Lifetime} {τ_f τ'_f : BC.Value}
    {τs τs' : List BC.Value}
    (hf : τ_f.EndLifetimes D Alpha τ'_f)
    (hlen : τs.length = τs'.length)
    (hs : ∀ i (hi : i < τs.length),
      BC.Value.EndLifetimes D Alpha τs[i] τs'[i]) :
    (latestFuture τ_f τs).EndLifetimes D Alpha
      (latestFuture τ'_f τs') := by
  induction τs generalizing τs' τ_f τ'_f with
  | nil =>
      cases τs' with
      | nil => exact hf
      | cons τ τs => simp at hlen
  | cons τ τs ih =>
      cases τs' with
      | nil => simp at hlen
      | cons τ' τs' =>
          simp only [List.length_cons, Nat.succ.injEq] at hlen
          apply ih (hs 0 (by simp)) hlen
          intro i hi
          have h := hs (Nat.succ i) (by simp; omega)
          change BC.Value.EndLifetimes D Alpha τs[i] τs'[i] at h
          exact h

private theorem Value.EndLifetimes.toBCSubtype {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Alpha : Finset Lifetime} (hD : D.WellFormed) :
    ∀ {v v' : Value} {τ' : BC.Value},
      v.EndLifetimes D Alpha v' →
      BC.Value.WellFormed D Δ.toBC v.toBC →
      v.toBC.EndLifetimes D Alpha τ' →
      BC.Subtype D Δ.toBC (Γ.killSet Alpha) ∅ v'.toBC τ' := by
  intro v v' τ' hend hwf hbc
  induction hend generalizing τ' with
  | lit hsource hout =>
      rename_i l
      subst_vars
      have hexpected :
          BC.Value.EndLifetimes D Alpha
            (Value.lit l).toBC (.lit l.ty) :=
        .lit (by
          simp only [Value.toBC, BC.Literal.Val.toType])
          rfl
      simpa only [Value.toBC, BC.Literal.Val.toType] using
        (hexpected.related hD hwf hbc).1
  | var hsource hout hinner ih =>
      subst_vars
      simp only [Value.toBC] at hbc
      simpa only [Value.toBC] using
        ((BC.Value.EndLifetimes.var rfl rfl).related hD
          (by simpa only [Value.toBC] using hwf) hbc).1
  | tuple hsource hout hlen hends ih =>
      rename_i source ended
      subst_vars
      cases hbc with
      | tuple hsourceBC houtBC hlenBC hendsBC =>
        simp only [Value.toBC] at hsourceBC
        injection hsourceBC
        subst_vars
        exact .tuple (τs := ended.map Value.toBC)
          (by simp only [Value.toBC]) rfl
          (by
            simpa using hlen.symm.trans (by simpa using hlenBC))
          (fun i hi => by
            have hiEnded : i < ended.length := by simpa using hi
            have hiSource : i < source.length := by omega
            have hb := hendsBC i (by simpa using hiSource)
            rw [List.getElem_map] at hb
            simpa only [List.getElem_map] using ih i hiSource
              (BC.Value.WellFormed.tuple_iff.mp
                (by simpa only [Value.toBC] using hwf)
                source[i].toBC
                (List.mem_map.mpr
                  ⟨source[i], List.getElem_mem hiSource, rfl⟩)) hb)
      | _ => simp_all [Value.toBC]
  | mutLoan hsource hout hf hlen hs =>
      subst_vars
      rename_i vis ℓ α₀ α τ_f τ'_f τs τs'
      have hlatest := latestFuture.endLifetimes hf hlen hs
      /- EndValue-MutLoan preserves the visibility flag, so the source and the ended
         value take the same ToBc-MutLoan rule; the two rules give different BC
         images, so the flag has to be split on. -/
      cases vis with
      | false =>
          simp only [Value.toBC] at hbc ⊢
          exact (hlatest.related hD
            (by simpa only [Value.toBC] using hwf) hbc).1
      | true =>
          simp only [Value.toBC] at hbc
          obtain ⟨τ_inner, houtBC, hinner⟩ := hbc.mutLoan_inv
          rw [houtBC]
          exact .mutLoan (by simp only [Value.toBC]) rfl
            (BC.LftLe.toEnded (some α))
            (hlatest.related hD
              (BC.Value.WellFormed.mutLoan_iff.mp
                (by simpa only [Value.toBC] using hwf)) hinner).1
  | mutBorrow hsource hout hp hc ih =>
      subst_vars
      simp only [Value.toBC] at hbc
      obtain ⟨τ_p', τ_c', houtBC, hpBC, hcBC⟩ := hbc.mutBorrow_inv
      rw [houtBC]
      have hwfb := BC.Value.WellFormed.mutBorrow_iff.mp
        (by simpa only [Value.toBC] using hwf)
      exact .mutBorrow (by simp only [Value.toBC]) rfl
        (BC.LftLe.fromEnded _)
        (hpBC.related hD hwfb.2.1 hp).1 (ih hwfb.2.2 hcBC)
  | deadMutBorrowNone hsource hout hp hc =>
      subst_vars
      simp only [Value.toBC] at hbc
      obtain ⟨τ_p', τ_c', houtBC, hpBC, hcBC⟩ := hbc.mutBorrow_inv
      rw [houtBC]
      have hwfb := BC.Value.WellFormed.mutBorrow_iff.mp
        (by simpa only [Value.toBC] using hwf)
      exact .mutBorrow (by simp only [Value.toBC]) rfl
        (BC.LftLe.fromEnded _)
        (hpBC.related hD hwfb.2.1 hp).1
        (hc.related hD hwfb.2.2 hcBC).1
  | deadMutBorrowSome hsource hout hp hc hinner ih =>
      subst_vars
      simp only [Value.toBC] at hbc
      obtain ⟨τ_p', τ_c', houtBC, hpBC, hcBC⟩ := hbc.mutBorrow_inv
      rw [houtBC]
      have hwfb := BC.Value.WellFormed.mutBorrow_iff.mp
        (by simpa only [Value.toBC] using hwf)
      exact .mutBorrow (by simp only [Value.toBC]) rfl
        (BC.LftLe.fromEnded _)
        (hpBC.related hD hwfb.2.1 hp).1
        (hc.related hD hwfb.2.2 hcBC).1
  | cyclicMutLoan hsource hout hf hlen hs =>
      subst_vars
      have hlatest := latestFuture.endLifetimes hf hlen hs
      /- Exactly as for `mutLoan`: `EndValue-CyclicMutLoan` preserves the
         visibility flag, and the two `ToBc` rules give different BC images. -/
      rename_i vis _ _ _ _ _ _
      cases vis with
      | false =>
          simp only [Value.toBC] at hbc ⊢
          exact (hlatest.related hD
            (by simpa only [Value.toBC] using hwf) hbc).1
      | true =>
          simp only [Value.toBC] at hbc
          obtain ⟨τ_inner, houtBC, hinner⟩ := hbc.mutLoan_inv
          rw [houtBC]
          exact .mutLoan (by simp only [Value.toBC]) rfl
            (BC.LftLe.toEnded _)
            (hlatest.related hD
              (BC.Value.WellFormed.mutLoan_iff.mp
                (by simpa only [Value.toBC] using hwf)) hinner).1
  | cyclicMutBorrow hsource hout hp hc hinner ih =>
      subst_vars
      /- A cyclic mutable borrow converts like a dead one: BC never sees the
         retained value, so the inner IH is unused. -/
      simp only [Value.toBC] at hbc
      obtain ⟨τ_p', τ_c', houtBC, hpBC, hcBC⟩ := hbc.mutBorrow_inv
      rw [houtBC]
      have hwfb := BC.Value.WellFormed.mutBorrow_iff.mp
        (by simpa only [Value.toBC] using hwf)
      exact .mutBorrow (by simp only [Value.toBC]) rfl
        (BC.LftLe.fromEnded _)
        (hpBC.related hD hwfb.2.1 hp).1
        (hc.related hD hwfb.2.2 hcBC).1
  | virtualMutLoan hsource hout hinner hf hlen hs ih =>
      subst_vars
      simp only [Value.toBC] at hbc
      have hlatest := latestFuture.endLifetimes hf hlen hs
      obtain ⟨τ_inner, houtBC, hinnerBC⟩ := hbc.mutLoan_inv
      rw [houtBC]
      exact .mutLoan (by simp only [Value.toBC]) rfl
        (BC.LftLe.toEnded _)
        (hlatest.related hD
          (BC.Value.WellFormed.mutLoan_iff.mp
            (by simpa only [Value.toBC] using hwf)) hinnerBC).1
  | fakeMutLoan hsource hout hinner ih =>
      subst_vars
      simp only [Value.toBC] at hbc
      obtain ⟨τ_inner, houtBC, hinnerBC⟩ := hbc.mutLoan_inv
      rw [houtBC]
      exact .mutLoan (by simp only [Value.toBC]) rfl
        (BC.LftLe.toEnded _)
        (ih (BC.Value.WellFormed.mutLoan_iff.mp
          (by simpa only [Value.toBC] using hwf)) hinnerBC)
  | shrLoan hsource hout hinner ih =>
      subst_vars
      rename_i vis ℓ α
      /- EndValue-SharedLoan preserves the visibility flag, so the source and the
         ended value take the same ToBc rule; as for a mutable loan, the two
         rules give different BC images, so the flag has to be split on. -/
      cases vis with
      | false =>
          simp only [Value.toBC] at hbc ⊢
          exact ih (by simpa only [Value.toBC] using hwf) hbc
      | true =>
          simp only [Value.toBC] at hbc
          obtain ⟨τ_inner, houtBC, hinnerBC⟩ := hbc.shrLoan_inv
          rw [houtBC]
          exact .shrLoan (by simp only [Value.toBC]) rfl
            (BC.LftLe.toEnded _)
            ((ih (BC.Value.WellFormed.shrLoan_iff.mp
              (by simpa only [Value.toBC] using hwf))
              hinnerBC).of_empty_alpha)
  | shrBorrow hsource hout h₀ hb =>
      subst_vars
      simp only [Value.toBC] at hbc
      obtain ⟨τ_inner, houtBC, hinnerBC⟩ := hbc.shrBorrow_inv
      rw [houtBC]
      exact .shrBorrow (by simp only [Value.toBC]) rfl
        (BC.LftLe.fromEnded _)
        (hb.related hD
          (BC.Value.WellFormed.shrBorrow_iff.mp
            (by simpa only [Value.toBC] using hwf)) hinnerBC).2.2.1
  | deadShrBorrowNone hsource hout hb =>
      subst_vars
      simp only [Value.toBC] at hbc
      obtain ⟨τ_inner, houtBC, hinnerBC⟩ := hbc.shrBorrow_inv
      rw [houtBC]
      exact .shrBorrow (by simp only [Value.toBC]) rfl
        (BC.LftLe.fromEnded _)
        (hb.related hD
          (BC.Value.WellFormed.shrBorrow_iff.mp
            (by simpa only [Value.toBC] using hwf)) hinnerBC).2.2.1
  | deadShrBorrowSome hsource hout hb hinner ih =>
      subst_vars
      simp only [Value.toBC] at hbc
      obtain ⟨τ_inner, houtBC, hinnerBC⟩ := hbc.shrBorrow_inv
      rw [houtBC]
      exact .shrBorrow (by simp only [Value.toBC]) rfl
        (BC.LftLe.fromEnded _)
        (hb.related hD
          (BC.Value.WellFormed.shrBorrow_iff.mp
            (by simpa only [Value.toBC] using hwf)) hinnerBC).2.2.1
  | box hsource hout hinner ih =>
      subst_vars
      simp only [Value.toBC] at hbc
      cases hbc with
      | box hsourceBC houtBC hinnerBC =>
        injection hsourceBC
        subst_vars
        exact .box (by simp only [Value.toBC]) rfl
          (ih (BC.Value.WellFormed.box_iff.mp
            (by simpa only [Value.toBC] using hwf)) hinnerBC)
      | lit hsource _ => cases hsource
      | var hsource _ => cases hsource
      | tuple hsource _ _ _ => cases hsource
      | mutBorrowDead hsource _ _ _ _ => cases hsource
      | mutBorrowLive hsource _ _ _ _ => cases hsource
      | shrBorrowDead hsource _ _ _ => cases hsource
      | shrBorrowLive hsource _ _ _ => cases hsource
      | mutLoanDead hsource _ _ _ => cases hsource
      | mutLoanLive hsource _ _ _ => cases hsource
      | shrLoanDead hsource _ _ _ => cases hsource
      | shrLoanLive hsource _ _ _ => cases hsource
      | adt hsource _ _ _ => cases hsource
      | cons hsource _ _ _ _ _ => cases hsource
      | bot hsource _ => cases hsource
  | adt hsource hout hlenτ hendsτ hlenυ hendsυ ih =>
      rename_i T n? cons αs τs ρs υs υs'
      subst_vars
      -- `Value.toBC` splits on `n?` and `cons`; both branches keep the
      -- lifetime/type arguments, which `EndLifetimes` rewrites identically on
      -- the source and on the ended value.
      -- `End-Bottom` may change a bottom's annotation, so the two endings of
      -- the type arguments need not be equal; they are related by subtyping
      have hwfAdt : BC.Value.WellFormed D Δ.toBC (BC.Value.adt T αs τs) := by
        cases n? with
        | none => simpa only [Value.toBC] using hwf
        | some n =>
            cases cons with
            | false => simpa only [Value.toBC] using hwf
            | true =>
                exact BC.Value.WellFormed.ofCons
                  (by simpa only [Value.toBC] using hwf)
      have hlist : ∀ (σs : List BC.Value) (hlenσ : τs.length = σs.length),
          (∀ j (hj : j < τs.length), BC.Value.EndLifetimes D Alpha τs[j] σs[j]) →
          BC.Subtype D Δ.toBC (Γ.killSet Alpha) ∅
            (.adt T (BC.endLftArgs Alpha αs) ρs)
            (.adt T (BC.endLftArgs Alpha αs) σs) := fun σs hlenσ hendsσ =>
        ((BC.Value.EndLifetimes.adt rfl rfl hlenτ hendsτ).related hD hwfAdt
          (BC.Value.EndLifetimes.adt rfl rfl hlenσ hendsσ)).1
      match hn : n?, hc : cons with
      | some n, true =>
          subst hn; subst hc
          simp only [Value.toBC] at hbc
          cases hbc with
          | cons hsourceBC houtBC hlenBC hendsBC hlenυBC hendsυBC =>
              injection hsourceBC with hT hn' hα hτ hυ
              subst_vars
              simp only [List.length_map] at hlenυBC
              refine .cons (τs := ρs) (υs := υs'.map Value.toBC)
                (by simp only [Value.toBC]; exact rfl) rfl ?_
                (by simp only [List.length_map]; omega) ?_
              · exact hlist _ hlenBC hendsBC
              · intro k hk
                simp only [List.length_map] at hk
                have hkυ : k < υs.length := by omega
                have hb := hendsυBC k (by simp only [List.length_map]; omega)
                rw [List.getElem_map] at hb
                simpa only [List.getElem_map] using ih k hkυ
                  ((BC.Value.WellFormed.cons_iff.mp
                    (by simpa only [Value.toBC] using hwf)).2.2
                    υs[k].toBC
                    (List.mem_map.mpr
                      ⟨υs[k], List.getElem_mem hkυ, rfl⟩)) hb
          | _ => simp only [reduceCtorEq] at *
      | some n, false =>
          subst hn; subst hc
          simp only [Value.toBC] at hbc
          cases hbc with
          | adt hsourceBC houtBC hlenBC hendsBC =>
              injection hsourceBC with hT hα hτ
              subst_vars
              simpa only [Value.toBC] using hlist _ hlenBC hendsBC
          | _ => simp only [reduceCtorEq] at *
      | none, _ =>
          subst hn
          simp only [Value.toBC] at hbc
          cases hbc with
          | adt hsourceBC houtBC hlenBC hendsBC =>
              injection hsourceBC with hT hα hτ
              subst_vars
              simpa only [Value.toBC] using hlist _ hlenBC hendsBC
          | _ => simp only [reduceCtorEq] at *
  | botNone hsource hout hc =>
      subst_vars
      simp only [Value.toBC] at hbc
      simpa only [Value.toBC] using
        ((BC.Value.EndLifetimes.bot rfl rfl hc).related hD
          (by simpa only [Value.toBC] using hwf) hbc).1
  | botSome hsource hout hinner hc ih =>
      subst_vars
      simp only [Value.toBC] at hbc
      simpa only [Value.toBC] using
        ((BC.Value.EndLifetimes.bot rfl rfl hc).related hD
          (by simpa only [Value.toBC] using hwf) hbc).1

private theorem BC.Values.existsEndLifetimes
    (Alpha : Finset Lifetime) :
    ∀ (τs : List BC.Value),
      (∀ τ ∈ τs, ∃ τ', BC.Value.EndLifetimes D Alpha τ τ') →
      ∃ τs' : List BC.Value, ∃ _hlen : τs.length = τs'.length,
        ∀ i (hi : i < τs.length), BC.Value.EndLifetimes D Alpha τs[i] τs'[i] := by
  intro τs
  induction τs with
  | nil =>
      intro _
      refine ⟨[], rfl, ?_⟩
      intro i hi
      simp at hi
  | cons τ τs ihTail =>
      intro hs
      obtain ⟨τ', hτ⟩ := hs τ (by simp)
      obtain ⟨τs', hlen, hends⟩ := ihTail (fun w hw => hs w (by simp [hw]))
      refine ⟨τ' :: τs', by simp [hlen], ?_⟩
      intro i hi
      cases i with
      | zero => exact hτ
      | succ i =>
          simpa only [List.getElem_cons_succ] using
            hends i (by simpa using hi)

theorem BC.Value.existsEndLifetimes
    (Alpha : Finset Lifetime) :
    ∀ τ : BC.Value, ∃ τ', τ.EndLifetimes D Alpha τ' := by
  intro τ
  induction τ using BC.Value.induct with
  | lit l => exact ⟨.lit l, .lit rfl rfl⟩
  | var name => exact ⟨.var name, .var rfl rfl⟩
  | tuple τs ihs =>
      have listExists :
          ∃ τs' : List BC.Value,
            ∃ hlen : τs.length = τs'.length,
            ∀ i (hi : i < τs.length),
              BC.Value.EndLifetimes D Alpha τs[i] τs'[i] := by
        induction τs with
        | nil =>
            refine ⟨[], rfl, ?_⟩
            intro i hi
            simp at hi
        | cons τ τs ihTail =>
            obtain ⟨τ', hτ⟩ := ihs τ (by simp)
            obtain ⟨τs', hlen, hends⟩ :=
              ihTail (fun source hmem => ihs source (by simp [hmem]))
            refine ⟨τ' :: τs', by simp [hlen], ?_⟩
            intro i hi
            cases i with
            | zero => exact hτ
            | succ i =>
                simpa only [List.getElem_cons_succ] using
                  hends i (by simpa using hi)
      obtain ⟨τs', hlen, hends⟩ := listExists
      exact ⟨.tuple τs', .tuple rfl rfl hlen hends⟩
  | mutBorrow α τ_p τ_c ihp ihc =>
      obtain ⟨τ'_p, hp⟩ := ihp
      obtain ⟨τ'_c, hc⟩ := ihc
      by_cases hα : BC.LftMem α Alpha
      · exact ⟨.mutBorrow none τ'_p τ'_c,
          .mutBorrowDead rfl rfl hα hp hc⟩
      · exact ⟨.mutBorrow α τ'_p τ'_c,
          .mutBorrowLive rfl rfl hα hp hc⟩
  | shrBorrow α τ ih =>
      obtain ⟨τ', hτ⟩ := ih
      by_cases hα : BC.LftMem α Alpha
      · exact ⟨.shrBorrow none τ', .shrBorrowDead rfl rfl hα hτ⟩
      · exact ⟨.shrBorrow α τ', .shrBorrowLive rfl rfl hα hτ⟩
  | mutLoan α τ ih =>
      obtain ⟨τ', hτ⟩ := ih
      by_cases hα : BC.LftMem α Alpha
      · exact ⟨.mutLoan none τ', .mutLoanDead rfl rfl hα hτ⟩
      · exact ⟨.mutLoan α τ', .mutLoanLive rfl rfl hα hτ⟩
  | shrLoan α τ ih =>
      obtain ⟨τ', hτ⟩ := ih
      by_cases hα : BC.LftMem α Alpha
      · exact ⟨.shrLoan none τ', .shrLoanDead rfl rfl hα hτ⟩
      · exact ⟨.shrLoan α τ', .shrLoanLive rfl rfl hα hτ⟩
  | box τ ih =>
      obtain ⟨τ', hτ⟩ := ih
      exact ⟨.box τ', .box rfl rfl hτ⟩
  | bot τ ih => exact ⟨.bot τ, .bot rfl rfl (BC.Compat.refl rfl)⟩
  | adt T αs τs ihs =>
      obtain ⟨τs', hlen, hends⟩ := BC.Values.existsEndLifetimes Alpha τs ihs
      exact ⟨.adt T (BC.endLftArgs Alpha αs) τs', .adt rfl rfl hlen hends⟩
  | cons T n αs τs υs ihτ ihυ =>
      obtain ⟨τs', hlenτ, hendsτ⟩ := BC.Values.existsEndLifetimes Alpha τs ihτ
      obtain ⟨υs', hlenυ, hendsυ⟩ := BC.Values.existsEndLifetimes Alpha υs ihυ
      exact ⟨.cons T n (BC.endLftArgs Alpha αs) τs' υs',
        .cons rfl rfl hlenτ hendsτ hlenυ hendsυ⟩

/-- LLBCα typing is preserved when an endable lifetime group is ended in the
    observed BC type.

    The typing is stated at `Α = ∅`: `BC.Subtype.endLifetimes`, which transports
    the underlying BC derivation, is itself only available at `∅`, and nothing
    relates an enclosing shared loan of `Γ` to one of `Γ.killSet Alpha`. -/
private theorem HasType.endLifetimes {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Alpha : Finset Lifetime}
    (hD : D.WellFormed)
    (hgroup : BC.IsEndableLftGroup Γ Alpha)
    {v v' : Value} {τ τ' : BC.Value}
    (hty : HasType D Δ Γ ∅ v τ)
    (hwf : BC.Value.WellFormed D Δ.toBC v.toBC)
    (hendv : v.EndLifetimes D Alpha v')
    (hend : τ.EndLifetimes D Alpha τ') :
    HasType D Δ (Γ.killSet Alpha) ∅ v' τ' := by
  obtain ⟨τ_v, hto, hsub⟩ := hty
  obtain ⟨τ'_v, hendτ_v⟩ :=
    BC.Value.existsEndLifetimes Alpha τ_v
  have hendSource : v.toBC.EndLifetimes D Alpha τ'_v := by
    rw [hto.toBC_eq]
    exact hendτ_v
  have hsubv : BC.Subtype D Δ.toBC (Γ.killSet Alpha) ∅ v'.toBC τ'_v :=
    hendv.toBCSubtype hD hwf hendSource
  /- `v'.toBC` is well formed because `τ'_v` is an ending of the well-formed
     `v.toBC`, and `hsubv` relates the two. -/
  have hwf' : BC.Value.WellFormed D Δ.toBC v'.toBC :=
    (hsubv.wellFormed_iff hD).mpr
      ((BC.Value.EndLifetimes.wellFormed_compat hD hendSource).1.mp hwf)
  exact ⟨v'.toBC, ToBC.total (hendv.consIndexed hto.consIndexed),
    BC.Subtype.trans hsubv
      (hsub.endLifetimes hD hgroup (hto.toBC_eq ▸ hwf) hendτ_v hend)⟩

end BorrowCheck.LLBCA

end
