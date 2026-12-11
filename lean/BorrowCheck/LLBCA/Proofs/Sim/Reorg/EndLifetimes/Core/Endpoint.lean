module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.Cleanup

@[expose] public section

namespace BorrowCheck.LLBCA

private theorem endLifetime_coe_dead {Γ : BC.LftCtx} {α : Option Lifetime}
    (h : BC.LftDead Γ α) : BC.LftCtx.endLft Γ α = none := by
  rw [BC.LftCtx.endLft, if_pos h]

private theorem endLifetime_coe_live {Γ : BC.LftCtx} {α : Option Lifetime}
    (h : ¬ BC.LftDead Γ α) : BC.LftCtx.endLft Γ α = α := by
  rw [BC.LftCtx.endLft, if_neg h]

private theorem Write.read_source
    {v new out : Value} {P : PathElems}
    (hwrite : Write v P new out) :
    ∃ old, Read v P old := by
  induction hwrite with
  | ifThenElse hv hp ho hi ih =>
      obtain ⟨old, hr⟩ := ih
      exact ⟨old, .ifThenElse hv hp hr⟩
  | resLoan hv hp ho hi ih =>
      obtain ⟨old, hr⟩ := ih
      exact ⟨old, .resLoan hv hp hr⟩
  | activatedResLoan hv hp ho hi ih =>
      obtain ⟨old, hr⟩ := ih
      exact ⟨old, .activatedResLoan hv hp hr⟩
  | activatedResBorrow hv hp ho hi ih =>
      obtain ⟨old, hr⟩ := ih
      exact ⟨old, .activatedResBorrow hv hp hr⟩
  | cyclicResLoan hv hp ho hi ih =>
      obtain ⟨old, hr⟩ := ih
      exact ⟨old, .cyclicResLoan hv hp hr⟩
  | base hP hout =>
      exact ⟨_, .base hP rfl⟩
  | var hv hP hout hinner ih =>
      obtain ⟨old, hread⟩ := ih
      exact ⟨old, .var hv hP hread⟩
  | derefBox hv hP hout hinner ih =>
      obtain ⟨old, hread⟩ := ih
      exact ⟨old, .derefBox hv hP hread⟩
  | derefMutBorrow hv hP hout hinner ih =>
      obtain ⟨old, hread⟩ := ih
      exact ⟨old, .derefMutBorrow hv hP hread⟩
  | pinnedMutBorrow hv hP hout hinner ih =>
      obtain ⟨old, hread⟩ := ih
      exact ⟨old, .pinnedMutBorrow hv hP hread⟩
  | cyclicMutBorrow hv hP hout hinner ih =>
      obtain ⟨old, hread⟩ := ih
      exact ⟨old, .cyclicMutBorrow hv hP hread⟩
  | virtualMutLoan hv hP hout hinner ih =>
      obtain ⟨old, hread⟩ := ih
      exact ⟨old, .virtualMutLoan hv hP hread⟩
  | fakeMutLoan hv hP hout hinner ih =>
      obtain ⟨old, hread⟩ := ih
      exact ⟨old, .fakeMutLoan hv hP hread⟩
  | bot hv hP hout hinner ih =>
      obtain ⟨old, hread⟩ := ih
      exact ⟨old, .bot hv hP hread⟩
  | deadMutBorrow hv hP hout hinner ih =>
      obtain ⟨old, hread⟩ := ih
      exact ⟨old, .deadMutBorrow hv hP hread⟩
  | deadShrBorrow hv hP hout hinner ih =>
      obtain ⟨old, hread⟩ := ih
      exact ⟨old, .deadShrBorrow hv hP hread⟩
  | shrLoan hv hP hout hinner ih =>
      obtain ⟨old, hread⟩ := ih
      exact ⟨old, .shrLoan hv hP hread⟩
  | fieldTuple hv hlookup hP hout hinner ih =>
      obtain ⟨old, hread⟩ := ih
      exact ⟨old, .fieldTuple hv hlookup hP hread⟩

  | fieldAdt hv hlookup hP hout hinner ih =>
      obtain ⟨old, hread⟩ := ih
      exact ⟨old, .fieldAdt hv hlookup hP hread⟩
  | fieldVariants hv hlookup hP hout hinner ih =>
      obtain ⟨old, hread⟩ := ih
      exact ⟨old, .fieldVariants hv hlookup hP hread⟩

theorem BC.Ty.EndLifetimes.write_left_llbca
    {Γ : BC.LftCtx}
    {v old new out : Value} {τ' : BC.Ty}
    {P : PathElems}
    (hend : v.toBC.EndLifetimes D Γ τ')
    (hread : Read v P old)
    (hwrite : Write v P new out)
    (hsame : ∀ {target},
      old.toBC.EndLifetimes D Γ target →
      new.toBC.EndLifetimes D Γ target) :
    out.toBC.EndLifetimes D Γ τ' := by
  induction hwrite generalizing old τ' with
  | @ifThenElse source new out inner inner' s b τ_i_0 τ P Q hv hp ho hi ih =>
      subst hv; subst hp; subst ho
      cases b with
      | false =>
          simp only [Value.toBC] at hend ⊢
          cases hend with
          | ifThenElse hs ht h₀ h₁ =>
              cases hs
              exact .ifThenElse rfl ht h₀ (ih h₁ (hread.after_child rfl) hsame)
          | lit hs | var hs | tuple hs | adt hs | cons hs | mutBorrowDead hs
          | mutBorrowLive hs | shrBorrowDead hs | shrBorrowLive hs | mutLoanDead hs
          | mutLoanLive hs | shrLoanDead hs | shrLoanLive hs | resLoan hs
          | resBorrow hs | box hs | bot hs | symbolic hs | fnPtr hs | variants hs => cases hs
      | true =>
          simp only [Value.toBC] at hend ⊢
          cases hend with
          | ifThenElse hs ht h₀ h₁ =>
              cases hs
              exact .ifThenElse rfl ht (ih h₀ (hread.after_child rfl) hsame) h₁
          | lit hs | var hs | tuple hs | adt hs | cons hs | mutBorrowDead hs
          | mutBorrowLive hs | shrBorrowDead hs | shrBorrowLive hs | mutLoanDead hs
          | mutLoanLive hs | shrLoanDead hs | shrLoanLive hs | resLoan hs
          | resBorrow hs | box hs | bot hs | symbolic hs | fnPtr hs | variants hs => cases hs
  | @resLoan source new out c c' res vis ℓ α₀ β₀ α β p f ts P Q hv hp ho hi ih =>
      subst hv; subst hp; subst ho
      cases res with
      | false =>
          cases vis with
          | false => simpa only [Value.toBC] using hend
          | true => simpa only [Value.toBC] using hend
      | true =>
          simp only [Value.toBC] at hend ⊢
          cases hend with
          | resLoan hs ht hα hβ he_p he_c he_f =>
              injection hs
              subst_free
              exact .resLoan rfl rfl rfl rfl he_p (ih he_c (hread.after_child rfl) hsame) he_f
          | lit hs | var hs | tuple hs | adt hs | cons hs | mutBorrowDead hs
          | mutBorrowLive hs | shrBorrowDead hs | shrBorrowLive hs | mutLoanDead hs
          | mutLoanLive hs | shrLoanDead hs | shrLoanLive hs | resBorrow hs
          | box hs | bot hs | symbolic hs | ifThenElse hs | fnPtr hs | variants hs => cases hs
  | activatedResLoan hv hp ho hi ih | activatedResBorrow hv hp ho hi ih =>
      subst hv; subst ho
      simpa only [Value.toBC] using hend
  | @cyclicResLoan source new out c c' vis ℓ Α_c β₀ β f ts P Q hv hp ho hi ih =>
      subst hv; subst ho
      cases vis with
      | false => simpa only [Value.toBC] using hend
      | true => simpa only [Value.toBC] using hend
  | base hP hout =>
      subst_vars
      have hold := hread.det (.base rfl rfl)
      subst old
      exact hsame hend
  | var hv hP hout hinner ih =>
      subst_vars
      simpa only [Value.toBC] using hend
  | derefBox hv hP hout hinner ih =>
      subst_vars
      obtain ⟨old₀, hread₀⟩ := hinner.read_source
      have hold : old = old₀ :=
        hread.det (.derefBox rfl rfl hread₀)
      subst old
      simp only [Value.toBC] at hend ⊢
      cases hend with
      | box hsource htarget hinnerEnd =>
          injection hsource
          subst_vars
          exact .box rfl rfl
            (ih hinnerEnd hread₀ hsame)
      | _ => simp only [reduceCtorEq] at *
  | derefMutBorrow hv hP hout hinner ih =>
      subst_vars
      obtain ⟨old₀, hread₀⟩ := hinner.read_source
      have hold : old = old₀ :=
        hread.det (.derefMutBorrow rfl rfl hread₀)
      subst old
      simp only [Value.toBC] at hend ⊢
      obtain ⟨τ'_p, τ'_c, rfl, hp, hc⟩ :=
        hend.mutBorrow_inv
      have hc' := ih hc hread₀ hsame
      rename_i v_n ℓ α₀ α τ_p_0 τ_p current current' Pi
      by_cases hα : BC.LftDead Γ α
      · exact .mutBorrowDead rfl
          (by rw [endLifetime_coe_dead hα]; rfl) hα hp hc'
      · exact .mutBorrowLive rfl
          (by rw [endLifetime_coe_live hα])
          (BC.LftLiveOpt.of_not_dead (by simpa using hα)) hp hc'
  | pinnedMutBorrow hv hP hout hinner ih =>
      subst_vars
      simpa only [Value.toBC] using hend
  | cyclicMutBorrow hv hP hout hinner ih =>
      /- The retained value is hidden from BC, exactly as a dead mutable
         borrow's is, so the BC image does not move. -/
      subst_vars
      simpa only [Value.toBC] using hend
  | virtualMutLoan hv hP hout hinner ih =>
      subst_vars
      simpa only [Value.toBC] using hend
  | fakeMutLoan hv hP hout hinner ih =>
      subst_vars
      obtain ⟨old₀, hread₀⟩ := hinner.read_source
      have hold : old = old₀ :=
        hread.det (.fakeMutLoan rfl rfl hread₀)
      subst old
      simp only [Value.toBC] at hend ⊢
      obtain ⟨target, rfl, hinnerEnd⟩ :=
        hend.mutLoan_inv
      have hinnerEnd' :=
        ih hinnerEnd hread₀ hsame
      rename_i v_n inner out α Pi
      by_cases hα : BC.LftDead Γ α
      · exact .mutLoanDead rfl
          (by rw [endLifetime_coe_dead hα]; rfl) hα hinnerEnd'
      · exact .mutLoanLive rfl
          (by rw [endLifetime_coe_live hα])
          (BC.LftLiveOpt.of_not_dead (by simpa using hα)) hinnerEnd'
  | bot hv hP hout hinner ih =>
      subst_vars
      simpa only [Value.toBC] using hend
  | deadMutBorrow hv hP hout hinner ih =>
      subst_vars
      simpa only [Value.toBC] using hend
  | deadShrBorrow hv hP hout hinner ih =>
      subst_vars
      simpa only [Value.toBC] using hend
  | @shrLoan _ _ _ _ _ vis _ α _ _ hv hP hout hinner ih =>
      /- `Value.toBC` only reduces at a shared loan once `vis` is a literal, and
         a hidden loan has no BC node at all. -/
      subst_vars
      obtain ⟨old₀, hread₀⟩ := hinner.read_source
      have hold : old = old₀ :=
        hread.det (.shrLoan rfl rfl hread₀)
      subst old
      cases vis with
      | false =>
          simp only [Value.toBC] at hend ⊢
          exact ih hend hread₀ hsame
      | true =>
          simp only [Value.toBC] at hend ⊢
          obtain ⟨target, rfl, hinnerEnd⟩ :=
            hend.shrLoan_inv
          have hinnerEnd' :=
            ih hinnerEnd hread₀ hsame
          by_cases hα : BC.LftDead Γ α
          · exact .shrLoanDead rfl
              (by rw [endLifetime_coe_dead hα]; rfl) hα hinnerEnd'
          · exact .shrLoanLive rfl
              (by rw [endLifetime_coe_live hα])
              (BC.LftLiveOpt.of_not_dead (by simpa using hα)) hinnerEnd'
  | @fieldTuple _ _ _ component target vs index
      _ Pi hv hlookup hP hout hinner ih =>
      subst_vars
      obtain ⟨old₀, hread₀⟩ := hinner.read_source
      have hold : old = old₀ :=
        hread.det (.fieldTuple rfl hlookup rfl hread₀)
      subst old
      simp only [Value.toBC] at hend ⊢
      cases hend with
      | tuple hsource htarget hlen hends =>
          injection hsource
          subst_vars
          rename_i targetTypes
          obtain ⟨hi, hget⟩ :=
            List.getElem?_eq_some_iff.mp hlookup
          exact .tuple rfl rfl
            (by simpa only [List.length_map, List.length_set] using hlen)
            (fun j hj => by
            by_cases hji : j = index
            · subst j
              have hendComponent :=
                hends index (by simpa using hi)
              rw [List.getElem_map, hget] at hendComponent
              simpa [List.getElem_map, List.getElem_set, hi] using
                ih hendComponent hread₀ hsame
            · have hjSource : j < vs.length := by
                simpa only [List.length_map, List.length_set] using hj
              have hendj := hends j (by simpa using hjSource)
              rw [List.getElem_map] at hendj
              simpa [List.getElem_map,
                List.getElem_set_ne (fun h => hji h.symm)] using
                hendj)
      | _ => simp only [reduceCtorEq] at *

  | @fieldAdt _ _ _ component target T n consFlag αs τs vs ηs ζ φ index _ Pi
      hv hlookup hP hout hinner ih =>
      subst_vars
      obtain ⟨old₀, hread₀⟩ := hinner.read_source
      have hold : old = old₀ :=
        hread.det (.fieldAdt rfl hlookup rfl hread₀)
      subst old
      have hunfolded :
          consFlag = true →
            (Value.adt T n consFlag αs τs
              (vs.set index target) ηs ζ φ).toBC.EndLifetimes D Γ τ' := by
        intro hcons
        subst hcons
        simp only [Value.toBC] at hend ⊢
        cases hend with
        | cons hsource htarget hlenτ hcompatτ hlenυ hends =>
            injection hsource
            subst_vars
            obtain ⟨hi, hget⟩ :=
              List.getElem?_eq_some_iff.mp hlookup
            exact .cons rfl rfl hlenτ hcompatτ
              (by simpa only [List.length_map, List.length_set] using hlenυ)
              (fun j hj => by
                by_cases hji : j = index
                · subst j
                  have hendComponent :=
                    hends index (by simpa using hi)
                  rw [List.getElem_map, hget] at hendComponent
                  simpa [List.getElem_map, List.getElem_set, hi] using
                    ih hendComponent hread₀ hsame
                · have hjSource : j < vs.length := by
                    simpa only [List.length_map, List.length_set] using hj
                  have hendj := hends j (by simpa using hjSource)
                  rw [List.getElem_map] at hendj
                  simpa [List.getElem_map,
                    List.getElem_set_ne (fun h => hji h.symm)] using
                    hendj)
        | _ => simp only [reduceCtorEq] at *
      cases consFlag with
      | false =>
          cases αs with
          | none => simpa only [Value.toBC] using hend
          | some hdr =>
              obtain ⟨lfts, θ₀⟩ := hdr
              simpa only [Value.toBC] using hend
      | true => exact hunfolded rfl
  | @fieldVariants _ _ _ component target T n τs vs V index _ Pi
      hv hlookup hP hout hinner ih =>
      subst_vars
      obtain ⟨old₀, hread₀⟩ := hinner.read_source
      have hold : old = old₀ :=
        hread.det (.fieldVariants rfl hlookup rfl hread₀)
      subst old
      simp only [Value.toBC] at hend ⊢
      obtain ⟨hi, hget⟩ := List.getElem?_eq_some_iff.mp hlookup
      obtain ⟨τs₁, V₁, rfl, -, -, -, hnone, hlenυ, hendsV⟩ :=
        BC.Ty.EndLifetimes.variants_inv hend
      by_cases hn : n < V.length
      · have hlk : BC.Variants.lookup (V.set n (some (vs.map Value.toBC))) n =
            some (vs.map Value.toBC) := BC.Variants.lookup_set_self hn
        obtain ⟨μs, hμ⟩ : ∃ μs, BC.Variants.lookup V₁ n = some μs :=
          Option.ne_none_iff_exists'.mp (fun h => by
            rw [(hnone n).mpr h] at hlk
            cases hlk)
        have hl := hlenυ n _ _ hlk hμ
        have hV₁ : V₁.set n (some μs) = V₁ := by
          have hn₁ := BC.Variants.lt_length_of_lookup hμ
          rw [BC.Variants.lookup_of_lt hn₁] at hμ
          rw [← hμ, List.set_getElem_self]
        have hset := BC.Ty.EndLifetimes.variants_set (n := n)
          (υs := (vs.set index target).map Value.toBC) (υs' := μs) hend
          (by simpa only [List.length_map, List.length_set] using hl)
          (fun j hj hj' => by
            have hjSource : j < vs.length := by
              simpa only [List.length_map, List.length_set] using hj
            have hendj := hendsV n _ μs hlk hμ j (by simpa using hjSource) hj'
            by_cases hji : j = index
            · subst j
              rw [List.getElem_map, hget] at hendj
              simpa [List.getElem_map, List.getElem_set, hi] using
                ih hendj hread₀ hsame
            · rw [List.getElem_map] at hendj
              simpa [List.getElem_map,
                List.getElem_set_ne (fun h => hji h.symm)] using
                hendj)
        rwa [List.set_set, hV₁] at hset
      · rw [List.set_eq_of_length_le (by omega)] at hend ⊢
        exact hend

private theorem bindingsToBC_endLifetimes_set_left
    {Γ : BC.LftCtx} :
    ∀ {bindings : List (Binder × Value)}
      {targets : List (String × BC.Ty)}
      {i : Nat} {b : Binder} {root root' : Value},
      List.Forall₂
        (fun p p' =>
          p.1 = p'.1 ∧
          p.2.EndLifetimes D Γ p'.2)
        (bindingsToBC bindings) targets →
      bindings[i]? = some (b, root) →
      (∀ {target},
        root.toBC.EndLifetimes D Γ target →
        root'.toBC.EndLifetimes D Γ target) →
      List.Forall₂
        (fun p p' =>
          p.1 = p'.1 ∧
          p.2.EndLifetimes D Γ p'.2)
        (bindingsToBC (bindings.set i (b, root'))) targets := by
  intro bindings
  induction bindings with
  | nil =>
      intro targets i b root root' hend hget
      simp at hget
  | cons p bindings ih =>
      intro targets i b root root' hend hget hsame
      obtain ⟨b₀, v₀⟩ := p
      cases i with
      | zero =>
          simp only [List.getElem?_cons_zero,
            Option.some.injEq] at hget
          cases hget
          simp only [List.set_cons_zero]
          cases b with
          | anon =>
              simpa [bindingsToBC] using hend
          | named x =>
              simp only [bindingsToBC, List.filterMap_cons] at hend ⊢
              cases hend with
              | cons hhead htail =>
                  exact .cons ⟨hhead.1, hsame hhead.2⟩ htail
      | succ i =>
          simp only [List.getElem?_cons_succ] at hget
          simp only [List.set_cons_succ]
          cases b₀ with
          | anon =>
              simpa [bindingsToBC] using ih hend hget hsame
          | named x =>
              simp only [bindingsToBC, List.filterMap_cons] at hend ⊢
              cases hend with
              | cons hhead htail =>
                  exact .cons hhead (ih htail hget hsame)

theorem BC.Env.EndLifetimes.write_left_llbca
    {Γ : BC.LftCtx}
    {Ω Ω' : Env} {Ω_r : BC.Env} {π : Path}
    {old new : Value}
    (hend : BC.Env.EndLifetimes D Γ Ω.toBC Ω_r)
    (hread : EnvRead Ω π old)
    (hwrite : EnvWrite Ω π new Ω')
    (hsame : ∀ {target},
      old.toBC.EndLifetimes D Γ target →
      new.toBC.EndLifetimes D Γ target) :
    BC.Env.EndLifetimes D Γ Ω'.toBC Ω_r := by
  cases hread with
  | base hlook hread =>
      cases hwrite with
      | @base root root' hlook' hwrite hΩ =>
          rw [hlook] at hlook'
          injection hlook' with hroot
          subst root
          subst Ω'
          obtain ⟨b, hget, hvalue⟩ :=
            Option.map_eq_some_iff.mp hlook
          subst hvalue
          simp only [BC.Env.EndLifetimes, Env.toBC] at hend ⊢
          by_cases hlt : π.pos < Ω.curFrame.bindings.length
          · have hget_c : Ω.curFrame.bindings[π.pos]? = some (b.1, b.2) := by
              rw [Env.curFrame_bindings_getElem? hlt]
              exact hget
            rw [Env.curFrame_bindings_update Ω π.pos root' hget_c]
            exact bindingsToBC_endLifetimes_set_left
              hend hget_c (fun hrootEnd =>
                BC.Ty.EndLifetimes.write_left_llbca
                  hrootEnd hread hwrite hsame)
          · have hnone : Ω.curFrame.bindings[π.pos]? = none :=
              List.getElem?_eq_none (Nat.le_of_not_lt hlt)
            rw [Env.curFrame_bindings_update_of_none Ω π.pos root' hnone]
            exact hend

/-- Ending a lifetime after it was already dropped to `∅` when dead gives the
    same result as ending it once. -/
private theorem endLifetime_coe_endIf {Ξ Γ : BC.LftCtx}
    (hΞ : ∀ α, BC.LftDead Ξ α → BC.LftDead Γ α) (α : Option Lifetime) :
    BC.LftCtx.endLft Γ (if BC.LftDead Ξ α then none else α) = BC.LftCtx.endLft Γ α := by
  by_cases h : BC.LftDead Ξ α
  · rw [if_pos h, BC.LftCtx.endLft, if_pos (BC.LftDead.emptyDead rfl), BC.LftCtx.endLft, if_pos (hΞ _ h)]
  · rw [if_neg h]

private theorem BC.Ty.EndLifetimes.resLoan_observers {Γ : BC.LftCtx}
    {α α' β β' : Option Lifetime} {p c f target : BC.Ty}
    (h : (BC.Ty.resLoan α p c β f).EndLifetimes D Γ target)
    (ha : BC.LftCtx.endLft Γ α' = BC.LftCtx.endLft Γ α)
    (hb : BC.LftCtx.endLft Γ β' = BC.LftCtx.endLft Γ β) :
    (BC.Ty.resLoan α' p c β' f).EndLifetimes D Γ target := by
  cases h with
  | resLoan hs ht hα hβ hp hc hf =>
      injection hs with h1 h2 h3 h4 h5
      rw [BC.LftVar.monadLift_inj] at h1 h4
      subst h1 h2 h3 h4 h5
      exact .resLoan rfl ht (hα.trans ha.symm) (hβ.trans hb.symm) hp hc hf
  | lit hs | var hs | tuple hs | adt hs | cons hs | mutBorrowDead hs | mutBorrowLive hs
  | shrBorrowDead hs | shrBorrowLive hs | mutLoanDead hs | mutLoanLive hs
  | shrLoanDead hs | shrLoanLive hs | resBorrow hs | box hs | bot hs
  | symbolic hs | ifThenElse hs | fnPtr hs | variants hs => cases hs

private theorem BC.Ty.EndLifetimes.resBorrow_observers {Γ : BC.LftCtx}
    {α α' β β' : Option Lifetime} {p f target : BC.Ty}
    (h : (BC.Ty.resBorrow α p β f).EndLifetimes D Γ target)
    (ha : BC.LftCtx.endLft Γ α' = BC.LftCtx.endLft Γ α)
    (hb : BC.LftCtx.endLft Γ β' = BC.LftCtx.endLft Γ β) :
    (BC.Ty.resBorrow α' p β' f).EndLifetimes D Γ target := by
  cases h with
  | resBorrow hs ht hα hβ hp hf =>
      injection hs with h1 h2 h3 h4
      rw [BC.LftVar.monadLift_inj] at h1 h3
      subst h1 h2 h3 h4
      exact .resBorrow rfl ht (hα.trans ha.symm) (hβ.trans hb.symm) hp hf
  | lit hs | var hs | tuple hs | adt hs | cons hs | mutBorrowDead hs | mutBorrowLive hs
  | shrBorrowDead hs | shrBorrowLive hs | mutLoanDead hs | mutLoanLive hs
  | shrLoanDead hs | shrLoanLive hs | resLoan hs | box hs | bot hs
  | symbolic hs | ifThenElse hs | fnPtr hs | variants hs => cases hs

/-- A step deciding deadness in `Ξ` keeps the BC ending in any `Γ` in which every lifetime
    dead in `Ξ` is dead. -/
theorem DirectSimpleEnd.endTargetOf
    {Ξ Γ : BC.LftCtx}
    {Ω Ω' : Env} {Ω_r : BC.Env}
    (hstep : DirectSimpleEnd Ξ Ω Ω')
    (hΞ : ∀ α, BC.LftDead Ξ α → BC.LftDead Γ α)
    (hend : BC.Env.EndLifetimes D Γ Ω.toBC Ω_r) :
    BC.Env.EndLifetimes D Γ Ω'.toBC Ω_r := by
  cases hstep with
  | @resLoanKeep π res vis ℓ α₀ α p c β₀ β f ts hr hd hl hw =>
      have hdead := hΞ _ (BC.LftDead.iff_not_liveNonempty.mpr (fun h => hd h.valid))
      refine BC.Env.EndLifetimes.write_left_llbca hend hr hw ?_
      intro target hold
      cases res with
      | false =>
          cases vis with
          | false => simpa only [Value.toBC] using hold
          | true => simpa only [Value.toBC] using hold
      | true =>
          simp only [Value.toBC] at hold ⊢
          exact BC.Ty.EndLifetimes.resLoan_observers hold
            (by simp [BC.LftCtx.endLft, hdead, BC.LftDead.emptyDead rfl]) rfl
  | resBorrowKeep hr hd hl hw =>
      rename_i π res_b ℓ α₀ α p ts β₀ β f₀ f
      have hdead := hΞ _ (BC.LftDead.iff_not_liveNonempty.mpr (fun h => hd h.valid))
      refine BC.Env.EndLifetimes.write_left_llbca hend hr hw ?_
      intro target hold
      cases res_b with
      | false =>
          simp only [Value.toBC] at hold ⊢
          obtain ⟨p, c, rfl, hp, hc⟩ := hold.mutBorrow_inv
          exact .mutBorrowDead rfl (by rw [endLifetime_coe_dead hdead]; rfl) (.emptyDead rfl) hp hc
      | true =>
          simp only [Value.toBC] at hold ⊢
          exact BC.Ty.EndLifetimes.resBorrow_observers (α := some α) hold rfl
            (by simp [BC.LftCtx.endLft, hdead, BC.LftDead.emptyDead rfl])
  | cyclicResBorrowKeep hr hd hl hw =>
      have hdead := hΞ _ (BC.LftDead.iff_not_liveNonempty.mpr (fun h => hd h.valid))
      refine BC.Env.EndLifetimes.write_left_llbca hend hr hw ?_
      intro target hold
      simp only [Value.toBC] at hold ⊢
      obtain ⟨p, c, rfl, hp, hc⟩ := hold.mutBorrow_inv
      exact .mutBorrowDead rfl (by rw [endLifetime_coe_dead hdead]; rfl) (.emptyDead rfl) hp hc
  | activatedResLoan hr hd hw =>
      refine BC.Env.EndLifetimes.write_left_llbca hend hr hw ?_
      intro target hold
      simp only [Value.toBC] at hold ⊢
      exact BC.Ty.EndLifetimes.resLoan_observers hold
        (endLifetime_coe_endIf hΞ _)
        (endLifetime_coe_endIf hΞ _)
  | activatedResBorrow hr hd hw =>
      refine BC.Env.EndLifetimes.write_left_llbca hend hr hw ?_
      intro target hold
      simp only [Value.toBC] at hold ⊢
      exact BC.Ty.EndLifetimes.resBorrow_observers hold
        (endLifetime_coe_endIf hΞ _)
        (endLifetime_coe_endIf hΞ _)
  | deadMutBorrow hread hmem hwrite =>
      have hdead := hΞ _ (BC.LftDead.iff_not_liveNonempty.mpr (fun h => hmem h.valid))
      exact BC.Env.EndLifetimes.write_left_llbca
        hend hread hwrite (by
        intro target hold
        simp only [Value.toBC] at hold ⊢
        obtain ⟨τ'_p, τ'_c, rfl, hp, hc⟩ :=
          hold.mutBorrow_inv
        exact .mutBorrowDead rfl
          (by rw [endLifetime_coe_dead hdead]; rfl) (.emptyDead rfl) hp hc)
  | pinnedMutBorrowReset hread hmem hwrite =>
      /- ReorgEnd-PinnedMutableBorrow-Reset: BC sees `&β mut (τ_p | τ_c)` with `β` dead
         become `&∅ mut (τ_p | τ_c)`, which `jend` reaches the same way. -/
      have hdead := hΞ _ (BC.LftDead.iff_not_liveNonempty.mpr (fun h => hmem h.valid))
      exact BC.Env.EndLifetimes.write_left_llbca
        hend hread hwrite (by
        intro target hold
        simp only [Value.toBC] at hold ⊢
        obtain ⟨τ'_p, τ'_c, rfl, hp, hc⟩ :=
          hold.mutBorrow_inv
        exact .mutBorrowDead rfl
          (by rw [endLifetime_coe_dead hdead]; rfl) (.emptyDead rfl) hp hc)
  | cyclicMutBorrowKeep hread hmem hwrite =>
      /- A cyclic mutable borrow's BC image is a mutable borrow at its stored
         lifetime, so dropping that lifetime to `∅` is the same BC move as for a
         dead mutable borrow. -/
      have hdead := hΞ _ (BC.LftDead.iff_not_liveNonempty.mpr (fun h => hmem h.valid))
      exact BC.Env.EndLifetimes.write_left_llbca
        hend hread hwrite (by
        intro target hold
        simp only [Value.toBC] at hold ⊢
        obtain ⟨τ'_p, τ'_c, rfl, hp, hc⟩ :=
          hold.mutBorrow_inv
        exact .mutBorrowDead rfl
          (by rw [endLifetime_coe_dead hdead]; rfl) (.emptyDead rfl) hp hc)
  | deadShrBorrow hread hmem hwrite =>
      have hdead := hΞ _ (BC.LftDead.iff_not_liveNonempty.mpr (fun h => hmem h.valid))
      exact BC.Env.EndLifetimes.write_left_llbca
        hend hread hwrite (by
        intro target hold
        simp only [Value.toBC] at hold ⊢
        obtain ⟨τ', rfl, hτ⟩ := hold.shrBorrow_inv
        exact .shrBorrowDead rfl
          (by rw [endLifetime_coe_dead hdead]; rfl) (.emptyDead rfl) hτ)
  | shrBorrowKeep hread hmem hdead hlive hwrite =>
      have hdead := hΞ _ hdead
      exact BC.Env.EndLifetimes.write_left_llbca
        hend hread hwrite (by
        intro target hold
        simp only [Value.toBC] at hold ⊢
        obtain ⟨τ', rfl, hτ⟩ := hold.shrBorrow_inv
        exact .shrBorrowDead rfl
          (by rw [endLifetime_coe_dead hdead]; rfl) (.emptyDead rfl) hτ)
  | @shrLoan π vis ℓ α v hread hmem hdead hwrite =>
      have hdead := hΞ _ hdead
      /- A hidden shared loan has no BC node, so its BC image does not move; a
         visible one is a BC shared loan at `α`. -/
      exact BC.Env.EndLifetimes.write_left_llbca
        hend hread hwrite (by
        intro target hold
        cases vis with
        | false => simpa only [Value.toBC] using hold
        | true =>
            simp only [Value.toBC] at hold ⊢
            obtain ⟨τ', rfl, hτ⟩ := hold.shrLoan_inv
            exact .shrLoanDead rfl
              (by rw [endLifetime_coe_dead hdead]; rfl) (.emptyDead rfl) hτ)
  | mutBorrowKeep hread hmem hdead hlive hwrite =>
      have hdead := hΞ _ hdead
      exact BC.Env.EndLifetimes.write_left_llbca
        hend hread hwrite (by
        intro target hold
        simp only [Value.toBC] at hold ⊢
        obtain ⟨τ'_p, τ'_c, rfl, hp, hc⟩ :=
          hold.mutBorrow_inv
        exact .mutBorrowDead rfl
          (by rw [endLifetime_coe_dead hdead]; rfl) (.emptyDead rfl) hp hc)
  | fakeMutLoan hread hmem hdead hwrite =>
      have hdead := hΞ _ hdead
      exact BC.Env.EndLifetimes.write_left_llbca
        hend hread hwrite (by
        intro target hold
        simp only [Value.toBC] at hold ⊢
        obtain ⟨τ', rfl, hτ⟩ := hold.mutLoan_inv
        exact .mutLoanDead rfl
          (by rw [endLifetime_coe_dead hdead]; rfl) (.emptyDead rfl) hτ)
  | @cyclicMutLoan π vis ℓ Α_c α τ_f τs hread hmem hdead hwrite =>
      have hdead := hΞ _ hdead
      /- A hidden cyclic mutable loan has no BC lifetime at all, so its BC image
         does not move; a visible one is a BC mutable loan at `α`. -/
      exact BC.Env.EndLifetimes.write_left_llbca
        hend hread hwrite (by
        intro target hold
        cases vis with
        | false => simpa only [Value.toBC] using hold
        | true =>
            simp only [Value.toBC] at hold ⊢
            obtain ⟨τ', rfl, hτ⟩ := hold.mutLoan_inv
            exact .mutLoanDead rfl
              (by rw [endLifetime_coe_dead hdead]; rfl) (.emptyDead rfl) hτ)

theorem DirectSimpleEnd.endTarget
    {Γ : BC.LftCtx}
    {Ω Ω' : Env} {Ω_r : BC.Env}
    (hstep : DirectSimpleEnd Γ Ω Ω')
    (hend : BC.Env.EndLifetimes D Γ Ω.toBC Ω_r) :
    BC.Env.EndLifetimes D Γ Ω'.toBC Ω_r :=
  hstep.endTargetOf (fun _ h => h) hend

theorem SimpleReorgEnd.endTarget
    {Γ : BC.LftCtx}
    {Ω Ω' : Env} {Ω_r : BC.Env}
    (hsteps : SimpleReorgEnd Γ Ω Ω')
    (hend : BC.Env.EndLifetimes D Γ Ω.toBC Ω_r) :
    BC.Env.EndLifetimes D Γ Ω'.toBC Ω_r := by
  induction hsteps with
  | refl =>
      exact hend
  | tail hprefix hlast ih =>
      exact hlast.endTarget ih

end BorrowCheck.LLBCA

end
