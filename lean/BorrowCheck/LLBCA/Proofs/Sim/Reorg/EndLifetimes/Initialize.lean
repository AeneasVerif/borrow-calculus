import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Basic
import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.RecAllEndable
import BorrowCheck.LLBCA.Proofs.Sim.Reorg.Substitution
import BorrowCheck.LLBCA.Proofs.Typing.TransportForgettableBackward

namespace BorrowCheck.LLBCA

private theorem Forgettable.of_toBC_inside
    {Γ : BC.LftCtx} {track : Option Lifetime}
    {v : Value} {τ : BC.Value}
    (hwf : v.WellFormed Γ)
    (hto : ToBC v τ)
    (hforget : BC.Forgettable Γ track true τ) :
    Forgettable Γ track true v := by
  have key : ∀ n, ∀ {track : Option Lifetime}
      {v : Value} {τ : BC.Value},
      v.WellFormed Γ → ToBC v τ →
      BC.Forgettable Γ track true τ → sizeOf τ < n →
      Forgettable Γ track true v := by
    intro n
    induction n with
    | zero =>
        intro track v τ hwf hto hforget hsize
        omega
    | succ n ih =>
        intro track v τ hwf hto hforget hsize
        cases hforget with
        | box hτ hinner =>
            subst hτ
            obtain ⟨v_inner, rfl, hto_inner⟩ :=
              toBC_box_inv hto
            exact .box rfl
              (ih hwf hto_inner hinner (by simp_all; omega))
        | pair hτ h₀ h₁ =>
            subst hτ
            obtain ⟨v₀, v₁, rfl, hto₀, hto₁⟩ :=
              toBC_pair_inv hto
            exact .pair rfl
              (ih hwf.1 hto₀ h₀ (by simp_all; omega))
              (ih hwf.2 hto₁ h₁ (by simp_all; omega))
        | lit hτ =>
            subst hτ
            cases hto with
            | lit hv _ => exact .lit hv
            | pair _ hτ _ _ => simp at hτ
            | mutLoan _ hτ => simp at hτ
            | mutBorrow _ _ hτ => simp at hτ
            | deadMutBorrow _ hτ => simp at hτ
            | virtualMutLoan _ hτ => simp at hτ
            | fakeMutLoan _ _ hτ => simp at hτ
            | shrLoan _ _ hτ => simp at hτ
            | shrBorrow _ hτ => simp at hτ
            | deadShrBorrow _ hτ => simp at hτ
            | box _ _ hτ => simp at hτ
            | bot _ hτ => simp at hτ
        | mutBorrow hτ hsub hinner =>
            subst hτ
            rcases toBC_mutBorrow_inv hto with
              ⟨ℓ, α₀, v_cur, rfl, hto_cur⟩ |
              ⟨v_inner, rfl⟩
            · exact .mutBorrow rfl hto_cur hsub
                (ih hwf.2.2 hto_cur hinner
                  (by simp_all; omega))
            · exact .deadMutBorrow rfl
                (.mutBorrow rfl hsub hinner)
        | shrBorrow hτ =>
            subst hτ
            rcases toBC_shrBorrow_inv hto with
              ⟨ℓ, P, α₀, τ₀, rfl⟩ |
              ⟨v_inner, rfl⟩
            · exact .shrBorrow rfl
            · exact .deadShrBorrow rfl
        | mutLoan hτ hinner hallow =>
            subst hτ
            rcases toBC_mutLoan_inv hto with
              ⟨ℓ, α₀, α, τ_f, τs, rfl, rfl, hlatest⟩ |
              ⟨α₀, α, v_inner, τ_f, τs,
                rfl, rfl, hlatest⟩ |
              ⟨v_inner, rfl, hto_inner⟩
            · subst hlatest
              exact .mutLoan rfl
                (.mutLoan rfl hinner hallow)
            · subst hlatest
              exact .virtualMutLoan rfl
                (.mutLoan rfl hinner hallow)
                hwf.2.2.2.2.retrack
            · exact .fakeMutLoan rfl hallow
                (ih hwf hto_inner hinner
                  (by simp_all; omega))
        | shrLoan hτ hinner hallow =>
            subst hτ
            obtain ⟨ℓ, v_inner, rfl, hto_inner⟩ :=
              toBC_shrLoan_inv hto
            exact .shrLoan rfl hallow
              (ih hwf hto_inner hinner
                (by simp_all; omega))
        | bot hτ =>
            subst hτ
            cases hto with
            | bot hv _ => exact .bot hv
            | lit _ hτ => simp [BC.Literal.Val.toType] at hτ
            | pair _ hτ _ _ => simp at hτ
            | mutLoan _ hτ => simp at hτ
            | mutBorrow _ _ hτ => simp at hτ
            | deadMutBorrow _ hτ => simp at hτ
            | virtualMutLoan _ hτ => simp at hτ
            | fakeMutLoan _ _ hτ => simp at hτ
            | shrLoan _ _ hτ => simp at hτ
            | shrBorrow _ hτ => simp at hτ
            | deadShrBorrow _ hτ => simp at hτ
            | box _ _ hτ => simp at hτ
  exact key (sizeOf τ + 1) hwf hto hforget
    (Nat.lt_succ_self _)

private theorem Forgettable.mutBorrow_outer
    {Γ : BC.LftCtx} {track track' : Option Lifetime}
    {inside inside' : Bool} {ℓ : LoanId} {α₀ : Lifetime}
    {α : Option Lifetime} {τ_p : BC.Value} {v_c : Value}
    (h : Forgettable Γ track inside
      (.mutBorrow ℓ α₀ α τ_p v_c)) :
    Forgettable Γ track' inside'
      (.mutBorrow ℓ α₀ α τ_p v_c) := by
  generalize htarget :
    Value.mutBorrow ℓ α₀ α τ_p v_c = target at h ⊢
  cases h with
  | mutBorrow hv hto hsub hinner =>
      exact .mutBorrow hv hto hsub hinner
  | lit hv => simp_all
  | pair hv _ _ => simp_all
  | deadMutBorrow hv _ => simp_all
  | mutLoan hv _ => simp_all
  | virtualMutLoan hv _ _ => simp_all
  | fakeMutLoan hv _ _ => simp_all
  | shrLoan hv _ _ => simp_all
  | shrBorrow hv => simp_all
  | deadShrBorrow hv => simp_all
  | box hv _ => simp_all
  | bot hv => simp_all

private theorem Forgettable.read_mutBorrow
    {Γ : BC.LftCtx} {track track' : Option Lifetime}
    {inside inside' : Bool} {v r : Value} {P : BC.PathElems}
    {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
    {τ_p : BC.Value} {v_c : Value}
    (hwf : v.WellFormed Γ)
    (hforget : Forgettable Γ track inside v)
    (hread : Read v P r)
    (htarget : r = .mutBorrow ℓ α₀ α τ_p v_c) :
    Forgettable Γ track' inside'
      (.mutBorrow ℓ α₀ α τ_p v_c) := by
  induction hread generalizing track inside ℓ α₀ α τ_p v_c with
  | base hP hv =>
      rw [htarget] at hv
      rw [← hv] at hforget
      exact hforget.mutBorrow_outer
  | derefBox hv hP hinner ih =>
      subst hv
      subst hP
      cases hforget with
      | box heq hforget =>
          injection heq
          subst_vars
          exact ih hwf hforget rfl
      | lit heq => simp at heq
      | pair heq _ _ => simp at heq
      | mutBorrow heq _ _ _ => simp at heq
      | deadMutBorrow heq _ => simp at heq
      | mutLoan heq _ => simp at heq
      | virtualMutLoan heq _ _ => simp at heq
      | fakeMutLoan heq _ _ => simp at heq
      | shrLoan heq _ _ => simp at heq
      | shrBorrow heq => simp at heq
      | deadShrBorrow heq => simp at heq
      | bot heq => simp at heq
  | derefMutBorrow hv hP hinner ih =>
      subst hv
      subst hP
      cases hforget with
      | mutBorrow heq hto hsub hforget =>
          injection heq
          subst_vars
          exact ih hwf.2.2 hforget rfl
      | lit heq => simp at heq
      | pair heq _ _ => simp at heq
      | deadMutBorrow heq _ => simp at heq
      | mutLoan heq _ => simp at heq
      | virtualMutLoan heq _ _ => simp at heq
      | fakeMutLoan heq _ _ => simp at heq
      | shrLoan heq _ _ => simp at heq
      | shrBorrow heq => simp at heq
      | deadShrBorrow heq => simp at heq
      | box heq _ => simp at heq
      | bot heq => simp at heq
  | deadMutBorrow hv hP hinner ih =>
      subst hv
      subst hP
      exact ih hwf.2.2.2.2 hwf.2.2.2.1 htarget
  | deadShrBorrow hv hP hinner ih =>
      subst hv
      subst hP
      exact ih hwf.2.2.2 hwf.2.2.1 htarget
  | virtualMutLoan hv hP hinner ih =>
      subst hv
      subst hP
      exact ih hwf.1 hwf.2.2.2.2 htarget
  | fakeMutLoan hv hP hinner ih =>
      subst hv
      subst hP
      cases hforget with
      | fakeMutLoan heq hallow hforget =>
          injection heq
          subst_vars
          exact ih hwf hforget rfl
      | lit heq => simp at heq
      | pair heq _ _ => simp at heq
      | mutBorrow heq _ _ _ => simp at heq
      | deadMutBorrow heq _ => simp at heq
      | mutLoan heq _ => simp at heq
      | virtualMutLoan heq _ _ => simp at heq
      | shrLoan heq _ _ => simp at heq
      | shrBorrow heq => simp at heq
      | deadShrBorrow heq => simp at heq
      | box heq _ => simp at heq
      | bot heq => simp at heq
  | bot hv hP hinner ih =>
      subst hv
      subst hP
      exact ih hwf.2.2 hwf.1 htarget
  | shrLoan hv hP hinner ih =>
      subst hv
      subst hP
      cases hforget with
      | shrLoan heq hallow hforget =>
          injection heq
          subst_vars
          exact ih hwf hforget rfl
      | lit heq => simp at heq
      | pair heq _ _ => simp at heq
      | mutBorrow heq _ _ _ => simp at heq
      | deadMutBorrow heq _ => simp at heq
      | mutLoan heq _ => simp at heq
      | virtualMutLoan heq _ _ => simp at heq
      | fakeMutLoan heq _ _ => simp at heq
      | shrBorrow heq => simp at heq
      | deadShrBorrow heq => simp at heq
      | box heq _ => simp at heq
      | bot heq => simp at heq
  | fieldFst hv hP hinner ih =>
      subst hv
      subst hP
      cases hforget with
      | pair heq hleft hright =>
          injection heq
          subst_vars
          exact ih hwf.1 hleft rfl
      | lit heq => simp at heq
      | mutBorrow heq _ _ _ => simp at heq
      | deadMutBorrow heq _ => simp at heq
      | mutLoan heq _ => simp at heq
      | virtualMutLoan heq _ _ => simp at heq
      | fakeMutLoan heq _ _ => simp at heq
      | shrLoan heq _ _ => simp at heq
      | shrBorrow heq => simp at heq
      | deadShrBorrow heq => simp at heq
      | box heq _ => simp at heq
      | bot heq => simp at heq
  | fieldSnd hv hP hinner ih =>
      subst hv
      subst hP
      cases hforget with
      | pair heq hleft hright =>
          injection heq
          subst_vars
          exact ih hwf.2 hright rfl
      | lit heq => simp at heq
      | mutBorrow heq _ _ _ => simp at heq
      | deadMutBorrow heq _ => simp at heq
      | mutLoan heq _ => simp at heq
      | virtualMutLoan heq _ _ => simp at heq
      | fakeMutLoan heq _ _ => simp at heq
      | shrLoan heq _ _ => simp at heq
      | shrBorrow heq => simp at heq
      | deadShrBorrow heq => simp at heq
      | box heq _ => simp at heq
      | bot heq => simp at heq

private inductive VisibleRead :
    Value → BC.PathElems → Value → Prop where
  | base : v = v' → P = [] → VisibleRead v P v'
  | derefBox :
      v = .box v₀ → P = .deref :: Q →
      VisibleRead v₀ Q v' → VisibleRead v P v'
  | derefMutBorrow :
      v = .mutBorrow ℓ α₀ α τ_p v_c →
      P = .deref :: Q →
      VisibleRead v_c Q v' → VisibleRead v P v'
  | fakeMutLoan :
      v = .fakeMutLoan α v_inner →
      P = .loan :: Q →
      VisibleRead v_inner Q v' → VisibleRead v P v'
  | shrLoan :
      v = .shrLoan ℓ α v_inner →
      P = .loan :: Q →
      VisibleRead v_inner Q v' → VisibleRead v P v'
  | fieldFst :
      v = .pair v₀ v₁ → P = .fst :: Q →
      VisibleRead v₀ Q v' → VisibleRead v P v'
  | fieldSnd :
      v = .pair v₀ v₁ → P = .snd :: Q →
      VisibleRead v₁ Q v' → VisibleRead v P v'

private inductive BCVisibleRead :
    BC.Value → BC.PathElems → BC.Value → Prop where
  | base : τ = τ' → P = [] → BCVisibleRead τ P τ'
  | derefBox :
      τ = .box τ₀ → P = .deref :: Q →
      BCVisibleRead τ₀ Q τ' → BCVisibleRead τ P τ'
  | derefMutBorrow :
      τ = .mutBorrow α τ_p τ_c →
      P = .deref :: Q →
      BCVisibleRead τ_c Q τ' → BCVisibleRead τ P τ'
  | mutLoan :
      τ = .mutLoan α τ₀ → P = .loan :: Q →
      BCVisibleRead τ₀ Q τ' → BCVisibleRead τ P τ'
  | shrLoan :
      τ = .shrLoan α τ₀ → P = .loan :: Q →
      BCVisibleRead τ₀ Q τ' → BCVisibleRead τ P τ'
  | fieldFst :
      τ = .pair τ₀ τ₁ → P = .fst :: Q →
      BCVisibleRead τ₀ Q τ' → BCVisibleRead τ P τ'
  | fieldSnd :
      τ = .pair τ₀ τ₁ → P = .snd :: Q →
      BCVisibleRead τ₁ Q τ' → BCVisibleRead τ P τ'

private theorem BCVisibleRead.toRead
    {τ τ' : BC.Value} {P : BC.PathElems}
    (h : BCVisibleRead τ P τ') : BC.Read τ P τ' := by
  induction h with
  | base hτ hP => exact .base hP hτ.symm
  | derefBox hτ hP _ ih =>
      exact .derefBox hτ hP ih
  | derefMutBorrow hτ hP _ ih =>
      exact .derefMutBorrow hτ hP ih
  | mutLoan hτ hP _ ih =>
      exact .mutLoan hτ hP ih
  | shrLoan hτ hP _ ih =>
      exact .shrLoan hτ hP ih
  | fieldFst hτ hP _ ih =>
      exact .fieldFst hτ hP ih
  | fieldSnd hτ hP _ ih =>
      exact .fieldSnd hτ hP ih

private theorem VisibleRead.toBC
    {v r : Value} {P : BC.PathElems}
    (h : VisibleRead v P r) :
    BCVisibleRead v.toBC P r.toBC := by
  induction h with
  | base hv hP =>
      subst hv
      exact .base rfl hP
  | derefBox hv hP _ ih =>
      subst hv
      exact .derefBox rfl hP ih
  | derefMutBorrow hv hP _ ih =>
      subst hv
      exact .derefMutBorrow rfl hP ih
  | fakeMutLoan hv hP _ ih =>
      subst hv
      exact .mutLoan rfl hP ih
  | shrLoan hv hP _ ih =>
      subst hv
      exact .shrLoan rfl hP ih
  | fieldFst hv hP _ ih =>
      subst hv
      exact .fieldFst rfl hP ih
  | fieldSnd hv hP _ ih =>
      subst hv
      exact .fieldSnd rfl hP ih

private theorem BCVisibleRead.split
    {τ₀ τ₂ : BC.Value} {P Q : BC.PathElems}
    (h : BCVisibleRead τ₀ (P ++ Q) τ₂) :
    ∃ τ₁, BCVisibleRead τ₀ P τ₁ ∧
      BCVisibleRead τ₁ Q τ₂ := by
  induction P generalizing τ₀ with
  | nil =>
      exact ⟨τ₀, .base rfl rfl, by simpa using h⟩
  | cons e P ih =>
      cases h with
      | base hτ hpath =>
          simp at hpath
      | derefBox hτ hP hinner =>
          simp only [List.cons_append, List.cons.injEq] at hP
          obtain ⟨rfl, hrest⟩ := hP
          rw [← hrest] at hinner
          obtain ⟨τ₁, h₀, h₁⟩ := ih hinner
          exact ⟨τ₁, .derefBox hτ rfl h₀, h₁⟩
      | derefMutBorrow hτ hP hinner =>
          simp only [List.cons_append, List.cons.injEq] at hP
          obtain ⟨rfl, hrest⟩ := hP
          rw [← hrest] at hinner
          obtain ⟨τ₁, h₀, h₁⟩ := ih hinner
          exact ⟨τ₁, .derefMutBorrow hτ rfl h₀, h₁⟩
      | mutLoan hτ hP hinner =>
          simp only [List.cons_append, List.cons.injEq] at hP
          obtain ⟨rfl, hrest⟩ := hP
          rw [← hrest] at hinner
          obtain ⟨τ₁, h₀, h₁⟩ := ih hinner
          exact ⟨τ₁, .mutLoan hτ rfl h₀, h₁⟩
      | shrLoan hτ hP hinner =>
          simp only [List.cons_append, List.cons.injEq] at hP
          obtain ⟨rfl, hrest⟩ := hP
          rw [← hrest] at hinner
          obtain ⟨τ₁, h₀, h₁⟩ := ih hinner
          exact ⟨τ₁, .shrLoan hτ rfl h₀, h₁⟩
      | fieldFst hτ hP hinner =>
          simp only [List.cons_append, List.cons.injEq] at hP
          obtain ⟨rfl, hrest⟩ := hP
          rw [← hrest] at hinner
          obtain ⟨τ₁, h₀, h₁⟩ := ih hinner
          exact ⟨τ₁, .fieldFst hτ rfl h₀, h₁⟩
      | fieldSnd hτ hP hinner =>
          simp only [List.cons_append, List.cons.injEq] at hP
          obtain ⟨rfl, hrest⟩ := hP
          rw [← hrest] at hinner
          obtain ⟨τ₁, h₀, h₁⟩ := ih hinner
          exact ⟨τ₁, .fieldSnd hτ rfl h₀, h₁⟩

private theorem BCVisibleRead.no_strict_sharedBorrow_prefix
    {τ τ_c : BC.Value} {P Q : BC.PathElems}
    (hread : BCVisibleRead τ P (.mutBorrow α τ_p τ_c))
    (hpre : Q <+: P) (hne : Q ≠ P)
    (hshared : BC.Read τ Q (.shrBorrow β σ)) :
    False := by
  obtain ⟨S, hP⟩ := PathElems.isPrefix_exists_append hpre
  have hS : S ≠ [] := by
    intro hnil
    subst S
    exact hne (by simpa using hP.symm)
  rw [hP] at hread
  obtain ⟨τ_mid, hprefix, htail⟩ := hread.split
  have heq : τ_mid = .shrBorrow β σ :=
    BC.Read.det hprefix.toRead hshared
  subst τ_mid
  cases htail with
  | base hτ hpath =>
      simp at hτ
  | derefBox hτ hpath hinner =>
      simp at hτ
  | derefMutBorrow hτ hpath hinner =>
      simp at hτ
  | mutLoan hτ hpath hinner =>
      simp at hτ
  | shrLoan hτ hpath hinner =>
      simp at hτ
  | fieldFst hτ hpath hinner =>
      simp at hτ
  | fieldSnd hτ hpath hinner =>
      simp at hτ

private theorem Read.visible_or_forgettable_mutBorrow
    {Γ : BC.LftCtx} {v r : Value} {P : BC.PathElems}
    {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
    {τ_p : BC.Value} {v_c : Value}
    (hwf : v.WellFormed Γ)
    (hread : Read v P r)
    (htarget : r = .mutBorrow ℓ α₀ α τ_p v_c) :
    VisibleRead v P (.mutBorrow ℓ α₀ α τ_p v_c) ∨
    Forgettable Γ none false
      (.mutBorrow ℓ α₀ α τ_p v_c) := by
  induction hread with
  | base hP hv =>
      exact Or.inl (.base (hv.symm.trans htarget) hP)
  | derefBox hv hP hinner ih =>
      subst hv
      rcases ih hwf htarget with hvisible | hforget
      · exact Or.inl (.derefBox rfl hP hvisible)
      · exact Or.inr hforget
  | derefMutBorrow hv hP hinner ih =>
      subst hv
      rcases ih hwf.2.2 htarget with hvisible | hforget
      · exact Or.inl (.derefMutBorrow rfl hP hvisible)
      · exact Or.inr hforget
  | deadMutBorrow hv hP hinner ih =>
      subst hv
      exact Or.inr
        (hwf.2.2.2.1.read_mutBorrow
          hwf.2.2.2.2 hinner htarget)
  | deadShrBorrow hv hP hinner ih =>
      subst hv
      exact Or.inr
        (hwf.2.2.1.read_mutBorrow
          hwf.2.2.2 hinner htarget)
  | virtualMutLoan hv hP hinner ih =>
      subst hv
      exact Or.inr
        (hwf.2.2.2.2.read_mutBorrow hwf.1 hinner htarget)
  | fakeMutLoan hv hP hinner ih =>
      subst hv
      rcases ih hwf htarget with hvisible | hforget
      · exact Or.inl (.fakeMutLoan rfl hP hvisible)
      · exact Or.inr hforget
  | bot hv hP hinner ih =>
      subst hv
      exact Or.inr
        (hwf.1.read_mutBorrow hwf.2.2 hinner htarget)
  | shrLoan hv hP hinner ih =>
      subst hv
      rcases ih hwf htarget with hvisible | hforget
      · exact Or.inl (.shrLoan rfl hP hvisible)
      · exact Or.inr hforget
  | fieldFst hv hP hinner ih =>
      subst hv
      rcases ih hwf.1 htarget with hvisible | hforget
      · exact Or.inl (.fieldFst rfl hP hvisible)
      · exact Or.inr hforget
  | fieldSnd hv hP hinner ih =>
      subst hv
      rcases ih hwf.2 htarget with hvisible | hforget
      · exact Or.inl (.fieldSnd rfl hP hvisible)
      · exact Or.inr hforget

private theorem bindingsToBC_get_named
    {bindings : List (TypedBinder × Value)}
    {i : Nat} {x : String} {τ : BC.Value} {v : Value}
    (hget : bindings[i]? = some (⟨.named x, τ⟩, v)) :
    ∃ j : Nat, (bindingsToBC bindings)[j]? =
      some (x, v.toBC) := by
  induction bindings generalizing i with
  | nil =>
      simp at hget
  | cons p ps ih =>
      obtain ⟨b, w⟩ := p
      cases i with
      | zero =>
          simp only [List.getElem?_cons_zero,
            Option.some.injEq] at hget
          injection hget with hb hv
          subst b
          subst w
          exact ⟨0, by simp [bindingsToBC]⟩
      | succ i =>
          simp only [List.getElem?_cons_succ] at hget
          obtain ⟨j, hj⟩ := ih hget
          cases hb : b.binder with
          | anon =>
              exact ⟨j, by
                simpa [bindingsToBC, hb] using hj⟩
          | named y =>
              exact ⟨j + 1, by
                simp only [bindingsToBC, List.filterMap_cons,
                  hb, List.getElem?_cons_succ]
                exact hj⟩

private theorem BC.AllEndable.visible_named
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime} {Ω : Env}
    (hall : BC.AllEndable Γ Alpha Ω.toBC)
    {i : Nat} {x : String} {τ_bind : BC.Value}
    {root : Value} {P : BC.PathElems}
    {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
    {τ_p : BC.Value} {v_c : Value}
    (hget : Ω.bindings[i]? =
      some (⟨.named x, τ_bind⟩, root))
    (hvisible : VisibleRead root P
      (Value.mutBorrow ℓ α₀ α τ_p v_c))
    (hpending : α = none ∨ BC.LftMem α Alpha)
    (hwf : (Value.mutBorrow ℓ α₀ α τ_p v_c).WellFormed
      (Γ.killSet Alpha)) :
    Forgettable (Γ.killSet Alpha) none false
      (Value.mutBorrow ℓ α₀ α τ_p v_c) := by
  obtain ⟨j, hget_r⟩ := bindingsToBC_get_named hget
  have hlook : Ω.toBC.lookup j = some root.toBC := by
    unfold BC.Env.lookup Env.toBC
    simpa using congrArg (Option.map Prod.snd) hget_r
  have henv : BC.EnvRead Ω.toBC ⟨j, P⟩
      (.mutBorrow α τ_p v_c.toBC) :=
    BC.EnvRead.base hlook hvisible.toBC.toRead
  rcases hall henv hpending with houter | hend
  · obtain ⟨π', β, τ_s, hpre, hne, hshared⟩ := houter
    cases hshared with
    | @base τ_root hlook' hread_shared =>
        have hpos : π'.pos = j := hpre.1
        subst hpos
        have hroot : τ_root = root.toBC :=
          Option.some.inj (hlook'.symm.trans hlook)
        subst τ_root
        exact (hvisible.toBC.no_strict_sharedBorrow_prefix
          hpre.2 (fun hprojs => hne (by
            cases π'
            simp_all [BC.Path.IsPrefix])) hread_shared).elim
  · generalize htarget :
      BC.Value.mutBorrow α τ_p v_c.toBC = target at hend
    cases hend with
    | mutBorrow hv hsub hinner =>
        have heq := htarget.trans hv
        injection heq
        subst_vars
        exact Forgettable.mutBorrow rfl (ToBC.total v_c) hsub
          (Forgettable.of_toBC_inside hwf.2.2
            (ToBC.total v_c) hinner)
    | box hv _ =>
        have heq := htarget.trans hv
        simp at heq
    | pair hv _ _ =>
        have heq := htarget.trans hv
        simp at heq
    | lit hv =>
        have heq := htarget.trans hv
        simp at heq
    | shrBorrow hv =>
        have heq := htarget.trans hv
        simp at heq
    | mutLoan hv _ _ =>
        have heq := htarget.trans hv
        simp at heq
    | shrLoan hv _ _ =>
        have heq := htarget.trans hv
        simp at heq
    | bot hv =>
        have heq := htarget.trans hv
        simp at heq

private def Env.ReadAllEndable
    (Γ : BC.LftCtx) (Alpha : Finset Lifetime) (Ω : Env) : Prop :=
  ∀ {π : BC.Path} {ℓ : LoanId} {α₀ : Lifetime}
    {α : Option Lifetime} {τ_p : BC.Value} {v_c : Value},
    EnvRead Ω π (.mutBorrow ℓ α₀ α τ_p v_c) →
    (α = none ∨ BC.LftMem α Alpha) →
    Forgettable (Γ.killSet Alpha) none false
      (.mutBorrow ℓ α₀ α τ_p v_c)

private theorem Env.SimInvariant.readAllEndable_of_toBC
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime} {Ω : Env}
    (hinv : Env.SimInvariant Γ [] Ω)
    (hall : BC.AllEndable Γ Alpha Ω.toBC) :
    Env.ReadAllEndable Γ Alpha Ω := by
  intro π ℓ α₀ α τ_p v_c hread hpending
  have hwf : Env.WellFormedAndLive Γ Ω := by
    simpa [Env.consAnonList] using hinv.1.1
  have hrootWf := hwf.wellFormed_of_envRead hread
  have htargetWf : (Value.mutBorrow ℓ α₀ α τ_p v_c).WellFormed
      (Γ.killSet Alpha) :=
    hrootWf.mono (BC.Ctx.Le.killSet_self Γ Alpha)
  cases hread with
  | @base root hlook hinner =>
      obtain ⟨p, hp, hroot⟩ :=
        Option.map_eq_some_iff.mp hlook
      obtain ⟨b, root'⟩ := p
      change root' = root at hroot
      subst root'
      have hget : Ω.bindings[π.pos]? = some (b, root) := hp
      have hrootWf' := hwf.bindingsWf (b, root)
        (List.mem_of_getElem? hp)
      rcases hinner.visible_or_forgettable_mutBorrow
          (hrootWf'.mono (BC.Ctx.Le.killSet_self Γ Alpha)) rfl with
        hvisible | hforget
      · cases b with
        | mk binder ty =>
            cases binder with
            | named x =>
                exact BC.AllEndable.visible_named hall hget hvisible
                  hpending htargetWf
            | anon =>
                have hdrop : Forgettable Γ none false root :=
                  hinv.1.2 (List.mem_of_getElem? hp) rfl
                exact
                  (hdrop.mono
                    (BC.Ctx.Le.killSet_self Γ Alpha)).read_mutBorrow
                    (hrootWf'.mono
                      (BC.Ctx.Le.killSet_self Γ Alpha))
                    hinner rfl
      · exact hforget

private def Value.EndableSource
    (Γ : BC.LftCtx) (Alpha : Finset Lifetime)
    (v : Value) : Prop :=
  (∃ τ, ToBC v τ ∧ τ.recAllEndable Γ Alpha) ∨
  ∃ track inside,
    Forgettable (Γ.killSet Alpha) track inside v

theorem BC.Forgettable.mutLoan_inner
    {Γ : BC.LftCtx} {track : Option Lifetime}
    {inside : Bool} {α : Option Lifetime} {τ : BC.Value}
    (h : BC.Forgettable Γ track inside (.mutLoan α τ)) :
    BC.Forgettable Γ track inside τ := by
  cases h with
  | mutLoan htarget hinner hallow =>
      injection htarget
      subst_vars
      exact hinner
  | box htarget hinner =>
      simp at htarget
  | pair htarget h₀ h₁ =>
      simp at htarget
  | lit htarget =>
      simp at htarget
  | mutBorrow htarget hsub hinner =>
      simp at htarget
  | shrBorrow htarget =>
      simp at htarget
  | shrLoan htarget hinner hallow =>
      simp at htarget
  | bot htarget =>
      simp at htarget

theorem Value.AllEndable.of_source
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    (hΓ : LftCtxWellFormed Γ)
    (hgroup : BC.IsEndableLftGroup Γ Alpha)
    {v : Value}
    (hwf : v.WellFormed (Γ.killSet Alpha))
    (hvalid : v.AllValidLifetimes Γ)
    (hsource : v.EndableSource Γ Alpha)
    (hidden : Bool) :
    v.AllEndable Γ Alpha hidden := by
  induction hsize : sizeOf v using Nat.strong_induction_on
      generalizing v hidden with
  | h n ih =>
    cases v with
    | lit =>
        trivial
    | pair v₀ v₁ =>
        have hsources :
            v₀.EndableSource Γ Alpha ∧
            v₁.EndableSource Γ Alpha := by
          rcases hsource with
            ⟨τ, hto, hrec⟩ |
            ⟨track, inside, hforget⟩
          · cases hto with
            | pair hv hτ hto₀ hto₁ =>
                injection hv
                subst τ
                subst_vars
                exact ⟨Or.inl ⟨_, hto₀, hrec.1⟩,
                  Or.inl ⟨_, hto₁, hrec.2⟩⟩
            | lit hv hτ => simp at hv
            | mutLoan hv hτ => simp at hv
            | mutBorrow hv hto hτ => simp at hv
            | deadMutBorrow hv hτ => simp at hv
            | virtualMutLoan hv hτ => simp at hv
            | fakeMutLoan hv hto hτ => simp at hv
            | shrLoan hv hto hτ => simp at hv
            | shrBorrow hv hτ => simp at hv
            | deadShrBorrow hv hτ => simp at hv
            | box hv hto hτ => simp at hv
            | bot hv hτ => simp at hv
          · cases hforget with
            | pair hv h₀ h₁ =>
                injection hv
                subst_vars
                exact ⟨Or.inr ⟨track, inside, h₀⟩,
                  Or.inr ⟨track, inside, h₁⟩⟩
            | lit hv => simp at hv
            | mutBorrow hv hto hsub hinner => simp at hv
            | deadMutBorrow hv hinner => simp at hv
            | mutLoan hv hinner => simp at hv
            | virtualMutLoan hv hloan hinner => simp at hv
            | fakeMutLoan hv hallow hinner => simp at hv
            | shrLoan hv hallow hinner => simp at hv
            | shrBorrow hv => simp at hv
            | deadShrBorrow hv => simp at hv
            | box hv hinner => simp at hv
            | bot hv => simp at hv
        exact ⟨ih (sizeOf v₀) (by
              simp at hsize ⊢
              omega)
            hwf.1 hvalid.1 hsources.1 hidden rfl,
          ih (sizeOf v₁) (by
              simp at hsize ⊢
              omega)
            hwf.2 hvalid.2 hsources.2 hidden rfl⟩
    | mutLoan ℓ α₀ α τ_f τs =>
        have hlatest :
            (latestFuture τ_f τs).recAllEndable Γ Alpha := by
          rcases hsource with
            ⟨τ, hto, hrec⟩ |
            ⟨track, inside, hforget⟩
          · cases hto with
            | mutLoan hv hτ =>
                injection hv
                subst τ
                subst_vars
                exact hrec
            | lit hv hτ => simp at hv
            | pair hv hτ h₀ h₁ => simp at hv
            | mutBorrow hv hto hτ => simp at hv
            | deadMutBorrow hv hτ => simp at hv
            | virtualMutLoan hv hτ => simp at hv
            | fakeMutLoan hv hto hτ => simp at hv
            | shrLoan hv hto hτ => simp at hv
            | shrBorrow hv hτ => simp at hv
            | deadShrBorrow hv hτ => simp at hv
            | box hv hto hτ => simp at hv
            | bot hv hτ => simp at hv
          · cases hforget with
            | mutLoan hv hloan =>
                injection hv
                subst_vars
                exact BC.Value.recAllEndable_of_forgettable
                  (BC.Value.AllLive.latestFuture
                    hvalid.2.2.1 hvalid.2.2.2)
                  (BC.Forgettable.mutLoan_inner hloan)
            | lit hv => simp at hv
            | pair hv h₀ h₁ => simp at hv
            | mutBorrow hv hto hsub hinner => simp at hv
            | deadMutBorrow hv hinner => simp at hv
            | virtualMutLoan hv hloan hinner => simp at hv
            | fakeMutLoan hv hallow hinner => simp at hv
            | shrLoan hv hallow hinner => simp at hv
            | shrBorrow hv => simp at hv
            | deadShrBorrow hv => simp at hv
            | box hv hinner => simp at hv
            | bot hv => simp at hv
        have hfutures :=
          subtypeSequence.recAllEndable_all
            hΓ hgroup hwf.2 hvalid.2.2.1
            hvalid.2.2.2 hlatest
        intro _ τ hτ
        rcases List.mem_cons.mp hτ with rfl | hτ
        · exact hfutures.1
        · exact hfutures.2 τ hτ
    | mutBorrow ℓ α₀ α τ_p v_c =>
        have hdata :
            ((α = none ∨ BC.LftMem α Alpha) →
              Forgettable (Γ.killSet Alpha) none false
                (.mutBorrow ℓ α₀ α τ_p v_c)) ∧
            v_c.EndableSource Γ Alpha := by
          rcases hsource with
            ⟨τ, hto, hrec⟩ |
            ⟨track, inside, hforget⟩
          · cases hto with
            | mutBorrow hv htoInner hτ =>
                injection hv
                subst τ
                subst_vars
                exact ⟨fun hpending =>
                    transportForgettableBackward hwf
                      (.mutBorrow rfl htoInner rfl)
                      (hrec.1 hpending),
                  Or.inl ⟨_, htoInner, hrec.2⟩⟩
            | lit hv hτ => simp at hv
            | pair hv hτ h₀ h₁ => simp at hv
            | mutLoan hv hτ => simp at hv
            | deadMutBorrow hv hτ => simp at hv
            | virtualMutLoan hv hτ => simp at hv
            | fakeMutLoan hv hto hτ => simp at hv
            | shrLoan hv hto hτ => simp at hv
            | shrBorrow hv hτ => simp at hv
            | deadShrBorrow hv hτ => simp at hv
            | box hv hto hτ => simp at hv
            | bot hv hτ => simp at hv
          · cases hforget with
            | mutBorrow hv hto hsub hinner =>
                injection hv
                subst_vars
                exact ⟨fun hpending =>
                    .mutBorrow rfl hto hsub hinner,
                  Or.inr ⟨_, _, hinner⟩⟩
            | lit hv => simp at hv
            | pair hv h₀ h₁ => simp at hv
            | deadMutBorrow hv hinner => simp at hv
            | mutLoan hv hinner => simp at hv
            | virtualMutLoan hv hloan hinner => simp at hv
            | fakeMutLoan hv hallow hinner => simp at hv
            | shrLoan hv hallow hinner => simp at hv
            | shrBorrow hv => simp at hv
            | deadShrBorrow hv => simp at hv
            | box hv hinner => simp at hv
            | bot hv => simp at hv
        exact ⟨hdata.1,
          ih (sizeOf v_c) (by
              simp at hsize ⊢
              omega)
            hwf.2.2 hvalid.2.2.2 hdata.2 hidden rfl⟩
    | deadMutBorrow α τ_p τ_c inner =>
        cases inner with
        | none =>
            trivial
        | some v =>
            exact ih (sizeOf v) (by
                simp at hsize ⊢
                omega)
              hwf.2.2.2.2 hvalid.2.2.2
              (Or.inr ⟨none, false, hwf.2.2.2.1⟩)
              true rfl
    | virtualMutLoan α₀ α v τ_f τs =>
        have hlatest :
            (latestFuture τ_f τs).recAllEndable Γ Alpha := by
          rcases hsource with
            ⟨τ, hto, hrec⟩ |
            ⟨track, inside, hforget⟩
          · cases hto with
            | virtualMutLoan hv hτ =>
                injection hv
                subst τ
                subst_vars
                exact hrec
            | lit hv hτ => simp at hv
            | pair hv hτ h₀ h₁ => simp at hv
            | mutLoan hv hτ => simp at hv
            | mutBorrow hv hto hτ => simp at hv
            | deadMutBorrow hv hτ => simp at hv
            | fakeMutLoan hv hto hτ => simp at hv
            | shrLoan hv hto hτ => simp at hv
            | shrBorrow hv hτ => simp at hv
            | deadShrBorrow hv hτ => simp at hv
            | box hv hto hτ => simp at hv
            | bot hv hτ => simp at hv
          · cases hforget with
            | virtualMutLoan hv hloan hinner =>
                injection hv
                subst_vars
                exact BC.Value.recAllEndable_of_forgettable
                  (BC.Value.AllLive.latestFuture
                    hvalid.2.2.2.1 hvalid.2.2.2.2)
                  (BC.Forgettable.mutLoan_inner hloan)
            | lit hv => simp at hv
            | pair hv h₀ h₁ => simp at hv
            | mutBorrow hv hto hsub hinner => simp at hv
            | deadMutBorrow hv hinner => simp at hv
            | mutLoan hv hinner => simp at hv
            | fakeMutLoan hv hallow hinner => simp at hv
            | shrLoan hv hallow hinner => simp at hv
            | shrBorrow hv => simp at hv
            | deadShrBorrow hv => simp at hv
            | box hv hinner => simp at hv
            | bot hv => simp at hv
        have hfutures :=
          subtypeSequence.recAllEndable_all
            hΓ hgroup hwf.2.2.2.1
            hvalid.2.2.2.1 hvalid.2.2.2.2 hlatest
        exact ⟨ih (sizeOf v) (by
              simp at hsize ⊢
              omega)
            hwf.1 hvalid.2.2.1
            (Or.inr ⟨some α₀, true, hwf.2.2.2.2⟩)
            true rfl,
          by
            intro _ τ hτ
            rcases List.mem_cons.mp hτ with rfl | hτ
            · exact hfutures.1
            · exact hfutures.2 τ hτ⟩
    | fakeMutLoan α v =>
        have hinnerSource : v.EndableSource Γ Alpha := by
          rcases hsource with
            ⟨τ, hto, hrec⟩ |
            ⟨track, inside, hforget⟩
          · cases hto with
            | fakeMutLoan hv htoInner hτ =>
                injection hv
                subst τ
                subst_vars
                exact Or.inl ⟨_, htoInner, hrec⟩
            | lit hv hτ => simp at hv
            | pair hv hτ h₀ h₁ => simp at hv
            | mutLoan hv hτ => simp at hv
            | mutBorrow hv hto hτ => simp at hv
            | deadMutBorrow hv hτ => simp at hv
            | virtualMutLoan hv hτ => simp at hv
            | shrLoan hv hto hτ => simp at hv
            | shrBorrow hv hτ => simp at hv
            | deadShrBorrow hv hτ => simp at hv
            | box hv hto hτ => simp at hv
            | bot hv hτ => simp at hv
          · cases hforget with
            | fakeMutLoan hv hallow hinner =>
                injection hv
                subst_vars
                exact Or.inr ⟨track, inside, hinner⟩
            | lit hv => simp at hv
            | pair hv h₀ h₁ => simp at hv
            | mutBorrow hv hto hsub hinner => simp at hv
            | deadMutBorrow hv hinner => simp at hv
            | mutLoan hv hinner => simp at hv
            | virtualMutLoan hv hloan hinner => simp at hv
            | shrLoan hv hallow hinner => simp at hv
            | shrBorrow hv => simp at hv
            | deadShrBorrow hv => simp at hv
            | box hv hinner => simp at hv
            | bot hv => simp at hv
        exact ih (sizeOf v) (by
            simp at hsize ⊢
            omega)
          (v := v) hwf hvalid.2 hinnerSource hidden rfl
    | shrLoan ℓ α v =>
        have hinnerSource : v.EndableSource Γ Alpha := by
          rcases hsource with
            ⟨τ, hto, hrec⟩ |
            ⟨track, inside, hforget⟩
          · cases hto with
            | shrLoan hv htoInner hτ =>
                injection hv
                subst τ
                subst_vars
                exact Or.inl ⟨_, htoInner, hrec⟩
            | lit hv hτ => simp at hv
            | pair hv hτ h₀ h₁ => simp at hv
            | mutLoan hv hτ => simp at hv
            | mutBorrow hv hto hτ => simp at hv
            | deadMutBorrow hv hτ => simp at hv
            | virtualMutLoan hv hτ => simp at hv
            | fakeMutLoan hv hto hτ => simp at hv
            | shrBorrow hv hτ => simp at hv
            | deadShrBorrow hv hτ => simp at hv
            | box hv hto hτ => simp at hv
            | bot hv hτ => simp at hv
          · cases hforget with
            | shrLoan hv hallow hinner =>
                injection hv
                subst_vars
                exact Or.inr ⟨track, inside, hinner⟩
            | lit hv => simp at hv
            | pair hv h₀ h₁ => simp at hv
            | mutBorrow hv hto hsub hinner => simp at hv
            | deadMutBorrow hv hinner => simp at hv
            | mutLoan hv hinner => simp at hv
            | virtualMutLoan hv hloan hinner => simp at hv
            | fakeMutLoan hv hallow hinner => simp at hv
            | shrBorrow hv => simp at hv
            | deadShrBorrow hv => simp at hv
            | box hv hinner => simp at hv
            | bot hv => simp at hv
        exact ih (sizeOf v) (by
            simp at hsize ⊢
            omega)
          (v := v) hwf hvalid.2 hinnerSource hidden rfl
    | shrBorrow =>
        trivial
    | deadShrBorrow α τ inner =>
        cases inner with
        | none =>
            trivial
        | some v =>
            exact ih (sizeOf v) (by
                simp at hsize ⊢
                omega)
              hwf.2.2.2 hvalid.2.2
              (Or.inr ⟨none, false, hwf.2.2.1⟩)
              true rfl
    | box v =>
        have hinnerSource : v.EndableSource Γ Alpha := by
          rcases hsource with
            ⟨τ, hto, hrec⟩ |
            ⟨track, inside, hforget⟩
          · cases hto with
            | box hv htoInner hτ =>
                injection hv
                subst τ
                subst_vars
                exact Or.inl ⟨_, htoInner, hrec⟩
            | lit hv hτ => simp at hv
            | pair hv hτ h₀ h₁ => simp at hv
            | mutLoan hv hτ => simp at hv
            | mutBorrow hv hto hτ => simp at hv
            | deadMutBorrow hv hτ => simp at hv
            | virtualMutLoan hv hτ => simp at hv
            | fakeMutLoan hv hto hτ => simp at hv
            | shrLoan hv hto hτ => simp at hv
            | shrBorrow hv hτ => simp at hv
            | deadShrBorrow hv hτ => simp at hv
            | bot hv hτ => simp at hv
          · cases hforget with
            | box hv hinner =>
                injection hv
                subst_vars
                exact Or.inr ⟨track, inside, hinner⟩
            | lit hv => simp at hv
            | pair hv h₀ h₁ => simp at hv
            | mutBorrow hv hto hsub hinner => simp at hv
            | deadMutBorrow hv hinner => simp at hv
            | mutLoan hv hinner => simp at hv
            | virtualMutLoan hv hloan hinner => simp at hv
            | fakeMutLoan hv hallow hinner => simp at hv
            | shrLoan hv hallow hinner => simp at hv
            | shrBorrow hv => simp at hv
            | deadShrBorrow hv => simp at hv
            | bot hv => simp at hv
        exact ih (sizeOf v) (by
            simp at hsize ⊢
            omega)
          (v := v) hwf hvalid hinnerSource hidden rfl
    | bot inner τ =>
        cases inner with
        | none =>
            trivial
        | some v =>
            exact ih (sizeOf v) (by
                simp at hsize ⊢
                omega)
              hwf.2.2 hvalid
              (Or.inr ⟨none, false, hwf.1⟩)
              true rfl

private theorem bindingsToBC_mem_named
    {bindings : List (TypedBinder × Value)}
    {x : String} {ty : BC.Value} {v : Value}
    (hmem : (⟨.named x, ty⟩, v) ∈ bindings) :
    (x, v.toBC) ∈ bindingsToBC bindings := by
  induction bindings with
  | nil =>
      simp at hmem
  | cons p bindings ih =>
      simp only [List.mem_cons] at hmem
      rcases hmem with rfl | hmem
      · simp [bindingsToBC]
      · obtain ⟨b, w⟩ := p
        cases b with
        | mk binder τ =>
            cases binder with
            | anon =>
                simpa [bindingsToBC] using ih hmem
            | named y =>
                change (x, v.toBC) ∈
                  (y, w.toBC) :: bindingsToBC bindings
                simp only [List.mem_cons]
                exact Or.inr (ih hmem)

theorem Env.SimInvariant.allEndable_of_toBC
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime} {Ω : Env}
    (hinv : Env.SimInvariant Γ [] Ω)
    (hgroup : BC.IsEndableLftGroup Γ Alpha)
    (hall : BC.AllEndable Γ Alpha Ω.toBC) :
    AllEndable Γ Alpha Ω := by
  have hwf : Env.WellFormedAndLive Γ Ω := by
    simpa [Env.consAnonList] using hinv.1.1
  have hbc :
      Ω.toBC.recAllEndable Γ Alpha :=
    BC.allEndable_iff_recAllEndable.mp hall
  intro p hp
  have hpWf :=
    hwf.bindingsWf p hp
  have hpValid :=
    hwf.allLive p hp
  cases p with
  | mk b v =>
      cases b with
      | mk binder ty =>
          cases binder with
          | named x =>
              have hvalueRec :
                  v.toBC.recAllEndable Γ Alpha :=
                hbc (x, v.toBC)
                  (bindingsToBC_mem_named hp)
              exact Value.AllEndable.of_source
                hwf.lftWf hgroup
                (hpWf.mono
                  (BC.Ctx.Le.killSet_self Γ Alpha))
                hpValid
                (Or.inl ⟨v.toBC, ToBC.total v,
                  hvalueRec⟩) false
          | anon =>
              have hforget : Forgettable
                  (Γ.killSet Alpha) none false v :=
                (hinv.1.2 hp rfl).mono
                  (BC.Ctx.Le.killSet_self Γ Alpha)
              exact Value.AllEndable.of_source
                hwf.lftWf hgroup
                (hpWf.mono
                  (BC.Ctx.Le.killSet_self Γ Alpha))
                hpValid
                (Or.inr ⟨none, false, hforget⟩) true

private theorem Env.WellFormed.mono
    {Γ Δ : BC.LftCtx} {Ω : Env}
    (hΓΔ : BC.Ctx.Le Γ Δ)
    (h : Env.WellFormed Γ Ω) :
    Env.WellFormed Δ Ω := by
  refine
    { bindingsWf := ?_
      mlToMb := ?_
      mbToMl := ?_
      mlUnique := h.mlUnique
      mbUnique := h.mbUnique
      slUnique := h.slUnique
      sbToSl := ?_ }
  · intro p hp
    exact (h.bindingsWf p hp).mono hΓΔ
  · intro π_l ℓ α_l₀ α_l τ_f τs hread
    obtain ⟨π_b, α_b₀, α_b, τ_p, v_cur,
      hborrow, hdisj, hrel⟩ := h.mlToMb hread
    exact ⟨π_b, α_b₀, α_b, τ_p, v_cur,
      hborrow, hdisj, hrel.mono hΓΔ⟩
  · intro π_b ℓ α_b₀ α_b τ_p v_cur hread
    obtain ⟨π_l, α_l₀, α_l, τ_f, τs,
      hloan, hdisj, hrel⟩ := h.mbToMl hread
    exact ⟨π_l, α_l₀, α_l, τ_f, τs,
      hloan, hdisj, hrel.mono hΓΔ⟩
  · intro π_b ℓ P α₀ τ₀ α τ hread
    obtain ⟨π_l, π', β, v_l, v', hloan,
      hle, hpe, hsub⟩ := h.sbToSl hread
    exact ⟨π_l, π', β, v_l, v', hloan,
      hΓΔ.lftLe hle, hpe.mono hΓΔ, hsub.mono hΓΔ⟩

theorem Env.SimInvariant.toReorgInvariant
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.SimInvariant Γ [] Ω)
    (hgroup : BC.IsEndableLftGroup Γ Alpha)
    (hall : BC.AllEndable Γ Alpha Ω.toBC)
    (hend : BC.Env.EndLifetimes Alpha Ω.toBC Ω'_r) :
    Env.ReorgInvariant Γ Alpha Ω'_r Ω := by
  have hwf : Env.WellFormedAndLive Γ Ω := by
    simpa [Env.consAnonList] using hinv.1.1
  exact ⟨hwf.lftWf, hgroup,
    hinv.allEndable_of_toBC hgroup hall,
    hwf.allLive,
    ⟨Ω.toBC, rfl, hend⟩,
    Env.WellFormed.mono (BC.Ctx.Le.killSet_self Γ Alpha)
      hwf.toWellFormed,
    Env.AnonDroppable.mono
      (BC.Ctx.Le.killSet_self Γ Alpha) hinv.1.2,
    by simpa [Env.consAnonList] using hinv.2⟩

end BorrowCheck.LLBCA
