import BorrowCheck.LLBCA.Proofs.Sim.Assign
import BorrowCheck.LLBCA.Proofs.ReorganizationSubtype
import Mathlib.Order.Preorder.Finite

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

theorem DirectBorrowDep.source_mem_acyclic
    {Ω : Env} {ℓ ℓ' : LoanId}
    (h : DirectBorrowDep Ω ℓ ℓ') :
    ℓ ∈ Ω.loanSet := by
  cases h with
  | mutLoan hsource htarget hread hinner
  | mutBorrow hsource htarget hread hinner =>
      subst_vars
      exact hread.loanSet_subset
        (by simp [Value.loanSet, Value.loans])

theorem BorrowDep.source_mem_acyclic
    {Ω : Env} {ℓ ℓ' : LoanId}
    (h : BorrowDep Ω ℓ ℓ') :
    ℓ ∈ Ω.loanSet := by
  induction h with
  | single hedge =>
      exact hedge.source_mem_acyclic
  | tail hprefix hlast ih =>
      exact ih

theorem BorrowDep.map_direct_acyclic {Ω Ω' : Env}
    (hmap : ∀ {ℓ ℓ' : LoanId},
      DirectBorrowDep Ω' ℓ ℓ' → BorrowDep Ω ℓ ℓ') :
    ∀ {ℓ ℓ' : LoanId},
      BorrowDep Ω' ℓ ℓ' → BorrowDep Ω ℓ ℓ' := by
  intro ℓ ℓ' hdep
  induction hdep with
  | single hedge =>
      exact hmap hedge
  | tail hprefix hlast ih =>
      exact ih.trans (hmap hlast)

theorem Env.BorrowAcyclic.of_direct_origin
    {Ω Ω' : Env}
    (hacyc : Ω.BorrowAcyclic)
    (hmap : ∀ {ℓ ℓ' : LoanId},
      DirectBorrowDep Ω' ℓ ℓ' → BorrowDep Ω ℓ ℓ') :
    Ω'.BorrowAcyclic := by
  intro ℓ hmem hcycle
  have hcycle' := hcycle.map_direct_acyclic hmap
  exact hacyc ℓ hcycle'.source_mem_acyclic hcycle'

theorem Env.BorrowAcyclic.exists_leaf {Ω : Env}
    {S : Finset LoanId}
    (hacyc : Ω.BorrowAcyclic)
    (hne : S.Nonempty) :
    ∃ ℓ ∈ S, ∀ k ∈ S, ¬ BorrowDep Ω ℓ k := by
  let T := {ℓ : LoanId // ℓ ∈ S}
  letI : PartialOrder T := {
    le a b := a = b ∨ BorrowDep Ω a b
    le_refl a := Or.inl rfl
    le_trans a b c hab hbc := by
      rcases hab with rfl | hab
      · exact hbc
      · rcases hbc with rfl | hbc
        · exact Or.inr hab
        · exact Or.inr (hab.trans hbc)
    le_antisymm a b hab hba := by
      rcases hab with hab | hab
      · exact hab
      · rcases hba with hba | hba
        · exact hba.symm
        · have hcycle := hab.trans hba
          exact (hacyc a hab.source_mem_acyclic hcycle).elim
  }
  have hnonempty : Set.Nonempty (Set.univ : Set T) := by
    obtain ⟨ℓ, hℓ⟩ := hne
    exact ⟨⟨ℓ, hℓ⟩, Set.mem_univ _⟩
  obtain ⟨leaf, hleaf⟩ :=
    (Set.univ : Set T).toFinite.exists_maximal hnonempty
  refine ⟨leaf, leaf.property, ?_⟩
  intro k hk hdep
  let target : T := ⟨k, hk⟩
  have hle : leaf ≤ target := Or.inr hdep
  have hback : target ≤ leaf :=
    hleaf.2 (Set.mem_univ target) hle
  rcases hback with hEq | hback
  · have hvalue : k = leaf := congrArg Subtype.val hEq
    subst k
    exact hacyc leaf hdep.source_mem_acyclic hdep
  · exact hacyc leaf hdep.source_mem_acyclic
      (hdep.trans hback)

def Value.NoMutBorrow (v : Value) : Prop :=
  ∀ {Q : BC.PathElems} {ℓ : LoanId}
    {α₀ : Lifetime} {α : Option Lifetime}
    {τ_p : BC.Value} {current : Value},
    ¬Read v Q (.mutBorrow ℓ α₀ α τ_p current)

theorem Copy.noMutBorrow {Γ : LftCtx} {v out : Value}
    (hcopy : Copy Γ v out) :
    out.NoMutBorrow := by
  induction hcopy with
  | lit hv hout =>
      subst hv
      subst hout
      intro Q ℓ α₀ α τ_p current hread
      cases hread with
      | _ => simp_all
  | shrBorrow hv hout hshared hle =>
      subst hv
      subst hout
      intro Q k α₀ α' τ_p current hread
      cases hread with
      | _ => simp_all
  | pair hv hout hleft hright ihLeft ihRight =>
      subst_vars
      intro Q k α₀ α τ_p current hread
      cases hread with
      | fieldFst hv hP hinner =>
          injection hv
          subst_vars
          exact ihLeft hinner
      | fieldSnd hv hP hinner =>
          injection hv
          subst_vars
          exact ihRight hinner
      | _ => simp_all
  | shrLoan hv hinner ih =>
      subst hv
      exact ih
  | virtualMutLoanSkip hv hinner ih =>
      subst hv
      exact ih
  | fakeMutLoanSkip hv hinner ih =>
      subst hv
      exact ih
  | deadMutBorrowSkip hv hinner ih =>
      subst hv
      exact ih
  | deadShrBorrowSkip hv hinner ih =>
      subst hv
      exact ih
  | botSkip hv hinner ih =>
      subst hv
      exact ih

theorem Subtype.noMutBorrow {Γ : LftCtx}
    {Λ : Finset LoanId} {v out : Value}
    (hsub : Subtype Γ Λ v out)
    (hnv : v.NoMutBorrow) :
    out.NoMutBorrow := by
  intro Q ℓ α₀ α τ_p current hread
  obtain ⟨Q₀, β₀, β, σ_p, sourceCurrent,
      hsource, htrace⟩ :=
    hsub.mutBorrowOrigin hread
  exact hnv hsource

theorem Env.BorrowAcyclic.consAnon_noMutBorrow
    {Ω : Env} {v : Value}
    (hacyc : Ω.BorrowAcyclic)
    (hnv : v.NoMutBorrow) :
    (Env.consAnon v Ω).BorrowAcyclic := by
  apply hacyc.of_direct_origin
  intro ℓ ℓ' hdep
  cases hdep with
  | @mutLoan π Q source target α₀ α
      α'₀ α' τ_p τ'_f τs' current
      hsource htarget houter hinner =>
      subst_vars
      obtain ⟨pos, projs⟩ := π
      cases pos with
      | zero =>
          rw [consAnon_envRead_zero] at houter
          exact (hnv houter).elim
      | succ i =>
          rw [consAnon_envRead_succ] at houter
          exact BorrowDep.mutLoan houter hinner
  | @mutBorrow π Q source target α₀ β₀
      α β τ_p τ'_p current current'
      hsource htarget houter hinner =>
      subst_vars
      obtain ⟨pos, projs⟩ := π
      cases pos with
      | zero =>
          rw [consAnon_envRead_zero] at houter
          exact (hnv houter).elim
      | succ i =>
          rw [consAnon_envRead_succ] at houter
          exact BorrowDep.mutBorrow houter hinner

theorem Env.BorrowAcyclic.pair_of_stack
    {Ω : Env} {v₀ v₁ : Value}
    (hacyc : Env.BorrowAcyclic
      (Env.consAnon v₁ (Env.consAnon v₀ Ω))) :
    (Env.consAnon (.pair v₀ v₁) Ω).BorrowAcyclic := by
  apply hacyc.of_direct_origin
  intro ℓ ℓ' hdep
  cases hdep with
  | mutLoan hsource htarget houter hinner =>
      subst_vars
      obtain ⟨π, hcorr, houter'⟩ :=
        envRead_pair_to_stack' houter (by simp)
      exact BorrowDep.mutLoan houter' hinner
  | mutBorrow hsource htarget houter hinner =>
      subst_vars
      obtain ⟨π, hcorr, houter'⟩ :=
        envRead_pair_to_stack' houter (by simp)
      exact BorrowDep.mutBorrow houter' hinner

theorem Relocated.source_append
    {i : Nat} {Pi suffix : BC.PathElems}
    {source target source' : BC.Path}
    (h₀ : Relocated i Pi source target)
    (h₁ : Relocated i Pi source' (target ++ suffix)) :
    source' = source ++ suffix := by
  obtain ⟨p, P⟩ := source
  obtain ⟨p', P'⟩ := source'
  rcases h₀ with rfl | ⟨rfl, Q, rfl, rfl⟩
  case inl =>
    rcases h₁ with hshift |
      ⟨hpos, Q', hprojs, hzero⟩
    · injection hshift with hpos hprojs
      change p + 1 = p' + 1 at hpos
      have hp : p = p' := by omega
      subst p'
      change P ++ suffix = P' at hprojs
      cases hprojs
      rfl
    · have hposZero := congrArg BC.Path.pos hzero
      simp at hposZero
  case inr =>
    rcases h₁ with hshift |
      ⟨hpos, Q', hprojs, hzero⟩
    · have hposShift := congrArg BC.Path.pos hshift
      simp at hposShift
    · injection hzero with hpos' hprojs'
      change Q ++ suffix = Q' at hprojs'
      subst Q'
      apply congrArg₂ BC.Path.mk
      · exact hpos
      · simpa [List.append_assoc] using hprojs

theorem Env.BorrowAcyclic.move_relocate
    {Γ : LftCtx} {Ω Ω' : Env} {p : BC.Place}
    {v : Value} {π : BC.Path} {τ : BC.Value}
    (hacyc : Ω.BorrowAcyclic)
    (hpl : Place Γ Ω p .mut v π)
    (hwrite : EnvWrite Ω π (.bot none τ) Ω') :
    (Env.consAnon v Ω').BorrowAcyclic := by
  obtain ⟨i, Pi⟩ := π
  cases hpl with
  | base hfind hlook hpe =>
      obtain ⟨Pi₀, hpath, hreadV⟩ :=
        place_mut_read hpe rfl
      simp only [BC.Path.mk.injEq, List.nil_append] at hpath
      obtain ⟨rfl, rfl⟩ := hpath
      cases hwrite with
      | @base old out hlook' hwriteValue hΩ =>
          change Ω.lookup i = some old at hlook'
          obtain rfl : old = _ :=
            Option.some.inj (hlook'.symm.trans hlook)
          subst hΩ
          apply hacyc.of_direct_origin
          intro ℓ ℓ' hdep
          cases hdep with
          | @mutLoan π Q source target α₀ α'
              α'₀ α'' τ_b τ'_f τs' current
              hsource htarget houter hinner =>
              subst_vars
              obtain ⟨source, current, hrel, houterSource⟩ :=
                reloc_in_mutBorrow hlook hreadV
                  hwriteValue houter
              have hcombined :
                  EnvRead
                    (Env.consAnon v (Ω.update i out))
                    (π ++ (BC.PathElem.deref :: Q))
                    (.mutLoan target α'₀ α'' τ'_f τs') :=
                houter.append
                  (Read.derefMutBorrow rfl rfl hinner)
              obtain ⟨sourceCombined, hrelCombined,
                  hcombinedSource⟩ :=
                reloc_in_simple hlook hreadV hwriteValue
                  ⟨by simp, by simp, by simp, by simp⟩
                  hcombined
              have hsourcePath :=
                hrel.source_append hrelCombined
              subst sourceCombined
              obtain ⟨mid, hprefix, hrest⟩ :=
                hcombinedSource.split
              have heq := EnvRead.det hprefix houterSource
              subst mid
              cases hrest with
              | derefMutBorrow hv hP hinnerSource =>
                  injection hv
                  subst_vars
                  exact BorrowDep.mutLoan
                    houterSource hinnerSource
              | _ => simp_all
          | @mutBorrow π Q source target α₀ β₀
              α' β τ_b τ'_p current current'
              hsource htarget houter hinner =>
              subst_vars
              obtain ⟨source, current, hrel, houterSource⟩ :=
                reloc_in_mutBorrow hlook hreadV
                  hwriteValue houter
              have hcombined :
                  EnvRead
                    (Env.consAnon v (Ω.update i out))
                    (π ++ (BC.PathElem.deref :: Q))
                    (.mutBorrow target β₀ β τ'_p current') :=
                houter.append
                  (Read.derefMutBorrow rfl rfl hinner)
              obtain ⟨sourceCombined, currentCombined,
                  hrelCombined, hcombinedSource⟩ :=
                reloc_in_mutBorrow hlook hreadV
                  hwriteValue hcombined
              have hsourcePath :=
                hrel.source_append hrelCombined
              subst sourceCombined
              obtain ⟨mid, hprefix, hrest⟩ :=
                hcombinedSource.split
              have heq := EnvRead.det hprefix houterSource
              subst mid
              cases hrest with
              | derefMutBorrow hv hP hinnerSource =>
                  injection hv
                  subst_vars
                  exact BorrowDep.mutBorrow
                    houterSource hinnerSource
              | _ => simp_all

theorem Env.consAnonList_inj {held : List Value}
    {Ω Ω' : Env}
    (h : Env.consAnonList held Ω =
      Env.consAnonList held Ω') :
    Ω = Ω' := by
  induction held with
  | nil =>
      simpa [Env.consAnonList] using h
  | cons head tail ih =>
      simp only [Env.consAnonList] at h
      injection h with hbindings
      apply ih
      exact congrArg Env.mk (List.cons.inj hbindings).2

theorem opMove_sim_held_full
    {Γ : LftCtx} {held : List Value}
    {Ω : Env} {p : BC.Place} {τ : BC.Value}
    {π : BC.Path} {Ω_r' : BC.Env}
    (hinv : Env.SimInvariant Γ held Ω)
    (hacc : BC.EnvAccess Γ Ω.toBC p .mut τ π)
    (hmv : τ.isMoveable = true)
    (hwrite : BC.EnvWrite Ω.toBC π (.bot τ) Ω_r') :
    OpSimHeld Γ held Ω (.move p) τ Ω_r' := by
  obtain ⟨Ω', v, heval, hcore, htoEnv, hto⟩ :=
    opMove_sim_held hinv.1 hacc hmv hwrite
  have hacyc :
      Env.BorrowAcyclic
        (Env.consAnonList (v :: held) Ω') := by
    change Env.BorrowAcyclic
      (Env.consAnon v (Env.consAnonList held Ω'))
    have hsourceAcyclic :
        Env.BorrowAcyclic
          (Env.consAnonList held Ω) := hinv.2
    cases heval with
    | move hrv hpl hmove hto' hsub hwrite' =>
        exact hsourceAcyclic.move_relocate hpl hwrite'
    | copy hop hpl hcopy hsub hΩ =>
        simp at hop
    | lit hop hvalue hΩ =>
        simp at hop
    | pair hop hτ hleft hright =>
        simp at hop
  exact ⟨Ω', v, heval, ⟨hcore, hacyc⟩, htoEnv, hto⟩

theorem opCopy_sim_held_full
    {Γ : LftCtx} {held : List Value}
    {Ω : Env} {p : BC.Place} {τ τ' : BC.Value}
    {π : BC.Path}
    (hinv : Env.SimInvariant Γ held Ω)
    (hacc : BC.EnvAccess Γ Ω.toBC p .immut τ π)
    (hcopy : BC.Copy τ τ') :
    OpSimHeld Γ held Ω (.copy p) τ' Ω.toBC := by
  obtain ⟨Ω', out, heval, hcore, htoEnv, hto⟩ :=
    opCopy_sim_held hinv.1 hacc hcopy
  have hacyc :
      Env.BorrowAcyclic
        (Env.consAnonList (out :: held) Ω') := by
    change Env.BorrowAcyclic
      (Env.consAnon out (Env.consAnonList held Ω'))
    cases heval with
    | move hop hpl hmove hto' hsub hwrite' =>
        simp at hop
    | copy hop hpl hcopyValue hsub hΩ =>
        have henv : Ω' = Ω :=
          Env.consAnonList_inj hΩ
        subst Ω'
        exact hinv.2.consAnon_noMutBorrow
          (hsub.noMutBorrow hcopyValue.noMutBorrow)
    | lit hop hvalue hΩ =>
        simp at hop
    | pair hop hτ hleft hright =>
        simp at hop
  exact ⟨Ω', out, heval, ⟨hcore, hacyc⟩,
    htoEnv, hto⟩

theorem opLit_sim_held_full
    {Γ : LftCtx} {held : List Value}
    {Ω : Env} {lv : Literal}
    (hinv : Env.SimInvariant Γ held Ω) :
    OpSimHeld Γ held Ω (.lit lv) lv.toType Ω.toBC := by
  obtain ⟨Ω', out, heval, hcore, htoEnv, hto⟩ :=
    opLit_sim_held hinv.1
  have hacyc :
      Env.BorrowAcyclic
        (Env.consAnonList (out :: held) Ω') := by
    change Env.BorrowAcyclic
      (Env.consAnon out (Env.consAnonList held Ω'))
    cases heval with
    | move hop hpl hmove hto' hsub hwrite' =>
        simp at hop
    | copy hop hpl hcopyValue hsub hΩ =>
        simp at hop
    | lit hop hvalue hΩ =>
        have henv : Ω' = Ω :=
          Env.consAnonList_inj hΩ
        subst Ω'
        exact hinv.2.consAnon_noMutBorrow
          (by
            intro Q ℓ α₀ α τ_p current hread
            cases hread with
            | _ => simp_all)
    | pair hop hτ hleft hright =>
        simp at hop
  exact ⟨Ω', out, heval, ⟨hcore, hacyc⟩,
    htoEnv, hto⟩

theorem operand_sim_held {Γ : LftCtx} {Ω_r : BC.Env}
    {op : BC.Operand} {τ : BC.Value} {Ω_r' : BC.Env}
    (hbc : BC.EvalOp Γ Ω_r op τ Ω_r') :
    ∀ {held : List Value} {Ω : Env},
      Env.SimInvariant Γ held Ω →
      Ω.toBC = Ω_r →
      OpSimHeld Γ held Ω op τ Ω_r' := by
  induction hbc with
  | move hop hacc hmove hwrite =>
      intro held Ω hinv hΩ
      subst hop
      rw [← hΩ] at hacc hwrite
      exact opMove_sim_held_full hinv hacc hmove hwrite
  | copy hop hacc hcopy hΩ' =>
      intro held Ω hinv hΩ
      subst hop
      subst hΩ'
      rw [← hΩ] at hacc
      simpa [hΩ] using
        opCopy_sim_held_full hinv hacc hcopy
  | lit hop hτ hΩ' =>
      intro held Ω hinv hΩ
      subst hop
      subst hτ
      subst hΩ'
      simpa [hΩ] using opLit_sim_held_full hinv
  | pair hop hτ heval₀ heval₁ ih₀ ih₁ =>
      intro held Ω hinv hΩ
      subst hop
      obtain ⟨Ω₀, v₀, heval₀', hinv₀, hΩ₀, hto₀⟩ :=
        ih₀ hinv hΩ
      obtain ⟨Ω₁, v₁, heval₁', hinv₁, hΩ₁, hto₁⟩ :=
        ih₁ hinv₀ hΩ₀
      obtain ⟨hcore₁, hacyc₁⟩ := hinv₁
      refine ⟨Ω₁, .pair v₀ v₁, ?_, ?_, hΩ₁, ?_⟩
      · exact EvalOp.pair rfl rfl heval₀'
          (by simpa [Env.consAnonList] using heval₁')
      · refine ⟨?_, ?_⟩
        · obtain ⟨hwf₁, hanon₁⟩ := hcore₁
          exact ⟨by
            simpa [Env.consAnonList] using
              wf_pair_of_stack hwf₁,
            hanon₁⟩
        · simpa [Env.consAnonList] using
            Env.BorrowAcyclic.pair_of_stack hacyc₁
      · subst hτ
        exact ToBC.pair rfl rfl hto₀ hto₁

theorem Env.BorrowAcyclic.of_inserted_node_acyclic
    {Ω Ω' : Env} {fresh : LoanId}
    (hacyc : Ω.BorrowAcyclic)
    (hmap : ∀ {ℓ ℓ' : LoanId},
        ℓ ≠ fresh → ℓ' ≠ fresh →
        DirectBorrowDep Ω' ℓ ℓ' → BorrowDep Ω ℓ ℓ')
    (hself : ¬ DirectBorrowDep Ω' fresh fresh)
    (hcontract : ∀ {ℓ ℓ' : LoanId},
        ℓ ≠ fresh → ℓ' ≠ fresh →
        DirectBorrowDep Ω' ℓ fresh →
        DirectBorrowDep Ω' fresh ℓ' →
        BorrowDep Ω ℓ ℓ') :
    Ω'.BorrowAcyclic := by
  have htransport : ∀ {a b : LoanId}
        (h : BorrowDep Ω' a b),
        (a ≠ fresh → b ≠ fresh → BorrowDep Ω a b) ∧
        (a = fresh → b ≠ fresh →
          ∀ {z : LoanId}, z ≠ fresh →
          DirectBorrowDep Ω' z fresh →
          BorrowDep Ω z b) := by
    intro a b h
    induction h using Relation.TransGen.head_induction_on with
    | single hedge =>
          constructor
          · intro ha hb
            exact hmap ha hb hedge
          · intro ha hb z hz hzin
            rw [ha] at hedge
            exact hcontract hz hb hzin hedge
    | @head a c hedge htail ih =>
          constructor
          · intro ha hb
            by_cases hc : c = fresh
            · subst c
              exact ih.2 rfl hb ha hedge
            · exact (hmap ha hc hedge).trans
                (ih.1 hc hb)
          · intro ha hb z hz hzin
            subst a
            by_cases hc : c = fresh
            · subst c
              exact absurd hedge hself
            · exact (hcontract hz hc hzin hedge).trans
                (ih.1 hc hb)
  intro ℓ hmem hcycle
  by_cases hℓ : ℓ = fresh
  · subst ℓ
    cases hcycle with
    | single hedge =>
          exact hself hedge
    | tail hprefix hlast =>
          rename_i c
          by_cases hc : c = fresh
          · subst c
            exact hself hlast
          · have hrot : BorrowDep Ω' c c :=
              Relation.TransGen.head hlast hprefix
            have hrot' : BorrowDep Ω c c :=
              (htransport hrot).1 hc hc
            exact hacyc c hrot'.source_mem_acyclic hrot'
  · have hcycle' : BorrowDep Ω ℓ ℓ :=
        (htransport hcycle).1 hℓ hℓ
    exact hacyc ℓ hcycle'.source_mem_acyclic hcycle'

theorem MutBorrowRelocated.source_append
    {i : Nat} {Pi suffix : BC.PathElems}
    {source target source' : BC.Path}
    (h₀ : MutBorrowRelocated i Pi source target)
    (h₁ : MutBorrowRelocated i Pi source'
        (target ++ suffix)) :
    source' = source ++ suffix := by
  obtain ⟨p, P⟩ := source
  obtain ⟨p', P'⟩ := source'
  rcases h₀ with rfl | ⟨rfl, Q, rfl, rfl⟩
  case inl =>
    rcases h₁ with hshift |
        ⟨hpos, Q', hprojs, hzero⟩
    · injection hshift with hpos hprojs
      change p + 1 = p' + 1 at hpos
      have hp : p = p' := by omega
      subst p'
      change P ++ suffix = P' at hprojs
      cases hprojs
      rfl
    · have hposZero := congrArg BC.Path.pos hzero
      simp at hposZero
  case inr =>
    rcases h₁ with hshift |
        ⟨hpos, Q', hprojs, hzero⟩
    · have hposShift := congrArg BC.Path.pos hshift
      simp at hposShift
    · injection hzero with hpos' hprojs'
      simp at hprojs'
      subst Q'
      apply congrArg₂ BC.Path.mk
      · exact hpos
      · simpa [List.append_assoc] using hprojs

theorem Env.BorrowAcyclic.mutBorrow_relocate_current
    {Ω Ω' : Env} {v_c w : Value}
    {i : Nat} {Pi : BC.PathElems}
    {ℓ : LoanId} {α β : Lifetime} {τ_p : BC.Value}
    (hacyc : Ω.BorrowAcyclic)
    (hfresh : ℓ ∉ Ω.loanSet)
    (hlook : Ω.lookup i = some w)
    (hread_v : MutRead w Pi v_c)
    (hwr : EnvWrite Ω ⟨i, Pi⟩
        (.mutLoan ℓ α α τ_p []) Ω') :
    (Env.consAnon
        (.mutBorrow ℓ α (some β) τ_p v_c) Ω').BorrowAcyclic := by
  apply hacyc.of_inserted_node_acyclic (fresh := ℓ)
  · intro k k' hk hk' hdep
    cases hdep with
    | @mutLoan π Q k₀ k₁ α₀ α' α'₀ α''
          τ_b τ'_f τs' current
          hsource htarget houter hinner =>
          subst_vars
          rcases mutBorrowReloc_in_mutBorrow
              hlook hread_v hwr houter with
            ⟨_, hk₀, _, _, _, _⟩ |
            ⟨σ, current₀, hrel, houter₀⟩
          · exact absurd hk₀ hk
          · have hcombined :=
              houter.append
                (Read.derefMutBorrow rfl rfl hinner)
            rcases mutBorrowReloc_in_mutLoan
                hlook hread_v hwr hcombined with
              ⟨_, hk₁, _, _, _, _⟩ |
              ⟨σc, hrelc, hcombined₀⟩
            · exact absurd hk₁ hk'
            · have hσc := hrel.source_append hrelc
              subst σc
              obtain ⟨mid, hprefix, hrest⟩ :=
                hcombined₀.split
              have hmid := EnvRead.det hprefix houter₀
              subst mid
              cases hrest with
              | derefMutBorrow hv _ hinside =>
                  cases hv
                  exact BorrowDep.mutLoan
                    houter₀ hinside
              | _ => simp_all
    | @mutBorrow π Q k₀ k₁ α₀ β₀ α' β'
          τ_b τ'_p current current'
          hsource htarget houter hinner =>
          subst_vars
          rcases mutBorrowReloc_in_mutBorrow
              hlook hread_v hwr houter with
            ⟨_, hk₀, _, _, _, _⟩ |
            ⟨σ, current₀, hrel, houter₀⟩
          · exact absurd hk₀ hk
          · have hcombined :=
              houter.append
                (Read.derefMutBorrow rfl rfl hinner)
            rcases mutBorrowReloc_in_mutBorrow
                hlook hread_v hwr hcombined with
              ⟨_, hk₁, _, _, _, _⟩ |
              ⟨σc, current₁, hrelc, hcombined₀⟩
            · exact absurd hk₁ hk'
            · have hσc := hrel.source_append hrelc
              subst σc
              obtain ⟨mid, hprefix, hrest⟩ :=
                hcombined₀.split
              have hmid := EnvRead.det hprefix houter₀
              subst mid
              cases hrest with
              | derefMutBorrow hv _ hinside =>
                  cases hv
                  exact BorrowDep.mutBorrow
                    houter₀ hinside
              | _ => simp_all
  · intro hself
    cases hself with
    | @mutLoan π Q k₀ k₁ α₀ α' α'₀ α''
          τ_b τ'_f τs' current
          hsource htarget houter hinner =>
          subst_vars
          rcases mutBorrowReloc_in_mutBorrow
              hlook hread_v hwr houter with
            ⟨_, _, _, _, _, hcurrent⟩ |
            ⟨σ, current₀, hrel, houter₀⟩
          · subst current
            have hmem : k₁ ∈ v_c.loanSet :=
              by
                simpa [Value.loanSet] using
                  hinner.loans_subset k₁
                    (by simp [Value.loans])
            exact hfresh
              ((EnvRead.base (π := ⟨i, Pi⟩)
                hlook hread_v.toRead).loanSet_subset hmem)
          · exact hfresh
              (houter₀.loanSet_subset
                (by simp [Value.loanSet, Value.loans]))
    | @mutBorrow π Q k₀ k₁ α₀ β₀ α' β'
          τ_b τ'_p current current'
          hsource htarget houter hinner =>
          subst_vars
          rcases mutBorrowReloc_in_mutBorrow
              hlook hread_v hwr houter with
            ⟨_, _, _, _, _, hcurrent⟩ |
            ⟨σ, current₀, hrel, houter₀⟩
          · subst current
            have hmem : k₁ ∈ v_c.loanSet :=
              by
                simpa [Value.loanSet] using
                  hinner.loans_subset k₁
                    (by simp [Value.loans])
            exact hfresh
              ((EnvRead.base (π := ⟨i, Pi⟩)
                hlook hread_v.toRead).loanSet_subset hmem)
          · exact hfresh
              (houter₀.loanSet_subset
                (by simp [Value.loanSet, Value.loans]))
  · intro k k' hk hk' hin hout
    have houtInner :
          (∃ Q α₀ α' τ_f τs,
            Read v_c Q
              (.mutLoan k' α₀ α' τ_f τs)) ∨
          (∃ Q β₀ β' τ'_p current',
            Read v_c Q
              (.mutBorrow k' β₀ β' τ'_p current')) := by
        cases hout with
        | @mutLoan π Q k₀ k₁ α₀ α' α'₀ α''
            τ_b τ'_f τs' current
            hsource htarget houter hinner =>
            subst_vars
            rcases mutBorrowReloc_in_mutBorrow
                hlook hread_v hwr houter with
              ⟨_, _, _, _, _, hcurrent⟩ |
              ⟨σ, current₀, hrel, houter₀⟩
            · subst current
              exact Or.inl
                ⟨Q, α'₀, α'', τ'_f, τs', hinner⟩
            · exact absurd
                (houter₀.loanSet_subset
                  (by simp [Value.loanSet, Value.loans]))
                hfresh
        | @mutBorrow π Q k₀ k₁ α₀ β₀ α' β'
            τ_b τ'_p current current'
            hsource htarget houter hinner =>
            subst_vars
            rcases mutBorrowReloc_in_mutBorrow
                hlook hread_v hwr houter with
              ⟨_, _, _, _, _, hcurrent⟩ |
              ⟨σ, current₀, hrel, houter₀⟩
            · subst current
              exact Or.inr
                ⟨Q, β₀, β', τ'_p, current', hinner⟩
            · exact absurd
                (houter₀.loanSet_subset
                  (by simp [Value.loanSet, Value.loans]))
                hfresh
    cases hin with
    | @mutLoan π Q k₀ k₁ α₀ α' α'₀ α''
          τ_b τ'_f τs' current
          hsource htarget houter hinner =>
          subst_vars
          rcases mutBorrowReloc_in_mutBorrow
              hlook hread_v hwr houter with
            ⟨_, hk₀, _, _, _, _⟩ |
            ⟨σ, current₀, hrel, houter₀⟩
          · exact absurd hk₀ hk
          · have hcombined :=
              houter.append
                (Read.derefMutBorrow rfl rfl hinner)
            rcases mutBorrowReloc_in_mutLoan
                hlook hread_v hwr hcombined with
              ⟨hnewPath, _, _, _, _, _⟩ |
              ⟨σc, hrelc, hcombined₀⟩
            · have hdestRel :
                  MutBorrowRelocated i Pi ⟨i, Pi⟩
                    (π ++ (.deref :: Q)) := by
                  exact Or.inl hnewPath
              have hdestEq :=
                hrel.source_append hdestRel
              have hdest : EnvRead Ω ⟨i, Pi⟩ v_c :=
                EnvRead.base hlook hread_v.toRead
              rw [hdestEq] at hdest
              obtain ⟨mid, hprefix, hrest⟩ :=
                hdest.split
              have hmid := EnvRead.det hprefix houter₀
              subst mid
              cases hrest with
              | derefMutBorrow hv _ hinside =>
                  cases hv
                  rcases houtInner with
                    ⟨R, γ₀, γ, ρ_f, ρs, houtRead⟩ |
                    ⟨R, γ₀, γ, ρ_p, current',
                      houtRead⟩
                  · exact BorrowDep.mutLoan houter₀
                      (hinside.append houtRead)
                  · exact BorrowDep.mutBorrow houter₀
                      (hinside.append houtRead)
              | _ => simp_all
            · exact absurd
                (hcombined₀.loanSet_subset
                  (by simp [Value.loanSet, Value.loans]))
                hfresh
    | @mutBorrow π Q k₀ k₁ α₀ β₀ α' β'
          τ_b τ'_p current current'
          hsource htarget houter hinner =>
          subst_vars
          rcases mutBorrowReloc_in_mutBorrow
              hlook hread_v hwr houter with
            ⟨_, hk₀, _, _, _, _⟩ |
            ⟨σ, current₀, hrel, houter₀⟩
          · exact absurd hk₀ hk
          · have hcombined :=
              houter.append
                (Read.derefMutBorrow rfl rfl hinner)
            rcases mutBorrowReloc_in_mutBorrow
                hlook hread_v hwr hcombined with
              ⟨hnewPath, _, _, _, _, _⟩ |
              ⟨σc, current₁, hrelc, hcombined₀⟩
            · have hprojs :=
                congrArg BC.Path.projs hnewPath
              simp at hprojs
            · exact absurd
                (hcombined₀.loanSet_subset
                  (by simp [Value.loanSet, Value.loans]))
                hfresh

theorem Env.BorrowAcyclic.of_mutBorrow_read_origin_current
    {Ω Ω' : Env}
    (hacyc : Ω.BorrowAcyclic)
    (horigin : ∀ {π : BC.Path} {ℓ : LoanId}
      {α₀ : Lifetime} {α : Option Lifetime}
      {τ_p : BC.Value} {v : Value},
      EnvRead Ω' π (.mutBorrow ℓ α₀ α τ_p v) →
      ∃ π₀, EnvRead Ω π₀
        (.mutBorrow ℓ α₀ α τ_p v)) :
    Ω'.BorrowAcyclic := by
  apply hacyc.of_direct_origin
  intro ℓ ℓ' hdep
  cases hdep with
  | mutLoan hsource htarget hread hinner =>
      subst_vars
      obtain ⟨π₀, hread₀⟩ := horigin hread
      exact BorrowDep.mutLoan hread₀ hinner
  | mutBorrow hsource htarget hread hinner =>
      subst_vars
      obtain ⟨π₀, hread₀⟩ := horigin hread
      exact BorrowDep.mutBorrow hread₀ hinner

theorem Env.BorrowAcyclic.tail_consAnon_current
    {Ω : Env} {v : Value}
    (hacyc : (Env.consAnon v Ω).BorrowAcyclic) :
    Ω.BorrowAcyclic := by
  apply hacyc.of_mutBorrow_read_origin_current
  intro π ℓ α₀ α τ_p current hread
  exact ⟨⟨π.pos + 1, π.projs⟩,
    (consAnon_envRead_succ (v := v)).mpr hread⟩

theorem Env.BorrowAcyclic.box_of_held_current
    {Ω : Env} {v : Value}
    (hacyc : (Env.consAnon v Ω).BorrowAcyclic) :
    (Env.consAnon (.box v) Ω).BorrowAcyclic := by
  apply hacyc.of_mutBorrow_read_origin_current
  intro π ℓ α₀ α τ_p current hread
  obtain ⟨π₀, hπ, hread₀⟩ :=
    boxShift_read_input hread
      (by intro w h; simp at h)
  exact ⟨π₀, hread₀⟩

theorem Value.NoMutBorrow.lit_current {lv : Literal} :
    (Value.lit lv).NoMutBorrow := by
  intro Q ℓ α₀ α τ_p current hread
  cases hread with
  | _ => simp_all

theorem Value.NoMutBorrow.shrBorrow_current
    {ℓ : LoanId} {P : Projs} {α₀ : Lifetime}
    {τ₀ : BC.Value} {α : Option Lifetime}
    {τ : BC.Value} :
    (Value.shrBorrow ℓ P α₀ τ₀ α τ).NoMutBorrow := by
  intro Q k β₀ β σ_p current hread
  cases hread with
  | _ => simp_all

theorem simInvariant_tail_lit_full_current
    {Γ : LftCtx} {Ω : Env} {lv : Literal}
    (hinv : Env.SimInvariant Γ [.lit lv] Ω) :
    Env.SimInvariant Γ [] Ω := by
  obtain ⟨hcore, hacyc⟩ := hinv
  exact ⟨simInvariant_tail_lit hcore,
    hacyc.tail_consAnon_current⟩

theorem rvMutBorrow_sim_full_current
    {Γ : LftCtx} {Ω : Env} {p : BC.Place}
    {τ_p τ_c : BC.Value} {π : BC.Path}
    {α β : Lifetime} {Ω_r' : BC.Env}
    (hinv : Env.SimInvariant Γ [] Ω)
    (hacc : BC.EnvAccess Γ Ω.toBC p .mut τ_c π)
    (hcompat : BC.Compat τ_p τ_c)
    (hwfτ : BC.Value.AllLive Γ τ_p)
    (hβ : BC.LftLive Γ β)
    (hαβ : BC.LftGe Γ (some α) (some β))
    (hwr : BC.EnvWrite Ω.toBC π
      (.mutLoan (some α) τ_p) Ω_r') :
    RvSim Γ Ω (.mutBorrow p)
      (.mutBorrow (some β) τ_p τ_c) Ω_r' := by
  obtain ⟨hcore, hacyc⟩ := hinv
  have hacycΩ : Ω.BorrowAcyclic := by
    simpa [Env.consAnonList] using hacyc
  obtain ⟨hwfHeld, hanon⟩ := hcore
  have hwf : Env.WellFormedAndLive Γ Ω := by
    simpa [Env.consAnonList] using hwfHeld
  obtain ⟨i, Pi⟩ := π
  obtain ⟨v_c, i_l, hpl, hto, hal⟩ :=
    access_toBC_mut hwf hacc
  have hα : BC.LftLive Γ α :=
    hwf.lftWf.live_of_ge hβ hαβ
  obtain ⟨ℓ, hfreshSet⟩ :=
    exists_freshLoanSet Ω.loanSet
  have hfresh : Ω.FreshLoan ℓ := by
    unfold Env.FreshLoan
    simpa [Env.loanSet] using hfreshSet
  obtain ⟨Ω', hwrite⟩ :=
    writeExists_of_place hpl
      (.mutLoan ℓ α α τ_p [])
  let target :=
    Value.mutBorrow ℓ α (some β) τ_p v_c
  have hwfTarget :
      Env.WellFormedAndLive Γ
        (Env.consAnon target Ω') := by
    simpa [target, WellFormedVal] using
      BorrowCheck.LLBCA.wf_mutBorrow_relocate
        hwf hpl hto hwfτ hcompat hα hβ hαβ
        hfresh hwrite hacc.bot_not_mem
  obtain ⟨w, hlook_l, hread_l⟩ :
      ∃ w, Ω.lookup i_l = some w ∧
        MutRead w Pi v_c := by
    cases hpl with
    | base _ hlook hpe =>
        obtain ⟨Pi₀, hpath, hread⟩ :=
          place_mut_read hpe rfl
        simp only [BC.Path.mk.injEq, List.nil_append] at hpath
        obtain ⟨rfl, rfl⟩ := hpath
        exact ⟨_, hlook, hread⟩
  have hacycTarget :
      (Env.consAnon target Ω').BorrowAcyclic := by
    apply hacycΩ.mutBorrow_relocate_current
      (i := i_l) (Pi := Pi)
      (ℓ := ℓ) (α := α) (β := β) (τ_p := τ_p)
    · simpa [Env.loanSet] using hfreshSet
    · exact hlook_l
    · exact hread_l
    · exact hwrite
  refine ⟨Ω', target,
    EvalRv.mutBorrow rfl hpl hto hcompat hwfτ
      hβ hαβ hfresh hwrite rfl,
    ⟨⟨by
      simpa [Env.consAnonList] using hwfTarget,
      hanon.write_place hpl hwrite⟩,
      by simpa [Env.consAnonList] using hacycTarget⟩,
    envWrite_toBC hpl hacc hwrite hwr
      (ToBC.mutLoan rfl rfl),
    ToBC.mutBorrow rfl hto rfl⟩

theorem rvShrBorrowFresh_sim_full_current
    {Γ : LftCtx} {Ω : Env} {p : BC.Place}
    {τ_a τ_l τ_c : BC.Value} {π : BC.Path}
    {α β : Lifetime} {Ω_r' : BC.Env}
    (hinv : Env.SimInvariant Γ [] Ω)
    (hacc : BC.EnvAccess Γ Ω.toBC p .noShrDeref τ_a π)
    (hβ : BC.LftLive Γ β)
    (hαβ : BC.LftGe Γ (some α) (some β))
    (hsub : BC.Subtype Γ τ_a τ_l)
    (hss : BC.SharedSubtype Γ τ_l τ_c)
    (hal_l : BC.Value.AllLive Γ τ_l)
    (hal_c : BC.Value.AllLive Γ τ_c)
    (hwr : BC.EnvWrite Ω.toBC π
      (.shrLoan (some α) τ_l) Ω_r') :
    RvSim Γ Ω (.shrBorrow p)
      (.shrBorrow (some β) τ_c) Ω_r' := by
  obtain ⟨hcore, hacyc⟩ := hinv
  obtain ⟨hwfHeld, hanon⟩ := hcore
  have hwf : Env.WellFormedAndLive Γ Ω := by
    simpa [Env.consAnonList] using hwfHeld
  obtain ⟨i, Pi⟩ := π
  obtain ⟨v_a, i_l, hpl, hto_a, hal_a⟩ :=
    access_toBC_noShrDeref_current hwf hacc
  obtain ⟨ρ, hread_a⟩ := hpl.envRead
  have hwf_a : v_a.WellFormed Γ :=
    hwf.wellTyped_of_envRead hread_a
  have hmut_a : v_a.MutBorrowLinked Γ Ω :=
    hwf.mutBorrowLinked_of_envRead hread_a
  have hshared_a : v_a.SharedBorrowLinked Γ Ω :=
    hwf.sharedBorrowLinked_of_envRead hread_a
  obtain ⟨v_l, hsub_l, hto_l, hal_v_l, hwf_l,
      hmutLoan_l, hmut_l, hshared_l⟩ :=
    BC.Subtype.retargetValue hwf.lftWf hsub
      hwf hread_a hto_a hal_a hwf_a hmut_a hshared_a
      hread_a.loanSet_subset hal_l
  have hrel_l : SharedSubtypeVT Γ v_l τ_c := by
    have hrefl : SharedSubtypeVT Γ v_l τ_l := by
      rw [← hto_l.toBC_eq]
      exact hwf_l.shared_toBC
    exact SharedSubtypeVT.trans hwf_l hrefl hss
  obtain ⟨ℓ, hfresh⟩ :=
    exists_freshLoanSet (Ω.loanSet ∪ v_l.loanSet)
  have hfreshΩ : Ω.FreshLoan ℓ := by
    intro hmem
    exact hfresh (Finset.mem_union.mpr
      (Or.inl (by simpa [Env.loanSet] using hmem)))
  have hfreshValue : ℓ ∉ v_l.loanSet := by
    intro hmem
    exact hfresh (Finset.mem_union.mpr (Or.inr hmem))
  obtain ⟨Ω', hwrite⟩ :=
    writeExists_of_place_shared_current hpl
      (.shrLoan ℓ (some α) v_l)
  have hα : BC.LftLive Γ α :=
    hwf.lftWf.live_of_ge hβ hαβ
  have hwf' : Env.WellFormedAndLive Γ Ω' :=
    sharedLoan_write_preserves_current hwf hpl
      hsub_l hal_v_l hmut_l hshared_l hα
      hfreshΩ hfreshValue hwrite hacc.bot_not_mem
  have hbindings :=
    sharedLoan_write_retargetedBindings_current
      hwf hpl hsub_l hal_v_l hmut_l hshared_l hα
      hfreshΩ hfreshValue hwrite hacc.bot_not_mem
  have hacyc' : Ω'.BorrowAcyclic :=
    RetargetedBindings.borrowAcyclic
      ⟨⟨hwfHeld, hanon⟩, hacyc⟩ hbindings
  let target :=
    Value.shrBorrow ℓ [] β τ_c (some β) τ_c
  have hwfTarget : target.WellFormed Γ :=
    ⟨BC.LftLe.refl rfl, BC.SharedSubtype.refl rfl⟩
  have halTarget : target.AllValidLifetimes Γ :=
    ⟨hβ, hal_c, by simpa [BC.LftLiveOpt] using hβ,
      hal_c⟩
  have hwfResult :
      Env.WellFormedAndLive Γ
        (Env.consAnon target Ω') := by
    apply wf_consAnon_shrBorrow_existing_current
      hwf' hwfTarget halTarget
    exact ⟨⟨i_l, Pi⟩,
      ⟨i_l, Pi ++ [BC.PathElem.loan]⟩,
      some α, v_l, v_l,
      hwrite.read_written_current, hαβ,
      PlaceEval.base rfl rfl, hrel_l⟩
  have hacycResult :
      (Env.consAnon target Ω').BorrowAcyclic :=
    hacyc'.consAnon_noMutBorrow
      Value.NoMutBorrow.shrBorrow_current
  refine ⟨Ω', target,
    EvalRv.shrBorrowFresh rfl hpl hβ hαβ
      hsub_l hrel_l hal_v_l hal_c hfreshΩ
      hfreshValue hwrite rfl,
    ⟨⟨by
      simpa [Env.consAnonList, target] using hwfResult,
      hanon.write_place_shared_current hpl hwrite⟩,
      by simpa [Env.consAnonList] using hacycResult⟩,
    envWrite_toBC_noShrDeref_current hpl hacc
      hwrite hwr (ToBC.shrLoan rfl hto_l rfl),
    ToBC.shrBorrow rfl rfl⟩

theorem rvShrBorrowBorrow_sim_full_current
    {Γ : LftCtx} {Ω : Env} {p : BC.Place}
    {P : BC.Projs} {α β : Lifetime}
    {τ_l τ_a τ_c : BC.Value}
    {π_b : BC.Path} {Pi : BC.PathElems}
    (hinv : Env.SimInvariant Γ [] Ω)
    (hacc : BC.EnvAccess Γ Ω.toBC p .immut
      (.shrBorrow (some α) τ_l) π_b)
    (hβ : BC.LftLive Γ β)
    (hαβ : BC.LftGe Γ (some α) (some β))
    (hproj : BC.Access Γ τ_l P (.deref β) τ_a Pi)
    (hss : BC.SharedSubtype Γ τ_a τ_c)
    (hal_c : BC.Value.AllLive Γ τ_c) :
    RvSim Γ Ω (.shrBorrow (p ++ .deref :: P))
      (.shrBorrow (some β) τ_c) Ω.toBC := by
  obtain ⟨hcore, hacyc⟩ := hinv
  obtain ⟨hwfHeld, hanon⟩ := hcore
  have hwf : Env.WellFormedAndLive Γ Ω := by
    simpa [Env.consAnonList] using hwfHeld
  obtain ⟨v, π₀, ρ₀, hpl₀, hrel₀, hread₀, hal₀⟩ :=
    access_shared hwf hacc
  have halAccess := access_toBC_allLive hwf hacc
  have hαlive : BC.LftLive Γ α := by
    have h := halAccess.1
    change BC.LftLive Γ α at h
    exact h
  obtain ⟨ℓ, P_b, α₀, τ₀, currentα, τ_b,
      π_b', ρ_b, π_l, π_a, γ, v_l, v_a,
      hpl, hstored, hα₀α, hread_b, hloan,
      hdisjoint, hγα, hpePrefix, hrel_a⟩ :=
    hpl₀.normalize_sharedBorrow hwf hrel₀ hal₀ hαlive
  have halBorrow := hwf.allLive_read hread_b
  obtain ⟨τ_a₀, Pi₀, hproj₀, hτ_a₀τ_a⟩ :=
    hstored.access_deref_backward hwf.lftWf
      halBorrow.2.1 halAccess.2 hproj
  have hss₀ : BC.SharedSubtype Γ τ_a₀ τ_c :=
    BC.SharedSubtype.trans hτ_a₀τ_a hss
  have hα₀β : BC.LftGe Γ (some α₀) (some β) :=
    BC.LftLe.trans hαβ hα₀α
  have hread_l :
      EnvRead Ω (π_l ++ [BC.PathElem.loan]) v_l :=
    hloan.append
      (Read.shrLoan rfl rfl (Read.base rfl rfl))
  obtain ⟨ρ_a, hread_a⟩ :=
    hpePrefix.envRead_output hread_l
  obtain ⟨v_out, π', hpe, hrel_out, hal_out⟩ :=
    placeEval_shared_subtype hwf hproj
      (.deref β rfl rfl) v_a hrel_a
      P rfl τ_l rfl π_a ρ_a
      (hwf.allLive_read hread_a)
      halAccess.2 hread_a
  have hrel_c :=
    SharedSubtypeVT.trans
      (hwf.wellFormed_of_envRead
        (hpe.envRead_output hread_a).choose_spec)
      hrel_out hss
  have hγβ : BC.LftGe Γ γ (some β) :=
    BC.LftLe.trans hαβ hγα
  have hpeFull :
      PlaceEval Γ Ω (π_l ++ [BC.PathElem.loan])
        v_l (P_b ++ P) (.deref β) v_out π' :=
    (hpePrefix.deref_mono hαβ).then hpe
  let target :=
    Value.shrBorrow ℓ (P_b ++ P) β τ_c
      (some β) τ_c
  have hwfTarget : target.WellFormed Γ :=
    ⟨BC.LftLe.refl rfl, BC.SharedSubtype.refl rfl⟩
  have halTarget : target.AllValidLifetimes Γ :=
    ⟨hβ, hal_c, by simpa [BC.LftLiveOpt] using hβ,
      hal_c⟩
  have hwfResult :
      Env.WellFormedAndLive Γ
        (Env.consAnon target Ω) :=
    wf_consAnon_shrBorrow_existing_current
      hwf hwfTarget halTarget
      ⟨π_l, π', γ, v_l, v_out,
        hloan, hγβ, hpeFull, hrel_c⟩
  have hacycΩ : Ω.BorrowAcyclic := by
    simpa [Env.consAnonList] using hacyc
  have hacycResult :
      (Env.consAnon target Ω).BorrowAcyclic :=
    hacycΩ.consAnon_noMutBorrow
      Value.NoMutBorrow.shrBorrow_current
  refine ⟨Ω, target,
    EvalRv.shrBorrowBorrow rfl hpl hproj₀
      hα₀β hss₀ rfl,
    ⟨⟨by
      simpa [Env.consAnonList, target] using hwfResult,
      hanon⟩,
      by simpa [Env.consAnonList] using hacycResult⟩,
    rfl, ToBC.shrBorrow rfl rfl⟩

theorem rvShrBorrowLoan_sim_full_current
    {Γ : LftCtx} {Ω : Env} {p : BC.Place}
    {P : BC.Projs} {α β : Lifetime}
    {τ_l τ_a τ_c : BC.Value}
    {π : BC.Path} {Pi : BC.PathElems}
    (hinv : Env.SimInvariant Γ [] Ω)
    (hacc : BC.EnvAccess Γ Ω.toBC p .immut
      (.shrLoan (some α) τ_l) π)
    (hβ : BC.LftLive Γ β)
    (hαβ : BC.LftGe Γ (some α) (some β))
    (hproj : BC.Access Γ τ_l P (.deref β) τ_a Pi)
    (hss : BC.SharedSubtype Γ τ_a τ_c)
    (hal_c : BC.Value.AllLive Γ τ_c) :
    RvSim Γ Ω (.shrBorrow (p ++ P))
      (.shrBorrow (some β) τ_c) Ω.toBC := by
  obtain ⟨hcore, hacyc⟩ := hinv
  obtain ⟨hwfHeld, hanon⟩ := hcore
  have hwf : Env.WellFormedAndLive Γ Ω := by
    simpa [Env.consAnonList] using hwfHeld
  obtain ⟨v, π₀, ρ₀, hpl₀, hrel₀, hread₀, hal₀⟩ :=
    access_shared hwf hacc
  have halAccess := access_toBC_allLive hwf hacc
  obtain ⟨ℓ, α₀, v_l, π_l, ρ_l,
      hpl, hα₀α, hrel_l, hloan⟩ :=
    hpl₀.normalize_sharedLoan hwf hrel₀ hal₀ halAccess
  have hαlive : BC.LftLive Γ α := by
    have h := halAccess.1
    change BC.LftLive Γ α at h
    exact h
  obtain ⟨α_l, hα₀⟩ : ∃ α_l, α₀ = some α_l := by
    cases α₀ with
    | none =>
        exact (hwf.lftWf.not_le_none hαlive hα₀α).elim
    | some α_l =>
        exact ⟨α_l, rfl⟩
  subst α₀
  have hread_l :
      EnvRead Ω (ρ_l ++ [BC.PathElem.loan]) v_l :=
    hloan.append
      (Read.shrLoan rfl rfl (Read.base rfl rfl))
  obtain ⟨v_out, π', hpe, hrel_out, hal_out⟩ :=
    placeEval_shared_subtype hwf hproj
      (.deref β rfl rfl) v_l hrel_l
      P rfl τ_l rfl
      (ρ_l ++ [BC.PathElem.loan])
      (ρ_l ++ [BC.PathElem.loan])
      (hwf.allLive_read hread_l) halAccess.2 hread_l
  have hrel_c :=
    SharedSubtypeVT.trans
      (hwf.wellFormed_of_envRead
        (hpe.envRead_output hread_l).choose_spec)
      hrel_out hss
  have hα₀β : BC.LftGe Γ α_l β :=
    BC.LftLe.trans hαβ hα₀α
  obtain ⟨π_eval, hpe_eval⟩ :=
    hpe.rebase (π_l ++ [BC.PathElem.loan])
  let target :=
    Value.shrBorrow ℓ P β τ_c (some β) τ_c
  have hwfTarget : target.WellFormed Γ :=
    ⟨BC.LftLe.refl rfl, BC.SharedSubtype.refl rfl⟩
  have halTarget : target.AllValidLifetimes Γ :=
    ⟨hβ, hal_c, by simpa [BC.LftLiveOpt] using hβ,
      hal_c⟩
  have hwfResult :
      Env.WellFormedAndLive Γ
        (Env.consAnon target Ω) :=
    wf_consAnon_shrBorrow_existing_current
      hwf hwfTarget halTarget
      ⟨ρ_l, π', some α_l, v_l, v_out, hloan,
        hα₀β, hpe, hrel_c⟩
  have hacycΩ : Ω.BorrowAcyclic := by
    simpa [Env.consAnonList] using hacyc
  have hacycResult :
      (Env.consAnon target Ω).BorrowAcyclic :=
    hacycΩ.consAnon_noMutBorrow
      Value.NoMutBorrow.shrBorrow_current
  refine ⟨Ω, target,
    EvalRv.shrBorrowLoan rfl hpl hβ hα₀β hpe_eval
      hrel_c hal_c rfl,
    ⟨⟨by
      simpa [target, Env.consAnonList] using hwfResult,
      hanon⟩,
      by simpa [Env.consAnonList] using hacycResult⟩,
    rfl, ToBC.shrBorrow rfl rfl⟩

theorem operand_sim {Γ : LftCtx} {Ω : Env} {op : BC.Operand}
    {τ : BC.Value} {Ω_r' : BC.Env}
    (hbc : BC.EvalOp Γ Ω.toBC op τ Ω_r')
    (hinv : Env.SimInvariant Γ [] Ω) :
    OpSim Γ Ω op τ Ω_r' := by
  simpa [OpSimHeld, OpSim, Env.consAnonList] using
    (operand_sim_held hbc hinv rfl)

theorem rvalue_sim {Γ : LftCtx} {Ω : Env} {rv : BC.Rvalue}
    {τ : BC.Value} {Ω_r' : BC.Env}
    (hbc : BC.EvalRv Γ Ω.toBC rv τ Ω_r')
    (hinv : Env.SimInvariant Γ [] Ω) :
    RvSim Γ Ω rv τ Ω_r' := by
  cases hbc with
  | op hrv hop =>
      subst hrv
      obtain ⟨Ω', v, heval, hinv', hΩ', hto⟩ :=
        operand_sim hop hinv
      exact ⟨Ω', v, EvalRv.op rfl heval,
        hinv', hΩ', hto⟩
  | mutBorrow hrv hacc hcompat hwfτ hβ hαβ hwr hτ =>
      subst hrv
      subst hτ
      exact rvMutBorrow_sim_full_current hinv hacc
        hcompat hwfτ hβ hαβ hwr
  | shrBorrowFresh hrv hacc hβ hαβ hsub hss
      hal_l hal_c hwr hτ =>
      subst hrv
      subst hτ
      exact rvShrBorrowFresh_sim_full_current hinv hacc
        hβ hαβ hsub hss hal_l hal_c hwr
  | shrBorrowBorrow hrv hacc hβ hαβ hproj hss
      hal_c hτ hΩ =>
      subst hrv
      subst hτ
      subst hΩ
      exact rvShrBorrowBorrow_sim_full_current hinv
        hacc hβ hαβ hproj hss hal_c
  | shrBorrowLoan hrv hacc hβ hαβ hproj hss
      hal_c hτ hΩ =>
      subst hrv
      subst hτ
      subst hΩ
      exact rvShrBorrowLoan_sim_full_current hinv
        hacc hβ hαβ hproj hss hal_c
  | boolNeg hrv hop hτ =>
      subst hrv
      subst hτ
      obtain ⟨Ω', v, heval, hinv', hΩ', hto⟩ :=
        operand_sim hop hinv
      obtain ⟨lv, hv, hty⟩ := toBC_lit_inv hto
      subst hv
      obtain ⟨b, rfl⟩ : ∃ b, lv = .bool b := by
        cases lv with
        | bool b => exact ⟨b, rfl⟩
        | u32 _ =>
            simp [BC.Literal.Val.toType,
              BC.Literal.Val.ty] at hty
        | i32 _ =>
            simp [BC.Literal.Val.toType,
              BC.Literal.Val.ty] at hty
      have hinvTail :=
        simInvariant_tail_lit_full_current hinv'
      obtain ⟨hcoreTail, hacycTail⟩ := hinvTail
      obtain ⟨hwfTail, hanon⟩ := hcoreTail
      have hwfΩ' : Env.WellFormedAndLive Γ Ω' := by
        simpa [Env.consAnonList] using hwfTail
      have hacycΩ' : Ω'.BorrowAcyclic := by
        simpa [Env.consAnonList] using hacycTail
      have hacycResult :
          (Env.consAnon (.lit (.bool (!b))) Ω').BorrowAcyclic :=
        hacycΩ'.consAnon_noMutBorrow
          Value.NoMutBorrow.lit_current
      refine ⟨Ω', .lit (.bool (!b)),
        EvalRv.boolNeg rfl heval rfl, ?_, hΩ',
        ToBC.lit rfl rfl⟩
      exact ⟨⟨by
        simpa [Env.consAnonList] using
          wf_consAnon_loanFree hwfΩ' rfl
            (by trivial) (by trivial),
        hanon⟩,
        by simpa [Env.consAnonList] using hacycResult⟩
  | u32Add hrv hop₁ hop₂ hτ =>
      subst hrv
      subst hτ
      obtain ⟨Ω₁, v₁, heval₁, hinv₁, hΩ₁, hto₁⟩ :=
        operand_sim hop₁ hinv
      obtain ⟨lv₁, hv₁, hty₁⟩ := toBC_lit_inv hto₁
      subst hv₁
      obtain ⟨n, rfl⟩ : ∃ n, lv₁ = .u32 n := by
        cases lv₁ with
        | u32 n => exact ⟨n, rfl⟩
        | bool _ =>
            simp [BC.Literal.Val.toType,
              BC.Literal.Val.ty] at hty₁
        | i32 _ =>
            simp [BC.Literal.Val.toType,
              BC.Literal.Val.ty] at hty₁
      have hinv₁' :=
        simInvariant_tail_lit_full_current hinv₁
      rw [← hΩ₁] at hop₂
      obtain ⟨Ω₂, v₂, heval₂, hinv₂, hΩ₂, hto₂⟩ :=
        operand_sim hop₂ hinv₁'
      obtain ⟨lv₂, hv₂, hty₂⟩ := toBC_lit_inv hto₂
      subst hv₂
      obtain ⟨m, rfl⟩ : ∃ m, lv₂ = .u32 m := by
        cases lv₂ with
        | u32 m => exact ⟨m, rfl⟩
        | bool _ =>
            simp [BC.Literal.Val.toType,
              BC.Literal.Val.ty] at hty₂
        | i32 _ =>
            simp [BC.Literal.Val.toType,
              BC.Literal.Val.ty] at hty₂
      have hinv₂' :=
        simInvariant_tail_lit_full_current hinv₂
      obtain ⟨hcore₂, hacyc₂⟩ := hinv₂'
      obtain ⟨hwf₂, hanon₂⟩ := hcore₂
      have hwfΩ₂ : Env.WellFormedAndLive Γ Ω₂ := by
        simpa [Env.consAnonList] using hwf₂
      have hacycΩ₂ : Ω₂.BorrowAcyclic := by
        simpa [Env.consAnonList] using hacyc₂
      have hacycResult :
          (Env.consAnon (.lit (.u32 (n + m))) Ω₂).BorrowAcyclic :=
        hacycΩ₂.consAnon_noMutBorrow
          Value.NoMutBorrow.lit_current
      refine ⟨Ω₂, .lit (.u32 (n + m)),
        EvalRv.u32Add rfl heval₁ heval₂ rfl,
        ?_, hΩ₂, ToBC.lit rfl rfl⟩
      exact ⟨⟨by
        simpa [Env.consAnonList] using
          wf_consAnon_loanFree hwfΩ₂ rfl
            (by trivial) (by trivial),
        hanon₂⟩,
        by simpa [Env.consAnonList] using hacycResult⟩
  | new hrv hop hτ =>
      subst hrv
      subst hτ
      obtain ⟨Ω', v, heval, hinv', hΩ', hto⟩ :=
        operand_sim hop hinv
      obtain ⟨hcore', hacyc'⟩ := hinv'
      obtain ⟨hwf', hanon'⟩ := hcore'
      refine ⟨Ω', .box v, EvalRv.new rfl heval rfl,
        ?_, hΩ', ToBC.box rfl hto rfl⟩
      exact ⟨⟨by
        simpa [Env.consAnonList] using
          wf_consAnon_box hwf',
        hanon'⟩,
        by
          simpa [Env.consAnonList] using
            hacyc'.box_of_held_current⟩

def MutRankCurrent (Ω : Env) (ℓ : LoanId) (n : Nat) : Prop :=
  ∃ (π : BC.Path) (α₀ : Lifetime)
    (α : Option Lifetime) (τ_p : BC.Value) (v : Value),
    EnvRead Ω π (.mutBorrow ℓ α₀ α τ_p v) ∧
      n = sizeOf v.toBC.shape

theorem MutRankCurrent.unique {Γ : LftCtx} {Ω : Env}
    {ℓ : LoanId} {n n' : Nat}
    (hwf : Env.WellFormedAndLive Γ Ω)
    (h : MutRankCurrent Ω ℓ n)
    (h' : MutRankCurrent Ω ℓ n') :
    n = n' := by
  obtain ⟨π, α₀, α, τ_p, v, hread, rfl⟩ := h
  obtain ⟨π', α'₀, α', τ'_p, v', hread', rfl⟩ := h'
  have hπ := hwf.mbUnique hread hread'
  subst π'
  have hv := EnvRead.det hread hread'
  injection hv
  subst_vars
  rfl

theorem EnvRead.mutRankCurrent {Ω : Env}
    {π : BC.Path} {ℓ : LoanId}
    {α₀ : Lifetime} {α : Option Lifetime}
    {τ_p : BC.Value} {v : Value}
    (hread : EnvRead Ω π
      (.mutBorrow ℓ α₀ α τ_p v)) :
    MutRankCurrent Ω ℓ (sizeOf v.toBC.shape) :=
  ⟨π, α₀, α, τ_p, v, hread, rfl⟩

theorem DirectBorrowDep.rank_le_current
    {Γ : LftCtx} {Ω : Env}
    (hwf : Env.WellFormedAndLive Γ Ω)
    {ℓ ℓ' : LoanId}
    (hdep : DirectBorrowDep Ω ℓ ℓ')
    {n n' : Nat}
    (hrank : MutRankCurrent Ω ℓ n)
    (hrank' : MutRankCurrent Ω ℓ' n') :
    n' ≤ n := by
  cases hdep with
  | @mutBorrow π Q l l' α₀ β₀ α β
      τ_p τ'_p v v' hs ht houter hinner =>
      subst_vars
      obtain ⟨π₀, γ₀, γ, σ_p, sourceCurrent,
          houter₀, hn⟩ := hrank
      obtain ⟨π₁, δ₀, δ, ρ_p, targetCurrent,
          htarget, hn'⟩ := hrank'
      have hπ₀ := hwf.mbUnique houter houter₀
      subst π₀
      have houtEq := EnvRead.det houter houter₀
      injection houtEq
      subst_vars
      have htargetAt :=
        houter.append
          (Read.derefMutBorrow rfl rfl hinner)
      have hπ₁ := hwf.mbUnique htargetAt htarget
      subst π₁
      have htargetEq := EnvRead.det htargetAt htarget
      injection htargetEq
      subst_vars
      have hwfOuter := hwf.wellFormed_of_envRead houter
      have hle :=
        hinner.toBC_shape_size_le hwfOuter.2.2
      simp [Value.toBC, BC.Value.shape] at hle ⊢
      omega
  | @mutLoan π Q l l' α₀ α
      α'₀ α' τ_p τ'_f τs' v
      hs ht houter hinner =>
      subst_vars
      obtain ⟨π₀, γ₀, γ, σ_p, sourceCurrent,
          houter₀, hn⟩ := hrank
      obtain ⟨π₁, δ₀, δ, ρ_p, targetCurrent,
          htarget, hn'⟩ := hrank'
      have hπ₀ := hwf.mbUnique houter houter₀
      subst π₀
      have houtEq := EnvRead.det houter houter₀
      injection houtEq
      subst_vars
      have hloan :=
        houter.append
          (Read.derefMutBorrow rfl rfl hinner)
      obtain ⟨π_b, β₀, β, τ'_p, v'_c,
          hborrow, hdisjoint, hrelated⟩ :=
        hwf.mlToMb hloan
      have hπ₁ := hwf.mbUnique hborrow htarget
      subst π₁
      have htargetEq := EnvRead.det hborrow htarget
      injection htargetEq
      subst_vars
      have hwfOuter := hwf.wellFormed_of_envRead houter
      have hle :=
        hinner.toBC_shape_size_le hwfOuter.2.2
      have hwfTarget := hwf.wellFormed_of_envRead hborrow
      have htargetShape :=
        CompatType.toBC_shape hwfTarget.2.1
      have hpromiseFutureShape :=
        hrelated.2.toCompat.toShape
      have hwfLoan := hwf.wellFormed_of_envRead hloan
      have hlatestShape :=
        subtypeSequence.latestFuture_shape hwfLoan.2
      rw [htargetShape, hpromiseFutureShape,
        ← hlatestShape]
      exact hle

theorem DirectBorrowDep.source_rank_exists_current
    {Ω : Env} {ℓ ℓ' : LoanId}
    (hdep : DirectBorrowDep Ω ℓ ℓ') :
    ∃ n, MutRankCurrent Ω ℓ n := by
  cases hdep with
  | mutLoan _ _ houter _
  | mutBorrow _ _ houter _ =>
      subst_vars
      exact ⟨_, houter.mutRankCurrent⟩

theorem DirectBorrowDep.target_rank_exists_current
    {Γ : LftCtx} {Ω : Env}
    (hwf : Env.WellFormedAndLive Γ Ω)
    {ℓ ℓ' : LoanId}
    (hdep : DirectBorrowDep Ω ℓ ℓ') :
    ∃ n, MutRankCurrent Ω ℓ' n := by
  cases hdep with
  | mutBorrow _ _ houter hinner =>
      subst_vars
      exact ⟨_, (houter.append
        (Read.derefMutBorrow rfl rfl hinner)).mutRankCurrent⟩
  | mutLoan _ _ houter hinner =>
      subst_vars
      have hloan :=
        houter.append
          (Read.derefMutBorrow rfl rfl hinner)
      obtain ⟨π_b, α₀, α, τ_p, current,
          hborrow, hdisjoint, hrelated⟩ :=
        hwf.mlToMb hloan
      exact ⟨_, hborrow.mutRankCurrent⟩

theorem BorrowDep.source_rank_exists_current
    {Ω : Env} {ℓ ℓ' : LoanId}
    (hdep : BorrowDep Ω ℓ ℓ') :
    ∃ n, MutRankCurrent Ω ℓ n := by
  induction hdep with
  | single hedge =>
      exact hedge.source_rank_exists_current
  | tail _ _ ih =>
      exact ih

theorem BorrowDep.target_rank_exists_current
    {Γ : LftCtx} {Ω : Env}
    (hwf : Env.WellFormedAndLive Γ Ω)
    {ℓ ℓ' : LoanId}
    (hdep : BorrowDep Ω ℓ ℓ') :
    ∃ n, MutRankCurrent Ω ℓ' n := by
  induction hdep with
  | single hedge =>
      exact hedge.target_rank_exists_current hwf
  | tail _ hedge _ =>
      exact hedge.target_rank_exists_current hwf

theorem BorrowDep.rank_le_current
    {Γ : LftCtx} {Ω : Env}
    (hwf : Env.WellFormedAndLive Γ Ω)
    {ℓ ℓ' : LoanId}
    (hdep : BorrowDep Ω ℓ ℓ')
    {n n' : Nat}
    (hrank : MutRankCurrent Ω ℓ n)
    (hrank' : MutRankCurrent Ω ℓ' n') :
    n' ≤ n := by
  induction hdep generalizing n n' with
  | single hedge =>
      exact hedge.rank_le_current hwf hrank hrank'
  | tail hprefix hedge ih =>
      obtain ⟨m, hrankm⟩ :=
        hedge.source_rank_exists_current
      exact Nat.le_trans
        (hedge.rank_le_current hwf hrankm hrank')
        (ih hrank hrankm)

theorem Env.BorrowAcyclic.of_ranked_edges_current
    {Γ : LftCtx} {Ω Ω' : Env}
    (hacyc : Ω.BorrowAcyclic)
    (hwf : Env.WellFormedAndLive Γ Ω)
    (hranks : ∀ {ℓ ℓ' : LoanId},
      DirectBorrowDep Ω' ℓ ℓ' →
      (∃ n, MutRankCurrent Ω ℓ n) ∧
        ∃ n', MutRankCurrent Ω ℓ' n')
    (hedges : ∀ {ℓ ℓ' : LoanId}
      (_h : DirectBorrowDep Ω' ℓ ℓ')
      {n n' : Nat},
      MutRankCurrent Ω ℓ n →
      MutRankCurrent Ω ℓ' n' →
      BorrowDep Ω ℓ ℓ' ∨ n' < n) :
    Ω'.BorrowAcyclic := by
  have hsummary : ∀ {ℓ ℓ' : LoanId}
      (h : BorrowDep Ω' ℓ ℓ')
      {n n' : Nat},
      MutRankCurrent Ω ℓ n →
      MutRankCurrent Ω ℓ' n' →
      BorrowDep Ω ℓ ℓ' ∨ n' < n := by
    intro ℓ ℓ' h n n' hrank hrank'
    induction h generalizing n n' with
    | single hedge =>
        exact hedges hedge hrank hrank'
    | tail hprefix hedge ih =>
        obtain ⟨⟨m, hrankm⟩, _⟩ := hranks hedge
        rcases ih hrank hrankm with hsource | hlt
        · rcases hedges hedge hrankm hrank' with
            hsource' | hlt'
          · exact Or.inl (hsource.trans hsource')
          · have hle :=
              hsource.rank_le_current hwf hrank hrankm
            exact Or.inr (by omega)
        · rcases hedges hedge hrankm hrank' with
            hsource' | hlt'
          · have hle :=
              hsource'.rank_le_current hwf
                hrankm hrank'
            exact Or.inr (by omega)
          · exact Or.inr (by omega)
  intro ℓ hmem hcycle
  have hstart : ∀ {a b : LoanId},
      BorrowDep Ω' a b →
      ∃ n, MutRankCurrent Ω a n := by
    intro a b h
    induction h with
    | single hedge => exact (hranks hedge).1
    | tail _ _ ih => exact ih
  have hend : ∀ {a b : LoanId},
      BorrowDep Ω' a b →
      ∃ n, MutRankCurrent Ω b n := by
    intro a b h
    induction h with
    | single hedge => exact (hranks hedge).2
    | tail _ hedge _ => exact (hranks hedge).2
  have hfirst := hstart hcycle
  have hlast := hend hcycle
  obtain ⟨n, hrank⟩ := hfirst
  obtain ⟨n', hrank'⟩ := hlast
  have hnn : n = n' := hrank.unique hwf hrank'
  subst n'
  rcases hsummary hcycle hrank hrank with hsource | hlt
  · exact hacyc ℓ hsource.source_mem_acyclic hsource
  · omega

theorem Relocated.nested_cases_current
    {i : Nat} {Pi S : BC.PathElems}
    {π ρ ρ' : BC.Path}
    (houter : Relocated i Pi π ρ)
    (hinner : Relocated i Pi (π ++ S) ρ') :
    ρ' = ρ ++ S ∨
      (π.pos = i ∧ ∃ Q,
        π.projs ++ S = Pi ++ Q ∧
        ρ = ⟨π.pos + 1, π.projs⟩ ∧
        ρ' = ⟨0, Q⟩) ∨
      (π.pos = i ∧ ∃ Q,
        π.projs = Pi ++ Q ∧
        ρ = ⟨0, Q⟩ ∧
        ρ' = ⟨π.pos + 1, π.projs ++ S⟩) := by
  rcases houter with hshift |
      ⟨hpos, Q, hprojs, hhead⟩
  · rcases hinner with hshift' |
        ⟨hpos', Q, hprojs', hhead'⟩
    · left
      rw [hshift, hshift']
      rfl
    · exact Or.inr (Or.inl
        ⟨hpos', Q, hprojs', hshift, hhead'⟩)
  · rcases hinner with hshift |
        ⟨hpos', Q', hprojs', hhead'⟩
    · exact Or.inr (Or.inr
        ⟨hpos, Q, hprojs, hhead, hshift⟩)
    · left
      subst ρ
      subst ρ'
      have htail : Q' = Q ++ S := by
        change π.projs ++ S = Pi ++ Q' at hprojs'
        rw [hprojs, List.append_assoc] at hprojs'
        exact List.append_cancel_left hprojs'.symm
      subst Q'
      rfl

theorem restore_outer_shape_ge_current
    {Ω : Env} {v w w' v_c v'_c : Value}
    {i : Nat} {Pi P S : BC.PathElems}
    {τ_h τ_p : BC.Value} {ℓ : LoanId}
    {α₀ : Lifetime} {α : Option Lifetime}
    (hlook : Ω.lookup i = some w)
    (hread_v : MutRead w Pi v)
    (hwrite : Write w Pi (.bot none τ_h) w')
    (hnoBot : BC.PathElem.bot ∉ Pi)
    (houter : EnvRead Ω ⟨i, P⟩
      (.mutBorrow ℓ α₀ α τ_p v_c))
    (houter' : EnvRead
      (Env.consAnon v (Ω.update i w')) ⟨i + 1, P⟩
      (.mutBorrow ℓ α₀ α τ_p v'_c))
    (hunder : Pi <+: P ++ S) :
    sizeOf v.toBC.shape ≤ sizeOf v_c.toBC.shape := by
  have houterPrefix : P <+: Pi := by
    have hP : P <+: P ++ S := ⟨S, rfl⟩
    rcases List.prefix_or_prefix_of_prefix hP hunder with
      hPPi | hPiP
    · exact hPPi
    · obtain ⟨Q, hP⟩ := hPiP
      rw [← hP] at houter'
      have hbot := Eread_underPi_bot hlook hwrite houter'
      simp at hbot
  obtain ⟨T, hPi⟩ := houterPrefix
  have hT : T ≠ [] := by
    rintro rfl
    simp only [List.append_nil] at hPi
    rw [hPi] at houter'
    have hbot := Eread_underPi_bot (Q := [])
      hlook hwrite (by simpa using houter')
    simp at hbot
  cases houter with
  | base hlook' hreadOuter =>
      rw [hlook] at hlook'
      injection hlook' with hw
      subst hw
      rw [← hPi] at hread_v
      obtain ⟨mid, hprefix, htail⟩ := hread_v.split
      have hmid := Read.det hprefix.toRead hreadOuter
      subst mid
      cases htail with
      | derefMutBorrow he hpath hcur =>
          injection he
          subst_vars
          exact hcur.toBC_shape_size_le_noBot (by
            intro hm
            apply hnoBot
            exact List.mem_append_right _
              (List.mem_cons_of_mem _ hm))
      | base hpath _ =>
          exact absurd hpath hT
      | _ => simp_all

theorem Value.AssignmentSafe.mutBorrow_shape_lt_current
    {Γ : LftCtx} {v : Value}
    {P : BC.PathElems} {ℓ : LoanId}
    {α₀ : Lifetime} {α : Option Lifetime}
    {τ_p : BC.Value} {v_c : Value}
    (_hsafe : v.AssignmentSafe)
    (hread : Read v P
      (.mutBorrow ℓ α₀ α τ_p v_c))
    (hwf : v.WellFormed Γ) :
    sizeOf v_c.toBC.shape < sizeOf v.toBC.shape := by
  have hle := hread.toBC_shape_size_le hwf
  simp [Value.toBC, BC.Value.shape] at hle
  omega

theorem Env.BorrowAcyclic.move_restore_current
    {Γ : LftCtx} {Ω Ω' : Env}
    {v w : Value} {i : Nat} {Pi : BC.PathElems}
    {τ_h : BC.Value}
    (hacyc : (Env.consAnon v Ω').BorrowAcyclic)
    (hwfMoved :
      Env.WellFormedAndLive Γ (Env.consAnon v Ω'))
    (hwfSource : Env.WellFormedAndLive Γ Ω)
    (hlook : Ω.lookup i = some w)
    (hread_v : MutRead w Pi v)
    (hsafe : v.AssignmentSafe)
    (hwr : EnvWrite Ω ⟨i, Pi⟩
      (.bot none τ_h) Ω')
    (hnoBot : BC.PathElem.bot ∉ Pi) :
    Ω.BorrowAcyclic := by
  obtain ⟨w', hwrite, rfl⟩ :
      ∃ w', Write w Pi (.bot none τ_h) w' ∧
        Ω' = Ω.update i w' := by
    cases hwr with
    | base hlook' hwrite hΩ' =>
        obtain rfl : w = _ :=
          Option.some.inj (hlook.symm.trans hlook')
        exact ⟨_, hwrite, hΩ'⟩
  have hwr' :
      EnvWrite Ω ⟨i, Pi⟩ (.bot none τ_h)
        (Ω.update i w') :=
    EnvWrite.base hlook hwrite rfl
  have hwf_v : v.WellFormed Γ :=
    hwfMoved.bindingsWf
      (⟨.anon, .bot (.lit .bool)⟩, v)
      (by simp [Env.consAnon])
  apply hacyc.of_ranked_edges_current hwfMoved
  · intro ℓ ℓ' hdep
    cases hdep with
    | @mutBorrow π Q k k' α₀ β₀ α β
        τ_p τ'_p v_c v'_c hs ht houter hinner =>
        subst_vars
        obtain ⟨ρ, v_m, hrel, houter_m⟩ :=
          reloc_out_mutBorrow hlook hread_v hwr' houter
        have hcombined :
            EnvRead Ω (π ++ (.deref :: Q))
              (.mutBorrow k' β₀ β τ'_p v'_c) :=
          houter.append
            (Read.derefMutBorrow rfl rfl hinner)
        obtain ⟨ρ', v'_m, hrel', hinner_m⟩ :=
          reloc_out_mutBorrow hlook hread_v hwr'
            hcombined
        exact ⟨⟨_, houter_m.mutRankCurrent⟩,
          ⟨_, hinner_m.mutRankCurrent⟩⟩
    | @mutLoan π Q k k' α₀ α
        α'₀ α' τ_p τ'_f τs' v_c
        hs ht houter hinner =>
        subst_vars
        obtain ⟨ρ, v_m, hrel, houter_m⟩ :=
          reloc_out_mutBorrow hlook hread_v hwr' houter
        have hcombined :
            EnvRead Ω (π ++ (.deref :: Q))
              (.mutLoan k' α'₀ α' τ'_f τs') :=
          houter.append
            (Read.derefMutBorrow rfl rfl hinner)
        obtain ⟨ρ', hrel', hloan_m⟩ :=
          reloc_out_simple hlook hread_v hwr'
            ⟨by simp, by simp, by simp, by simp⟩
            hcombined
        obtain ⟨π_b, β₀, β, τ'_p, v'_c,
            hborrow_m, hdisjoint, hrelated⟩ :=
          hwfMoved.mlToMb hloan_m
        exact ⟨⟨_, houter_m.mutRankCurrent⟩,
          ⟨_, hborrow_m.mutRankCurrent⟩⟩
  · intro ℓ ℓ' hdep n n' hrank hrank'
    cases hdep with
    | @mutBorrow π Q k k' α₀ β₀ α β
        τ_p τ'_p v_c v'_c hs ht houter hinner =>
        subst_vars
        obtain ⟨ρ, v_m, hrel, houter_m⟩ :=
          reloc_out_mutBorrow hlook hread_v hwr' houter
        have hn : n = sizeOf v_m.toBC.shape :=
          hrank.unique hwfMoved houter_m.mutRankCurrent
        have hcombined :
            EnvRead Ω (π ++ (.deref :: Q))
              (.mutBorrow k' β₀ β τ'_p v'_c) :=
          houter.append
            (Read.derefMutBorrow rfl rfl hinner)
        obtain ⟨ρ', v'_m, hrel', hinner_m⟩ :=
          reloc_out_mutBorrow hlook hread_v hwr'
            hcombined
        have hn' : n' = sizeOf v'_m.toBC.shape :=
          hrank'.unique hwfMoved
            hinner_m.mutRankCurrent
        rcases hrel.nested_cases_current hrel' with
          hold | hnew | hbad
        · left
          rw [hold] at hinner_m
          obtain ⟨mid, hprefix, hrest⟩ :=
            hinner_m.split
          have hmid := EnvRead.det hprefix houter_m
          subst mid
          cases hrest with
          | derefMutBorrow he _ hinside =>
              cases he
              exact BorrowDep.mutBorrow houter_m hinside
          | _ => simp_all
        · right
          rcases hnew with
            ⟨hpos, R, hunder, hshift, hhead⟩
          obtain ⟨p, P⟩ := π
          simp only at hpos hunder hshift hhead
          subst p
          rw [hshift] at houter_m
          rw [hhead] at hinner_m
          have hreadInner :
              Read v R
                (.mutBorrow k' β₀ β τ'_p v'_m) := by
            rw [consAnon_envRead_zero] at hinner_m
            exact hinner_m
          have hlt :=
            hsafe.mutBorrow_shape_lt_current
              hreadInner hwf_v
          have hle :=
            restore_outer_shape_ge_current hlook
              hread_v hwrite hnoBot houter houter_m
              ⟨R, hunder.symm⟩
          have hwfOuterSource :=
            hwfSource.wellFormed_of_envRead houter
          have hwfOuterMoved :=
            hwfMoved.wellFormed_of_envRead houter_m
          have houterShape :
              v_m.toBC.shape = v_c.toBC.shape :=
            (CompatType.toBC_shape
              hwfOuterMoved.2.1).trans
              (CompatType.toBC_shape
                hwfOuterSource.2.1).symm
          rw [hn, hn', houterShape]
          omega
        · rcases hbad with
            ⟨hpos, R, hprojs, hhead, hshift⟩
          obtain ⟨p, P⟩ := π
          simp only at hpos hprojs hhead hshift
          subst p
          rw [hshift] at hinner_m
          have hbot := Eread_underPi_bot hlook hwrite (by
            simpa [hprojs, List.append_assoc] using hinner_m)
          simp at hbot
    | @mutLoan π Q k k' α₀ α
        α'₀ α' τ_p τ'_f τs' v_c
        hs ht houter hinner =>
        subst_vars
        obtain ⟨ρ, v_m, hrel, houter_m⟩ :=
          reloc_out_mutBorrow hlook hread_v hwr' houter
        have hn : n = sizeOf v_m.toBC.shape :=
          hrank.unique hwfMoved houter_m.mutRankCurrent
        have hcombined :
            EnvRead Ω (π ++ (.deref :: Q))
              (.mutLoan k' α'₀ α' τ'_f τs') :=
          houter.append
            (Read.derefMutBorrow rfl rfl hinner)
        obtain ⟨ρ', hrel', hloan_m⟩ :=
          reloc_out_simple hlook hread_v hwr'
            ⟨by simp, by simp, by simp, by simp⟩
            hcombined
        obtain ⟨π_b, β₀, β, τ'_p, v'_c,
            hborrow_m, hdisjoint, hrelated⟩ :=
          hwfMoved.mlToMb hloan_m
        have hn' : n' = sizeOf v'_c.toBC.shape :=
          hrank'.unique hwfMoved
            hborrow_m.mutRankCurrent
        rcases hrel.nested_cases_current hrel' with
          hold | hnew | hbad
        · left
          rw [hold] at hloan_m
          obtain ⟨mid, hprefix, hrest⟩ :=
            hloan_m.split
          have hmid := EnvRead.det hprefix houter_m
          subst mid
          cases hrest with
          | derefMutBorrow he _ hinside =>
              cases he
              exact BorrowDep.mutLoan houter_m hinside
          | _ => simp_all
        · right
          rcases hnew with
            ⟨hpos, R, hunder, hshift, hhead⟩
          obtain ⟨p, P⟩ := π
          simp only at hpos hunder hshift hhead
          subst p
          rw [hshift] at houter_m
          rw [hhead] at hloan_m
          have hreadInner :
              Read v R
                (.mutLoan k' α'₀ α' τ'_f τs') := by
            rw [consAnon_envRead_zero] at hloan_m
            exact hloan_m
          have hlt :=
            hsafe.mutLoan_shape_lt hreadInner hwf_v
          have hle :=
            restore_outer_shape_ge_current hlook
              hread_v hwrite hnoBot houter houter_m
              ⟨R, hunder.symm⟩
          have hwfOuterSource :=
            hwfSource.wellFormed_of_envRead houter
          have hwfOuterMoved :=
            hwfMoved.wellFormed_of_envRead houter_m
          have houterShape :
              v_m.toBC.shape = v_c.toBC.shape :=
            (CompatType.toBC_shape
              hwfOuterMoved.2.1).trans
              (CompatType.toBC_shape
                hwfOuterSource.2.1).symm
          have hwfBorrow :=
            hwfMoved.wellFormed_of_envRead hborrow_m
          have htargetShape :=
            CompatType.toBC_shape hwfBorrow.2.1
          have hpromiseFutureShape :=
            hrelated.2.toCompat.toShape
          have hwfLoan :=
            hwfMoved.wellFormed_of_envRead hloan_m
          have hlatestShape :=
            subtypeSequence.latestFuture_shape hwfLoan.2
          rw [hn, hn', houterShape, htargetShape,
            hpromiseFutureShape, ← hlatestShape]
          omega
        · rcases hbad with
            ⟨hpos, R, hprojs, hhead, hshift⟩
          obtain ⟨p, P⟩ := π
          simp only at hpos hprojs hhead hshift
          subst p
          rw [hshift] at hloan_m
          have hbot := Eread_underPi_bot hlook hwrite (by
            simpa [hprojs, List.append_assoc] using hloan_m)
          simp at hbot

theorem Env.BorrowAcyclic.swap_heads_current
    {Ω : Env} {v₀ v₁ : Value}
    (hacyc :
      (Env.consAnon v₀ (Env.consAnon v₁ Ω)).BorrowAcyclic) :
    (Env.consAnon v₁ (Env.consAnon v₀ Ω)).BorrowAcyclic := by
  apply hacyc.of_mutBorrow_read_origin_current
  intro π ℓ α₀ α τ_p current hread
  obtain ⟨π₀, hcorr, hread₀⟩ :=
    envRead_swap_heads (a := v₁) (b := v₀) hread
  exact ⟨π₀, hread₀⟩

theorem Env.BorrowAcyclic.pushAnon_of_consAnon_current
    {Ω : Env} {v : Value} {τ : BC.Value}
    (hacyc : (Env.consAnon v Ω).BorrowAcyclic) :
    (Ω.pushAnon τ v).BorrowAcyclic := by
  apply hacyc.of_mutBorrow_read_origin_current
  intro π ℓ α₀ α τ_p current hread
  exact ⟨π, hread.pushAnon_to_consAnon⟩

theorem assign_sim {Γ : LftCtx} {Ω : Env} {s : BC.Statement}
    {Ω_r' : BC.Env}
    (hinv : Env.SimInvariant Γ [] Ω)
    (hbc : BC.EvalStmt Γ Ω.toBC s Ω_r') :
    StmtSim Γ Ω s Ω_r' := by
  cases hbc with
  | @assign p rv τ_rv Ω_r₁ τ_dest π_dest Ω_r₂
      hs hrv hacc hassign hdrop hcompat hwr hΩ =>
      subst hs
      subst hΩ
      obtain ⟨Ω₁, v_rv, hrv_l, hinv₁, hΩ₁, hto_rv⟩ :=
        rvalue_sim hrv hinv
      rw [← hΩ₁] at hacc hwr
      obtain ⟨hcore₁, hacyc₁⟩ := hinv₁
      obtain ⟨hwf₁, hanon₁⟩ := hcore₁
      obtain ⟨i, Pi⟩ := π_dest
      obtain ⟨v_dest, i_l, hpl, hto_dest, hal_dest⟩ :=
        access_toBC_mut_held (held := [v_rv]) hwf₁ hacc
      cases hpl with
      | base hfind hlook_dest hpe =>
          obtain ⟨Pi₀, hπ, hread_dest⟩ :=
            place_mut_read hpe rfl
          simp only [BC.Path.mk.injEq, List.nil_append] at hπ
          obtain ⟨rfl, rfl⟩ := hπ
          have hlookHeld :
              (Env.consAnon v_rv Ω₁).lookup (i_l + 1) =
                some _ :=
            (consAnon_lookup_succ v_rv Ω₁ i_l).trans
              hlook_dest
          have hreadHeld :
              EnvRead (Env.consAnonList [v_rv] Ω₁)
                ⟨i_l + 1, Pi⟩ v_dest := by
            change EnvRead (Env.consAnon v_rv Ω₁)
              ⟨i_l + 1, Pi⟩ v_dest
            exact EnvRead.base hlookHeld hread_dest.toRead
          have hwf_dest : v_dest.WellFormed Γ :=
            hwf₁.wellFormed_of_envRead hreadHeld
          have hforget_dest :
              Forgettable Γ none false v_dest :=
            Forgettable.of_toBC hwf₁.lftWf hal_dest
              hwf_dest hto_dest hdrop
          have hassign_dest :
              v_dest.isAssignable = true := by
            rw [toBC_isAssignable hto_dest]
            exact hassign
          have hcompat_l : Compat v_rv v_dest :=
            ⟨τ_rv, τ_dest, hto_rv, hto_dest, hcompat⟩
          obtain ⟨Ω₂, hwl⟩ :=
            writeExists_of_place
              (.base hfind hlook_dest hpe) v_rv
          have hΩ₂ :=
            envWrite_toBC
              (.base hfind hlook_dest hpe)
              hacc hwl hwr hto_rv
          have hwf_v : v_rv.WellFormed Γ :=
            hwf₁.bindingsWf
              (⟨.anon, .bot (.lit .bool)⟩, v_rv)
              (by simp [Env.consAnonList, Env.consAnon])
          have hal_v : v_rv.AllLive Γ :=
            hwf₁.allLive
              (⟨.anon, .bot (.lit .bool)⟩, v_rv)
              (by simp [Env.consAnonList, Env.consAnon])
          have hmove_v : v_rv.isMoveable = true := by
            rw [toBC_isMoveable hto_rv]
            exact hrv.result_moveable
          have hsafe_rv : v_rv.AssignmentSafe :=
            Value.assignmentSafe_of_wellFormed
              hwf₁.lftWf hwf_v hal_v hmove_v
          obtain ⟨Ω_b, hbot⟩ :=
            writeExists_of_place
              (.base hfind hlook_dest hpe)
              (.bot none τ_dest)
          have hplHeld :=
            place_mut_lift (held := [v_rv])
              (.base hfind hlook_dest hpe)
          have hbotHeld :=
            hbot.consAnonList (held := [v_rv])
          have hwfMoved :
              Env.WellFormedAndLive Γ
                (Env.consAnon v_dest
                  (Env.consAnon v_rv Ω_b)) := by
            change WellFormedVal Γ v_dest
              (Env.consAnonList [v_rv] Ω_b)
            exact wf_move_relocate hwf₁ hplHeld
              hto_dest hbotHeld hacc.bot_not_mem
          have hacycMoved :
              (Env.consAnon v_dest
                (Env.consAnon v_rv Ω_b)).BorrowAcyclic := by
            change
              (Env.consAnon v_dest
                (Env.consAnonList [v_rv] Ω_b)).BorrowAcyclic
            exact hacyc₁.move_relocate hplHeld hbotHeld
          have hwfSwapped := hwfMoved.swap_heads
          have hacycSwapped :=
            hacycMoved.swap_heads_current
          cases hwl with
          | @base old_new out_new hlook_new
              hwrite_new hΩ₂ =>
              have hrootNew :=
                Option.some.inj
                  (hlook_dest.symm.trans hlook_new)
              subst hrootNew
              cases hbot with
              | @base old_bot out_bot hlook_bot
                  hwrite_bot hΩ_b =>
                  have hrootBot :=
                    Option.some.inj
                      (hlook_dest.symm.trans hlook_bot)
                  subst hrootBot
                  subst hΩ₂
                  subst hΩ_b
                  have hreadNew :
                      MutRead out_new Pi v_rv :=
                    hread_dest.write_new hwrite_new
                  have hlookNew :
                      (Env.consAnon v_dest
                        (Ω₁.update i_l out_new)).lookup
                          (i_l + 1) = some out_new :=
                    (consAnon_lookup_succ v_dest
                      (Ω₁.update i_l out_new) i_l).trans
                      (Env.lookup_update_self hlook_dest)
                  have hwriteRestore :
                      Write out_new Pi
                        (.bot none τ_dest) out_bot :=
                    hwrite_new.replace hwrite_bot
                  have hrestore :
                      EnvWrite
                        (Env.consAnon v_dest
                          (Ω₁.update i_l out_new))
                        ⟨i_l + 1, Pi⟩
                        (.bot none τ_dest)
                        (Env.consAnon v_dest
                          (Ω₁.update i_l out_bot)) := by
                    exact EnvWrite.base hlookNew
                      hwriteRestore
                      (calc
                        Env.consAnon v_dest
                            (Ω₁.update i_l out_bot) =
                          Env.consAnon v_dest
                            ((Ω₁.update i_l out_new).update
                              i_l out_bot) := by
                                rw [Env.update_override
                                  hlook_dest]
                        _ =
                          (Env.consAnon v_dest
                            (Ω₁.update i_l out_new)).update
                              (i_l + 1) out_bot :=
                          (update_consAnon v_dest
                            (Ω₁.update i_l out_new)
                            i_l out_bot).symm)
                  have hwfRestored :=
                    wf_move_restore hwfSwapped hlookNew
                      hreadNew hto_rv hsafe_rv
                      (BC.Compat.toShape hcompat).symm
                      hrestore hacc.bot_not_mem
                  have hacycRestored :=
                    hacycSwapped.move_restore_current
                      hwfSwapped hwfRestored hlookNew
                      hreadNew hsafe_rv hrestore
                      hacc.bot_not_mem
                  refine ⟨
                    (Ω₁.update i_l out_new).pushAnon
                      τ_dest v_dest,
                    EvalStmt.assign rfl hrv_l
                      (.base hfind hlook_dest hpe)
                      hassign_dest hto_dest hforget_dest
                      hdrop hcompat_l
                      (EnvWrite.base hlook_new hwrite_new rfl)
                      rfl,
                    ?_, by simpa using hΩ₂⟩
                  exact ⟨⟨
                    Env.WellFormedAndLive.pushAnon_of_consAnon
                      hwfRestored,
                    Env.AnonDroppable.pushAnon
                      (hanon₁.write_place
                        (.base hfind hlook_dest hpe)
                        (EnvWrite.base hlook_new
                          hwrite_new rfl))
                      hforget_dest⟩,
                    hacycRestored.pushAnon_of_consAnon_current⟩

end BorrowCheck.LLBCA

