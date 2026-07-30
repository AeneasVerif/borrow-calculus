import BorrowCheck.LLBCA.Proofs.Sim.Contracts
import BorrowCheck.LLBCA.Proofs.Sim.Access
import BorrowCheck.LLBCA.Proofs.Sim.Write
import BorrowCheck.LLBCA.Proofs.Sim.MoveReloc
import BorrowCheck.LLBCA.Proofs.Sim.Operand.TupleWf

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

theorem Env.VmlTyped.consAnon_lit {Γ : LftCtx} {Ω : Env} {lv : Literal}
    (h : Env.VmlTyped Γ Ω) : Env.VmlTyped Γ (Env.consAnon (.lit lv) Ω) := by
  intro π α_s α v τ_s τ_f hread
  obtain ⟨pos, projs⟩ := π
  cases pos with
  | zero =>
      rw [consAnon_envRead_zero] at hread
      obtain ⟨hp, hv⟩ := Read.lit_eq hread
      simp at hv
  | succ i =>
      rw [consAnon_envRead_succ] at hread
      have hmap : Ω.MutLoansInto (Env.consAnon (.lit lv) Ω) := by
        constructor
        · intro π_l ℓ α_s' α' τ_s' τ_f' hloan
          exact ⟨⟨π_l.pos + 1, π_l.projs⟩,
            (consAnon_envRead_succ (v := .lit lv)).2 hloan⟩
        · ext ℓ
          simp [Env.loanSet, Env.loans, Env.consAnon, Value.loans]
      exact (h hread).mapEnv hmap

theorem Env.VmlLinked.consAnon_lit {Γ : LftCtx} {Ω : Env} {lv : Literal}
    (h : Env.VmlLinked Γ Ω) :
    Env.VmlLinked Γ (Env.consAnon (.lit lv) Ω) := by
  intro π α_s α v τ_s τ_f hread
  obtain ⟨pos, projs⟩ := π
  cases pos with
  | zero =>
      rw [consAnon_envRead_zero] at hread
      obtain ⟨hp, hv⟩ := Read.lit_eq hread
      simp at hv
  | succ i =>
      rw [consAnon_envRead_succ] at hread
      exact h hread

theorem Env.VirtualBottomPartiallyForgettable.consAnon
    {Γ : LftCtx} {Ω : Env} {v₀ : Value}
    (h : Env.VirtualBottomPartiallyForgettable Γ Ω)
    (h₀ : ∀ {P : BC.PathElems} {v : Value} {τ : BC.Value},
      Read v₀ P (.bot (some v) τ) →
      PartialForgettable Γ (Env.consAnon v₀ Ω) none v) :
    Env.VirtualBottomPartiallyForgettable Γ (Env.consAnon v₀ Ω) := by
  intro π v τ hread
  obtain ⟨i, P⟩ := π
  cases i with
  | zero =>
      exact h₀ ((consAnon_envRead_zero (v := v₀) (Ω := Ω)).mp hread)
  | succ i =>
      exact (h ((consAnon_envRead_succ (v := v₀)).mp hread)).consAnon

theorem Env.VirtualBottomPartiallyForgettable.consAnon_lit
    {Γ : LftCtx} {Ω : Env} {lv : Literal}
    (h : Env.VirtualBottomPartiallyForgettable Γ Ω) :
    Env.VirtualBottomPartiallyForgettable Γ
      (Env.consAnon (.lit lv) Ω) := by
  apply h.consAnon
  intro P v τ hread
  cases hread <;> simp_all

def Value.NoVml (v : Value) : Prop :=
  ∀ {P : BC.PathElems} {α_s α : Lifetime} {w : Value}
      {τ_s τ_f : BC.Value},
    Read v P (.virtualMutLoan α_s α w τ_s τ_f) → False

theorem Value.NoVml.lit {lv : Literal} : Value.NoVml (.lit lv) := by
  intro P α_s α w τ_s τ_f h
  cases h <;> simp_all

theorem Value.NoVml.shrBorrow {ℓ : LoanId} {P : Projs} {α : Lifetime} {τ : BC.Value} :
    Value.NoVml (.shrBorrow ℓ P α τ) := by
  intro Q β_s β w τ'_s τ'_f h
  cases h <;> simp_all

theorem Value.NoVml.pair {v₁ v₂ : Value} (h₁ : v₁.NoVml) (h₂ : v₂.NoVml) :
    Value.NoVml (.pair v₁ v₂) := by
  intro P α_s α w τ_s τ_f h
  cases h with
  | base _ hv => simp at hv
  | fieldFst hv _ hr =>
      injection hv with e₁ e₂
      subst e₁; subst e₂
      exact h₁ hr
  | fieldSnd hv _ hr =>
      injection hv with e₁ e₂
      subst e₁; subst e₂
      exact h₂ hr
  | derefBox hv _ _ => simp at hv
  | derefMutBorrow hv _ _ => simp at hv
  | virtualMutLoan hv _ _ => simp at hv
  | bot hv _ _ => simp at hv
  | shrLoan hv _ _ => simp at hv

theorem EnvRead.loanSet_subset {Ω : Env} {ρ : BC.Path} {v : Value}
    (h : EnvRead Ω ρ v) : v.loanSet ⊆ Ω.loanSet := by
  intro ℓ hmem
  have hmem' : ℓ ∈ v.loans := by
    simpa [Value.loanSet] using hmem
  cases h with
  | base hlook hread =>
      obtain ⟨pr, hpr, hpr2⟩ := Option.map_eq_some_iff.mp hlook
      have hroot : ℓ ∈ pr.2.loans := by
        rw [hpr2]
        exact Read.loans_subset hread ℓ hmem'
      have henv : ℓ ∈ Ω.loans :=
        List.mem_flatMap.mpr ⟨pr, List.mem_of_getElem? hpr, hroot⟩
      simpa [Env.loanSet] using henv

theorem Env.mutLoansInto_consAnon_subset {Ω : Env} {v : Value}
    (hloans : v.loanSet ⊆ Ω.loanSet) :
    Ω.MutLoansInto (Env.consAnon v Ω) := by
  constructor
  · intro π_l ℓ α_s α τ_s τ_f hloan
    exact ⟨⟨π_l.pos + 1, π_l.projs⟩,
      (consAnon_envRead_succ (v := v)).2 hloan⟩
  · have hcons :
        (Env.consAnon v Ω).loanSet = v.loanSet ∪ Ω.loanSet := by
      ext ℓ
      simp [Env.loanSet, Env.loans, Env.consAnon, Value.loanSet]
    rw [hcons]
    exact (Finset.union_eq_right.mpr hloans).symm

theorem Env.VmlTyped.consAnon_noVml {Γ : LftCtx} {Ω : Env} {v : Value}
    (h : Env.VmlTyped Γ Ω) (hnv : v.NoVml)
    (hloans : v.loanSet ⊆ Ω.loanSet) :
    Env.VmlTyped Γ (Env.consAnon v Ω) := by
  intro π α_s α w τ_s τ_f hread
  obtain ⟨i, P⟩ := π
  cases i with
  | zero =>
      rw [consAnon_envRead_zero] at hread
      exact (hnv hread).elim
  | succ i =>
      rw [consAnon_envRead_succ] at hread
      exact (h hread).mapEnv
        (Env.mutLoansInto_consAnon_subset hloans)

theorem Env.VmlLinked.consAnon_noVml {Γ : LftCtx} {Ω : Env} {v : Value}
    (h : Env.VmlLinked Γ Ω) (hnv : v.NoVml) :
    Env.VmlLinked Γ (Env.consAnon v Ω) := by
  intro π α_s α w τ_s τ_f hread
  obtain ⟨i, P⟩ := π
  cases i with
  | zero =>
      rw [consAnon_envRead_zero] at hread
      exact (hnv hread).elim
  | succ i =>
      rw [consAnon_envRead_succ] at hread
      exact h hread

theorem opLit_sim {Γ : LftCtx} {Ω : Env} {lv : Literal}
    (hinv : Env.CoreSimInvariant Γ [] Ω) :
    CoreOpSim Γ Ω (.lit lv) lv.toType Ω.toBC := by
  obtain ⟨hwf, hlink, hvml, hpartial, hanon⟩ := hinv
  refine ⟨Ω, .lit lv, EvalOp.lit rfl rfl rfl, ?_, rfl, ToBC.lit rfl rfl⟩
  refine ⟨?_, ?_, ?_, ?_, hanon⟩
  · simpa [Env.consAnonList] using
      wf_consAnon_loanFree hwf rfl (WellTyped.lit rfl) trivial
  · change Env.VmlLinked Γ (Env.consAnon (.lit lv) Ω)
    exact Env.VmlLinked.consAnon_lit hlink
  · change Env.VmlTyped Γ (Env.consAnon (.lit lv) Ω)
    exact Env.VmlTyped.consAnon_lit (Γ := Γ) hvml
  · change Env.VirtualBottomPartiallyForgettable Γ Ω at hpartial
    exact Env.VirtualBottomPartiallyForgettable.consAnon_lit
      (lv := lv) hpartial

theorem PartialSubtypeVT.move_relocate
    {Γ : LftCtx} {Ω Ω' : Env} {v w : Value}
    {i : Nat} {Pi : BC.PathElems} {τ_v : BC.Value}
    (hlook : Ω.lookup i = some w) (hread_v : MutRead w Pi v)
    (hwr : EnvWrite Ω ⟨i, Pi⟩ (.bot none τ_v) Ω')
    {u : Value} {τ : BC.Value}
    (h : PartialSubtypeVT Γ Ω u τ) :
    PartialSubtypeVT Γ (Env.consAnon v Ω') u τ := by
  apply h.mapEnv
  exact {
    mutLoan := fun hloan => by
      obtain ⟨ρ_l, hrel, hloan'⟩ :=
        reloc_out_simple hlook hread_v hwr
          ⟨by simp, by simp, by simp, by simp⟩ hloan
      exact ⟨ρ_l, hloan'⟩
    shrLoanPlace := fun hloan hplace => by
      obtain ⟨ρ_l, hrel, hloan'⟩ :=
        reloc_out_simple hlook hread_v hwr
          ⟨by simp, by simp, by simp, by simp⟩ hloan
      obtain ⟨ρ', hrel', hplace'⟩ :=
        PlaceEval.reloc_out hlook hread_v hwr hrel hplace
      exact ⟨ρ_l, ρ', hloan', hplace'⟩
  }

theorem PartialForgettable.move_relocate
    {Γ : LftCtx} {Ω Ω' : Env} {v w : Value}
    {i : Nat} {Pi : BC.PathElems} {τ_v : BC.Value}
    (hlook : Ω.lookup i = some w) (hread_v : MutRead w Pi v)
    (hwr : EnvWrite Ω ⟨i, Pi⟩ (.bot none τ_v) Ω')
    {u : Value} {track : Option Lifetime}
    (h : PartialForgettable Γ Ω track u) :
    PartialForgettable Γ (Env.consAnon v Ω') track u := by
  apply h.mapEnv
  exact {
    mutLoan := fun hloan => by
      obtain ⟨ρ_l, hrel, hloan'⟩ :=
        reloc_out_simple hlook hread_v hwr
          ⟨by simp, by simp, by simp, by simp⟩ hloan
      exact ⟨ρ_l, hloan'⟩
    shrLoanPlace := fun hloan hplace => by
      obtain ⟨ρ_l, hrel, hloan'⟩ :=
        reloc_out_simple hlook hread_v hwr
          ⟨by simp, by simp, by simp, by simp⟩ hloan
      obtain ⟨ρ', hrel', hplace'⟩ :=
        PlaceEval.reloc_out hlook hread_v hwr hrel hplace
      exact ⟨ρ_l, ρ', hloan', hplace'⟩
  }

theorem reloc_in_virtualBottom
    {Ω Ω' : Env} {v w : Value} {i : Nat} {Pi : BC.PathElems}
    {τ_v : BC.Value}
    (hlook : Ω.lookup i = some w) (hread_v : MutRead w Pi v)
    (hwr : EnvWrite Ω ⟨i, Pi⟩ (.bot none τ_v) Ω')
    (hnoBot : BC.PathElem.bot ∉ Pi)
    {ρ : BC.Path} {u : Value} {τ : BC.Value}
    (hread : EnvRead (Env.consAnon v Ω') ρ (.bot (some u) τ)) :
    ∃ σ, EnvRead Ω σ (.bot (some u) τ) := by
  cases hwr with
  | @base old out hlook_w hwrite hΩ =>
      subst hΩ
      have hold := Option.some.inj (hlook.symm.trans hlook_w)
      subst old
      obtain ⟨pos, P⟩ := ρ
      cases pos with
      | zero =>
          exact ⟨⟨i, Pi ++ P⟩,
            (reloc_zero hlook hread_v.toRead).mp hread⟩
      | succ k =>
          by_cases hk : k = i
          · subst k
            have hread' :=
              (reloc_succ_self (v := v) (hlook_i := hlook)).mp hread
            rcases writeBot_readI hwrite hread' with
              ⟨hdisj, hread_old⟩ |
              ⟨St, hP, hread_bot⟩ |
              ⟨St, hPi, hSt, mid, hread_mid, hwrite_mid⟩
            · exact ⟨⟨i, P⟩, EnvRead.base hlook hread_old⟩
            · cases hread_bot <;> simp_all
            · cases hwrite_mid <;> simp_all
          · exact ⟨⟨k, P⟩,
              (reloc_succ_ne (v := v) (w' := out) hk).mp hread⟩

theorem Env.VirtualBottomPartiallyForgettable.move_relocate
    {Γ : LftCtx} {Ω Ω' : Env} {p : BC.Place}
    {v : Value} {i : Nat} {Pi : BC.PathElems} {τ : BC.Value}
    (hpartial : Env.VirtualBottomPartiallyForgettable Γ Ω)
    (hpl : Place Γ Ω p .mut v ⟨i, Pi⟩)
    (hwr : EnvWrite Ω ⟨i, Pi⟩ (.bot none τ) Ω')
    (hnoBot : BC.PathElem.bot ∉ Pi) :
    Env.VirtualBottomPartiallyForgettable Γ
      (Env.consAnon v Ω') := by
  cases hpl with
  | base hfind hlook hpe =>
      obtain ⟨Pi0, hπeq, hread_v⟩ := place_mut_read hpe rfl
      simp only [BC.Path.mk.injEq, List.nil_append] at hπeq
      obtain ⟨rfl, rfl⟩ := hπeq
      intro ρ u τ_u hread
      obtain ⟨σ, hread_old⟩ :=
        reloc_in_virtualBottom hlook hread_v hwr hnoBot hread
      exact (hpartial hread_old).move_relocate hlook hread_v hwr

theorem Env.VmlTyped.move_relocate {Γ : LftCtx} {Ω Ω' : Env} {p : BC.Place}
    {v : Value} {i : Nat} {Pi : BC.PathElems} {τ : BC.Value}
    (hvml : Env.VmlTyped Γ Ω) (hpl : Place Γ Ω p .mut v ⟨i, Pi⟩)
    (hwr : EnvWrite Ω ⟨i, Pi⟩ (.bot none τ) Ω') :
    Env.VmlTyped Γ (Env.consAnon v Ω') := by
  cases hpl with
  | base hfind hlook hpe =>
      obtain ⟨Pi0, hπeq, hReadv⟩ := place_mut_read hpe rfl
      simp only [BC.Path.mk.injEq, List.nil_append] at hπeq
      obtain ⟨rfl, rfl⟩ := hπeq
      cases hwr with
      | base hlook_w hWrite hΩ =>
          have hold := Option.some.inj (hlook.symm.trans hlook_w)
          subst hold
          subst hΩ
          intro π α_s α v_inner τ_s τ_f hread
          obtain ⟨σ, hrel, hread_old⟩ :=
            reloc_in_simple hlook hReadv hWrite
              ⟨by simp, by simp, by simp, by simp⟩ hread
          exact (hvml hread_old).mapEnv
            (Env.mutLoansInto_move_relocate hlook hReadv hWrite)

theorem Env.VmlLinked.move_relocate {Γ : LftCtx} {Ω Ω' : Env} {p : BC.Place}
    {v : Value} {i : Nat} {Pi : BC.PathElems} {τ : BC.Value}
    (hvml : Env.VmlLinked Γ Ω) (hpl : Place Γ Ω p .mut v ⟨i, Pi⟩)
    (hwr : EnvWrite Ω ⟨i, Pi⟩ (.bot none τ) Ω') :
    Env.VmlLinked Γ (Env.consAnon v Ω') := by
  cases hpl with
  | base hfind hlook hpe =>
      obtain ⟨Pi0, hπeq, hReadv⟩ := place_mut_read hpe rfl
      simp only [BC.Path.mk.injEq, List.nil_append] at hπeq
      obtain ⟨rfl, rfl⟩ := hπeq
      cases hwr with
      | base hlook_w hWrite hΩ =>
          have hold := Option.some.inj (hlook.symm.trans hlook_w)
          subst hold
          subst hΩ
          intro π α_s α v_inner τ_s τ_f hread
          obtain ⟨σ, hrel, hread_old⟩ :=
            reloc_in_simple hlook hReadv hWrite
              ⟨by simp, by simp, by simp, by simp⟩ hread
          exact hvml hread_old

theorem Env.AnonDroppable.update_named {Γ : LftCtx} {Ω : Env} {i : Nat}
    {b : TypedBinder} {old new : Value} {x : String}
    (hdrop : Env.AnonDroppable Γ Ω)
    (hget : Ω.bindings[i]? = some (b, old)) (hb : b.binder = .named x) :
    Env.AnonDroppable Γ (Ω.update i new) := by
  /- BLOCKER (documented, not a rule/invariant issue): as stated, this lemma carries *no*
     connection between `old` and `new` (no `Write`/`EnvWrite` witness, and no
     `Env.WellFormed Γ Ω` hypothesis). It is not provable in this generality: `Env.AnonDroppable`
     for the *other* (already-existing, untouched) anonymous bindings `(b', v')` requires
     `Forgettable Γ (Ω.update i new) none v'`, and `Forgettable.mutBorrow` demands that every
     mutable-loan witness a mutBorrow inside `v'` depends on remain `EnvRead`-reachable. If some
     such witness currently lives inside `old`'s subtree (at position `i`) and `new` does not
     preserve it there (e.g. `new` erases or relocates that subtree, as happens for a move where
     `new = out` writes `.bot none _` at some sub-path of `old`), the proof breaks.

     Concretely this lemma is only ever invoked (via `write_place`) with `new` the structural
     `Write`-result of overwriting a *sub-path* of `old` (not `old` itself, and for the only
     current caller `opMove_sim`, specifically with a `.bot none τ` at the *moved* sub-path).
     Loans outside that sub-path are preserved verbatim by `Write`, so the only genuine risk is a
     mutable loan strictly *inside* the moved subtree `v` being referenced by some *other*
     (already-anon, or even named) binding elsewhere in `Ω`. Ruling that out requires an
     exclusivity fact: "nothing outside the place being moved (accessed with the exclusive `.mut`
     capability) holds a live mutable reference into it" — i.e. that mutable place access is
     exclusive. This is a real borrow-checking soundness property, but no lemma establishing it
     currently exists in `Sim/*` (the closest candidate machinery — reachability/dependency
     tracking between loans — lives in `Sim/Acyclic.lean`, whose `DirectBorrowDep`/`BorrowDep`
     apparatus tracks loan-id dependency edges but does not yet connect "being read via a mutable
     `Place` at `π`" to "no external mutBorrow depends on a loan inside the subtree at `π`").

     To close this for real, either:
     (a) add hypotheses to this lemma (or thread them through from `write_place`/`opMove_sim`):
         `Env.WellFormed Γ Ω`, the actual `MutRead`/`Write` witnesses connecting `old` to `new`,
         and a new exclusivity lemma (likely built on `Sim/Acyclic.lean`'s dependency graph) that
         no live mutBorrow outside the moved place points to a loan inside it; or
     (b) restate `Env.AnonDroppable.write_place`/`update_named` to only require preservation of
         `Forgettable` for loans *outside* the written sub-path, pushing the exclusivity argument
         to the (single) actual call site in `opMove_sim`, where the relevant `BC.EnvAccess`
         premises may already encode the needed exclusivity and could be exploited directly.

     Left as a documented sorry pending that additional infrastructure; not attempting a false
     proof. -/
  sorry

theorem Env.AnonDroppable.write_place {Γ : LftCtx} {Ω Ω' : Env} {p : BC.Place}
    {v nv : Value} {π : BC.Path}
    (hdrop : Env.AnonDroppable Γ Ω) (hpl : Place Γ Ω p .mut v π)
    (hwr : EnvWrite Ω π nv Ω') :
    Env.AnonDroppable Γ Ω' := by
  cases hpl with
  | base hfind hlook hpe =>
      obtain ⟨Pi, hpath, hread⟩ := placeEval_mut_read hpe rfl
      cases hwr with
      | @base old out hlook_w hWrite hΩ =>
          subst hΩ
          simp only [List.nil_append] at hpath
          obtain ⟨rfl, rfl⟩ := hpath
          obtain ⟨⟨b, old⟩, hget, hval⟩ := Option.map_eq_some_iff.mp hlook
          subst hval
          have hb : b.binder = .named p.var := by
            rw [Env.findVarPos, List.findIdx?_eq_some_iff_getElem] at hfind
            obtain ⟨hlt, hp, _⟩ := hfind
            have hentry :=
              Option.some.inj ((List.getElem?_eq_getElem hlt).symm.trans hget)
            rw [hentry] at hp
            simpa using hp
          intro b' v' hmem hAnon
          exact (Env.AnonDroppable.update_named (new := out) hdrop hget hb) hmem hAnon

theorem opMove_sim {Γ : LftCtx} {Ω : Env} {p : BC.Place}
    {τ : BC.Value} {π : BC.Path} {Ω_r' : BC.Env}
    (hinv : Env.CoreSimInvariant Γ [] Ω)
    (hacc : BC.EnvAccess Γ Ω.toBC p .mut τ π)
    (hmv : τ.isMoveable = true)
    (hwr : BC.EnvWrite Ω.toBC π (.bot τ) Ω_r') :
    CoreOpSim Γ Ω (.move p) τ Ω_r' := by
  obtain ⟨hwf, hlink, hvml, hpartial, hanon⟩ := hinv
  obtain ⟨i_r, Pi⟩ := π
  obtain ⟨v, i_l, hpl, hto, hal⟩ := access_toBC_mut hwf hacc
  have hmv_v : v.isMoveable = true := by
    rw [toBC_isMoveable hto]
    exact hmv
  obtain ⟨Ω', hwl⟩ := writeExists_of_place hpl (.bot none τ)
  refine ⟨Ω', v, EvalOp.move rfl hpl hmv_v hto .refl hwl, ?_,
    envWrite_toBC hpl hacc hwl hwr (ToBC.bot rfl rfl), hto⟩
  refine ⟨wf_move_relocate hwf hpl hto hwl hacc.bot_not_mem, ?_, ?_, ?_, ?_⟩
  · exact hlink.move_relocate hpl hwl
  · exact hvml.move_relocate hpl hwl
  · exact hpartial.move_relocate hpl hwl hacc.bot_not_mem
  · exact hanon.write_place hpl hwl

theorem Copy.loans_subset {Γ : LftCtx} {Ω : Env} {v v' : Value}
    (h : Copy Γ Ω v v') :
    v'.loanSet ⊆ v.loanSet := by
  induction h with
  | lit hv hv' => subst hv; subst hv'; exact Finset.Subset.rfl
  | shrBorrow hv hv' _ _ _ _ => subst hv; subst hv'; exact Finset.Subset.rfl
  | pair hv hv' _ _ ih₁ ih₂ =>
      subst hv; subst hv'
      rw [Value.loanSet_pair, Value.loanSet_pair]
      exact Finset.union_subset_union ih₁ ih₂
  | shrLoan hv _ ih =>
      subst hv
      exact Finset.Subset.trans ih (by
        rw [Value.loanSet_shrLoan]
        exact Finset.subset_insert _ _)
  | virtualMutLoanSkip hv _ ih =>
      subst hv
      exact ih
  | botSkip hv _ ih =>
      subst hv
      exact ih

theorem PlaceEval.envRead_output {Ω : Env} {π π' ρ : BC.Path} {v v' : Value}
    {P : Projs} {k : Capa}
    (h : PlaceEval Γ Ω π v P k v' π') (hread : EnvRead Ω ρ v) :
    ∃ ρ', EnvRead Ω ρ' v' := by
  induction h generalizing ρ with
  | base hP hv =>
      subst hP; subst hv; exact ⟨ρ, hread⟩
  | derefBox hv hP _ ih =>
      subst hv; subst hP
      exact ih (hread.append (Read.derefBox rfl rfl (Read.base rfl rfl)))
  | derefMutBorrow hv hP _ _ ih =>
      subst hv; subst hP
      exact ih (hread.append (Read.derefMutBorrow rfl rfl (Read.base rfl rfl)))
  | derefMutBorrowDerefCapa hv hP _ _ _ _ ih =>
      subst hv; subst hP
      exact ih (hread.append (Read.derefMutBorrow rfl rfl (Read.base rfl rfl)))
  | derefShrBorrow hv hloan hPk _ _ ih =>
      exact ih (hloan.append (Read.shrLoan rfl rfl (Read.base rfl rfl)))
  | enterSharedLoan hv _ _ ih =>
      subst hv
      exact ih (hread.append (Read.shrLoan rfl rfl (Read.base rfl rfl)))
  | enterVirtualMutLoan hv _ _ ih =>
      subst hv
      exact ih
        (hread.append (Read.virtualMutLoan rfl rfl (Read.base rfl rfl)))
  | enterVirtualBottom hv _ ih =>
      subst hv
      exact ih (hread.append (Read.bot rfl rfl (Read.base rfl rfl)))
  | fieldFst hv hP _ ih =>
      subst hv; subst hP
      exact ih (hread.append (Read.fieldFst rfl rfl (Read.base rfl rfl)))
  | fieldSnd hv hP _ ih =>
      subst hv; subst hP
      exact ih (hread.append (Read.fieldSnd rfl rfl (Read.base rfl rfl)))

theorem Place.envRead {Ω : Env} {p : BC.Place} {k : Capa} {v : Value} {π : BC.Path}
    (h : Place Γ Ω p k v π) : ∃ ρ, EnvRead Ω ρ v := by
  cases h with
  | @base i v₀ hfind hlook hpe =>
      refine hpe.envRead_output (ρ := ⟨i, []⟩) ?_
      exact EnvRead.base hlook (Read.base rfl rfl)

theorem PlaceEval.then {Ω : Env} {π π' π'' : BC.Path}
    {v v' out : Value} {P Q : Projs} {k : Capa}
    (h : PlaceEval Γ Ω π v P k v' π')
    (hnext : PlaceEval Γ Ω π' v' Q k out π'') :
    PlaceEval Γ Ω π v (P ++ Q) k out π'' := by
  induction h with
  | base hP hv =>
      subst hP
      subst hv
      simpa using hnext
  | derefBox hv hP _ ih =>
      exact PlaceEval.derefBox hv (by rw [hP]; rfl) (ih hnext)
  | derefMutBorrow hv hP hallow _ ih =>
      exact PlaceEval.derefMutBorrow hv (by rw [hP]; rfl) hallow (ih hnext)
  | derefMutBorrowDerefCapa hv hP hk hread hle _ ih =>
      exact PlaceEval.derefMutBorrowDerefCapa hv (by rw [hP]; rfl)
        hk hread hle (ih hnext)
  | derefShrBorrow hv hloan hPk hallow _ ih =>
      exact PlaceEval.derefShrBorrow hv hloan
        (by rw [hPk]; simp [List.append_assoc]) hallow (ih hnext)
  | enterSharedLoan hv hk _ ih =>
      exact PlaceEval.enterSharedLoan hv hk (ih hnext)
  | enterVirtualMutLoan hv hallow _ ih =>
      exact PlaceEval.enterVirtualMutLoan hv hallow (ih hnext)
  | enterVirtualBottom hv _ ih =>
      exact PlaceEval.enterVirtualBottom hv (ih hnext)
  | fieldFst hv hP _ ih =>
      exact PlaceEval.fieldFst hv (by rw [hP]; rfl) (ih hnext)
  | fieldSnd hv hP _ ih =>
      exact PlaceEval.fieldSnd hv (by rw [hP]; rfl) (ih hnext)

theorem consAnon_shrBorrow_read {Ω : Env} {ℓ : LoanId} {P : Projs}
    {α : Lifetime} {τ : BC.Value} {π : BC.Path} {r : Value}
    (h : EnvRead (Env.consAnon (.shrBorrow ℓ P α τ) Ω) π r) :
    (π = ⟨0, []⟩ ∧ r = .shrBorrow ℓ P α τ) ∨
      ∃ π', π = ⟨π'.pos + 1, π'.projs⟩ ∧ EnvRead Ω π' r := by
  obtain ⟨i, Q⟩ := π
  cases i with
  | zero =>
      rw [consAnon_envRead_zero] at h
      cases h with
      | base hQ hr =>
          subst hQ; subst hr
          exact Or.inl ⟨rfl, rfl⟩
      | derefBox hv _ _ => simp at hv
      | derefMutBorrow hv _ _ => simp at hv
      | virtualMutLoan hv _ _ => simp at hv
      | bot hv _ _ => simp at hv
      | shrLoan hv _ _ => simp at hv
      | fieldFst hv _ _ => simp at hv
      | fieldSnd hv _ _ => simp at hv
  | succ i =>
      rw [consAnon_envRead_succ] at h
      exact Or.inr ⟨⟨i, Q⟩, rfl, h⟩

theorem wf_consAnon_shrBorrow_existing {Γ : LftCtx} {Ω : Env}
    {ℓ : LoanId} {P : Projs} {α : Lifetime} {τ : BC.Value}
    (hwf : Env.WellFormed Γ Ω)
    (hal : Value.AllLive Γ (.shrBorrow ℓ P α τ))
    (hmatch : ∃ (π_l π' : BC.Path) (β : Lifetime) (v_l v' : Value),
      EnvRead Ω π_l (.shrLoan ℓ β v_l) ∧
      BC.LftLe Γ α β ∧ PlaceEval Γ Ω π_l v_l P (.deref α) v' π' ∧
      SharedSubtypeVT Γ Ω v' τ ∧ BC.Compat v'.toBC τ) :
    Env.WellFormed Γ (Env.consAnon (.shrBorrow ℓ P α τ) Ω) := by
  have hloans :
      (Value.shrBorrow ℓ P α τ).loanSet ⊆ Ω.loanSet := by
    intro k hk
    have hk' : k = ℓ := by
      simpa [Value.loanSet, Value.loans] using hk
    subst hk'
    obtain ⟨π_l, π', β, v_l, v', hloan, hle, hpe, hsub⟩ :=
      hmatch
    exact hloan.loanSet_subset (by
      simp [Value.loanSet, Value.loans])
  have hmap :=
    Env.mutLoansInto_consAnon_subset hloans
  refine
    { lftWf := hwf.lftWf
      bindingsWt := ?_
      mlToMb := ?_
      mbToMl := ?_
      borrowPromiseCompat := ?_
      allLive := ?_
      mlUnique := ?_
      mbUnique := ?_
      slUnique := ?_
      sbToSl := ?_ }
  · intro q hq
    simp only [Env.consAnon, List.mem_cons] at hq
    rcases hq with rfl | hq
    · exact WellTyped.shrBorrow rfl
    · exact (hwf.bindingsWt q hq).mapEnv hmap
  · intro π_l k α_s β τ_s τ_f hread
    rcases consAnon_shrBorrow_read hread with ⟨_, hv⟩ | ⟨π, hπ, hr⟩
    · simp at hv
    · subst hπ
      obtain ⟨π_b, γ, τ_p, v_cur, τ_c, hEb, hto, hd, hrel⟩ := hwf.mlToMb hr
      exact ⟨⟨π_b.pos + 1, π_b.projs⟩, γ, τ_p, v_cur, τ_c,
        (consAnon_envRead_succ (v := .shrBorrow ℓ P α τ)).mpr hEb,
        hto, (Path.disjoint_succ).mpr hd, hrel⟩
  · intro π_b k β τ_p v_cur hread
    rcases consAnon_shrBorrow_read hread with ⟨_, hv⟩ | ⟨π, hπ, hr⟩
    · simp at hv
    · subst hπ
      obtain ⟨π_l, γ_s, γ, σ_s, σ_f, τ_c, hEl, hto, hd, hrel⟩ :=
        hwf.mbToMl hr
      exact ⟨⟨π_l.pos + 1, π_l.projs⟩, γ_s, γ, σ_s, σ_f, τ_c,
        (consAnon_envRead_succ (v := .shrBorrow ℓ P α τ)).mpr hEl,
        hto, (Path.disjoint_succ).mpr hd, hrel⟩
  · intro π k β τ_p v_cur hread
    rcases consAnon_shrBorrow_read hread with ⟨_, hv⟩ | ⟨π', hπ, hr⟩
    · simp at hv
    · exact hwf.borrowPromiseCompat hr
  · intro q hq
    simp only [Env.consAnon, List.mem_cons] at hq
    rcases hq with rfl | hq
    · exact hal
    · exact hwf.allLive q hq
  · intro π π' k α_s β α'_s β' τ_s τ_f τ'_s τ'_f hr hr'
    rcases consAnon_shrBorrow_read hr with ⟨_, hv⟩ | ⟨ρ, hρ, hread⟩
    · simp at hv
    · rcases consAnon_shrBorrow_read hr' with ⟨_, hv⟩ | ⟨ρ', hρ', hread'⟩
      · simp at hv
      · subst hρ; subst hρ'
        have heq := hwf.mlUnique hread hread'
        subst heq
        rfl
  · intro π π' k β β' τ_p τ_p' v v' hr hr'
    rcases consAnon_shrBorrow_read hr with ⟨_, hv⟩ | ⟨ρ, hρ, hread⟩
    · simp at hv
    · rcases consAnon_shrBorrow_read hr' with ⟨_, hv⟩ | ⟨ρ', hρ', hread'⟩
      · simp at hv
      · subst hρ; subst hρ'
        have heq := hwf.mbUnique hread hread'
        subst heq
        rfl
  · intro π π' k α α' v v' hr hr'
    rcases consAnon_shrBorrow_read hr with ⟨_, hv⟩ | ⟨ρ, hρ, hread⟩
    · simp at hv
    · rcases consAnon_shrBorrow_read hr' with ⟨_, hv⟩ | ⟨ρ', hρ', hread'⟩
      · simp at hv
      · subst hρ; subst hρ'
        have heq := hwf.slUnique hread hread'
        subst heq
        rfl
  · intro π_b k Q β σ hread
    rcases consAnon_shrBorrow_read hread with ⟨hπ, hv⟩ | ⟨ρ, hρ, hr⟩
    · subst hπ
      injection hv with hk hQ hβ hσ
      subst hk; subst hQ; subst hβ; subst hσ
      obtain ⟨π_l, π', γ, v_l, v', hEl, hle, hpe, hsub⟩ := hmatch
      have hpe' : PlaceEval Γ (Env.consAnon (.shrBorrow k Q β σ) Ω)
          ⟨π_l.pos + 1, π_l.projs⟩ v_l Q (.deref β) v'
          (shiftPath π') := by
        simpa [shiftPath] using hpe.consAnon (v₀ := .shrBorrow k Q β σ)
      exact ⟨⟨π_l.pos + 1, π_l.projs⟩, shiftPath π', γ, v_l, v',
        (consAnon_envRead_succ (v := .shrBorrow k Q β σ)).mpr hEl,
        by simp [BC.Path.Disjoint, BC.Path.IsPrefix],
        hle, hpe',
        ⟨hsub.1.consAnon (.shrBorrow k Q β σ), hsub.2⟩⟩
    · subst hρ
      obtain ⟨π_l, π', γ, v_l, v', hEl, hd, hle, hpe, hsub⟩ :=
        hwf.sbToSl hr
      have hpe' : PlaceEval Γ (Env.consAnon (.shrBorrow ℓ P α τ) Ω)
          ⟨π_l.pos + 1, π_l.projs⟩ v_l Q (.deref β) v'
          (shiftPath π') := by
        simpa [shiftPath] using hpe.consAnon (v₀ := .shrBorrow ℓ P α τ)
      exact ⟨⟨π_l.pos + 1, π_l.projs⟩, shiftPath π', γ, v_l, v',
        (consAnon_envRead_succ (v := .shrBorrow ℓ P α τ)).mpr hEl,
        (Path.disjoint_succ).mpr hd, hle, hpe',
        ⟨hsub.1.consAnon (.shrBorrow ℓ P α τ), hsub.2⟩⟩
inductive Value.CopyShape : Value → Prop where
  | lit : ∀ {lv : Literal}, CopyShape (.lit lv)
  | shrBorrow : ∀ {ℓ : LoanId} {P : Projs} {α : Lifetime} {τ : BC.Value},
      CopyShape (.shrBorrow ℓ P α τ)
  | pair : ∀ {v₁ v₂ : Value}, CopyShape v₁ → CopyShape v₂ → CopyShape (.pair v₁ v₂)

theorem Value.CopyShape.noVml {v : Value} (h : v.CopyShape) : v.NoVml := by
  induction h with
  | lit => exact Value.NoVml.lit
  | shrBorrow => exact Value.NoVml.shrBorrow
  | pair _ _ ih₁ ih₂ => exact ih₁.pair ih₂

theorem Value.CopyShape.noVirtualBottom
    {v : Value} (h : v.CopyShape) :
    ∀ {P : BC.PathElems} {w : Value} {τ : BC.Value},
      ¬ Read v P (.bot (some w) τ) := by
  induction h with
  | lit =>
      intro P w τ hread
      cases hread <;> simp_all
  | shrBorrow =>
      intro P w τ hread
      cases hread <;> simp_all
  | pair h₀ h₁ ih₀ ih₁ =>
      intro P w τ hread
      cases hread with
      | fieldFst hv hP hread =>
          injection hv with h₀ h₁
          subst_vars
          exact ih₀ hread
      | fieldSnd hv hP hread =>
          injection hv with h₀ h₁
          subst_vars
          exact ih₁ hread
      | _ => simp_all

theorem Env.VirtualBottomPartiallyForgettable.consAnon_copyShape
    {Γ : LftCtx} {Ω : Env} {v : Value}
    (h : Env.VirtualBottomPartiallyForgettable Γ Ω)
    (hshape : v.CopyShape) :
    Env.VirtualBottomPartiallyForgettable Γ (Env.consAnon v Ω) := by
  apply h.consAnon
  intro P w τ hread
  exact (hshape.noVirtualBottom hread).elim

theorem Value.CopyShape.loans_subset_env
    {Γ : LftCtx} {Ω : Env} {v : Value}
    (hshape : v.CopyShape) (hlinked : v.SharedBorrowLinked Γ Ω) :
    v.loanSet ⊆ Ω.loanSet := by
  induction hshape with
  | lit => simp [Value.loanSet, Value.loans]
  | @shrBorrow ℓ P α τ =>
      intro k hk
      have hk' : k = ℓ := by
        simpa [Value.loanSet, Value.loans] using hk
      subst hk'
      obtain ⟨π_l, π', β, v_l, v', hloan, hle, hpe, hsub⟩ :=
        hlinked (Read.base rfl rfl)
      exact hloan.loanSet_subset (by
        simp [Value.loanSet, Value.loans])
  | pair h₁ h₂ ih₁ ih₂ =>
      intro k hk
      simp only [Value.loanSet_pair, Finset.mem_union] at hk
      rcases hk with hk | hk
      · exact ih₁ (by
          intro Q ℓ P α τ hread
          exact hlinked (Read.fieldFst rfl rfl hread)) hk
      · exact ih₂ (by
          intro Q ℓ P α τ hread
          exact hlinked (Read.fieldSnd rfl rfl hread)) hk

/-
theorem PlaceEval.mono {Γ Δ : LftCtx} {Ω : Env} {π π' : BC.Path}
    {v v' : Value} {P : Projs} {k : Capa}
    (hΓΔ : BC.Ctx.Le Γ Δ) (h : PlaceEval Γ Ω π v P k v' π') :
    PlaceEval Δ Ω π v P k v' π' := by
  induction h with
  | base hP hv => exact .base hP hv
  | derefBox hv hP _ ih => exact .derefBox hv hP ih
  | derefMutBorrow hv hP hallow _ ih =>
      refine .derefMutBorrow hv hP ?_ ih
      rcases hallow with h | h | h | ⟨β, h, hle⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr ⟨β, h, hΓΔ.lftLe hle⟩))
  | derefShrBorrow hv hread hPk hallow _ ih =>
      refine .derefShrBorrow hv hread hPk ?_ ih
      rcases hallow with h | ⟨β, h, hle⟩
      · exact Or.inl h
      · exact Or.inr ⟨β, h, hΓΔ.lftLe hle⟩
  | enterSharedLoan hv hk _ ih => exact .enterSharedLoan hv hk ih
  | enterVirtualMutLoan hv hallow _ ih =>
      exact .enterVirtualMutLoan hv hallow ih
  | enterVirtualBottom hv _ ih => exact .enterVirtualBottom hv ih
  | fieldFst hv hP _ ih => exact .fieldFst hv hP ih
  | fieldSnd hv hP _ ih => exact .fieldSnd hv hP ih
-/

theorem Value.SharedBorrowLinked.mono {Γ Δ : LftCtx} {Ω : Env} {v : Value}
    (hΓΔ : BC.Ctx.Le Γ Δ) (h : v.SharedBorrowLinked Γ Ω) :
    v.SharedBorrowLinked Δ Ω := by
  intro Q ℓ P α τ hread
  obtain ⟨π_l, π', β, v_l, v', hEl, hle, hpe, hsub⟩ := h hread
  exact ⟨π_l, π', β, v_l, v', hEl, hΓΔ.lftLe hle, hpe.mono hΓΔ,
    hsub.mono hΓΔ⟩

theorem Subtype.mutBorrowLinked {Γ : LftCtx} {Ω : Env}
    {Λ : Finset LoanId} {v v' : Value}
    (hsub : Subtype Γ Ω Λ v v') (h : v.MutBorrowLinked Γ Ω) :
    v'.MutBorrowLinked Γ Ω := by
  /- BLOCKER (documented, not a rule/invariant issue): `Value.MutBorrowLinked Γ Ω v` is stated
     uniformly for a *fixed* `Γ` at every depth of `v` (its `Read`-traversal never kills a
     lifetime). But `Subtype`'s `virtualMutLoan` (and `mutLoanRight`) constructors relate the
     *inner* values only under a strictly more-killed context (`Subtype (Γ.kill β) Ω Λ v_inner
     v'_inner`). A structural recursion on `hsub` (as in the commented-out attempt below) reaches
     that case with an inductive hypothesis about `Γ.kill β`, not `Γ`; but `LftLe.kill_mono`
     (`BC/Proofs/Subtyping.lean`) only transports `LftLe`/`LftGe` facts from `Γ` *into* a more
     killed context, never back out. Concretely: to conclude `v'.MutBorrowLinked Γ Ω`, a
     mutBorrow nested inside `v'_inner` needs a `BC.LftLe Γ β α_s` fact (unkilled); the only
     ingredients available are (a) `h`'s own witness for the *corresponding* mutBorrow inside
     `v_inner`, which genuinely is unkilled (`h` is stated for the fixed outer `Γ`), and (b)
     whatever `LftGe`/`LftLe` chain-connecting fact the nested `Subtype` node used to justify the
     lifetime change at that depth, which is stated w.r.t. `Γ.kill β` (or deeper) and is not
     generally re-derivable in the unkilled `Γ` (e.g. if it used `LftLe.deadLe` on `β`'s newly
     killed liveness). Composing (a) and (b) via `LftLe.trans` requires both facts in the *same*
     context, and there is no general "un-kill" transport lemma — nor should there be one, since
     it would be false in general (killing can introduce genuinely new orderings not valid
     before).

     Resolving this needs one of:
     (a) a lemma establishing that the specific `LftGe`/`LftLe` fact attached to a `Subtype`
         `mutBorrow`/`virtualMutLoan` node inside a killed sub-derivation never actually depends
         on the killed lifetime being dead (i.e. is already derivable in the unkilled `Γ`) — a
         nontrivial side-condition on well-formed `Subtype` derivations that is not currently
         established anywhere; or
     (b) reformulating `Value.MutBorrowLinked`/its transport lemma to thread a killed context
         alongside the read depth, mirroring `virtualMutLoan`'s own context change — this would
         be an invariant-level change and is out of scope here.

     The two call sites (`Sim/Acyclic.lean`, `Sim/Rvalue.lean`) both invoke this at a
     `Subtype`/`retargetValue` result that in practice may never exercise the `virtualMutLoan`
     case, but proving that specialization is itself a nontrivial fact about `retargetValue`'s
     shape and was not attempted here. Left as a documented sorry; the commented-out proof below
     is complete for every other `Subtype` constructor and shows exactly where the gap is (the
     `virtualMutLoan` case). -/
  sorry
/-
  revert h
  apply hsub.brecOnly
  intro Γ Ω Λ v v' hsub below
  intro h
  cases below with
  | refl hv =>
      subst hv
      exact h
  | mutBorrow hv hv' hloan hle hp hcur _ ih =>
      subst hv; subst hv'
      intro Q ℓ β τ_p v_c hr
      cases hr with
      | base hQ hout =>
          subst hQ
          injection hout with hℓ hβ hτ hv
          subst hℓ; subst hβ; subst hτ; subst hv
          obtain ⟨π_l, α_s, α, τ_s, τ_f, hEl, hα⟩ :=
            h (Read.base rfl rfl)
          exact ⟨π_l, α_s, α, τ_s, τ_f, hEl, BC.LftLe.trans hle hα⟩
      | derefMutBorrow hv hQ hr =>
          injection hv with hℓ hβ hτ hcur
          subst hℓ; subst hβ; subst hτ; subst hcur
          exact ih (by
            intro R k δ σ_p w hread
            exact h (Read.derefMutBorrow rfl rfl hread)) hr
      | _ => simp_all
  | shrBorrow hv hv' hle hs =>
      subst hv; subst hv'
      intro Q ℓ β τ_p v_c hr
      cases hr <;> simp_all
  | mutLoan hv hv' hle heq htarget hfuture =>
      subst hv; subst hv'
      intro Q ℓ β τ_p v_c hr
      cases hr <;> simp_all
  | virtualMutLoan hv hv' hle heq htarget hshared hfuture
      hcur hty _ ih _ _ =>
      subst hv; subst hv'
      intro Q ℓ β τ_p v_c hr
      cases hr with
      | virtualMutLoan hv hQ hr =>
          injection hv with _ _ hinner _ _
          subst hinner
          exact ih (by
            intro R k δ σ_p w hread
            exact h (Read.virtualMutLoan rfl rfl hread)) hr
      | _ => simp_all
  | shrLoan hv hv' hle hcur _ ih =>
      subst hv; subst hv'
      intro Q ℓ β τ_p v_c hr
      cases hr with
      | shrLoan hv hQ hr =>
          injection hv with _ _ hinner
          subst hinner
          exact ih (by
            intro R k δ σ_p w hread
            exact h (Read.shrLoan rfl rfl hread)) hr
      | _ => simp_all
  | box hv hv' hcur _ ih =>
      subst hv; subst hv'
      intro Q ℓ β τ_p v_c hr
      cases hr with
      | derefBox hv hQ hr =>
          injection hv with hinner
          subst hinner
          exact ih (by
            intro R k δ σ_p w hread
            exact h (Read.derefBox rfl rfl hread)) hr
      | _ => simp_all
  | pair hv hv' h₁ h₂ _ ih₁ _ ih₂ =>
      subst hv; subst hv'
      intro Q ℓ β τ_p v_c hr
      cases hr with
      | fieldFst hv hQ hr =>
          injection hv with hleft hright
          subst hleft; subst hright
          exact ih₁ (by
            intro R k δ σ_p w hread
            exact h (Read.fieldFst rfl rfl hread)) hr
      | fieldSnd hv hQ hr =>
          injection hv with hleft hright
          subst hleft; subst hright
          exact ih₂ (by
            intro R k δ σ_p w hread
            exact h (Read.fieldSnd rfl rfl hread)) hr
      | _ => simp_all
  | bot hv hv' hcur hforget hto hp hc _ ih _ _ =>
      subst hv; subst hv'
      intro Q ℓ β τ_p v_c hr
      cases hr with
      | bot hv hQ hr =>
          injection hv with hinner _
          injection hinner with hinner
          subst hinner
          exact ih h hr
      | _ => simp_all
  | botBotEmpty hv hv' hc =>
      subst hv; subst hv'
      intro Q ℓ β τ_p v_c hr
      cases hr <;> simp_all
  | botBotSameValue hv hv' hc hto hcompat =>
      subst hv; subst hv'
      intro Q ℓ β τ_p v_c hr
      cases hr with
      | bot hv hQ hr =>
          injection hv with hinner _
          injection hinner with hinner
          subst hinner
          exact h (Read.bot rfl rfl hr)
      | _ => simp_all
  | botBotValue hv hv' hc hcur hforget hto hp hcompat _ ih _ _ =>
      subst hv; subst hv'
      intro Q ℓ β τ_p v_c hr
      cases hr with
      | bot hv hQ hr =>
          injection hv with hinner _
          injection hinner with hinner
          subst hinner
          exact ih (by
            intro R k δ σ_p w hread
            exact h (Read.bot rfl rfl hread)) hr
      | _ => simp_all
  | mutLoanRight hv hv' hle hreg hshared hcur hty _ ih _ _ =>
      subst hv; subst hv'
      intro Q ℓ β τ_p v_c hr
      cases hr with
      | virtualMutLoan hv hQ hr =>
          injection hv with _ _ hinner _ _
          subst hinner
          exact ih h hr
      | _ => simp_all
  | shrLoanRight hv hv' hfresh hcur _ ih =>
      subst hv; subst hv'
      intro Q ℓ β τ_p v_c hr
      cases hr with
      | shrLoan hv hQ hr =>
          injection hv with _ _ hinner
          subst hinner
          exact ih h hr
      | _ => simp_all
-/

theorem Env.WellFormed.mutLoanLinked_of_envRead {Γ : LftCtx} {Ω : Env}
    {π : BC.Path} {v : Value}
    (hwf : Env.WellFormed Γ Ω) (hread : EnvRead Ω π v) :
    v.MutLoanLinked Γ := by
  intro Q ℓ α_s α τ_s τ_f hr
  obtain ⟨π_b, β, τ_p, v_c, τ_c, hEb, hto, hd, hrel⟩ :=
    hwf.mlToMb (hread.append hr)
  exact ⟨hrel.2.2.2.2.2.1, hrel.2.1, hrel.2.2.1⟩

theorem Env.WellFormed.mutBorrowLinked_of_envRead {Γ : LftCtx} {Ω : Env}
    {π : BC.Path} {v : Value}
    (hwf : Env.WellFormed Γ Ω) (hread : EnvRead Ω π v) :
    v.MutBorrowLinked Γ Ω := by
  intro Q ℓ β τ_p v_c hr
  obtain ⟨π_l, α_s, α, τ_s, τ_f, τ_c, hEl, _, _, hrel⟩ :=
    hwf.mbToMl (hread.append hr)
  exact ⟨π_l, α_s, α, τ_s, τ_f, hEl, hrel.2.2.2.2.1⟩

theorem Value.SharedBorrowLinked.consAnon {Γ : LftCtx} {Ω : Env} {v v₀ : Value}
    (h : v.SharedBorrowLinked Γ Ω) :
    v.SharedBorrowLinked Γ (Env.consAnon v₀ Ω) := by
  intro Q ℓ P α τ hread
  obtain ⟨π_l, π', β, v_l, v', hEl, hle, hpe, hsub⟩ := h hread
  exact ⟨⟨π_l.pos + 1, π_l.projs⟩, shiftPath π', β, v_l, v',
    (consAnon_envRead_succ (v := v₀)).mpr hEl, hle,
    by simpa [shiftPath] using hpe.consAnon (v₀ := v₀),
    hsub.consAnon v₀⟩

theorem ToBC.sharedSubtype_refl {Γ : LftCtx} {Ω : Env}
    {v : Value} {τ : BC.Value}
    (hto : ToBC v τ) (hshared : v.SharedBorrowLinked Γ Ω)
    (hvml : v.VmlLinked Γ)
    (hmut : v.MutLoanLinked Γ)
    (hborrow : v.MutBorrowLinked Γ Ω) :
    SharedSubtypeVT Γ Ω v τ := by
  induction hto with
  | lit hv hτ => exact .lit hv rfl hτ
  | pair hv hτ _ _ ih₁ ih₂ =>
      subst hv; subst hτ
      exact .pair rfl rfl
        (ih₁ (by
          intro Q ℓ P α τ hr
          exact hshared (Read.fieldFst rfl rfl hr)) (by
          intro Q α_s α w τ_s τ_f hr
          exact hvml (Read.fieldFst rfl rfl hr)) (by
          intro Q ℓ α_s α τ_s τ_f hr
          exact hmut (Read.fieldFst rfl rfl hr)) (by
          intro Q ℓ β τ_p v_c hr
          exact hborrow (Read.fieldFst rfl rfl hr)))
        (ih₂ (by
          intro Q ℓ P α τ hr
          exact hshared (Read.fieldSnd rfl rfl hr)) (by
          intro Q α_s α w τ_s τ_f hr
          exact hvml (Read.fieldSnd rfl rfl hr)) (by
          intro Q ℓ α_s α τ_s τ_f hr
          exact hmut (Read.fieldSnd rfl rfl hr)) (by
          intro Q ℓ β τ_p v_c hr
          exact hborrow (Read.fieldSnd rfl rfl hr)))
  | mutLoan hv hτ =>
      subst hv; subst hτ
      obtain ⟨hle, hreg, hs⟩ :=
        hmut (Read.base rfl rfl)
      exact .mutLoan rfl rfl hle hs
  | mutBorrow hv _ hτ ih =>
      subst hv; subst hτ
      obtain ⟨π_l, α_s, α, τ_s, τ_f, hEl, hle⟩ :=
        hborrow (Read.base rfl rfl)
      exact .mutBorrow rfl rfl hEl hle BC.Compat.refl
        (ih (by
          intro Q ℓ P α τ hr
          exact hshared (Read.derefMutBorrow rfl rfl hr)) (by
          intro Q α_s α w τ_s τ_f hr
          exact hvml (Read.derefMutBorrow rfl rfl hr)) (by
          intro Q ℓ α_s α τ_s τ_f hr
          exact hmut (Read.derefMutBorrow rfl rfl hr)) (by
          intro Q ℓ β τ_p v_c hr
          exact hborrow (Read.derefMutBorrow rfl rfl hr)))
  | virtualMutLoan hv hτ =>
      subst hv; subst hτ
      obtain ⟨hle, hreg, hshared⟩ := hvml (Read.base rfl rfl)
      exact .virtualMutLoan rfl rfl hle hshared
  | shrLoan hv _ hτ ih =>
      subst hv; subst hτ
      exact .shrLoan rfl rfl (BC.LftLe.refl rfl)
        (ih (by
          intro Q ℓ P α τ hr
          exact hshared (Read.shrLoan rfl rfl hr)) (by
          intro Q α_s α w τ_s τ_f hr
          exact hvml (Read.shrLoan rfl rfl hr)) (by
          intro Q ℓ α_s α τ_s τ_f hr
          exact hmut (Read.shrLoan rfl rfl hr)) (by
          intro Q ℓ β τ_p v_c hr
          exact hborrow (Read.shrLoan rfl rfl hr)))
  | shrBorrow hv hτ =>
      subst hv; subst hτ
      obtain ⟨π_l, π', β, v_l, v_a, hEl, hle, hpe, hrel⟩ :=
        hshared (Read.base rfl rfl)
      exact .shrBorrow rfl rfl hEl hpe hrel hle
  | box hv _ hτ ih =>
      subst hv; subst hτ
      exact .box rfl rfl (ih (by
        intro Q ℓ P α τ hr
        exact hshared (Read.derefBox rfl rfl hr)) (by
        intro Q α_s α w τ_s τ_f hr
        exact hvml (Read.derefBox rfl rfl hr)) (by
        intro Q ℓ α_s α τ_s τ_f hr
        exact hmut (Read.derefBox rfl rfl hr)) (by
        intro Q ℓ β τ_p v_c hr
        exact hborrow (Read.derefBox rfl rfl hr)))
  | bot hv hτ =>
      exact .botBot hv hτ BC.Compat.refl

def Capa.IsShared : Capa → Prop
  | .immut => True
  | .deref _ => True
  | _ => False

theorem Env.WellFormed.wellTyped_of_envRead_local
    {Γ : LftCtx} {Ω : Env} {π : BC.Path} {v : Value}
    (hwf : Env.WellFormed Γ Ω) (hread : EnvRead Ω π v) :
    WellTyped Γ Ω v := by
  cases hread with
  | base hlook hr =>
      obtain ⟨pr, hpr, hval⟩ := Option.map_eq_some_iff.mp hlook
      have hwt := hwf.bindingsWt pr (List.mem_of_getElem? hpr)
      rw [hval] at hwt
      exact WellTyped.read hwt hr

theorem WellTyped.bot_some_info {Γ : LftCtx} {Ω : Env}
    {v : Value} {τ : BC.Value}
    (h : WellTyped Γ Ω (.bot (some v) τ)) :
    ∃ τ_v, ToBC v τ_v ∧ BC.Compat τ_v τ ∧
      WellTyped Γ Ω v := by
  cases h with
  | bot hv hforget hcompat hwt =>
      injection hv
      subst_vars
      obtain ⟨τ_v, hto, hc⟩ := hcompat v (by simp)
      exact ⟨τ_v, hto, hc, hwt v (by simp)⟩
  | _ => simp_all

theorem PlaceEval.empty_toBC_compat {Γ Δ : LftCtx} {Ω : Env}
    (hwf : Env.WellFormed Γ Ω) (hvml : Env.VmlTyped Γ Ω)
    {π π' ρ : BC.Path} {v v' : Value} {P : Projs} {k : Capa}
    (hcap : k.IsShared)
    (hread : EnvRead Ω ρ v)
    (hP : P = [])
    (h : PlaceEval Δ Ω π v P k v' π') :
    BC.Compat v.toBC v'.toBC := by
  induction h generalizing ρ with
  | base hP hv =>
      subst hv
      exact BC.Compat.refl
  | enterSharedLoan hv hk _ ih =>
      subst hv
      exact BC.Compat.shrLoan rfl
        (ih hcap
          (hread.append (Read.shrLoan rfl rfl (Read.base rfl rfl))) hP)
  | enterVirtualMutLoan hv hallow _ ih =>
      subst hv
      have hc := ih hcap
        (hread.append
          (Read.virtualMutLoan rfl rfl (Read.base rfl rfl))) hP
      exact BC.Compat.mutLoan rfl
        (by
          exact BC.Compat.trans
            (BC.Compat.symm (hvml hread).toBCPartial.toCompat) hc)
  | enterVirtualBottom hv _ ih =>
      subst hv
      obtain ⟨τ_v, hto, hc_annot, hwt⟩ :=
        WellTyped.bot_some_info (hwf.wellTyped_of_envRead_local hread)
      have hc := ih hcap
        (hread.append (Read.bot rfl rfl (Read.base rfl rfl))) hP
      rw [← hto.toBC_eq] at hc_annot
      exact BC.Compat.bot rfl (BC.Compat.trans (BC.Compat.symm hc_annot) hc)
  | derefBox hv hprojs _ ih => simp_all
  | derefMutBorrow hv hprojs hallow _ ih => simp_all
  | derefMutBorrowDerefCapa hv hprojs hread hle _ ih => simp_all
  | derefShrBorrow hv hread_l hPk hallow _ ih => simp_all
  | fieldFst hv hprojs _ ih => simp_all
  | fieldSnd hv hprojs _ ih => simp_all
theorem PlaceEval.outputs_toBC_compat
    {Γ Δ₁ Δ₂ : LftCtx} {Ω : Env}
    (hwf : Env.WellFormed Γ Ω) (hvml : Env.VmlTyped Γ Ω)
    {π π₁ π₂ ρ : BC.Path} {v v₁ v₂ : Value} {P : Projs}
    {k₁ k₂ : Capa}
    (hcap₁ : k₁.IsShared) (hcap₂ : k₂.IsShared)
    (hread : EnvRead Ω ρ v)
    (h₁ : PlaceEval Δ₁ Ω π v P k₁ v₁ π₁)
    (h₂ : PlaceEval Δ₂ Ω π v P k₂ v₂ π₂) :
    BC.Compat v₁.toBC v₂.toBC := by
  induction h₁ generalizing ρ v₂ π₂ k₂ with
  | base hP hv =>
      subst hP; subst hv
      exact PlaceEval.empty_toBC_compat hwf hvml hcap₂ hread rfl h₂
  | derefBox hv hP _ ih =>
      subst hP
      cases h₂ with
      | derefBox hv₂ hP₂ hinner =>
          injection hP₂ with eQ
          injection hv.symm.trans hv₂
          subst_vars
          exact ih hcap₁ hcap₂
            (hread.append (Read.derefBox rfl rfl (Read.base rfl rfl)))
            hinner
      | _ => simp_all
  | derefMutBorrow hv hP hallow _ ih =>
      subst hP
      cases h₂ with
      | derefMutBorrow hv₂ hP₂ hallow₂ hinner =>
          injection hP₂ with eQ
          injection hv.symm.trans hv₂
          subst_vars
          exact ih hcap₁ hcap₂
            (hread.append
              (Read.derefMutBorrow rfl rfl (Read.base rfl rfl)))
            hinner
      | derefMutBorrowDerefCapa hv₂ hP₂ hk₂ hloan₂ hle₂ hinner =>
          injection hP₂ with eQ
          injection hv.symm.trans hv₂
          subst_vars
          exact ih hcap₁ hcap₂
            (hread.append
              (Read.derefMutBorrow rfl rfl (Read.base rfl rfl)))
            hinner
      | _ => simp_all
  | derefMutBorrowDerefCapa hv hP hk hloan hle _ ih =>
      subst hP
      cases h₂ with
      | derefMutBorrow hv₂ hP₂ hallow₂ hinner =>
          injection hP₂ with eQ
          injection hv.symm.trans hv₂
          subst_vars
          exact ih hcap₁ hcap₂
            (hread.append
              (Read.derefMutBorrow rfl rfl (Read.base rfl rfl)))
            hinner
      | derefMutBorrowDerefCapa hv₂ hP₂ hk₂ hloan₂ hle₂ hinner =>
          injection hP₂ with eQ
          injection hv.symm.trans hv₂
          subst_vars
          exact ih hcap₁ hcap₂
            (hread.append
              (Read.derefMutBorrow rfl rfl (Read.base rfl rfl)))
            hinner
      | _ => simp_all
  | derefShrBorrow hv hloan hPk hallow _ ih =>
      cases h₂ with
      | derefShrBorrow hv₂ hloan₂ hPk₂ hallow₂ hinner =>
          injection hv.symm.trans hv₂
          subst_vars
          have hπ := hwf.slUnique hloan hloan₂
          subst hπ
          have hloanEq := EnvRead.det hloan hloan₂
          injection hloanEq
          subst_vars
          exact ih hcap₁ hcap₂
            (hloan.append (Read.shrLoan rfl rfl (Read.base rfl rfl)))
            hinner
      | _ => simp_all
  | enterSharedLoan hv hk hinner₁ ih =>
      cases h₂ with
      | base hP hv₂ =>
          subst hP; subst hv₂
          exact BC.Compat.symm
            (PlaceEval.empty_toBC_compat hwf hvml hcap₁ hread
              rfl (.enterSharedLoan hv hk hinner₁))
      | enterSharedLoan hv₂ hk₂ hinner =>
          injection hv.symm.trans hv₂
          subst_vars
          exact ih hcap₁ hcap₂
            (hread.append (Read.shrLoan rfl rfl (Read.base rfl rfl)))
            hinner
      | _ => simp_all
  | enterVirtualMutLoan hv hallow hinner₁ ih =>
      cases h₂ with
      | base hP hv₂ =>
          subst hP; subst hv₂
          exact BC.Compat.symm
            (PlaceEval.empty_toBC_compat hwf hvml hcap₁ hread
              rfl (.enterVirtualMutLoan hv hallow hinner₁))
      | enterVirtualMutLoan hv₂ hallow₂ hinner =>
          injection hv.symm.trans hv₂
          subst_vars
          exact ih hcap₁ hcap₂
            (hread.append
              (Read.virtualMutLoan rfl rfl (Read.base rfl rfl)))
            hinner
      | _ => simp_all
  | enterVirtualBottom hv hinner₁ ih =>
      cases h₂ with
      | base hP hv₂ =>
          subst hP; subst hv₂
          exact BC.Compat.symm
            (PlaceEval.empty_toBC_compat hwf hvml hcap₁ hread
              rfl (.enterVirtualBottom hv hinner₁))
      | enterVirtualBottom hv₂ hinner =>
          injection hv.symm.trans hv₂ with eopt eτ
          injection eopt with ev
          subst_vars
          exact ih hcap₁ hcap₂
            (hread.append (Read.bot rfl rfl (Read.base rfl rfl)))
            hinner
      | _ => simp_all
  | fieldFst hv hP _ ih =>
      subst hP
      cases h₂ with
      | fieldFst hv₂ hP₂ hinner =>
          injection hP₂ with eQ
          injection hv.symm.trans hv₂
          subst_vars
          exact ih hcap₁ hcap₂
            (hread.append (Read.fieldFst rfl rfl (Read.base rfl rfl)))
            hinner
      | _ => simp_all
  | fieldSnd hv hP _ ih =>
      subst hP
      cases h₂ with
      | fieldSnd hv₂ hP₂ hinner =>
          injection hP₂ with eQ
          injection hv.symm.trans hv₂
          subst_vars
          exact ih hcap₁ hcap₂
            (hread.append (Read.fieldSnd rfl rfl (Read.base rfl rfl)))
            hinner
      | _ => simp_all

private theorem ctxLeTrans {Γ Δ Θ : LftCtx}
    (hΓΔ : BC.Ctx.Le Γ Δ) (hΔΘ : BC.Ctx.Le Δ Θ) :
    BC.Ctx.Le Γ Θ :=
  ⟨fun _ h => hΔΘ.1 (hΓΔ.1 h),
    fun x h => hΔΘ.lftDead (hΓΔ.2 x h)⟩

private theorem ctxLeRefl (Γ : LftCtx) : BC.Ctx.Le Γ Γ :=
  ⟨fun _ h => h, fun _ h => BC.LftDead.mem h⟩
theorem SharedSubtypeVT.toCompat_of_invariant
    {Γ Δ : LftCtx} {Ω : Env} {ρ : BC.Path} {v : Value}
    {τ : BC.Value}
    (hwf : Env.WellFormed Γ Ω) (hlink : Env.VmlLinked Γ Ω)
    (hvml : Env.VmlTyped Γ Ω) (hΓΔ : BC.Ctx.Le Γ Δ)
    (hread : EnvRead Ω ρ v) (h : SharedSubtypeVT Δ Ω v τ) :
    BC.Compat v.toBC τ := by
  induction h generalizing ρ with
  | lit hv hτ hty =>
      subst hv; subst hτ; subst hty
      exact BC.Compat.refl
  | pair hv hτ h₁ h₂ ih₁ ih₂ =>
      subst hv; subst hτ
      exact .pair rfl rfl
        (ih₁ hwf hlink hvml hΓΔ
          (hread.append (Read.fieldFst rfl rfl (Read.base rfl rfl))))
        (ih₂ hwf hlink hvml hΓΔ
          (hread.append (Read.fieldSnd rfl rfl (Read.base rfl rfl))))
  | mutBorrow hv hτ hEl hge hp hcur ih =>
      subst hv; subst hτ
      exact .mutBorrow rfl rfl
        (ih hwf hlink hvml hΓΔ
          (hread.append (Read.derefMutBorrow rfl rfl (Read.base rfl rfl))))
  | @shrBorrow _ _ _ _ ℓ P α α' β τ_b τ' π π' v_l v'
      hv hτ hEl hpe hinner hle ih =>
      subst hv; subst hτ
      obtain ⟨π_l, π₀, β₀, v_l₀, v₀, hEl₀, _, _, hpe₀,
          hview₀, hc₀⟩ := hwf.sbToSl hread
      have hπ := hwf.slUnique hEl hEl₀
      rw [hπ] at hEl₀ hpe₀
      have hloanEq := EnvRead.det hEl hEl₀
      injection hloanEq
      subst_vars
      have hroot :=
        hEl.append (Read.shrLoan rfl rfl (Read.base rfl rfl))
      have hout :=
        PlaceEval.outputs_toBC_compat (k₁ := .deref β)
          (k₂ := .deref α) hwf hvml (by trivial) (by trivial)
          hroot hpe hpe₀
      obtain ⟨_, hread_out⟩ := hpe.envRead_output hroot
      have hinnerCompat := ih hwf hlink hvml hΓΔ hread_out
      exact .shrBorrow rfl rfl
        (BC.Compat.trans (BC.Compat.symm hc₀)
          (BC.Compat.trans (BC.Compat.symm hout) hinnerCompat))
  | @mutLoan _ _ _ _ ℓ α_s α β τ_s τ_f τ' hv hτ hle hs =>
      subst hv; subst hτ
      obtain ⟨π_b, β_b, τ_p, v_c, τ_c, hEb, hto, hdisj, hrel⟩ :=
        hwf.mlToMb hread
      have hc : BC.Compat τ_f τ' :=
        BC.Compat.trans (BC.Compat.symm hrel.2.2.1.toCompat) hs.toCompat
      exact .mutLoan rfl
        (BC.Compat.symm (.mutLoan rfl (BC.Compat.symm hc)))
  | @virtualMutLoan _ _ _ _ α_s α β v_inner τ_s τ_f τ'
      hv hτ hle hs =>
      subst hv; subst hτ
      obtain ⟨_, _, hshared⟩ := hlink hread
      have hc : BC.Compat τ_f τ' :=
        BC.Compat.trans (BC.Compat.symm hshared.toCompat) hs.toCompat
      exact .mutLoan rfl
        (BC.Compat.symm (.mutLoan rfl (BC.Compat.symm hc)))
  | @virtualMutLoanSkip _ _ _ _ α_s α v_inner τ_s τ_f
      hv hinner ih =>
      subst hv
      have hfuture : BC.Compat v_inner.toBC τ_f :=
        (hvml hread).toBCPartial.toCompat
      have hinnerCompat := ih hwf hlink hvml hΓΔ
        (hread.append (Read.virtualMutLoan rfl rfl (Read.base rfl rfl)))
      exact .mutLoan rfl
        (BC.Compat.trans (BC.Compat.symm hfuture) hinnerCompat)
  | virtualMutLoanDeadLeft hv hd hs =>
      subst hv
      obtain ⟨_, _, hshared⟩ := hlink hread
      exact .mutLoan rfl
        (BC.Compat.trans (BC.Compat.symm hshared.toCompat) hs.toCompat)
  | shrLoan hv hτ hle hinner ih =>
      subst hv; subst hτ
      have hc := ih hwf hlink hvml hΓΔ
        (hread.append (Read.shrLoan rfl rfl (Read.base rfl rfl)))
      exact .shrLoan rfl
        (BC.Compat.symm (.shrLoan rfl (BC.Compat.symm hc)))
  | box hv hτ hinner ih =>
      subst hv; subst hτ
      exact .box rfl rfl
        (ih hwf hlink hvml hΓΔ
          (hread.append (Read.derefBox rfl rfl (Read.base rfl rfl))))
  | botBot hv hτ hc =>
      subst hv; subst hτ
      exact BC.Compat.ofShape (by
        simpa [Value.toBC, BC.Value.shape] using hc.toShape)
  | @botEnter _ _ _ _ v_inner τ₀ hv hinner ih =>
      subst hv
      have hwt := hwf.wellTyped_of_envRead_local hread
      obtain ⟨τ_v, hto, hc₀, _⟩ := hwt.bot_some_info
      have heq : v_inner.toBC = τ_v := ToBC.det (ToBC.total _) hto
      have hinnerCompat := ih hwf hlink hvml hΓΔ
        (hread.append (Read.bot rfl rfl (Read.base rfl rfl)))
      exact .bot rfl
        (BC.Compat.trans (by simpa [heq] using BC.Compat.symm hc₀)
          hinnerCompat)
  | @bot _ _ v τ τ_v τ_b hτ hinner hc ih =>
      subst hτ
      have hinnerCompat := ih hwf hlink hvml hΓΔ hread
      exact BC.Compat.symm (.bot rfl
        (BC.Compat.symm (BC.Compat.trans hinnerCompat hc)))
  | mutBorrowDeadRight hτ hinner hd hc ih =>
      subst hτ
      exact BC.Compat.trans (ih hwf hlink hvml hΓΔ hread) hc
  | shrBorrowDeadRight hτ hinner hd hc ih =>
      subst hτ
      exact BC.Compat.trans (ih hwf hlink hvml hΓΔ hread) hc
  | @mutLoanDeadLeft _ _ _ _ ℓ α_s α τ_s τ_f hv hd hs =>
      subst hv
      obtain ⟨π_b, β_b, τ_p, v_c, τ_c, hEb, hto, hdisj, hrel⟩ :=
        hwf.mlToMb hread
      exact .mutLoan rfl
        (BC.Compat.trans (BC.Compat.symm hrel.2.2.1.toCompat) hs.toCompat)
  | shrLoanLeft hv hinner ih =>
      subst hv
      exact .shrLoan rfl
        (ih hwf hlink hvml hΓΔ
          (hread.append (Read.shrLoan rfl rfl (Read.base rfl rfl))))
  | @mutLoanRight Δ Ω v τ α τ' hτ hinner ih =>
      subst hτ
      have hbaseKill : BC.Ctx.Le Γ (Δ.kill α) :=
        ctxLeTrans (BC.Ctx.Le.kill_self Γ α) (hΓΔ.kill α)
      have hc := ih hwf hlink hvml hbaseKill hread
      exact BC.Compat.symm (.mutLoan rfl (BC.Compat.symm hc))
  | shrLoanDeadRight hτ hd hinner ih =>
      subst hτ
      have hc := ih hwf hlink hvml hΓΔ hread
      exact BC.Compat.symm (.shrLoan rfl (BC.Compat.symm hc))
theorem WellTyped.pair_inv {Γ : LftCtx} {Ω : Env}
    {v₁ v₂ : Value}
    (h : WellTyped Γ Ω (.pair v₁ v₂)) :
    WellTyped Γ Ω v₁ ∧ WellTyped Γ Ω v₂ := by
  cases h <;> simp_all

theorem wf_consAnon_copyShape {Γ : LftCtx} {Ω : Env} {v : Value}
    (hwf : Env.WellFormed Γ Ω) (hshape : v.CopyShape)
    (hlinked : v.SharedBorrowLinked Γ Ω)
    (hlink : Env.VmlLinked Γ Ω) (hvml : Env.VmlTyped Γ Ω)
    (hwt : WellTyped Γ Ω v) (hal : Value.AllLive Γ v) :
    Env.WellFormed Γ (Env.consAnon v Ω) := by
  induction hshape generalizing Ω with
  | lit =>
      exact wf_consAnon_loanFree hwf rfl hwt hal
  | shrBorrow =>
      apply wf_consAnon_shrBorrow_existing hwf hal
      obtain ⟨π_l, π', β, v_l, v', hEl, hle, hpe, hsub⟩ :=
        hlinked (Read.base rfl rfl)
      have hroot := hEl.append
        (Read.shrLoan rfl rfl (Read.base rfl rfl))
      obtain ⟨ρ, hread⟩ := hpe.envRead_output hroot
      exact ⟨π_l, π', β, v_l, v', hEl, hle, hpe,
        hsub, hsub.toCompat_of_invariant hwf hlink hvml
          (ctxLeRefl Γ) hread⟩
  | @pair v₁ v₂ hs₁ hs₂ ih₁ ih₂ =>
      obtain ⟨hwt₁, hwt₂⟩ := hwt.pair_inv
      have hal₁ := hal.1
      have hal₂ := hal.2
      have hlinked₁ : v₁.SharedBorrowLinked Γ Ω := by
        intro Q ℓ P α τ hread
        exact hlinked (Read.fieldFst rfl rfl hread)
      have hlink₁ : Env.VmlLinked Γ (Env.consAnon v₁ Ω) :=
        Env.VmlLinked.consAnon_noVml hlink hs₁.noVml
      have hvml₁ : Env.VmlTyped Γ (Env.consAnon v₁ Ω) :=
        Env.VmlTyped.consAnon_noVml (Γ := Γ) hvml hs₁.noVml
          (hs₁.loans_subset_env hlinked₁)
      have hwf₁ := ih₁ hwf hlinked₁ hlink hvml hwt₁ hal₁
      have hlinked₂ : v₂.SharedBorrowLinked Γ (Env.consAnon v₁ Ω) := by
        apply Value.SharedBorrowLinked.consAnon
        intro Q ℓ P α τ hread
        exact hlinked (Read.fieldSnd rfl rfl hread)
      have hwt₂' : WellTyped Γ (Env.consAnon v₁ Ω) v₂ :=
        hwt₂.mapEnv
          (Env.mutLoansInto_consAnon_subset
            (hs₁.loans_subset_env hlinked₁))
      have hwf₂ := ih₂ hwf₁ hlinked₂ hlink₁ hvml₁ hwt₂' hal₂
      exact wf_pair_of_stack hwf₂
theorem Value.SharedBorrowLinked.shrBorrow_of_read {Γ : LftCtx} {Ω : Env}
    {ρ : BC.Path} {ℓ : LoanId} {P : Projs} {α β : Lifetime} {τ τ_b : BC.Value}
    (hwf : Env.WellFormed Γ Ω)
    (hread : EnvRead Ω ρ (.shrBorrow ℓ P α τ))
    (hle : BC.LftLe Γ β α) (hsub : BC.SharedSubtype Γ τ τ_b) :
    Value.SharedBorrowLinked Γ Ω (.shrBorrow ℓ P β τ_b) := by
  intro Q k R γ σ hr
  cases hr with
  | base hQ hv =>
      subst hQ
      injection hv with hk hR hγ hσ
      subst hk; subst hR; subst hγ; subst hσ
      obtain ⟨π_l, π', δ, v_l, v', hEl, hd, hle', hpe, hsub'⟩ :=
        hwf.sbToSl hread
      exact ⟨π_l, π', δ, v_l, v', hEl, BC.LftLe.trans hle hle',
        hpe.deref_mono hle,
        SharedSubtypeVT.trans hsub'.1 hsub⟩
  | derefBox hv _ _ => simp at hv
  | derefMutBorrow hv _ _ => simp at hv
  | virtualMutLoan hv _ _ => simp at hv
  | bot hv _ _ => simp at hv
  | shrLoan hv _ _ => simp at hv
  | fieldFst hv _ _ => simp at hv
  | fieldSnd hv _ _ => simp at hv

theorem hasType_shrBorrow_shape {Γ : LftCtx} {Ω : Env}
    {v : Value} {β : Lifetime} {τ_b : BC.Value}
    (hwf : LftCtxWellFormed Γ) (hal : Value.AllLive Γ v) (hβ : BC.LftLive Γ β)
    (h : HasType Γ Ω v (.shrBorrow β τ_b)) :
    ∃ ℓ P α τ, v = .shrBorrow ℓ P α τ ∧
      BC.LftGe Γ α β ∧ BC.SharedSubtype Γ τ τ_b := by
  cases h with
  | intro hsub hto =>
    obtain ⟨ℓ, P, htarget⟩ := toBC_shrBorrow_inv hto
    cases hsub
    case refl he =>
      subst_vars
      exact ⟨ℓ, P, β, τ_b, rfl,
        BC.LftLe.refl rfl, BC.SharedSubtype.refl rfl⟩
    case shrBorrow hle hss hsource htarget' =>
      injection htarget'.symm.trans htarget with _ _ eβ eτ
      subst eβ
      subst eτ
      exact ⟨_, _, _, _, hsource, hle, hss⟩
    case mutBorrow => simp_all
    case mutLoan => simp_all
    case virtualMutLoan => simp_all
    case shrLoan => simp_all
    case box => simp_all
    case pair => simp_all
    case bot => simp_all
    case botBotEmpty => simp_all
    case botBotSameValue hc htoInner hcompatInner hsource htarget' =>
      have hfalse := htarget.symm.trans htarget'
      simp at hfalse
    case botBotValue => simp_all
    case mutLoanRight => simp_all
    case shrLoanRight => simp_all
/-
  obtain ⟨σ, hto, hsub⟩ := h
  cases hsub with
  | refl heq =>
      subst heq
      obtain ⟨ℓ, P, hv⟩ := toBC_shrBorrow_inv hto
      exact ⟨ℓ, P, β, τ_b, hv, BC.LftLe.refl rfl, BC.SharedSubtype.refl rfl⟩
  | shrBorrow hσ htarget hle hss =>
      injection htarget with hβ hτ
      subst hβ; subst hτ; subst hσ
      obtain ⟨ℓ, P, hv⟩ := toBC_shrBorrow_inv hto
      exact ⟨ℓ, P, _, _, hv, hle, hss⟩
  | mutLoanDeadLeft hσ _ hdead _ =>
      subst hσ
      rcases toBC_mutLoan_inv hto with ⟨_, _, _, hv⟩ | ⟨_, hv⟩
      · subst hv; exact absurd hal.2.1 (lftDead_not_live hwf hdead)
      · rcases hv with ⟨_, _, hv⟩
        subst hv
        exact absurd hal.2.1 (lftDead_not_live hwf hdead)
  | shrLoanDeadLeft hσ _ hdead _ =>
      subst hσ
      obtain ⟨_, _, hv, _⟩ := toBC_shrLoan_inv hto
      subst hv
      exact absurd hal.1 (lftDead_not_live hwf hdead)
  | mutBorrow _ htarget _ _ _ => simp at htarget
  | mutLoan _ htarget _ _ => simp at htarget
  | shrLoan _ htarget _ _ => simp at htarget
  | box _ htarget _ => simp at htarget
  | pair _ htarget _ _ => simp at htarget
  | bot _ htarget _ _ => simp at htarget
  | mutBorrowDeadRight htarget _ _ _ => cases htarget
  | shrBorrowDeadRight htarget hdead _ _ =>
      injection htarget with hβ' hτ
      subst hβ'
      subst hτ
      exact absurd hβ (lftDead_not_live hwf hdead)
  | mutLoanRight _ htarget _ => simp at htarget
  | shrLoanRight _ htarget _ => simp at htarget

/-- Copy the actual LLBC^α value first, then explicitly retarget the copy to the exact BC result.
    The result contains only literals, pairs, and shared borrows, and every copied shared borrow
    remains linked to its original shared loan in `Ω`. -/
-/
theorem copy_value_toBC {Γ : LftCtx} {Ω : Env} {ρ : BC.Path}
    {Λ : Finset LoanId} {v : Value} {τ τ' : BC.Value}
    (hwf : Env.WellFormed Γ Ω) (hread : EnvRead Ω ρ v) (hal : Value.AllLive Γ v)
    (hvalid : v.loanSet ⊆ Λ) (hty : HasType Γ Ω v τ)
    (hcp : BC.Copy τ τ')
    (hal' : BCValueAllLive Γ τ') :
    ∃ v' v_c, Copy Γ Ω v v' ∧ Subtype Γ Ω Λ v' v_c ∧
      ToBC v_c τ' ∧
      v_c.NoVml ∧ WellTyped Γ Ω v_c ∧ Value.AllLive Γ v_c ∧
      v_c.CopyShape ∧ v_c.SharedBorrowLinked Γ Ω := by
  induction hcp generalizing Λ v ρ with
  | lit he he' =>
      subst he; subst he'
      obtain ⟨lv, hv, hty_lit⟩ := canonical_forms_lit hwf.lftWf hal hty
      subst v
      exact ⟨.lit lv, .lit lv, Copy.lit rfl rfl, Subtype.refl rfl,
        ToBC.lit rfl (by simpa [BC.Literal.Val.toType] using hty_lit.symm), Value.NoVml.lit,
        WellTyped.lit rfl, trivial, .lit, by
          intro Q k P α τ hr
          cases hr <;> simp_all⟩
  | @shrBorrow source target β τ_b he he' =>
      subst he; subst he'
      obtain ⟨ℓ, P, α, τ, hv, hle, hss⟩ :=
        hasType_shrBorrow_shape hwf.lftWf hal hal'.1 hty
      subst hv
      obtain ⟨π_l, π', γ, v_l, v_a, hEl, hd, hle_l, hpe, hrel⟩ :=
        hwf.sbToSl hread
      have hrel' := hrel.1.trans hss
      exact ⟨.shrBorrow ℓ P β τ_b, .shrBorrow ℓ P β τ_b,
        Copy.shrBorrow rfl rfl hEl hpe.deref_to_immut hrel'
          (BC.LftLe.trans hle hle_l),
        Subtype.refl rfl,
        ToBC.shrBorrow rfl rfl, Value.NoVml.shrBorrow, WellTyped.shrBorrow rfl, hal',
        .shrBorrow, Value.SharedBorrowLinked.shrBorrow_of_read hwf hread hle hss⟩
  | pair he he' hcp₁ hcp₂ ih₁ ih₂ =>
      subst he; subst he'
      obtain ⟨v₁, v₂, hv, hty₁, hty₂, hal₁, hal₂⟩ :=
        hasType_pair_inv hwf.lftWf hal hty
      subst hv
      have hread₁ : EnvRead Ω ⟨ρ.pos, ρ.projs ++ [.fst]⟩ v₁ :=
        hread.append (Read.fieldFst rfl rfl (Read.base rfl rfl))
      have hread₂ : EnvRead Ω ⟨ρ.pos, ρ.projs ++ [.snd]⟩ v₂ :=
        hread.append (Read.fieldSnd rfl rfl (Read.base rfl rfl))
      have hvalid₁ : v₁.loanSet ⊆ Λ := by
        intro ℓ hmem
        exact hvalid (by rw [Value.loanSet_pair]; exact Finset.mem_union.mpr (Or.inl hmem))
      have hvalid₂ : v₂.loanSet ⊆ Λ := by
        intro ℓ hmem
        exact hvalid (by rw [Value.loanSet_pair]; exact Finset.mem_union.mpr (Or.inr hmem))
      obtain ⟨v₁', v_c₁, hcopy₁, hsub₁, hto₁, hnv₁, hwt₁, halc₁, hshape₁, hlink₁⟩ :=
        ih₁ hread₁ hal₁ hvalid₁ hty₁ hal'.1
      have hvalid₂' : v₂.loanSet ⊆ Λ ∪ v_c₁.loanSet :=
        Finset.Subset.trans hvalid₂ Finset.subset_union_left
      obtain ⟨v₂', v_c₂, hcopy₂, hsub₂, hto₂, hnv₂, hwt₂, halc₂, hshape₂, hlink₂⟩ :=
        ih₂ hread₂ hal₂ hvalid₂' hty₂ hal'.2
      exact ⟨.pair v₁' v₂', .pair v_c₁ v_c₂,
        Copy.pair rfl rfl hcopy₁ hcopy₂, Subtype.pair rfl rfl hsub₁ hsub₂,
        ToBC.pair rfl rfl hto₁ hto₂, hnv₁.pair hnv₂,
        WellTyped.pair rfl hwt₁ hwt₂, ⟨halc₁, halc₂⟩, .pair hshape₁ hshape₂, by
          intro Q k P α τ hr
          cases hr with
          | base _ hv => simp at hv
          | fieldFst hv _ hrd =>
              injection hv with e₁ e₂
              subst e₁; subst e₂
              exact hlink₁ hrd
          | fieldSnd hv _ hrd =>
              injection hv with e₁ e₂
              subst e₁; subst e₂
              exact hlink₂ hrd
          | derefBox hv _ _ => simp at hv
          | derefMutBorrow hv _ _ => simp at hv
          | virtualMutLoan hv _ _ => simp at hv
          | bot hv _ _ => simp at hv
          | shrLoan hv _ _ => simp at hv⟩
  | shrLoan he hcp_inner ih =>
      subst he
      cases hty with
      | intro hsub hto =>
        obtain ⟨ℓ, v_inner, htarget, hto_inner⟩ :=
          toBC_shrLoan_inv hto
        cases hsub
        case refl heq =>
          subst_vars
          have hreadInner :
              EnvRead Ω ⟨ρ.pos, ρ.projs ++ [.loan]⟩ v_inner :=
            hread.append (Read.shrLoan rfl rfl (Read.base rfl rfl))
          have hvalidInner : v_inner.loanSet ⊆ Λ := by
            intro k hmem
            exact hvalid (by
              rw [Value.loanSet_shrLoan]
              exact Finset.mem_insert.mpr (Or.inr hmem))
          obtain ⟨v', v_c, hcopy, hsub, hto, hnv, hwt,
              halc, hshape, hlink⟩ :=
            ih hreadInner hal.2 hvalidInner
              (.intro (.refl rfl) hto_inner) hal'
          exact ⟨v', v_c, Copy.shrLoan rfl hcopy, hsub, hto,
            hnv, hwt, halc, hshape, hlink⟩
        case shrLoan hle hcur hsource htarget' =>
          injection htarget'.symm.trans htarget with eℓ eα einner
          subst einner
          subst v
          have hreadInner :=
            hread.append (Read.shrLoan rfl rfl (Read.base rfl rfl))
          obtain ⟨v', v_c, hcopy, hsub, hto, hnv, hwt,
              halc, hshape, hlink⟩ :=
            ih hreadInner hal.2 (by
              intro k hmem
              exact hvalid (by
                rw [Value.loanSet_shrLoan]
                exact Finset.mem_insert.mpr (Or.inr hmem)))
              (.intro hcur hto_inner) hal'
          exact ⟨v', v_c, Copy.shrLoan rfl hcopy, hsub, hto,
            hnv, hwt, halc, hshape, hlink⟩
        case shrLoanRight hfresh hcur hsource htarget' =>
          injection htarget'.symm.trans htarget with eℓ eα einner
          subst einner
          subst v
          obtain ⟨v', v_c, hcopy, hsub, hto, hnv, hwt,
              halc, hshape, hlink⟩ :=
            ih hread hal hvalid
              (.intro (hcur.anti (Finset.subset_insert _ _)) hto_inner)
              hal'
          exact ⟨v', v_c, hcopy, hsub, hto, hnv, hwt,
            halc, hshape, hlink⟩
        case mutBorrow => simp_all
        case shrBorrow => simp_all
        case mutLoan => simp_all
        case virtualMutLoan => simp_all
        case box => simp_all
        case pair => simp_all
        case bot => simp_all
        case botBotEmpty => simp_all
        case botBotSameValue => subst_vars; simp_all
        case botBotValue => simp_all
        case mutLoanRight => simp_all

/-
theorem copy_value_shared {Γ : LftCtx} {Ω : Env} {ρ : BC.Path}
    {Λ : Finset LoanId} {v : Value} {σ τ τ' : BC.Value}
    (hwf : Env.WellFormed Γ Ω) (hread : EnvRead Ω ρ v)
    (hal : Value.AllLive Γ v) (hvalid : v.loanSet ⊆ Λ)
    (hto : ToBC v σ) (hss : BC.SharedSubtype Γ σ τ)
    (halτ : BC.Value.AllLive Γ τ) (hcp : BC.Copy τ τ') :
    ∃ v' v_c, Copy Γ Ω v v' ∧ Subtype Γ Λ v' v_c ∧ ToBC v_c τ' ∧
      v_c.NoVml ∧ WellTyped Γ v_c ∧ Value.AllLive Γ v_c ∧
      v_c.CopyShape ∧ v_c.SharedBorrowLinked Γ Ω := by
  induction hss generalizing Λ v ρ τ' with
  | refl heq =>
      subst heq
      exact copy_value_toBC hwf hread hal hvalid
        ⟨_, hto, BC.Subtype.refl rfl⟩ hcp (bcCopy_allLive hcp halτ)
  | mutBorrow hv htarget hle hcompat hcur ih =>
      cases hcp <;> simp_all
  | shrBorrow hv htarget hle hinner =>
      cases hcp with
      | shrBorrow hcopy_src hcopy_dst =>
          subst hcopy_src
          subst τ'
          injection htarget with hβ hτ
          subst hβ; subst hτ
          subst hv
          obtain ⟨ℓ, P, hveq⟩ := toBC_shrBorrow_inv hto
          subst hveq
          obtain ⟨π_l, π', γ, v_l, v_a, hEl, hd, hle_l, hpe, hrel⟩ :=
            hwf.sbToSl hread
          have hrel' := hrel.trans hinner
          exact ⟨.shrBorrow ℓ P _ _, .shrBorrow ℓ P _ _,
            Copy.shrBorrow rfl rfl hEl hpe hrel'
              (BC.LftLe.trans hle hle_l),
            Subtype.refl rfl,
            ToBC.shrBorrow rfl rfl, Value.NoVml.shrBorrow,
            WellTyped.shrBorrow rfl, halτ, .shrBorrow,
            Value.SharedBorrowLinked.shrBorrow_of_read hwf hread hle hinner⟩
      | lit hsrc _ => simp_all
      | pair hsrc _ _ _ => simp_all
      | shrLoan hsrc _ => simp_all
  | mutLoan hv htarget hle hinner ih =>
      cases hcp <;> simp_all
  | shrLoan hv htarget hle hinner ih =>
      cases hcp with
      | shrLoan hcopy_src hcp_inner =>
          subst hcopy_src
          injection htarget with hβ hτ
          subst hβ; subst hτ
          subst hv
          obtain ⟨ℓ, v_inner, hveq, hto_inner⟩ := toBC_shrLoan_inv hto
          subst hveq
          have hread_inner : EnvRead Ω ⟨ρ.pos, ρ.projs ++ [BC.PathElem.loan]⟩ v_inner :=
            hread.append (Read.shrLoan rfl rfl (Read.base rfl rfl))
          have hvalid_inner : v_inner.loanSet ⊆ Λ := by
            intro k hk
            exact hvalid (by
              rw [Value.loanSet_shrLoan]
              exact Finset.mem_insert.mpr (Or.inr hk))
          obtain ⟨v', v_c, hcopy, hsub, hto_c, hnv, hwt, halc, hshape, hlinked⟩ :=
            ih hwf hread_inner hal.2 hvalid_inner hto_inner halτ.2 hcp_inner
          exact ⟨v', v_c, Copy.shrLoan rfl hcopy, hsub, hto_c, hnv, hwt, halc,
            hshape, hlinked⟩
      | lit hsrc _ => simp_all
      | shrBorrow hsrc _ => simp_all
      | pair hsrc _ _ _ => simp_all
  | box hv htarget hinner ih =>
      cases hcp <;> simp_all
  | pair hv htarget h₁ h₂ ih₁ ih₂ =>
      cases hcp with
      | pair hcopy_src hcopy_dst hcp₁ hcp₂ =>
          subst hcopy_src
          subst τ'
          injection htarget with ht₁ ht₂
          subst ht₁; subst ht₂
          subst hv
          obtain ⟨v₁, v₂, hveq, hto₁, hto₂⟩ := toBC_pair_inv hto
          subst hveq
          have hread₁ : EnvRead Ω ⟨ρ.pos, ρ.projs ++ [BC.PathElem.fst]⟩ v₁ :=
            hread.append (Read.fieldFst rfl rfl (Read.base rfl rfl))
          have hread₂ : EnvRead Ω ⟨ρ.pos, ρ.projs ++ [BC.PathElem.snd]⟩ v₂ :=
            hread.append (Read.fieldSnd rfl rfl (Read.base rfl rfl))
          have hvalid₁ : v₁.loanSet ⊆ Λ := by
            intro k hk
            exact hvalid (by rw [Value.loanSet_pair]; exact Finset.mem_union.mpr (Or.inl hk))
          have hvalid₂ : v₂.loanSet ⊆ Λ := by
            intro k hk
            exact hvalid (by rw [Value.loanSet_pair]; exact Finset.mem_union.mpr (Or.inr hk))
          obtain ⟨v₁', v_c₁, hcopy₁, hsub₁, hto_c₁, hnv₁, hwt₁, halc₁,
              hshape₁, hlinked₁⟩ :=
            ih₁ hwf hread₁ hal.1 hvalid₁ hto₁ halτ.1 hcp₁
          have hvalid₂' : v₂.loanSet ⊆ Λ ∪ v_c₁.loanSet :=
            Finset.Subset.trans hvalid₂ Finset.subset_union_left
          obtain ⟨v₂', v_c₂, hcopy₂, hsub₂, hto_c₂, hnv₂, hwt₂, halc₂,
              hshape₂, hlinked₂⟩ :=
            ih₂ hwf hread₂ hal.2 hvalid₂' hto₂ halτ.2 hcp₂
          exact ⟨.pair v₁' v₂', .pair v_c₁ v_c₂,
            Copy.pair rfl rfl hcopy₁ hcopy₂, Subtype.pair rfl rfl hsub₁ hsub₂,
            ToBC.pair rfl rfl hto_c₁ hto_c₂, hnv₁.pair hnv₂,
            WellTyped.pair rfl hwt₁ hwt₂, ⟨halc₁, halc₂⟩,
            .pair hshape₁ hshape₂, by
              intro Q k P α τ hread_pair
              cases hread_pair with
              | base _ heq => simp at heq
              | fieldFst heq _ hr =>
                  injection heq with e₁ e₂
                  subst e₁; subst e₂
                  exact hlinked₁ hr
              | fieldSnd heq _ hr =>
                  injection heq with e₁ e₂
                  subst e₁; subst e₂
                  exact hlinked₂ hr
              | derefBox heq _ _ => simp at heq
              | derefMutBorrow heq _ _ => simp at heq
              | virtualMutLoan heq _ _ => simp at heq
              | bot heq _ _ => simp at heq
              | shrLoan heq _ _ => simp at heq⟩
      | lit hsrc _ => simp_all
      | shrBorrow hsrc _ => simp_all
      | shrLoan hsrc _ => simp_all
  | boxBot hv htarget hcompat hdrop ih =>
      cases hcp <;> simp_all
  | pairBot hv htarget hcompat hdrop₁ hdrop₂ ih₁ ih₂ =>
      cases hcp <;> simp_all
  | litBot hv htarget hcompat =>
      cases hcp <;> simp_all
  | mutBorrowBot hv htarget hcompat =>
      cases hcp <;> simp_all
  | shrBorrowBot hv htarget hcompat =>
      cases hcp <;> simp_all
  | botBot hv htarget hcompat =>
      cases hcp <;> simp_all
  | mutLoanDeadLeft hv htarget hdead hinner ih =>
      subst hv
      rcases toBC_mutLoan_inv hto with ⟨_, _, _, hveq⟩ | ⟨_, hveq⟩
      · subst hveq; exact absurd hal.2.1 (lftDead_not_live hwf.lftWf hdead)
      · subst hveq; exact absurd hal.1 (lftDead_not_live hwf.lftWf hdead)
  | shrLoanLeft hv htarget hinner ih =>
      subst hv; subst htarget
      obtain ⟨ℓ, v_inner, hveq, hto_inner⟩ := toBC_shrLoan_inv hto
      subst hveq
      have hread_inner : EnvRead Ω ⟨ρ.pos, ρ.projs ++ [BC.PathElem.loan]⟩ v_inner :=
        hread.append (Read.shrLoan rfl rfl (Read.base rfl rfl))
      have hvalid_inner : v_inner.loanSet ⊆ Λ := by
        intro k hk
        exact hvalid (by
          rw [Value.loanSet_shrLoan]
          exact Finset.mem_insert.mpr (Or.inr hk))
      obtain ⟨v', v_c, hcopy, hsub, hto_c, hnv, hwt, halc, hshape, hlinked⟩ :=
        ih hwf hread_inner hal.2 hvalid_inner hto_inner halτ hcp
      exact ⟨v', v_c, Copy.shrLoan rfl hcopy, hsub, hto_c, hnv, hwt, halc,
        hshape, hlinked⟩
  | mutLoanRight hv htarget hinner ih =>
      cases hcp <;> simp_all
  | shrLoanDeadRight hv htarget hdead hinner ih =>
      subst hv; subst htarget
      exact absurd halτ.1 (lftDead_not_live hwf.lftWf hdead)

-/
theorem copy_value_shared {Γ : LftCtx} {Ω : Env} {ρ : BC.Path}
    {Λ : Finset LoanId} {v : Value} {τ τ' : BC.Value}
    (hwf : Env.WellFormed Γ Ω) (hread : EnvRead Ω ρ v)
    (hal : Value.AllLive Γ v) (hvalid : v.loanSet ⊆ Λ)
    (hrel : SharedSubtypeVT Γ Ω v τ)
    (halτ : BC.Value.AllLive Γ τ) (hcp : BC.Copy τ τ') :
    ∃ v' v_c, Copy Γ Ω v v' ∧ Subtype Γ Ω Λ v' v_c ∧
      ToBC v_c τ' ∧
      v_c.NoVml ∧ WellTyped Γ Ω v_c ∧ Value.AllLive Γ v_c ∧
      v_c.CopyShape ∧ v_c.SharedBorrowLinked Γ Ω := by
  induction hrel generalizing Λ ρ τ' with
  | @lit _ _ _ _ lv _ hv hτ hty =>
      subst_vars
      cases hcp with
      | lit hs ht =>
          subst ht
          exact ⟨_, _, Copy.lit rfl rfl, Subtype.refl rfl,
            ToBC.lit rfl hs.symm, Value.NoVml.lit, WellTyped.lit rfl,
            trivial, .lit, by
              intro Q k P α σ hr
              exact (Read.loanFree_ne_shrBorrow
                (by simp [Value.loans]) hr).elim⟩
      | _ => simp_all [BC.Literal.Val.toType]
  | @pair _ _ _ _ v₁ v₂ τ₁ τ₂ hv hτ h₁ h₂ ih₁ ih₂ =>
      subst_vars
      cases hcp with
      | pair hs ht hc₁ hc₂ =>
          injection hs with e₁ e₂
          subst e₁; subst e₂; subst ht
          have hr₁ := hread.append (Read.fieldFst rfl rfl (Read.base rfl rfl))
          have hr₂ := hread.append (Read.fieldSnd rfl rfl (Read.base rfl rfl))
          have hv₁ : v₁.loanSet ⊆ Λ := by
            intro k hk
            apply hvalid
            rw [Value.loanSet_pair]
            exact Finset.mem_union.mpr (Or.inl hk)
          obtain ⟨v'₁, v_c₁, hcopy₁, hsub₁, hto₁, hnv₁, hwt₁,
              hal₁, hshape₁, hlink₁⟩ :=
            ih₁ hwf hr₁ hal.1 hv₁ halτ.1 hc₁
          have hv₂ : v₂.loanSet ⊆ Λ ∪ v_c₁.loanSet := by
            intro k hk
            apply Finset.mem_union.mpr
            left
            apply hvalid
            rw [Value.loanSet_pair]
            exact Finset.mem_union.mpr (Or.inr hk)
          obtain ⟨v'₂, v_c₂, hcopy₂, hsub₂, hto₂, hnv₂, hwt₂,
              hal₂, hshape₂, hlink₂⟩ :=
            ih₂ hwf hr₂ hal.2 hv₂ halτ.2 hc₂
          exact ⟨.pair v'₁ v'₂, .pair v_c₁ v_c₂,
            Copy.pair rfl rfl hcopy₁ hcopy₂,
            Subtype.pair rfl rfl hsub₁ hsub₂,
            ToBC.pair rfl rfl hto₁ hto₂, hnv₁.pair hnv₂,
            WellTyped.pair rfl hwt₁ hwt₂, ⟨hal₁, hal₂⟩,
            .pair hshape₁ hshape₂, by
              intro Q k P α σ hr
              cases hr with
              | fieldFst he _ hr =>
                  injection he with e₁ e₂
                  subst e₁; subst e₂
                  exact hlink₁ hr
              | fieldSnd he _ hr =>
                  injection he with e₁ e₂
                  subst e₁; subst e₂
                  exact hlink₂ hr
              | _ => simp_all⟩
      | _ => simp_all
  | shrBorrow hv hτ hEl hpe hinner hle ih =>
      subst_vars
      cases hcp with
      | shrBorrow hs ht =>
          injection hs with e₁ e₂
          subst e₁; subst e₂; subst ht
          exact ⟨_, _, Copy.shrBorrow rfl rfl hEl hpe.deref_to_immut hinner hle,
            Subtype.refl rfl, ToBC.shrBorrow rfl rfl,
            Value.NoVml.shrBorrow, WellTyped.shrBorrow rfl, halτ,
            .shrBorrow, by
              intro Q k R γ σ hr
              cases hr with
              | base hQ he =>
                  subst hQ
                  injection he with e₁ e₂ e₃ e₄
                  subst e₁; subst e₂; subst e₃; subst e₄
                  exact ⟨_, _, _, _, _, hEl, hle, hpe, hinner⟩
              | _ => simp_all⟩
      | _ => simp_all
  | @shrLoan _ _ _ _ _ _ _ v_inner _ hv hτ hle hinner ih =>
      subst_vars
      cases hcp with
      | shrLoan hs hc =>
          injection hs with e₁ e₂
          subst e₁; subst e₂
          have hr := hread.append (Read.shrLoan rfl rfl (Read.base rfl rfl))
          have hvi : v_inner.loanSet ⊆ Λ := by
            intro k hk
            apply hvalid
            rw [Value.loanSet_shrLoan]
            exact Finset.mem_insert.mpr (Or.inr hk)
          obtain ⟨v', v_c, hcopy, hsub, hto_c, hnv, hwt, halc,
              hshape, hlinked⟩ :=
            ih hwf hr hal.2 hvi halτ.2 hc
          exact ⟨v', v_c, Copy.shrLoan rfl hcopy, hsub, hto_c,
            hnv, hwt, halc, hshape, hlinked⟩
      | _ => simp_all
  | botEnter hv hinner ih =>
      subst_vars
      have hr := hread.append (Read.bot rfl rfl (Read.base rfl rfl))
      obtain ⟨v', v_c, hcopy, hsub, hto_c, hnv, hwt, halc,
          hshape, hlinked⟩ :=
        ih hwf hr hal hvalid halτ hcp
      exact ⟨v', v_c, Copy.botSkip rfl hcopy, hsub, hto_c,
        hnv, hwt, halc, hshape, hlinked⟩
  | mutBorrowDeadRight hτ hinner hd hc ih =>
      subst hτ
      exact absurd halτ.1 (lftDead_not_live hwf.lftWf hd)
  | shrBorrowDeadRight hτ hinner hd hc ih =>
      subst hτ
      exact absurd halτ.1 (lftDead_not_live hwf.lftWf hd)
  | @shrLoanLeft _ _ _ _ _ _ v_inner hv hinner ih =>
      subst_vars
      have hr := hread.append (Read.shrLoan rfl rfl (Read.base rfl rfl))
      have hvi : v_inner.loanSet ⊆ Λ := by
        intro k hk
        apply hvalid
        rw [Value.loanSet_shrLoan]
        exact Finset.mem_insert.mpr (Or.inr hk)
      obtain ⟨v', v_c, hcopy, hsub, hto_c, hnv, hwt, halc,
          hshape, hlinked⟩ :=
        ih hwf hr hal.2 hvi halτ hcp
      exact ⟨v', v_c, Copy.shrLoan rfl hcopy, hsub, hto_c,
        hnv, hwt, halc, hshape, hlinked⟩
  | mutLoanDeadLeft hv hd hs =>
      subst_vars
      exact absurd hal.1 (lftDead_not_live hwf.lftWf hd)
  | shrLoanDeadRight hτ hd hinner ih =>
      subst_vars
      cases hcp with
      | shrLoan hs hc =>
          injection hs with e₁ e₂
          subst e₁; subst e₂
          exact ih hwf hread hal hvalid halτ.2 hc
      | _ => simp_all
  | virtualMutLoanSkip hv hinner ih =>
      subst hv
      have hr := hread.append
        (Read.virtualMutLoan rfl rfl (Read.base rfl rfl))
      obtain ⟨v', v_c, hcopy, hsub, hto_c, hnv, hwt, halc,
          hshape, hlinked⟩ :=
        ih hwf hr hal.2.2.1 hvalid halτ hcp
      exact ⟨v', v_c, Copy.virtualMutLoanSkip rfl hcopy, hsub,
        hto_c, hnv, hwt, halc, hshape, hlinked⟩
  | virtualMutLoanDeadLeft hv hd hs =>
      subst hv
      exact absurd hal.1 (lftDead_not_live hwf.lftWf hd)
  | _ =>
      subst_vars
      exfalso
      simpa [BC.Value.isCopyable] using
        BC.Copy.implies_isCopyable _ _ hcp
theorem placeEval_prefix_of_read {Ω : Env} {pre π' : BC.Path}
    {v v_a out : Value} {P₀ P : Projs}
    (hread : Read v (P₀.map projToPathElem) v_a)
    (hpe : PlaceEval Γ Ω
      ⟨pre.pos, pre.projs ++ P₀.map projToPathElem⟩ v_a P .immut out π') :
    PlaceEval Γ Ω pre v (P₀ ++ P) .immut out π' := by
  induction P₀ generalizing pre v v_a with
  | nil =>
      simp only [List.map_nil, List.append_nil] at hread hpe ⊢
      cases hread with
      | base hp hv =>
          subst hv
          simpa using hpe
      | _ => simp_all
  | cons p P₀ ih =>
      cases p with
      | deref =>
          simp only [List.map_cons, projToPathElem] at hread ⊢
          cases hread with
          | derefBox hv hp hr =>
              subst hv
              injection hp with _ hrest
              subst hrest
              apply PlaceEval.derefBox rfl rfl
              apply ih hr
              simpa [projToPathElem, List.append_assoc] using hpe
          | derefMutBorrow hv hp hr =>
              subst hv
              injection hp with _ hrest
              subst hrest
              apply PlaceEval.derefMutBorrow rfl rfl
                (Or.inr (Or.inl rfl))
              apply ih hr
              simpa [projToPathElem, List.append_assoc] using hpe
          | base hp _ => simp at hp
          | virtualMutLoan _ hp _ => simp at hp
          | bot _ hp _ => simp at hp
          | shrLoan _ hp _ => simp at hp
          | fieldFst _ hp _ => simp at hp
          | fieldSnd _ hp _ => simp at hp
      | fst =>
          simp only [List.map_cons, projToPathElem] at hread ⊢
          cases hread with
          | fieldFst hv hp hr =>
              subst hv
              injection hp with _ hrest
              subst hrest
              apply PlaceEval.fieldFst rfl rfl
              apply ih hr
              simpa [projToPathElem, List.append_assoc] using hpe
          | base hp _ => simp at hp
          | derefBox _ hp _ => simp at hp
          | derefMutBorrow _ hp _ => simp at hp
          | virtualMutLoan _ hp _ => simp at hp
          | bot _ hp _ => simp at hp
          | shrLoan _ hp _ => simp at hp
          | fieldSnd _ hp _ => simp at hp
      | snd =>
          simp only [List.map_cons, projToPathElem] at hread ⊢
          cases hread with
          | fieldSnd hv hp hr =>
              subst hv
              injection hp with _ hrest
              subst hrest
              apply PlaceEval.fieldSnd rfl rfl
              apply ih hr
              simpa [projToPathElem, List.append_assoc] using hpe
          | base hp _ => simp at hp
          | derefBox _ hp _ => simp at hp
          | derefMutBorrow _ hp _ => simp at hp
          | virtualMutLoan _ hp _ => simp at hp
          | bot _ hp _ => simp at hp
          | shrLoan _ hp _ => simp at hp
          | fieldFst _ hp _ => simp at hp

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
-- The original mutually recursive copy proofs are retained below for reference.

/-
theorem placeEval_copy_shared {Γ : LftCtx} {Ω : Env}
    (hwf : Env.WellFormed Γ Ω)
    {σ₀ σ : BC.Value} {P : BC.Projs} {τ : BC.Value} {Pi : BC.PathElems}
    (hacc : BC.Access Γ σ P .immut τ Pi) (hss : BC.SharedSubtype Γ σ₀ σ)
    (v : Value) :
    ∀ {τ' : BC.Value}, BC.Copy τ τ' →
    ∀ (pre ρ : BC.Path), ToBC v σ₀ →
      Value.AllLive Γ v → BC.Value.AllLive Γ σ →
      EnvRead Ω ρ v →
    ∃ v_a v' v_c π',
      PlaceEval Γ Ω pre v P .immut v_a π' ∧ Copy Γ Ω v_a v' ∧
      Subtype Γ Ω Ω.loanSet v' v_c ∧ ToBC v_c τ' ∧ v_c.NoVml ∧
      WellTyped Γ Ω v_c ∧ Value.AllLive Γ v_c ∧ v_c.CopyShape ∧
      v_c.SharedBorrowLinked Γ Ω := by
  /- Superseded legacy proof body; the active theorem below is proved. -/

/-
  intro τ' hcp pre ρ hto hal halσ hread
  have hwhole := hss
  cases hss with
  | refl he =>
      subst he
      exact placeEval_copy hwf hacc v _ rfl _ rfl rfl hcp pre ρ
        hto hto.toBC_eq hal hread
  | mutBorrow hv ht hle hcompat hcur =>
      subst hv; subst ht
      cases hacc with
      | base hP hτ hPi =>
          subst hP; subst hτ; subst hPi
          obtain ⟨v', v_c, hc, hs, hto_c, hnv, hwt, halc, hshape, hlinked⟩ :=
            copy_value_shared hwf hread hal hread.loanSet_subset hto hwhole halσ hcp
          exact ⟨v, v', v_c, pre, PlaceEval.base rfl rfl, hc, hs, hto_c,
            hnv, hwt, halc, hshape, hlinked⟩
      | derefMutBorrow ha hP hPi hinner =>
          injection ha with e₁ e₂ e₃
          subst e₁; subst e₂; subst e₃
          subst hP; subst hPi
          obtain ⟨ℓ, v_cur, rfl, hto_cur⟩ := toBC_mutBorrow_inv hto
          obtain ⟨v_a, v', v_c, π', hpe, hc, hs, hto_c, hnv, hwt, halc,
              hshape, hlinked⟩ :=
            placeEval_copy_shared hwf hinner hcur v_cur hcp
              (pre ++ [BC.PathElem.deref]) ⟨ρ.pos, ρ.projs ++ [BC.PathElem.deref]⟩
              hto_cur hal.2.2 halσ.2.2
              (hread.append (Read.derefMutBorrow rfl rfl (Read.base rfl rfl)))
          exact ⟨v_a, v', v_c, π', PlaceEval.derefMutBorrow rfl rfl hpe,
            hc, hs, hto_c, hnv, hwt, halc, hshape, hlinked⟩
      | _ => simp_all
  | shrBorrow hv ht hle hcur =>
      subst hv; subst ht
      cases hacc with
      | base hP hτ hPi =>
          subst hP; subst hτ; subst hPi
          obtain ⟨v', v_c, hc, hs, hto_c, hnv, hwt, halc, hshape, hlinked⟩ :=
            copy_value_shared hwf hread hal hread.loanSet_subset hto hwhole halσ hcp
          exact ⟨v, v', v_c, pre, PlaceEval.base rfl rfl, hc, hs, hto_c,
            hnv, hwt, halc, hshape, hlinked⟩
      | derefSharedBorrow ha hP hPi hinner =>
          injection ha with e₁ e₂
          subst e₁; subst e₂
          subst hP; subst hPi
          obtain ⟨ℓ, P_b, rfl⟩ := toBC_shrBorrow_inv hto
          obtain ⟨π_l, π_a, γ, v_l, v_a, hEl, hd, hl, hpe_a, hrel⟩ :=
            hwf.sbToSl hread
          obtain ⟨σ_a, hto_a, hss_a⟩ := hrel
          have hss_a' := BC.SharedSubtype.trans hss_a hcur
          obtain ⟨ρ_a, hreal⟩ := hpe_a.envRead_output
            (hEl.append (Read.shrLoan rfl rfl (Read.base rfl rfl)))
          obtain ⟨v_o, v', v_c, π', hpe, hc, hs, hto_c, hnv, hwt, halc,
              hshape, hlinked⟩ :=
            placeEval_copy_shared hwf hinner hss_a' v_a hcp
              π_a ρ_a hto_a
              (hwf.allLive_read hreal) halσ.2 hreal
          exact ⟨v_o, v', v_c, π',
            PlaceEval.derefShrBorrow rfl hEl rfl (hpe_a.then hpe),
            hc, hs, hto_c, hnv, hwt, halc, hshape, hlinked⟩
      | _ => simp_all
  | shrLoan hv ht hle hcur =>
      subst hv; subst ht
      cases hacc with
      | base hP hτ hPi =>
          subst hP; subst hτ; subst hPi
          obtain ⟨v', v_c, hc, hs, hto_c, hnv, hwt, halc, hshape, hlinked⟩ :=
            copy_value_shared hwf hread hal hread.loanSet_subset hto hwhole halσ hcp
          exact ⟨v, v', v_c, pre, PlaceEval.base rfl rfl, hc, hs, hto_c,
            hnv, hwt, halc, hshape, hlinked⟩
      | enterSharedLoan ha hk hP hPi hinner =>
          injection ha with e₁ e₂
          subst e₁; subst e₂
          subst hP; subst hPi
          obtain ⟨ℓ, v_i, rfl, hto_i⟩ := toBC_shrLoan_inv hto
          obtain ⟨v_a, v', v_c, π', hpe, hc, hs, hto_c, hnv, hwt, halc,
              hshape, hlinked⟩ :=
            placeEval_copy_shared hwf hinner hcur v_i hcp
              (pre ++ [BC.PathElem.loan]) ⟨ρ.pos, ρ.projs ++ [BC.PathElem.loan]⟩
              hto_i hal.2 halσ.2
              (hread.append (Read.shrLoan rfl rfl (Read.base rfl rfl)))
          exact ⟨v_a, v', v_c, π', PlaceEval.enterSharedLoan rfl (by decide) hpe,
            hc, hs, hto_c, hnv, hwt, halc, hshape, hlinked⟩
      | _ => simp_all
  | shrLoanLeft hv ht hcur =>
      subst hv; subst ht
      obtain ⟨ℓ, v_i, rfl, hto_i⟩ := toBC_shrLoan_inv hto
      obtain ⟨v_a, v', v_c, π', hpe, hc, hs, hto_c, hnv, hwt, halc,
          hshape, hlinked⟩ :=
        placeEval_copy_shared hwf hacc hcur v_i hcp
          (pre ++ [BC.PathElem.loan]) ⟨ρ.pos, ρ.projs ++ [BC.PathElem.loan]⟩
          hto_i hal.2 halσ
          (hread.append (Read.shrLoan rfl rfl (Read.base rfl rfl)))
      exact ⟨v_a, v', v_c, π', PlaceEval.enterSharedLoan rfl (by decide) hpe,
        hc, hs, hto_c, hnv, hwt, halc, hshape, hlinked⟩
  | box hv ht hcur =>
      subst hv; subst ht
      cases hacc with
      | base hP hτ hPi =>
          subst hP; subst hτ; subst hPi
          cases hcp <;> simp_all
      | derefBox ha hP hPi hinner =>
          injection ha with e
          subst e
          subst hP; subst hPi
          obtain ⟨v_i, rfl, hto_i⟩ := toBC_box_inv hto
          obtain ⟨v_a, v', v_c, π', hpe, hc, hs, hto_c, hnv, hwt, halc,
              hshape, hlinked⟩ :=
            placeEval_copy_shared hwf hinner hcur v_i hcp
              (pre ++ [BC.PathElem.deref]) ⟨ρ.pos, ρ.projs ++ [BC.PathElem.deref]⟩
              hto_i hal halσ
              (hread.append (Read.derefBox rfl rfl (Read.base rfl rfl)))
          exact ⟨v_a, v', v_c, π', PlaceEval.derefBox rfl rfl hpe,
            hc, hs, hto_c, hnv, hwt, halc, hshape, hlinked⟩
      | _ => simp_all
  | pair hv ht h₁ h₂ =>
      subst hv; subst ht
      cases hacc with
      | base hP hτ hPi =>
          subst hP; subst hτ; subst hPi
          obtain ⟨v', v_c, hc, hs, hto_c, hnv, hwt, halc, hshape, hlinked⟩ :=
            copy_value_shared hwf hread hal hread.loanSet_subset hto hwhole halσ hcp
          exact ⟨v, v', v_c, pre, PlaceEval.base rfl rfl, hc, hs, hto_c,
            hnv, hwt, halc, hshape, hlinked⟩
      | fieldFst ha hP hPi hinner =>
          injection ha with e₁ e₂
          subst e₁; subst e₂
          subst hP; subst hPi
          obtain ⟨v₁, v₂, rfl, hto₁, hto₂⟩ := toBC_pair_inv hto
          obtain ⟨v_a, v', v_c, π', hpe, hc, hs, hto_c, hnv, hwt, halc,
              hshape, hlinked⟩ :=
            placeEval_copy_shared hwf hinner h₁ v₁ hcp
              (pre ++ [BC.PathElem.fst]) ⟨ρ.pos, ρ.projs ++ [BC.PathElem.fst]⟩
              hto₁ hal.1 halσ.1
              (hread.append (Read.fieldFst rfl rfl (Read.base rfl rfl)))
          exact ⟨v_a, v', v_c, π', PlaceEval.fieldFst rfl rfl hpe,
            hc, hs, hto_c, hnv, hwt, halc, hshape, hlinked⟩
      | fieldSnd ha hP hPi hinner =>
          injection ha with e₁ e₂
          subst e₁; subst e₂
          subst hP; subst hPi
          obtain ⟨v₁, v₂, rfl, hto₁, hto₂⟩ := toBC_pair_inv hto
          obtain ⟨v_a, v', v_c, π', hpe, hc, hs, hto_c, hnv, hwt, halc,
              hshape, hlinked⟩ :=
            placeEval_copy_shared hwf hinner h₂ v₂ hcp
              (pre ++ [BC.PathElem.snd]) ⟨ρ.pos, ρ.projs ++ [BC.PathElem.snd]⟩
              hto₂ hal.2 halσ.2
              (hread.append (Read.fieldSnd rfl rfl (Read.base rfl rfl)))
          exact ⟨v_a, v', v_c, π', PlaceEval.fieldSnd rfl rfl hpe,
            hc, hs, hto_c, hnv, hwt, halc, hshape, hlinked⟩
      | _ => simp_all
  | mutLoanDeadLeft hv ht hdead hcur =>
      subst hv
      rcases toBC_mutLoan_inv hto with ⟨_, _, _, hveq⟩ | ⟨_, hveq⟩
      · subst hveq
        exact absurd hal.2.1 (lftDead_not_live hwf.lftWf hdead)
      · subst hveq
        exact absurd hal.1 (lftDead_not_live hwf.lftWf hdead)
  | shrLoanDeadRight hv ht hdead hcur =>
      subst hv; subst ht
      exact absurd halσ.1 (lftDead_not_live hwf.lftWf hdead)
  | _ =>
      cases hacc <;> simp_all; cases hcp <;> simp_all
termination_by (P.length, 2 * sizeOf σ₀ + 1)
decreasing_by
  subst_vars
  decreasing_tactic

-/
-/

theorem placeEval_copy_shared {Γ : LftCtx} {Ω : Env}
    (hwf : Env.WellFormed Γ Ω)
    {Λ : Finset LoanId} {σ : BC.Value} {P : BC.Projs}
    {τ : BC.Value} {Pi : BC.PathElems}
    (hacc : BC.Access Γ σ P .immut τ Pi) (v : Value)
    (hrel : SharedSubtypeVT Γ Ω v σ)
    (hΩΛ : Ω.loanSet ⊆ Λ)
    (hvalid : v.loanSet ⊆ Λ) :
    ∀ {τ' : BC.Value}, BC.Copy τ τ' →
    ∀ (pre ρ : BC.Path),
      Value.AllLive Γ v → BC.Value.AllLive Γ σ →
      EnvRead Ω ρ v →
    ∃ v_a v' v_c π',
      PlaceEval Γ Ω pre v P .immut v_a π' ∧ Copy Γ Ω v_a v' ∧
      Subtype Γ Ω Λ v' v_c ∧ ToBC v_c τ' ∧ v_c.NoVml ∧
      WellTyped Γ Ω v_c ∧ Value.AllLive Γ v_c ∧ v_c.CopyShape ∧
      v_c.SharedBorrowLinked Γ Ω := by
  intro τ' hcp pre ρ hal halσ hread
  induction hrel generalizing Λ P τ Pi pre ρ τ' with
  | @lit _ _ _ _ lv _ hv hσ hty =>
      subst_vars
      have hto : ToBC (.lit lv) lv.toType := ToBC.lit rfl rfl
      cases hacc with
      | base hP hτ hPi =>
          subst hP; subst hτ; subst hPi
          obtain ⟨v', v_c, hcopy, hsub, hto_c, hnv, hwt, halc,
              hshape, hlinked⟩ :=
            copy_value_toBC hwf hread hal hvalid
              (.intro (.refl rfl) hto) hcp
              (bcCopy_allLive hcp halσ)
          exact ⟨_, v', v_c, pre, PlaceEval.base rfl rfl,
            hcopy, hsub, hto_c, hnv, hwt, halc, hshape, hlinked⟩
      | _ => simp_all [BC.Literal.Val.toType]
  | @pair _ _ _ _ v₁ v₂ τ₁ τ₂ hv hσ h₁ h₂ ih₁ ih₂ =>
      subst hv; subst hσ
      cases hacc with
      | base hP hτ hPi =>
          subst hP; subst hτ; subst hPi
          obtain ⟨v', v_c, hcopy, hsub, hto_c, hnv, hwt, halc,
              hshape, hlinked⟩ :=
            copy_value_shared hwf hread hal hvalid
              (SharedSubtypeVT.pair rfl rfl h₁ h₂) halσ hcp
          exact ⟨_, v', v_c, pre, PlaceEval.base rfl rfl,
            hcopy, hsub, hto_c, hnv, hwt, halc, hshape, hlinked⟩
          /-
          subst hP; subst hτ; subst hPi
          cases hcp with
          | pair hs ht hc₁ hc₂ =>
              injection hs with e₁ e₂
              subst e₁; subst e₂; subst ht
              have hr₁ := hread.append (Read.fieldFst rfl rfl (Read.base rfl rfl))
              have hr₂ := hread.append (Read.fieldSnd rfl rfl (Read.base rfl rfl))
              have hv₁ : v₁.loanSet ⊆ Λ := by
                intro k hk
                exact hvalid (by
                  rw [Value.loanSet_pair]
                  exact Finset.mem_union.mpr (Or.inl hk))
              obtain ⟨v_a₁, v'₁, v_c₁, π₁, hpe₁, hcopy₁, hsub₁, hto₁, hnv₁,
                  hwt₁, hal₁, hshape₁, hlink₁⟩ :=
                ih₁ hwf (BC.Access.base rfl rfl rfl) hΩΛ hv₁ hc₁
                  pre _ hal.1 halσ.1 hr₁
              have hva₁ : v_a₁ = v₁ := by
                cases hpe₁ <;> simp_all
              subst v_a₁
              have hv₂ : v₂.loanSet ⊆ Λ ∪ v_c₁.loanSet := by
                intro k hk
                exact Finset.mem_union.mpr (Or.inl (hvalid (by
                  rw [Value.loanSet_pair]
                  exact Finset.mem_union.mpr (Or.inr hk))))
              obtain ⟨v_a₂, v'₂, v_c₂, π₂, hpe₂, hcopy₂, hsub₂, hto₂, hnv₂,
                  hwt₂, hal₂, hshape₂, hlink₂⟩ :=
                ih₂ hwf (BC.Access.base rfl rfl rfl)
                  (Finset.Subset.trans hΩΛ Finset.subset_union_left)
                  hv₂ hc₂ pre _ hal.2 halσ.2 hr₂
              have hva₂ : v_a₂ = v₂ := by
                cases hpe₂ <;> simp_all
              subst v_a₂
              exact ⟨_, .pair v'₁ v'₂, .pair v_c₁ v_c₂, pre,
                PlaceEval.base rfl rfl, Copy.pair rfl rfl hcopy₁ hcopy₂,
                Subtype.pair rfl rfl hsub₁ hsub₂,
                ToBC.pair rfl rfl hto₁ hto₂, hnv₁.pair hnv₂,
                WellTyped.pair rfl hwt₁ hwt₂, ⟨hal₁, hal₂⟩,
                .pair hshape₁ hshape₂, by
                  intro Q k R α σ hr
                  cases hr with
                  | fieldFst he _ hr =>
                      injection he with e₁ e₂
                      subst e₁; subst e₂
                      exact hlink₁ hr
                  | fieldSnd he _ hr =>
                      injection he with e₁ e₂
                      subst e₁; subst e₂
                      exact hlink₂ hr
                  | _ => simp_all⟩
          | _ => simp_all
          -/
      | fieldFst hv hP hPi hinner =>
          injection hv with e₁ e₂
          subst e₁; subst e₂; subst hP; subst hPi
          have hv₁ : v₁.loanSet ⊆ Λ := by
            intro k hk
            apply hvalid
            rw [Value.loanSet_pair]
            exact Finset.mem_union.mpr (Or.inl hk)
          obtain ⟨v_a, v', v_c, π', hpe, hc, hs, hto_c, hnv, hwt,
              halc, hshape, hlinked⟩ :=
            ih₁ hwf hinner hΩΛ hv₁
              hcp (pre ++ [BC.PathElem.fst]) _
              hal.1 halσ.1
              (hread.append (Read.fieldFst rfl rfl (Read.base rfl rfl)))
          exact ⟨v_a, v', v_c, π', PlaceEval.fieldFst rfl rfl hpe,
            hc, hs, hto_c, hnv, hwt, halc, hshape, hlinked⟩
      | fieldSnd hv hP hPi hinner =>
          injection hv with e₁ e₂
          subst e₁; subst e₂; subst hP; subst hPi
          have hv₂ : v₂.loanSet ⊆ Λ := by
            intro k hk
            apply hvalid
            rw [Value.loanSet_pair]
            exact Finset.mem_union.mpr (Or.inr hk)
          obtain ⟨v_a, v', v_c, π', hpe, hc, hs, hto_c, hnv, hwt,
              halc, hshape, hlinked⟩ :=
            ih₂ hwf hinner hΩΛ hv₂
              hcp (pre ++ [BC.PathElem.snd]) _
              hal.2 halσ.2
              (hread.append (Read.fieldSnd rfl rfl (Read.base rfl rfl)))
          exact ⟨v_a, v', v_c, π', PlaceEval.fieldSnd rfl rfl hpe,
            hc, hs, hto_c, hnv, hwt, halc, hshape, hlinked⟩
      | _ => simp_all
  | @mutBorrow Γ₀ Ω₀ v₀ τ₀ ℓ α_s α β γ τ_s τ_f τ_p τ'_p τ'_c
      v_cur π hv hσ hEl hge hc hcur ih =>
      subst hv; subst hσ
      cases hacc with
      | base hP hτ hPi =>
          subst hP; subst hτ; subst hPi
          obtain ⟨v', v_c, hcopy, hsub, hto_c, hnv, hwt, halc,
              hshape, hlinked⟩ :=
            copy_value_shared hwf hread hal hvalid
              (SharedSubtypeVT.mutBorrow rfl rfl hEl hge hc hcur) halσ hcp
          exact ⟨_, v', v_c, pre, PlaceEval.base rfl rfl,
            hcopy, hsub, hto_c, hnv, hwt, halc, hshape, hlinked⟩
      | derefMutBorrow hv hP hPi hallow hinner =>
          injection hv with e₁ e₂ e₃
          subst e₁; subst e₂; subst e₃; subst hP; subst hPi
          have hvi : v_cur.loanSet ⊆ Λ := by
            intro k hk
            apply hvalid
            rw [Value.loanSet_mutBorrow]
            exact Finset.mem_insert.mpr (Or.inr hk)
          obtain ⟨v_a, v', v_c, π', hpe, hcopy, hsub, hto_c, hnv,
              hwt, halc, hshape, hlinked⟩ :=
            ih hwf hinner hΩΛ hvi
              hcp (pre ++ [BC.PathElem.deref]) _
              hal.2.2 halσ.2.2
              (hread.append (Read.derefMutBorrow rfl rfl (Read.base rfl rfl)))
          exact ⟨v_a, v', v_c, π', PlaceEval.derefMutBorrow rfl rfl
            (Or.inr (Or.inl rfl)) hpe,
            hcopy, hsub, hto_c, hnv, hwt, halc, hshape, hlinked⟩
      | _ => simp_all
  | shrBorrow hv hσ hEl hpe hinner hle ih =>
      subst hv; subst hσ
      cases hacc with
      | base hP hτ hPi =>
          subst hP; subst hτ; subst hPi
          obtain ⟨v', v_c, hcopy, hsub, hto_c, hnv, hwt, halc,
              hshape, hlinked⟩ :=
            copy_value_shared hwf hread hal hvalid
              (SharedSubtypeVT.shrBorrow rfl rfl hEl hpe hinner hle)
              halσ hcp
          exact ⟨_, v', v_c, pre, PlaceEval.base rfl rfl,
            hcopy, hsub, hto_c, hnv, hwt, halc, hshape, hlinked⟩
      | derefSharedBorrow hv hP hPi hallow hacc_inner =>
          injection hv with e₁ e₂
          subst e₁; subst e₂; subst hP; subst hPi
          obtain ⟨ρ_a, hreal⟩ := hpe.envRead_output
            (hEl.append (Read.shrLoan rfl rfl (Read.base rfl rfl)))
          obtain ⟨v_a, v', v_c, π', hpe', hcopy, hsub, hto_c, hnv,
              hwt, halc, hshape, hlinked⟩ :=
            ih hwf hacc_inner hΩΛ
              (Finset.Subset.trans hreal.loanSet_subset hΩΛ)
              hcp _ ρ_a
              (hwf.allLive_read hreal) halσ.2 hreal
          exact ⟨v_a, v', v_c, π',
            PlaceEval.derefShrBorrow rfl hEl rfl (Or.inl rfl)
              (hpe.deref_to_immut.then hpe'),
            hcopy, hsub, hto_c, hnv, hwt, halc, hshape, hlinked⟩
      | _ => simp_all
  | @shrLoan _ _ _ _ _ _ _ v_inner _ hv hσ hle hinner ih =>
      subst hv; subst hσ
      cases hacc with
      | base hP hτ hPi =>
          subst hP; subst hτ; subst hPi
          obtain ⟨v', v_c, hcopy, hsub, hto_c, hnv, hwt, halc,
              hshape, hlinked⟩ :=
            copy_value_shared hwf hread hal hvalid
              (SharedSubtypeVT.shrLoan rfl rfl hle hinner) halσ hcp
          exact ⟨_, v', v_c, pre, PlaceEval.base rfl rfl,
            hcopy, hsub, hto_c, hnv, hwt, halc, hshape, hlinked⟩
      | enterSharedLoan hv hk hP hPi hacc_inner =>
          injection hv with e₁ e₂
          subst e₁; subst e₂; subst hP; subst hPi
          have hvi : v_inner.loanSet ⊆ Λ := by
            intro k hk
            apply hvalid
            rw [Value.loanSet_shrLoan]
            exact Finset.mem_insert.mpr (Or.inr hk)
          obtain ⟨v_a, v', v_c, π', hpe, hcopy, hsub, hto_c, hnv,
              hwt, halc, hshape, hlinked⟩ :=
            ih hwf hacc_inner hΩΛ hvi
              hcp
              (pre ++ [BC.PathElem.loan]) _ hal.2 halσ.2
              (hread.append (Read.shrLoan rfl rfl (Read.base rfl rfl)))
          exact ⟨v_a, v', v_c, π', PlaceEval.enterSharedLoan rfl (by decide) hpe,
            hcopy, hsub, hto_c, hnv, hwt, halc, hshape, hlinked⟩
      | _ => simp_all
  | box hv hσ hinner ih =>
      subst hv; subst hσ
      cases hacc with
      | base hP hτ hPi =>
          subst hP; subst hτ; subst hPi
          obtain ⟨v', v_c, hcopy, hsub, hto_c, hnv, hwt, halc,
              hshape, hlinked⟩ :=
            copy_value_shared hwf hread hal hvalid
              (SharedSubtypeVT.box rfl rfl hinner) halσ hcp
          exact ⟨_, v', v_c, pre, PlaceEval.base rfl rfl,
            hcopy, hsub, hto_c, hnv, hwt, halc, hshape, hlinked⟩
      | derefBox hv hP hPi hacc_inner =>
          injection hv with e
          subst e; subst hP; subst hPi
          obtain ⟨v_a, v', v_c, π', hpe, hcopy, hsub, hto_c, hnv,
              hwt, halc, hshape, hlinked⟩ :=
            ih hwf hacc_inner hΩΛ hvalid hcp
              (pre ++ [BC.PathElem.deref]) _ hal halσ
              (hread.append (Read.derefBox rfl rfl (Read.base rfl rfl)))
          exact ⟨v_a, v', v_c, π', PlaceEval.derefBox rfl rfl hpe,
            hcopy, hsub, hto_c, hnv, hwt, halc, hshape, hlinked⟩
      | _ => simp_all
  | botEnter hv hinner ih =>
      subst hv
      obtain ⟨v_a, v', v_c, π', hpe, hcopy, hsub, hto_c, hnv,
          hwt, halc, hshape, hlinked⟩ :=
        ih hwf hacc hΩΛ hvalid hcp
          (pre ++ [BC.PathElem.bot]) _ hal halσ
          (hread.append (Read.bot rfl rfl (Read.base rfl rfl)))
      exact ⟨v_a, v', v_c, π', PlaceEval.enterVirtualBottom rfl hpe,
        hcopy, hsub, hto_c, hnv, hwt, halc, hshape, hlinked⟩
  | @shrLoanLeft _ _ _ _ _ _ v_inner hv hinner ih =>
      subst hv
      have hvi : v_inner.loanSet ⊆ Λ := by
        intro k hk
        apply hvalid
        rw [Value.loanSet_shrLoan]
        exact Finset.mem_insert.mpr (Or.inr hk)
      obtain ⟨v_a, v', v_c, π', hpe, hcopy, hsub, hto_c, hnv,
          hwt, halc, hshape, hlinked⟩ :=
        ih hwf hacc hΩΛ hvi
          hcp (pre ++ [BC.PathElem.loan]) _ hal.2 halσ
          (hread.append (Read.shrLoan rfl rfl (Read.base rfl rfl)))
      exact ⟨v_a, v', v_c, π', PlaceEval.enterSharedLoan rfl (by decide) hpe,
        hcopy, hsub, hto_c, hnv, hwt, halc, hshape, hlinked⟩
  | mutLoanDeadLeft hv hd hs =>
      subst hv
      exact absurd hal.1 (lftDead_not_live hwf.lftWf hd)
  | shrLoanDeadRight hσ hd hinner ih =>
      subst hσ
      cases hacc with
      | base hP hτ hPi =>
          subst hP; subst hτ; subst hPi
          cases hcp with
          | shrLoan hs hc =>
              injection hs with e₁ e₂
              subst e₁; subst e₂
              exact ih hwf (BC.Access.base rfl rfl rfl) hΩΛ hvalid
                hc pre ρ hal halσ.2 hread
          | _ => simp_all
      | enterSharedLoan hv hk hP hPi hacc_inner =>
          injection hv with e₁ e₂
          subst e₁; subst e₂; subst hP; subst hPi
          exact ih hwf hacc_inner hΩΛ hvalid hcp pre ρ hal halσ.2 hread
      | _ => simp_all
  | virtualMutLoanSkip hv hinner ih =>
      subst hv
      obtain ⟨v_a, v', v_c, π', hpe, hcopy, hsub, hto_c, hnv,
          hwt, halc, hshape, hlinked⟩ :=
        ih hwf hacc hΩΛ hvalid hcp (pre ++ [BC.PathElem.loan]) _
          hal.2.2.1 halσ
          (hread.append
            (Read.virtualMutLoan rfl rfl (Read.base rfl rfl)))
      exact ⟨v_a, v', v_c, π',
        PlaceEval.enterVirtualMutLoan rfl (Or.inl rfl) hpe,
        hcopy, hsub, hto_c, hnv, hwt, halc, hshape, hlinked⟩
  | mutBorrowDeadRight hσ hinner hd hc ih =>
      subst hσ
      exact absurd halσ.1 (lftDead_not_live hwf.lftWf hd)
  | shrBorrowDeadRight hσ hinner hd hc ih =>
      subst hσ
      exact absurd halσ.1 (lftDead_not_live hwf.lftWf hd)
  | virtualMutLoanDeadLeft hv hd hs =>
      subst hv
      exact absurd hal.1 (lftDead_not_live hwf.lftWf hd)
  | _ =>
      subst_vars
      cases hacc with
      | base hP hτ hPi =>
          subst hP; subst hτ; subst hPi
          have hc := BC.Copy.implies_isCopyable _ _ hcp
          simp [BC.Value.isCopyable] at hc
      | derefBox hv hP hPi hinner => simp_all
      | derefMutBorrow hv hP hPi hinner => simp_all
      | derefSharedBorrow hv hP hPi hinner => simp_all
      | enterSharedLoan hv hk hP hPi hinner => simp_all
      | fieldFst hv hP hPi hinner => simp_all
      | fieldSnd hv hP hPi hinner => simp_all

theorem placeEval_copy {Γ : LftCtx} {Ω : Env}
    (hwf : Env.WellFormed Γ Ω)
    {σ : BC.Value} {P : BC.Projs} {k : BC.Capa} {τ : BC.Value} {Pi : BC.PathElems}
    (hacc : BC.Access Γ σ P k τ Pi) (v : Value)
    (P₀ : BC.Projs) (hP₀ : P = P₀) (τ₀ : BC.Value) (hτ₀ : τ = τ₀) :
    k = .immut → ∀ {τ' : BC.Value}, BC.Copy τ τ' →
    ∀ (pre ρ : BC.Path), ToBC v σ → v.toBC = σ →
      Value.AllLive Γ v → EnvRead Ω ρ v →
    ∃ v_a v' v_c π',
      PlaceEval Γ Ω pre v P .immut v_a π' ∧ Copy Γ Ω v_a v' ∧
      Subtype Γ Ω Ω.loanSet v' v_c ∧ ToBC v_c τ' ∧ v_c.NoVml ∧
      WellTyped Γ Ω v_c ∧ Value.AllLive Γ v_c ∧ v_c.CopyShape ∧
      v_c.SharedBorrowLinked Γ Ω := by
  cases hacc with
  | base hP hτ hPi =>
      intro hk τ' hcp pre ρ hto hto_eq hal hread
      subst hP; subst hτ; subst hPi
      have halτ' := bcCopy_allLive hcp (toBC_allLive hal hto)
      obtain ⟨v', v_c, hcopy, hsub, hto_c, hnv, hwt, halc, hshape, hlinked⟩ :=
        copy_value_toBC hwf hread hal hread.loanSet_subset
          (.intro (.refl rfl) hto) hcp halτ'
      exact ⟨v, v', v_c, pre, PlaceEval.base rfl rfl, hcopy, hsub, hto_c,
        hnv, hwt, halc, hshape, hlinked⟩
  | derefBox hv hP hPi hinner =>
      intro hk τ' hcp pre ρ hto hto_eq hal hread
      subst hv; subst hP; subst hPi
      obtain ⟨v_inner, rfl, hto_inner⟩ := toBC_box_inv hto
      obtain ⟨v_a, v', v_c, π', hpe, hcopy, hsub, hto_c, hnv, hwt, halc,
          hshape, hlinked⟩ :=
        placeEval_copy hwf hinner v_inner _ rfl τ₀ hτ₀ hk hcp
          (pre ++ [BC.PathElem.deref])
          ⟨ρ.pos, ρ.projs ++ [BC.PathElem.deref]⟩
          hto_inner hto_inner.toBC_eq hal
          (hread.append (Read.derefBox rfl rfl (Read.base rfl rfl)))
      exact ⟨v_a, v', v_c, π', PlaceEval.derefBox rfl rfl hpe, hcopy, hsub,
        hto_c, hnv, hwt, halc, hshape, hlinked⟩
  | derefMutBorrow hv hP hPi hallow hinner =>
      intro hk τ' hcp pre ρ hto hto_eq hal hread
      subst hv; subst hP; subst hPi
      obtain ⟨ℓ, v_cur, rfl, hto_cur⟩ := toBC_mutBorrow_inv hto
      obtain ⟨v_a, v', v_c, π', hpe, hcopy, hsub, hto_c, hnv, hwt, halc,
          hshape, hlinked⟩ :=
        placeEval_copy hwf hinner v_cur _ rfl τ₀ hτ₀ hk hcp
          (pre ++ [BC.PathElem.deref])
          ⟨ρ.pos, ρ.projs ++ [BC.PathElem.deref]⟩
          hto_cur hto_cur.toBC_eq hal.2.2
          (hread.append (Read.derefMutBorrow rfl rfl (Read.base rfl rfl)))
      exact ⟨v_a, v', v_c, π', PlaceEval.derefMutBorrow rfl rfl
        (Or.inr (Or.inl rfl)) hpe, hcopy,
        hsub, hto_c, hnv, hwt, halc, hshape, hlinked⟩
  | @derefSharedBorrow vty out τ_inner α ps P_tail psout Pi_tail k
      hv hP hPi hallow hinner =>
      intro hk τ' hcp pre ρ hto hto_eq hal hread
      subst k
      subst hv; subst hP; subst hPi
      have hsize : sizeOf τ_inner < sizeOf v.toBC := by
        rw [hto.toBC_eq]
        simp
        omega
      obtain ⟨ℓ, P_b, hveq⟩ := toBC_shrBorrow_inv hto
      subst hveq
      obtain ⟨π_l, π_a, β, v_l, v_a, hEl, hdisj, hle, hpe_prefix, hrel⟩ :=
        hwf.sbToSl hread
      obtain ⟨ρ_a, hreal⟩ := hpe_prefix.envRead_output
        (hEl.append (Read.shrLoan rfl rfl (Read.base rfl rfl)))
      have hal_a := hwf.allLive_read hreal
      obtain ⟨v_out, v', v_c, π', hpe_out, hcopy, hsub, hto_c, hnv, hwt,
          halc, hshape, hlinked⟩ :=
        placeEval_copy_shared hwf hinner v_a hrel.1
          Finset.Subset.rfl hreal.loanSet_subset hcp
          π_a ρ_a hal_a hal.2 hreal
      exact ⟨v_out, v', v_c, π',
        PlaceEval.derefShrBorrow rfl hEl rfl (Or.inl rfl)
          (hpe_prefix.deref_to_immut.then hpe_out),
        hcopy, hsub, hto_c, hnv, hwt, halc, hshape, hlinked⟩
  | enterSharedLoan hv hk hP hPi hinner =>
      intro hk' τ' hcp pre ρ hto hto_eq hal hread
      subst hv; subst hP; subst hPi
      obtain ⟨ℓ, v_inner, rfl, hto_inner⟩ := toBC_shrLoan_inv hto
      obtain ⟨v_a, v', v_c, π', hpe, hcopy, hsub, hto_c, hnv, hwt, halc,
          hshape, hlinked⟩ :=
        placeEval_copy hwf hinner v_inner _ rfl τ₀ hτ₀ hk' hcp
          (pre ++ [BC.PathElem.loan])
          ⟨ρ.pos, ρ.projs ++ [BC.PathElem.loan]⟩
          hto_inner hto_inner.toBC_eq hal.2
          (hread.append (Read.shrLoan rfl rfl (Read.base rfl rfl)))
      exact ⟨v_a, v', v_c, π', PlaceEval.enterSharedLoan rfl (by decide) hpe,
        hcopy, hsub, hto_c, hnv, hwt, halc, hshape, hlinked⟩
  | fieldFst hv hP hPi hinner =>
      intro hk τ' hcp pre ρ hto hto_eq hal hread
      subst hv; subst hP; subst hPi
      obtain ⟨v₁, v₂, rfl, hto₁, hto₂⟩ := toBC_pair_inv hto
      obtain ⟨v_a, v', v_c, π', hpe, hcopy, hsub, hto_c, hnv, hwt, halc,
          hshape, hlinked⟩ :=
        placeEval_copy hwf hinner v₁ _ rfl τ₀ hτ₀ hk hcp
          (pre ++ [BC.PathElem.fst])
          ⟨ρ.pos, ρ.projs ++ [BC.PathElem.fst]⟩
          hto₁ hto₁.toBC_eq hal.1
          (hread.append (Read.fieldFst rfl rfl (Read.base rfl rfl)))
      exact ⟨v_a, v', v_c, π', PlaceEval.fieldFst rfl rfl hpe, hcopy, hsub,
        hto_c, hnv, hwt, halc, hshape, hlinked⟩
  | fieldSnd hv hP hPi hinner =>
      intro hk τ' hcp pre ρ hto hto_eq hal hread
      subst hv; subst hP; subst hPi
      obtain ⟨v₁, v₂, rfl, hto₁, hto₂⟩ := toBC_pair_inv hto
      obtain ⟨v_a, v', v_c, π', hpe, hcopy, hsub, hto_c, hnv, hwt, halc,
          hshape, hlinked⟩ :=
        placeEval_copy hwf hinner v₂ _ rfl τ₀ hτ₀ hk hcp
          (pre ++ [BC.PathElem.snd])
          ⟨ρ.pos, ρ.projs ++ [BC.PathElem.snd]⟩
          hto₂ hto₂.toBC_eq hal.2
          (hread.append (Read.fieldSnd rfl rfl (Read.base rfl rfl)))
      exact ⟨v_a, v', v_c, π', PlaceEval.fieldSnd rfl rfl hpe, hcopy, hsub,
        hto_c, hnv, hwt, halc, hshape, hlinked⟩
termination_by (P₀.length, 2 * sizeOf σ)
decreasing_by
  all_goals subst_vars
  all_goals decreasing_tactic
theorem access_copy {Γ : LftCtx} {Ω : Env} {p : BC.Place}
    {τ τ' : BC.Value} {π : BC.Path}
    (hwf : Env.WellFormed Γ Ω)
    (hacc : BC.EnvAccess Γ Ω.toBC p .immut τ π)
    (hcp : BC.Copy τ τ') :
    ∃ v v' v_c π',
      Place Γ Ω p .immut v π' ∧ Copy Γ Ω v v' ∧
      Subtype Γ Ω Ω.loanSet v' v_c ∧
      ToBC v_c τ' ∧ v_c.NoVml ∧
      WellTyped Γ Ω v_c ∧ Value.AllLive Γ v_c ∧
      v_c.CopyShape ∧ v_c.SharedBorrowLinked Γ Ω := by
  cases hacc with
  | base hfind hlook hacc hpath =>
      obtain ⟨i_l, v_bind, hf_l, hl_l, hto_eq⟩ := Ω.toBC_resolve hfind hlook
      obtain ⟨pr, hpr, hpr2⟩ := Option.map_eq_some_iff.mp hl_l
      have hal : Value.AllLive Γ v_bind :=
        hpr2 ▸ hwf.allLive pr (List.mem_of_getElem? hpr)
      have hto : ToBC v_bind _ := ToBC.total v_bind
      rw [hto_eq] at hto
      have hread : EnvRead Ω ⟨i_l, []⟩ v_bind :=
        EnvRead.base hl_l (Read.base rfl rfl)
      obtain ⟨v, v', v_c, π', hpe, hcopy, hsub, hto_c, hnv, hwt, halc,
          hshape, hlinked⟩ :=
        placeEval_copy hwf hacc v_bind _ rfl _ rfl rfl hcp
          ⟨i_l, []⟩ ⟨i_l, []⟩
          hto hto.toBC_eq hal hread
      exact ⟨v, v', v_c, π', Place.base hf_l hl_l hpe, hcopy, hsub, hto_c,
        hnv, hwt, halc, hshape, hlinked⟩

theorem opCopy_sim {Γ : LftCtx} {Ω : Env} {p : BC.Place} {τ τ' : BC.Value}
    {π : BC.Path}
    (hinv : Env.CoreSimInvariant Γ [] Ω)
    (hacc : BC.EnvAccess Γ Ω.toBC p .immut τ π)
    (hcp : BC.Copy τ τ') :
    CoreOpSim Γ Ω (.copy p) τ' Ω.toBC := by
  obtain ⟨hwf, hlink, hvml, hpartial, hanon⟩ := hinv
  obtain ⟨v, v', v_c, π', hpl, hcopy, hsub, hto, hnv, hwt, halc, hshape, hlinked⟩ :=
    access_copy hwf hacc hcp
  refine ⟨Ω, v_c, EvalOp.copy rfl hpl hcopy hsub rfl, ?_, rfl, hto⟩
  refine ⟨?_, ?_, ?_, ?_, hanon⟩
  · simpa [Env.consAnonList] using
      wf_consAnon_copyShape hwf hshape hlinked hlink hvml hwt halc
  · change Env.VmlLinked Γ (Env.consAnon v_c Ω)
    exact Env.VmlLinked.consAnon_noVml hlink hnv
  · change Env.VmlTyped Γ (Env.consAnon v_c Ω)
    change Env.VmlTyped Γ Ω at hvml
    intro ρ α_s α w σ_s σ_f hread'
    exact (@Env.VmlTyped.consAnon_noVml Γ Ω v_c hvml hnv
      (hshape.loans_subset_env hlinked)) hread'
  · change Env.VirtualBottomPartiallyForgettable Γ Ω at hpartial
    exact Env.VirtualBottomPartiallyForgettable.consAnon_copyShape
      hpartial hshape

/-- Exact operand simulation. The tuple case requires a held-prefix version of the exact
    contract: the first component is deliberately non-droppable while the second is evaluated. -/
theorem opLit_sim_held {Γ : LftCtx} {held : List Value} {Ω : Env} {lv : Literal}
    (hinv : Env.CoreSimInvariant Γ held Ω) :
    CoreOpSimHeld Γ held Ω (.lit lv) lv.toType Ω.toBC := by
  obtain ⟨hwf, hlink, hvml, hpartial, hanon⟩ := hinv
  refine ⟨Ω, .lit lv, EvalOp.lit rfl rfl rfl, ?_, rfl, ToBC.lit rfl rfl⟩
  refine ⟨?_, ?_, ?_, ?_, hanon⟩
  · simpa [Env.consAnonList] using
      wf_consAnon_loanFree hwf rfl (WellTyped.lit rfl) trivial
  · change Env.VmlLinked Γ (Env.consAnon (.lit lv) (Env.consAnonList held Ω))
    exact hlink.consAnon_lit
  · change Env.VmlTyped Γ (Env.consAnon (.lit lv) (Env.consAnonList held Ω))
    exact hvml.consAnon_lit
  · exact hpartial.consAnon_lit

theorem opMove_sim_held {Γ : LftCtx} {held : List Value} {Ω : Env}
    {p : BC.Place} {τ : BC.Value} {π : BC.Path} {Ω_r' : BC.Env}
    (hinv : Env.CoreSimInvariant Γ held Ω)
    (hacc : BC.EnvAccess Γ Ω.toBC p .mut τ π)
    (hmv : τ.isMoveable = true)
    (hwr : BC.EnvWrite Ω.toBC π (.bot τ) Ω_r') :
    CoreOpSimHeld Γ held Ω (.move p) τ Ω_r' := by
  obtain ⟨hwf, hlink, hvml, hpartial, hanon⟩ := hinv
  obtain ⟨i_r, Pi⟩ := π
  obtain ⟨v, i_l, hpl_base, hto, hal⟩ := access_toBC_mut_held hwf hacc
  have hpl := place_mut_lift (held := held) hpl_base
  have hmv_v : v.isMoveable = true := by
    rw [toBC_isMoveable hto]
    exact hmv
  obtain ⟨Ω_full', hwl⟩ := writeExists_of_place hpl (.bot none τ)
  obtain ⟨Ω', hΩ', hwl_base⟩ := envWrite_consAnonList_inv hwl
  subst hΩ'
  have hacc_full :
      BC.EnvAccess Γ (Env.consAnonList held Ω).toBC p .mut τ ⟨i_r, Pi⟩ := by
    simpa using hacc
  have hwr_full :
      BC.EnvWrite (Env.consAnonList held Ω).toBC ⟨i_r, Pi⟩ (.bot τ) Ω_r' := by
    simpa using hwr
  have hto_env :=
    envWrite_toBC hpl hacc_full hwl hwr_full (ToBC.bot rfl rfl)
  refine ⟨Ω', v, EvalOp.move rfl hpl hmv_v hto .refl hwl, ?_, ?_, hto⟩
  · refine ⟨?_, ?_, ?_, ?_,
      hanon.write_place hpl_base hwl_base⟩
    · change WellFormedVal Γ v (Env.consAnonList held Ω')
      exact wf_move_relocate hwf hpl hto hwl hacc.bot_not_mem
    · change Env.VmlLinked Γ (Env.consAnon v (Env.consAnonList held Ω'))
      exact hlink.move_relocate hpl hwl
    · change Env.VmlTyped Γ (Env.consAnon v (Env.consAnonList held Ω'))
      exact hvml.move_relocate hpl hwl
    · exact hpartial.move_relocate hpl hwl hacc.bot_not_mem
  · simpa using hto_env

theorem opCopy_sim_held {Γ : LftCtx} {held : List Value} {Ω : Env}
    {p : BC.Place} {τ τ' : BC.Value} {π : BC.Path}
    (hinv : Env.CoreSimInvariant Γ held Ω)
    (hacc : BC.EnvAccess Γ Ω.toBC p .immut τ π)
    (hcp : BC.Copy τ τ') :
    CoreOpSimHeld Γ held Ω (.copy p) τ' Ω.toBC := by
  obtain ⟨hwf, hlink, hvml, hpartial, hanon⟩ := hinv
  obtain ⟨i, Pi⟩ := π
  have hacc_full :
      BC.EnvAccess Γ (Env.consAnonList held Ω).toBC p .immut τ ⟨i, Pi⟩ := by
    simpa using hacc
  obtain ⟨v, v', v_c, π', hpl, hcopy, hsub, hto, hnv, hwt, halc, hshape, hlinked⟩ :=
    access_copy hwf hacc_full hcp
  refine ⟨Ω, v_c, EvalOp.copy rfl hpl hcopy hsub rfl, ?_, rfl, hto⟩
  refine ⟨?_, ?_, ?_, ?_, hanon⟩
  · simpa [Env.consAnonList] using
      wf_consAnon_copyShape hwf hshape hlinked hlink hvml hwt halc
  · change Env.VmlLinked Γ
      (Env.consAnon v_c (Env.consAnonList held Ω))
    exact Env.VmlLinked.consAnon_noVml hlink hnv
  · change Env.VmlTyped Γ
      (Env.consAnon v_c (Env.consAnonList held Ω))
    exact Env.VmlTyped.consAnon_noVml (Γ := Γ) hvml hnv
      (hshape.loans_subset_env hlinked)
  · exact hpartial.consAnon_copyShape hshape

theorem operand_core_sim_held {Γ : LftCtx} {Ω_r : BC.Env} {op : BC.Operand}
    {τ : BC.Value} {Ω_r' : BC.Env}
    (hbc : BC.EvalOp Γ Ω_r op τ Ω_r') :
    ∀ {held : List Value} {Ω : Env},
      Env.CoreSimInvariant Γ held Ω → Ω.toBC = Ω_r →
      CoreOpSimHeld Γ held Ω op τ Ω_r' := by
  induction hbc with
  | move hop hacc hmv hwr =>
      intro held Ω hinv hΩ
      subst hop
      rw [← hΩ] at hacc hwr
      exact opMove_sim_held hinv hacc hmv hwr
  | copy hop hacc hcp hΩ' =>
      intro held Ω hinv hΩ
      subst hop; subst hΩ'
      rw [← hΩ] at hacc
      simpa [hΩ] using opCopy_sim_held hinv hacc hcp
  | lit hop hτ hΩ' =>
      intro held Ω hinv hΩ
      subst hop; subst hτ; subst hΩ'
      simpa [hΩ] using opLit_sim_held hinv
  | pair hop hτ he₁ he₂ ih₁ ih₂ =>
      intro held Ω hinv hΩ
      subst hop
      obtain ⟨Ω₁, v₁, he₁l, hinv₁, hΩ₁, hto₁⟩ := ih₁ hinv hΩ
      obtain ⟨Ω₂, v₂, he₂l, hinv₂, hΩ₂, hto₂⟩ := ih₂ hinv₁ hΩ₁
      obtain ⟨hwf₂, hlink₂, hvml₂, hpartial₂, hanon₂⟩ := hinv₂
      refine ⟨Ω₂, .pair v₁ v₂, ?_, ?_, hΩ₂, ?_⟩
      · exact EvalOp.pair rfl rfl he₁l (by simpa [Env.consAnonList] using he₂l)
      · refine ⟨?_, ?_, ?_, ?_, hanon₂⟩
        · simpa [Env.consAnonList] using wf_pair_of_stack hwf₂
        · change Env.VmlLinked Γ
            (Env.consAnon (.pair v₁ v₂) (Env.consAnonList held Ω₂))
          change Env.VmlLinked Γ
            (Env.consAnon v₂ (Env.consAnon v₁ (Env.consAnonList held Ω₂))) at hlink₂
          exact Env.VmlLinked.pair_of_stack hlink₂
        · change Env.VmlTyped Γ
            (Env.consAnon (.pair v₁ v₂) (Env.consAnonList held Ω₂))
          change Env.VmlTyped Γ
            (Env.consAnon v₂ (Env.consAnon v₁ (Env.consAnonList held Ω₂))) at hvml₂
          intro ρ α_s α w σ_s σ_f hread
          exact (@Env.VmlTyped.pair_of_stack Γ v₁ v₂
            (Env.consAnonList held Ω₂) hvml₂) hread
        · change Env.VirtualBottomPartiallyForgettable Γ
            (Env.consAnon v₂
              (Env.consAnon v₁ (Env.consAnonList held Ω₂))) at hpartial₂
          exact Env.VirtualBottomPartiallyForgettable.pair_of_stack hpartial₂
      · subst hτ
        exact ToBC.pair rfl rfl hto₁ hto₂

theorem operand_core_sim {Γ : LftCtx} {Ω : Env} {op : BC.Operand} {τ : BC.Value}
    {Ω_r' : BC.Env}
    (hbc : BC.EvalOp Γ Ω.toBC op τ Ω_r')
    (hinv : Env.CoreSimInvariant Γ [] Ω) :
    CoreOpSim Γ Ω op τ Ω_r' := by
  simpa [CoreOpSimHeld, CoreOpSim, Env.consAnonList] using (operand_core_sim_held hbc hinv rfl)

end BorrowCheck.LLBCA
