import BorrowCheck.LLBCA.Proofs.Sim.Operand
import BorrowCheck.LLBCA.Proofs.Sim.Access
import BorrowCheck.LLBCA.Proofs.Sim.Place
import BorrowCheck.LLBCA.Proofs.Sim.Rvalue.SharedReloc
import BorrowCheck.LLBCA.Proofs.Sim.Rvalue.SharedAccess

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx Path LftLive LftGe)

theorem exists_freshLoan (Ω : Env) : ∃ ℓ, Ω.FreshLoan ℓ := by
  refine ⟨⟨(Ω.loans.map LLBC.LoanId.id).foldr Nat.max 0 + 1⟩, ?_⟩
  simp only [Env.FreshLoan]
  intro hmem
  have h1 : ((Ω.loans.map LLBC.LoanId.id).foldr Nat.max 0 + 1) ∈
      Ω.loans.map LLBC.LoanId.id :=
    List.mem_map.mpr ⟨_, hmem, rfl⟩
  have h2 : ∀ (l : List Nat) (n : Nat),
      n ∈ l → n ≤ l.foldr Nat.max 0 := by
    intro l
    induction l with
    | nil =>
        intro n hn
        simp at hn
    | cons a l ih =>
        intro n hn
        simp only [List.foldr_cons]
        rcases List.mem_cons.mp hn with rfl | hn'
        · exact Nat.le_max_left _ _
        · exact le_trans (ih n hn') (Nat.le_max_right _ _)
  exact absurd (h2 _ _ h1) (by omega)

theorem Env.VmlTyped.tail_consAnon {Γ : LftCtx} {Ω : Env} {v : Value}
    (hlf : v.loans = [])
    (h : Env.VmlTyped Γ (Env.consAnon v Ω)) :
    Env.VmlTyped Γ Ω := by
  intro π α_s α w τ_s τ_f hread
  exact (h ((consAnon_envRead_succ (v := v)).mpr hread)).mapEnv
    (Env.mutLoansInto_tail_loanFree hlf)

theorem Env.VmlLinked.tail_consAnon {Γ : LftCtx} {Ω : Env} {v : Value}
    (h : Env.VmlLinked Γ (Env.consAnon v Ω)) : Env.VmlLinked Γ Ω := by
  intro π α_s α w τ_s τ_f hread
  exact h ((consAnon_envRead_succ (v := v)).mpr hread)

theorem Env.VmlTyped.box_of_held {Γ : LftCtx} {Ω : Env} {v : Value}
    (h : Env.VmlTyped Γ (Env.consAnon v Ω)) :
    Env.VmlTyped Γ (Env.consAnon (.box v) Ω) := by
  intro π α_s α w τ_s τ_f hread
  obtain ⟨π', _, hread'⟩ := boxShift_read_input hread (by simp)
  exact (h hread').mapEnv Env.mutLoansInto_consAnon_box

theorem Env.VmlLinked.box_of_held {Γ : LftCtx} {Ω : Env} {v : Value}
    (h : Env.VmlLinked Γ (Env.consAnon v Ω)) :
    Env.VmlLinked Γ (Env.consAnon (.box v) Ω) := by
  intro π α_s α w τ_s τ_f hread
  obtain ⟨π', _, hread'⟩ := boxShift_read_input hread (by simp)
  exact h hread'

theorem toBC_lit_inv {v : Value} {τ_lit : BC.Literal.Ty}
    (h : ToBC v (.lit τ_lit)) :
    ∃ lv : Literal, v = .lit lv ∧ lv.toType = .lit τ_lit := by
  cases h with
  | lit hv hτ => exact ⟨_, hv, hτ.symm⟩
  | pair _ hτ _ _ => simp at hτ
  | mutLoan _ hτ => simp at hτ
  | mutBorrow _ _ hτ => simp at hτ
  | virtualMutLoan _ hτ => simp at hτ
  | shrLoan _ _ hτ => simp at hτ
  | shrBorrow _ hτ => simp at hτ
  | box _ _ hτ => simp at hτ
  | bot _ hτ => simp at hτ

theorem simInvariant_tail_lit {Γ : LftCtx} {Ω : Env} {lv : Literal}
    (h : Env.CoreSimInvariant Γ [.lit lv] Ω) :
    Env.CoreSimInvariant Γ [] Ω := by
  obtain ⟨hwf, hlink, hvml, hpartial, hanon⟩ := h
  refine ⟨?_, ?_, ?_, ?_, hanon⟩
  · simpa [Env.consAnonList] using
      wf_tail_loanFree hwf (by simp [Value.loans])
  · change Env.VmlLinked Γ Ω
    change Env.VmlLinked Γ (Env.consAnon (.lit lv) Ω) at hlink
    exact hlink.tail_consAnon
  · change Env.VmlTyped Γ Ω
    change Env.VmlTyped Γ (Env.consAnon (.lit lv) Ω) at hvml
    exact hvml.tail_consAnon (by simp [Value.loans])
  · change Env.VirtualBottomPartiallyForgettable Γ
      (Env.consAnon (.lit lv) Ω) at hpartial
    exact hpartial.tail_consAnon_loanFree (by simp [Value.loans])

theorem rvOp_sim {Γ : LftCtx} {Ω : Env} {o : BC.Operand} {τ : BC.Value}
    {Ω_r' : BC.Env}
    (h : CoreOpSim Γ Ω o τ Ω_r') :
    CoreRvSim Γ Ω (.op o) τ Ω_r' := by
  obtain ⟨Ω', v, he, hinv, hΩ, hto⟩ := h
  exact ⟨Ω', v, EvalRv.op rfl he, hinv, hΩ, hto⟩

theorem rvBoolNeg_sim {Γ : LftCtx} {Ω : Env} {o : BC.Operand} {Ω_r' : BC.Env}
    (hinv : Env.CoreSimInvariant Γ [] Ω)
    (ho : BC.EvalOp Γ Ω.toBC o (.lit .bool) Ω_r') :
    CoreRvSim Γ Ω (.unOp .neg o) (.lit .bool) Ω_r' := by
  obtain ⟨Ω', v, he, hinv', hΩ, hto⟩ := operand_core_sim ho hinv
  obtain ⟨lv, hv, hty⟩ := toBC_lit_inv hto
  subst hv
  obtain ⟨b, rfl⟩ : ∃ b, lv = .bool b := by
    cases lv with
    | bool b => exact ⟨b, rfl⟩
    | u32 _ => simp [BC.Literal.Val.toType, BC.Literal.Val.ty] at hty
    | i32 _ => simp [BC.Literal.Val.toType, BC.Literal.Val.ty] at hty
  obtain ⟨hwf, hlink, hvml, hpartial, hanon⟩ := hinv'
  have hwfΩ : Env.WellFormedAndLive Γ Ω' :=
    wf_tail_loanFree hwf (by simp [Value.loans])
  have hvmlΩ : Env.VmlTyped Γ Ω' := by
    change Env.VmlTyped Γ (Env.consAnon (.lit (.bool b)) Ω') at hvml
    exact hvml.tail_consAnon (by simp [Value.loans])
  have hlinkΩ : Env.VmlLinked Γ Ω' := by
    change Env.VmlLinked Γ (Env.consAnon (.lit (.bool b)) Ω') at hlink
    exact hlink.tail_consAnon
  have hpartialΩ : Env.VirtualBottomPartiallyForgettable Γ Ω' := by
    change Env.VirtualBottomPartiallyForgettable Γ
      (Env.consAnon (.lit (.bool b)) Ω') at hpartial
    exact hpartial.tail_consAnon_loanFree (by simp [Value.loans])
  refine ⟨Ω', .lit (.bool (!b)), EvalRv.boolNeg rfl he rfl, ?_, hΩ,
    ToBC.lit rfl rfl⟩
  refine ⟨?_, ?_, ?_, ?_, hanon⟩
  · simpa [Env.consAnonList] using
      wf_consAnon_loanFree hwfΩ rfl (Value.WellFormed.lit rfl) trivial
  · change Env.VmlLinked Γ (Env.consAnon (.lit (.bool (!b))) Ω')
    exact hlinkΩ.consAnon_lit
  · change Env.VmlTyped Γ (Env.consAnon (.lit (.bool (!b))) Ω')
    exact hvmlΩ.consAnon_lit
  · exact hpartialΩ.consAnon_lit

theorem rvU32Add_sim {Γ : LftCtx} {Ω : Env} {o₁ o₂ : BC.Operand}
    {Ω_r₁ Ω_r' : BC.Env}
    (hinv : Env.CoreSimInvariant Γ [] Ω)
    (ho₁ : BC.EvalOp Γ Ω.toBC o₁ (.lit .u32) Ω_r₁)
    (ho₂ : BC.EvalOp Γ Ω_r₁ o₂ (.lit .u32) Ω_r') :
    CoreRvSim Γ Ω (.binOp .add o₁ o₂) (.lit .u32) Ω_r' := by
  obtain ⟨Ω₁, v₁, he₁, hinv₁, hΩ₁, hto₁⟩ := operand_core_sim ho₁ hinv
  obtain ⟨lv₁, hv₁, hty₁⟩ := toBC_lit_inv hto₁
  subst hv₁
  obtain ⟨n, rfl⟩ : ∃ n, lv₁ = .u32 n := by
    cases lv₁ with
    | u32 n => exact ⟨n, rfl⟩
    | bool _ => simp [BC.Literal.Val.toType, BC.Literal.Val.ty] at hty₁
    | i32 _ => simp [BC.Literal.Val.toType, BC.Literal.Val.ty] at hty₁
  have hinv₁' := simInvariant_tail_lit hinv₁
  rw [← hΩ₁] at ho₂
  obtain ⟨Ω₂, v₂, he₂, hinv₂, hΩ₂, hto₂⟩ := operand_core_sim ho₂ hinv₁'
  obtain ⟨lv₂, hv₂, hty₂⟩ := toBC_lit_inv hto₂
  subst hv₂
  obtain ⟨m, rfl⟩ : ∃ m, lv₂ = .u32 m := by
    cases lv₂ with
    | u32 m => exact ⟨m, rfl⟩
    | bool _ => simp [BC.Literal.Val.toType, BC.Literal.Val.ty] at hty₂
    | i32 _ => simp [BC.Literal.Val.toType, BC.Literal.Val.ty] at hty₂
  obtain ⟨hwf₂, hlink₂, hvml₂, hpartial₂, hanon₂⟩ := hinv₂
  have hwfΩ₂ : Env.WellFormedAndLive Γ Ω₂ :=
    wf_tail_loanFree hwf₂ (by simp [Value.loans])
  have hvmlΩ₂ : Env.VmlTyped Γ Ω₂ := by
    change Env.VmlTyped Γ (Env.consAnon (.lit (.u32 m)) Ω₂) at hvml₂
    exact hvml₂.tail_consAnon (by simp [Value.loans])
  have hlinkΩ₂ : Env.VmlLinked Γ Ω₂ := by
    change Env.VmlLinked Γ (Env.consAnon (.lit (.u32 m)) Ω₂) at hlink₂
    exact hlink₂.tail_consAnon
  have hpartialΩ₂ : Env.VirtualBottomPartiallyForgettable Γ Ω₂ := by
    change Env.VirtualBottomPartiallyForgettable Γ
      (Env.consAnon (.lit (.u32 m)) Ω₂) at hpartial₂
    exact hpartial₂.tail_consAnon_loanFree (by simp [Value.loans])
  refine ⟨Ω₂, .lit (.u32 (n + m)), EvalRv.u32Add rfl he₁ he₂ rfl, ?_, hΩ₂,
    ToBC.lit rfl rfl⟩
  refine ⟨?_, ?_, ?_, ?_, hanon₂⟩
  · simpa [Env.consAnonList] using
      wf_consAnon_loanFree hwfΩ₂ rfl (Value.WellFormed.lit rfl) trivial
  · change Env.VmlLinked Γ (Env.consAnon (.lit (.u32 (n + m))) Ω₂)
    exact hlinkΩ₂.consAnon_lit
  · change Env.VmlTyped Γ (Env.consAnon (.lit (.u32 (n + m))) Ω₂)
    exact hvmlΩ₂.consAnon_lit
  · exact hpartialΩ₂.consAnon_lit

theorem rvNew_sim {Γ : LftCtx} {Ω : Env} {o : BC.Operand} {τ : BC.Value}
    {Ω_r' : BC.Env}
    (hinv : Env.CoreSimInvariant Γ [] Ω)
    (ho : BC.EvalOp Γ Ω.toBC o τ Ω_r') :
    CoreRvSim Γ Ω (.new o) (.box τ) Ω_r' := by
  obtain ⟨Ω', v, he, hinv', hΩ, hto⟩ := operand_core_sim ho hinv
  obtain ⟨hwf, hlink, hvml, hpartial, hanon⟩ := hinv'
  refine ⟨Ω', .box v, EvalRv.new rfl he rfl, ?_, hΩ, ToBC.box rfl hto rfl⟩
  refine ⟨?_, ?_, ?_, ?_, hanon⟩
  · simpa [Env.consAnonList] using wf_consAnon_box hwf
  · change Env.VmlLinked Γ (Env.consAnon (.box v) Ω')
    change Env.VmlLinked Γ (Env.consAnon v Ω') at hlink
    exact hlink.box_of_held
  · change Env.VmlTyped Γ (Env.consAnon (.box v) Ω')
    change Env.VmlTyped Γ (Env.consAnon v Ω') at hvml
    exact hvml.box_of_held
  · change Env.VirtualBottomPartiallyForgettable Γ
      (Env.consAnon v Ω') at hpartial
    exact hpartial.box_of_held

theorem PartialSubtypeVT.mutBorrow_relocate
    {Γ : LftCtx} {Ω Ω' : Env} {v_c w : Value}
    {i : Nat} {Pi : BC.PathElems} {ℓ : LoanId}
    {α β : Lifetime} {τ_p : BC.Value}
    (hlook : Ω.lookup i = some w) (hread_v : MutRead w Pi v_c)
    (hwr : EnvWrite Ω ⟨i, Pi⟩
      (.mutLoan ℓ α α τ_p τ_p) Ω')
    {u : Value} {τ : BC.Value}
    (h : PartialSubtypeVT Γ Ω u τ) :
    PartialSubtypeVT Γ
      (Env.consAnon (.mutBorrow ℓ β τ_p v_c) Ω') u τ := by
  apply h.mapEnv
  exact {
    mutLoan := fun hloan => by
      obtain ⟨ρ_l, hrel, hloan'⟩ :=
        relocMB_out_simple hlook hread_v hwr
          ⟨by simp, by simp, by simp, by simp⟩ hloan
      exact ⟨ρ_l, hloan'⟩
    shrLoanPlace := fun hloan hplace => by
      obtain ⟨ρ_l, hrel, hloan'⟩ :=
        relocMB_out_simple hlook hread_v hwr
          ⟨by simp, by simp, by simp, by simp⟩ hloan
      obtain ⟨ρ', hrel', hplace'⟩ :=
        PlaceEval.relocMB_out hlook hread_v hwr hrel hplace
      exact ⟨ρ_l, ρ', hloan', hplace'⟩
  }

theorem PartialForgettable.mutBorrow_relocate
    {Γ : LftCtx} {Ω Ω' : Env} {v_c w : Value}
    {i : Nat} {Pi : BC.PathElems} {ℓ : LoanId}
    {α β : Lifetime} {τ_p : BC.Value}
    (hlook : Ω.lookup i = some w) (hread_v : MutRead w Pi v_c)
    (hwr : EnvWrite Ω ⟨i, Pi⟩
      (.mutLoan ℓ α α τ_p τ_p) Ω')
    {u : Value} {track : Option Lifetime}
    (h : PartialForgettable Γ Ω track u) :
    PartialForgettable Γ
      (Env.consAnon (.mutBorrow ℓ β τ_p v_c) Ω') track u := by
  apply h.mapEnv
  exact {
    mutLoan := fun hloan => by
      obtain ⟨ρ_l, hrel, hloan'⟩ :=
        relocMB_out_simple hlook hread_v hwr
          ⟨by simp, by simp, by simp, by simp⟩ hloan
      exact ⟨ρ_l, hloan'⟩
    shrLoanPlace := fun hloan hplace => by
      obtain ⟨ρ_l, hrel, hloan'⟩ :=
        relocMB_out_simple hlook hread_v hwr
          ⟨by simp, by simp, by simp, by simp⟩ hloan
      obtain ⟨ρ', hrel', hplace'⟩ :=
        PlaceEval.relocMB_out hlook hread_v hwr hrel hplace
      exact ⟨ρ_l, ρ', hloan', hplace'⟩
  }

theorem relocMB_in_virtualBottom
    {Ω Ω' : Env} {v_c w : Value}
    {i : Nat} {Pi : BC.PathElems} {ℓ : LoanId}
    {α β : Lifetime} {τ_p : BC.Value}
    (hlook : Ω.lookup i = some w) (hread_v : MutRead w Pi v_c)
    (hwr : EnvWrite Ω ⟨i, Pi⟩
      (.mutLoan ℓ α α τ_p τ_p) Ω')
    (hnoBot : BC.PathElem.bot ∉ Pi)
    {ρ : BC.Path} {u : Value} {τ : BC.Value}
    (hread : EnvRead
      (Env.consAnon (.mutBorrow ℓ β τ_p v_c) Ω')
      ρ (.bot (some u) τ)) :
    ∃ σ, EnvRead Ω σ (.bot (some u) τ) := by
  cases hwr with
  | @base old out hlook_w hwrite hΩ =>
      subst hΩ
      have hold := Option.some.inj (hlook.symm.trans hlook_w)
      subst old
      obtain ⟨pos, P⟩ := ρ
      cases pos with
      | zero =>
          rw [consAnon_envRead_zero] at hread
          cases hread with
          | derefMutBorrow he hP hread_inner =>
              injection he with hℓ hβ hτ hv
              subst_vars
              exact ⟨⟨i, _⟩, EnvRead.base hlook
                (hread_v.toRead.append hread_inner)⟩
          | _ => simp_all
      | succ k =>
          by_cases hk : k = i
          · subst k
            rw [consAnon_envRead_succ] at hread
            cases hread with
            | base hlook' hread' =>
                rw [Env.lookup_update_self hlook] at hlook'
                injection hlook' with hout
                subst out
                rcases write_readI hwrite hread' with
                  ⟨hdisj, hread_old⟩ |
                  ⟨St, hP, hread_new⟩ |
                  ⟨St, hPi, hSt, mid, hread_mid, hwrite_mid⟩
                · exact ⟨⟨i, P⟩, EnvRead.base hlook hread_old⟩
                · cases hread_new <;> simp_all
                · cases hwrite_mid <;> simp_all
          · rw [consAnon_envRead_succ] at hread
            exact ⟨⟨k, P⟩,
              (reloc_succ_ne
                (v := .mutBorrow ℓ β τ_p v_c)
                (w' := out) hk).mp
                ((consAnon_envRead_succ
                  (v := .mutBorrow ℓ β τ_p v_c)).mpr hread)⟩

theorem Env.VirtualBottomPartiallyForgettable.mutBorrow_relocate
    {Γ : LftCtx} {Ω Ω' : Env} {p : BC.Place}
    {v_c : Value} {i : Nat} {Pi : BC.PathElems} {ℓ : LoanId}
    {α β : Lifetime} {τ_p : BC.Value}
    (hpartial : Env.VirtualBottomPartiallyForgettable Γ Ω)
    (hpl : Place Γ Ω p .mut v_c ⟨i, Pi⟩)
    (hwr : EnvWrite Ω ⟨i, Pi⟩
      (.mutLoan ℓ α α τ_p τ_p) Ω')
    (hnoBot : BC.PathElem.bot ∉ Pi) :
    Env.VirtualBottomPartiallyForgettable Γ
      (Env.consAnon (.mutBorrow ℓ β τ_p v_c) Ω') := by
  cases hpl with
  | base hfind hlook hpe =>
      obtain ⟨Pi₀, hπ, hread_v⟩ := place_mut_read hpe rfl
      simp only [BC.Path.mk.injEq, List.nil_append] at hπ
      obtain ⟨rfl, rfl⟩ := hπ
      intro ρ u τ hread
      obtain ⟨σ, hread_old⟩ :=
        relocMB_in_virtualBottom hlook hread_v hwr hnoBot hread
      exact (hpartial hread_old).mutBorrow_relocate
        hlook hread_v hwr

theorem Env.VmlTyped.mutBorrow_relocate {Γ : LftCtx} {Ω Ω' : Env} {p : BC.Place}
    {v_c : Value} {i : Nat} {Pi : BC.PathElems} {ℓ : LoanId}
    {α β : Lifetime} {τ_p : BC.Value}
    (hvml : Env.VmlTyped Γ Ω)
    (hpl : Place Γ Ω p .mut v_c ⟨i, Pi⟩)
    (hwr : EnvWrite Ω ⟨i, Pi⟩ (.mutLoan ℓ α α τ_p τ_p) Ω') :
    Env.VmlTyped Γ (Env.consAnon (.mutBorrow ℓ β τ_p v_c) Ω') := by
  /- BLOCKER (documented, not a rule/invariant issue): unlike the move case
     (`Env.VmlTyped.move_relocate` in `Sim/Operand.lean`, closed via a new
     `Env.mutLoansInto_move_relocate` lemma), this operation *creates a fresh loan* `ℓ`: the
     accessed subtree at `⟨i, Pi⟩` is overwritten with `.mutLoan ℓ α α τ_p τ_p` and `v_c` is held
     as `.mutBorrow ℓ β τ_p v_c` in a new anonymous binding. The combined environment's loan set is
     `Ω.loanSet ∪ {ℓ}` — a *strict superset* of `Ω.loanSet` whenever `ℓ` is fresh (and this lemma
     does not even assume `Ω.FreshLoan ℓ`, unlike its `Env.WellFormedAndLive`-level counterpart
     `wf_mutBorrow_relocate` in `Sim/Rvalue/MutBorrowReloc.lean`, which does).

     `Env.MutLoansInto Ω Ω'` (`BC/../Subtyping.lean`) requires *exact* loan-set equality
     (`Ω.loanSet = Ω'.loanSet`), so it cannot hold here — it was designed for loan-preserving
     relocations (moves), not loan-*introducing* ones. But `Value.VmlTyped.mapEnv`/
     `HasType.mapEnv`, the only transport tools available to carry an existing `HasType (Γ.kill
     α) Ω w τ_f` witness (from `hvml hread_old`) across to the new environment, both require
     exactly an `Env.MutLoansInto` instance. There is no weaker transport lemma available for
     "`Ω`'s reachable mutable loans stay reachable, plus one disjoint fresh loan is added" (which
     is what would actually be needed: reachability-preservation, as already established by
     `relocMB_out_simple`/`relocMB_in_*` in this file, together with a fact that `Subtype`'s
     internal `Λ`-threading — the "loan ids already spoken for" side condition used e.g. by
     `Subtype.shrLoanRight`'s `ℓ ∉ Λ` — remains satisfiable after growing `Λ` by one genuinely
     fresh element).

     Building that weaker transport principle would mean re-deriving most of `HasType.mapEnv`'s
     (itself currently `sorry`-blocked in `Subtyping.lean`) structural induction with a different
     hypothesis — substantial, `Subtyping.lean`-scale infrastructure work belonging to that file,
     not a `Sim/Rvalue*` proof gap. Left as a documented sorry pending that infrastructure. -/
  sorry
/-
  cases hpl with
  | base hfind hlook hpe =>
      obtain ⟨Pi₀, hπ, hread_v⟩ := place_mut_read hpe rfl
      simp only [BC.Path.mk.injEq, List.nil_append] at hπ
      obtain ⟨rfl, rfl⟩ := hπ
      intro π γ_s γ w τ_s τ_f hread
      obtain ⟨σ, _, hread_old⟩ :=
        relocMB_in_simple hlook hread_v hwr
          ⟨by simp, by simp, by simp, by simp, by simp⟩ hread
      exact hvml hread_old
-/

theorem Env.VmlLinked.mutBorrow_relocate {Γ : LftCtx} {Ω Ω' : Env}
    {p : BC.Place} {v_c : Value} {i : Nat} {Pi : BC.PathElems}
    {ℓ : LoanId} {α β : Lifetime} {τ_p : BC.Value}
    (hvml : Env.VmlLinked Γ Ω)
    (hpl : Place Γ Ω p .mut v_c ⟨i, Pi⟩)
    (hwr : EnvWrite Ω ⟨i, Pi⟩ (.mutLoan ℓ α α τ_p τ_p) Ω') :
    Env.VmlLinked Γ (Env.consAnon (.mutBorrow ℓ β τ_p v_c) Ω') := by
  cases hpl with
  | base hfind hlook hpe =>
      obtain ⟨Pi₀, hπ, hread_v⟩ := place_mut_read hpe rfl
      simp only [BC.Path.mk.injEq, List.nil_append] at hπ
      obtain ⟨rfl, rfl⟩ := hπ
      intro π γ_s γ w τ_s τ_f hread
      obtain ⟨σ, _, hread_old⟩ :=
        relocMB_in_simple hlook hread_v hwr
          ⟨by simp, by simp, by simp, by simp, by simp⟩ hread
      exact hvml hread_old

theorem rvMutBorrow_sim {Γ : LftCtx} {Ω : Env} {p : BC.Place}
    {τ_p τ_c : BC.Value} {π : Path} {α β : Lifetime} {Ω_r' : BC.Env}
    (hinv : Env.CoreSimInvariant Γ [] Ω)
    (hacc : BC.EnvAccess Γ Ω.toBC p .mut τ_c π)
    (hcompat : BC.Compat τ_p τ_c)
    (hwfτ : BC.Value.AllLive Γ τ_p)
    (hβ : LftLive Γ β) (hαβ : LftGe Γ α β)
    (hwr : BC.EnvWrite Ω.toBC π (.mutLoan α τ_p) Ω_r') :
    CoreRvSim Γ Ω (.mutBorrow p) (.mutBorrow β τ_p τ_c) Ω_r' := by
  obtain ⟨hwf, hlink, hvml, hpartial, hanon⟩ := hinv
  obtain ⟨i, Pi⟩ := π
  obtain ⟨v_c, i_l, hpl, hto_c, hal⟩ := access_toBC_mut hwf hacc
  have hα := hwf.lftWf.live_of_ge hβ hαβ
  obtain ⟨ℓ, hfresh⟩ := exists_freshLoan Ω
  obtain ⟨Ω', hwl⟩ :=
    writeExists_of_place hpl (.mutLoan ℓ α α τ_p τ_p)
  refine ⟨Ω', .mutBorrow ℓ β τ_p v_c,
    EvalRv.mutBorrow rfl hpl hto_c hcompat hwfτ hβ hαβ hfresh hwl rfl, ?_,
    envWrite_toBC hpl hacc hwl hwr (ToBC.mutLoan rfl rfl),
    ToBC.mutBorrow rfl hto_c rfl⟩
  refine ⟨wf_mutBorrow_relocate hwf hpl hto_c hwfτ hcompat hα hβ hαβ hfresh hwl
      hacc.bot_not_mem,
    ?_, ?_, ?_, hanon.write_place hpl hwl⟩
  · exact hlink.mutBorrow_relocate hpl hwl
  · exact hvml.mutBorrow_relocate hpl hwl
  · exact hpartial.mutBorrow_relocate hpl hwl hacc.bot_not_mem

theorem rvShrBorrowFresh_sim {Γ : LftCtx} {Ω : Env} {p : BC.Place}
    {τ_a τ_l τ_c : BC.Value} {π : Path} {α β : Lifetime} {Ω_r' : BC.Env}
    (hinv : Env.CoreSimInvariant Γ [] Ω)
    (hacc : BC.EnvAccess Γ Ω.toBC p .noShrDeref τ_a π)
    (hβ : LftLive Γ β) (hαβ : LftGe Γ α β)
    (hsub : BC.Subtype Γ τ_a τ_l) (hss : BC.SharedSubtype Γ τ_l τ_c)
    (hal_l : BC.Value.AllLive Γ τ_l) (hal_c : BC.Value.AllLive Γ τ_c)
    (hwr : BC.EnvWrite Ω.toBC π (.shrLoan α τ_l) Ω_r') :
    CoreRvSim Γ Ω (.shrBorrow p) (.shrBorrow β τ_c) Ω_r' := by
  obtain ⟨hwf, hlink, hvml, hpartial, hanon⟩ := hinv
  change Env.WellFormedAndLive Γ Ω at hwf
  change Env.VmlLinked Γ Ω at hlink
  change Env.VmlTyped Γ Ω at hvml
  obtain ⟨i, Pi⟩ := π
  obtain ⟨v_a, i_l, hpl, hto_v, hal⟩ :=
    access_toBC_noShrDeref hwf hacc
  have hsub_l : BC.Subtype Γ τ_a τ_l := hsub
  obtain ⟨ρ, hread⟩ := hpl.envRead
  have hwt_a := hwf.wellTyped_of_envRead hread
  have hvml_a : Value.VmlTyped Γ Ω v_a :=
    Env.VmlTyped.value_of_envRead (Γ := Γ) hvml hread
  have hlink_a : Value.VmlLinked Γ v_a := by
    intro Q α_s γ w σ_s σ_f hr
    exact hlink (hread.append hr)
  have hlinked_a : Value.SharedBorrowLinked Γ Ω v_a :=
    Env.WellFormedAndLive.sharedBorrowLinked_of_envRead hwf hread
  have hmut_a : Value.MutLoanLinked Γ v_a :=
    hwf.mutLoanLinked_of_envRead hread
  have hborrow_a : Value.MutBorrowLinked Γ Ω v_a :=
    hwf.mutBorrowLinked_of_envRead hread
  obtain ⟨v_l, hsub_value, hto_l, hal_value, hwt_l,
      hlink_l, hvml_l, hmut_l⟩ :=
    BC.Subtype.retargetValue hwf.lftWf hsub_l hwf hread hto_v hal hwt_a
      hlink_a hvml_a hmut_a hborrow_a hread.loanSet_subset hal_l
  have hlinked_l : Value.SharedBorrowLinked Γ Ω v_l :=
    Subtype.sharedBorrowLinked hsub_value hlinked_a
  have hborrow_l : Value.MutBorrowLinked Γ Ω v_l :=
    hsub_value.mutBorrowLinked hborrow_a
  have hrel_l : SharedSubtypeVT Γ Ω v_l τ_c :=
    (hto_l.sharedSubtype_refl hlinked_l hlink_l hmut_l hborrow_l).trans hss
  obtain ⟨ℓ, hfresh⟩ := exists_freshLoanSet (Ω.loanSet ∪ v_l.loanSet)
  have hfreshΩ : Ω.FreshLoan ℓ := by
    intro hmem
    exact hfresh (Finset.mem_union.mpr (Or.inl (by
      simpa [Env.loanSet] using hmem)))
  have hfreshValue : ℓ ∉ v_l.loanSet := by
    intro hmem
    exact hfresh (Finset.mem_union.mpr (Or.inr hmem))
  obtain ⟨Ω', hwl⟩ := writeExists_of_place_shared hpl (.shrLoan ℓ α v_l)
  refine ⟨Ω', .shrBorrow ℓ [] β τ_c,
    EvalRv.shrBorrowFresh rfl hpl hβ hαβ hsub_value hrel_l
      hal_value hal_c hfreshΩ hfreshValue hwl rfl,
    ?_,
    envWrite_toBC_noShrDeref hpl hacc hwl hwr (ToBC.shrLoan rfl hto_l rfl),
    ToBC.shrBorrow rfl rfl⟩
  obtain ⟨hwf', hlink', hvml'⟩ :=
    sharedLoan_write_preserves hwf hlink hvml hpl hto_v
      (hwf.lftWf.live_of_ge hβ hαβ) hsub_value hto_l
      hal_value hwt_l hlink_l hvml_l hmut_l hfreshΩ hfreshValue
      hacc.bot_not_mem hwl
  refine ⟨?_, ?_, ?_, ?_,
    hanon.write_place_noShrDeref hpl hwl⟩
  · have hread_l := hwl.read_written.append
      (Read.shrLoan rfl rfl (Read.base rfl rfl))
    have hrel_l' : SharedSubtypeVT Γ Ω' v_l τ_c :=
      (hwf'.sharedSubtype_refl hlink' hread_l hto_l).trans hss
    have hcompat_l' :=
      hrel_l'.toCompat_of_invariant hwf' hlink' hvml'
        ⟨fun _ h => h, fun _ h => BC.LftDead.mem h⟩ hread_l
    simpa [Env.consAnonList] using
      wf_consAnon_freshShrBorrow hwf' hwl hαβ hrel_l' hcompat_l'
        ⟨hβ, hal_c⟩
  · change Env.VmlLinked Γ (Env.consAnon (.shrBorrow ℓ [] β τ_c) Ω')
    exact hlink'.consAnon_shrBorrow
  · change Env.VmlTyped Γ (Env.consAnon (.shrBorrow ℓ [] β τ_c) Ω')
    exact hvml'.consAnon_shrBorrow
  · /- BLOCKER (documented, not a rule/invariant issue): need
       `Env.VirtualBottomPartiallyForgettable Γ (Env.consAnon (.shrBorrow ℓ [] β τ_c) Ω')`. Since
       `.shrBorrow ...` carries no virtual bottom, this reduces (via the generic
       `Env.VirtualBottomPartiallyForgettable.consAnon`, `Sim/Operand.lean`) to
       `Env.VirtualBottomPartiallyForgettable Γ Ω'`, i.e. transporting `hpartial`'s witnesses for
       `Ω` across the shared-loan write `hwl` (which retargets `v_a` to `v_l` via
       `hsub_value : Subtype Γ Ω Ω.loanSet v_a v_l`, a *general* subtyping derivation, not a
       plain structural relocation).

       The natural tool is `PartialForgettable.mapEnv` (`Subtyping.lean`), which needs only the
       *weak* `Env.PartialInto Ω Ω'` (reachability-preserving, not `Env.MutLoansInto`'s exact
       loan-set equality) — so, unlike `Env.VmlTyped.mutBorrow_relocate`/`sharedLoan_write`
       above, this is *not* blocked by loan-set growth from the fresh `ℓ`. But two supporting
       pieces are themselves still `sorry` in files outside this scope: `PartialForgettable.mapEnv`
       itself (`Subtyping.lean`), and `Forgettable.toPartial` (`PartialSubtyping.lean`), which
       would be needed to bridge `Env.WellFormedAndLive.virtualBottomForgettable`'s `Forgettable`
       conclusion (available unconditionally from `hwf'`, no transport needed) into the
       `PartialForgettable` that `Env.VirtualBottomPartiallyForgettable` actually requires.
       Additionally, building the `Env.PartialInto Ω Ω'` instance itself would need a
       `sharedWrite`-specific reachability lemma analogous to `relocMB_out_simple`/
       `PlaceEval.relocMB_out` (`Rvalue/MutBorrowReloc.lean`) adapted to a *retyping* write
       (general `Subtype`, not a fixed structural replacement) — `sharedWrite_mutLoan_target_simple`
       (`Rvalue/SharedReloc.lean`) is close but yields a mutLoan with a possibly *different*
       current lifetime/type after subtyping, not the exact match `Env.PartialInto.mutLoan`
       requires.

       Left as a documented sorry pending the two unfinished `Subtyping.lean`/
       `PartialSubtyping.lean` transport lemmas (owned by the parallel proof effort on those
       files) plus a new `sharedWrite`-reachability helper. -/
    sorry

theorem rvShrBorrowBorrow_sim {Γ : LftCtx} {Ω : Env} {p : BC.Place}
    {P : BC.Projs} {α β : Lifetime} {τ_l τ_a τ_c : BC.Value}
    {π_b : Path} {Pi : BC.PathElems}
    (hinv : Env.CoreSimInvariant Γ [] Ω)
    (hacc : BC.EnvAccess Γ Ω.toBC p .immut (.shrBorrow α τ_l) π_b)
    (hproj : BC.Access Γ τ_l P (.deref β) τ_a Pi)
    (hβ : LftLive Γ β) (hαβ : LftGe Γ α β)
    (hss : BC.SharedSubtype Γ τ_a τ_c)
    (hal_c : BC.Value.AllLive Γ τ_c) :
    CoreRvSim Γ Ω (.shrBorrow (p ++ P)) (.shrBorrow β τ_c) Ω.toBC := by
  obtain ⟨hwf, hlink, hvml, hpartial, hanon⟩ := hinv
  obtain ⟨v, π₀, ρ₀, hpl₀, hrel₀, hread₀, hal₀⟩ :=
    access_shared hwf hlink hacc
  have hal_access := access_toBC_allLive hwf hacc
  obtain ⟨ℓ, P_b, α₀, τ_b, π_b, ρ_b, π_l, π_a, α_l, v_l, v_a,
      hpl, hread_b, hEl, hdisj, hα_lα, hpe_prefix, hrel_a⟩ :=
    hpl₀.normalize_sharedBorrow hwf hrel₀ hal₀ hal_access.1
  obtain ⟨ρ_a, hread_a⟩ := hpe_prefix.envRead_output
    (hEl.append (Read.shrLoan rfl rfl (Read.base rfl rfl)))
  obtain ⟨v_out, π', hpe, hrel_out, hal_out⟩ :=
    placeEval_shared_subtype hwf hproj (.deref β rfl rfl) v_a hrel_a
      π_a ρ_a (hwf.allLive_read hread_a)
      hal_access.2 hread_a
  have hrel_c := hrel_out.trans hss
  obtain ⟨ρ_out, hread_out⟩ := hpe.envRead_output hread_a
  have hcompat_c := hrel_c.toCompat_of_invariant hwf hlink hvml
    ⟨fun _ h => h, fun _ h => BC.LftDead.mem h⟩ hread_out
  have hα_lβ : LftGe Γ α_l β :=
    BC.LftLe.trans hαβ hα_lα
  have hpe_full :
      PlaceEval Γ Ω π_l v_l (P_b ++ P) (.deref β) v_out π' :=
    (hpe_prefix.deref_mono hαβ).then hpe
  refine ⟨Ω, .shrBorrow ℓ (P_b ++ P) β τ_c,
    EvalRv.shrBorrowBorrow rfl hpl hEl hβ hα_lβ hpe_full
      hrel_c hal_c rfl,
    ?_, rfl, ToBC.shrBorrow rfl rfl⟩
  refine ⟨?_, ?_, ?_, ?_, hanon⟩
  · simpa [Env.consAnonList] using
      wf_consAnon_shrBorrow_existing hwf ⟨hβ, bcAllLive_of hal_c⟩
        ⟨π_l, π', α_l, v_l, v_out, hEl,
          hα_lβ, hpe_full, hrel_c, hcompat_c⟩
  · change Env.VmlLinked Γ
      (Env.consAnon (.shrBorrow ℓ (P_b ++ P) β τ_c) Ω)
    exact hlink.consAnon_shrBorrow
  · change Env.VmlTyped Γ
      (Env.consAnon (.shrBorrow ℓ (P_b ++ P) β τ_c) Ω)
    exact hvml.consAnon_shrBorrow
  · apply hpartial.consAnon
    intro Q v τ hread
    cases hread <;> simp_all

theorem rvShrBorrowLoan_sim {Γ : LftCtx} {Ω : Env} {p : BC.Place}
    {P : BC.Projs} {α β : Lifetime} {τ_l τ_a τ_c : BC.Value}
    {π : Path} {Pi : BC.PathElems}
    (hinv : Env.CoreSimInvariant Γ [] Ω)
    (hacc : BC.EnvAccess Γ Ω.toBC p .immut (.shrLoan α τ_l) π)
    (hproj : BC.Access Γ τ_l P (.deref β) τ_a Pi)
    (hβ : LftLive Γ β) (hαβ : LftGe Γ α β)
    (hss : BC.SharedSubtype Γ τ_a τ_c)
    (hal_c : BC.Value.AllLive Γ τ_c) :
    CoreRvSim Γ Ω (.shrBorrow (p ++ P)) (.shrBorrow β τ_c) Ω.toBC := by
  obtain ⟨hwf, hlink, hvml, hpartial, hanon⟩ := hinv
  obtain ⟨v, π₀, ρ₀, hpl₀, hrel₀, hread₀, hal₀⟩ :=
    access_shared hwf hlink hacc
  have hal_access := access_toBC_allLive hwf hacc
  obtain ⟨ℓ, α₀, v_l, π_l, ρ_l, hpl, hα₀α, hrel_l, hEl⟩ :=
    hpl₀.normalize_sharedLoan hwf hrel₀ hal₀ hal_access
  have hread_l : EnvRead Ω
      ⟨ρ_l.pos, ρ_l.projs ++ [BC.PathElem.loan]⟩ v_l :=
    hEl.append (Read.shrLoan rfl rfl (Read.base rfl rfl))
  obtain ⟨v_out, π', hpe_inv, hrel_out, hal_out⟩ :=
    placeEval_shared_subtype hwf hproj (.deref β rfl rfl) v_l hrel_l
      ρ_l _ (hwf.allLive_read hread_l)
      hal_access.2 hread_l
  have hrel_c := hrel_out.trans hss
  obtain ⟨ρ_out, hread_out⟩ := hpe_inv.envRead_output hread_l
  have hcompat_c := hrel_c.toCompat_of_invariant hwf hlink hvml
    ⟨fun _ h => h, fun _ h => BC.LftDead.mem h⟩ hread_out
  obtain ⟨π_eval, hpe_eval⟩ :=
    hpe_inv.rebase (π_l ++ [BC.PathElem.loan])
  have hα₀β : LftGe Γ α₀ β :=
    BC.LftLe.trans hαβ hα₀α
  refine ⟨Ω, .shrBorrow ℓ P β τ_c,
    EvalRv.shrBorrowLoan rfl hpl hβ hα₀β hpe_eval
      hrel_c hal_c rfl,
    ?_, rfl, ToBC.shrBorrow rfl rfl⟩
  refine ⟨?_, ?_, ?_, ?_, hanon⟩
  · simpa [Env.consAnonList] using
      wf_consAnon_shrBorrow_existing hwf ⟨hβ, bcAllLive_of hal_c⟩
        ⟨ρ_l, π', α₀, v_l, v_out, hEl, hα₀β,
          hpe_inv, hrel_c, hcompat_c⟩
  · change Env.VmlLinked Γ
      (Env.consAnon (.shrBorrow ℓ P β τ_c) Ω)
    exact hlink.consAnon_shrBorrow
  · change Env.VmlTyped Γ
      (Env.consAnon (.shrBorrow ℓ P β τ_c) Ω)
    exact hvml.consAnon_shrBorrow
  · apply hpartial.consAnon
    intro Q v τ hread
    cases hread <;> simp_all

theorem rvalue_core_sim {Γ : LftCtx} {Ω : Env} {rv : BC.Rvalue} {τ : BC.Value}
    {Ω_r' : BC.Env}
    (hbc : BC.EvalRv Γ Ω.toBC rv τ Ω_r')
    (hinv : Env.CoreSimInvariant Γ [] Ω) :
    CoreRvSim Γ Ω rv τ Ω_r' := by
  induction hbc with
  | op hrv ho =>
      subst hrv
      exact rvOp_sim (operand_core_sim ho hinv)
  | mutBorrow hrv hacc hcompat hwfτ hβ hαβ hwr hτ =>
      subst hrv; subst hτ
      exact rvMutBorrow_sim hinv hacc hcompat hwfτ hβ hαβ hwr
  | shrBorrowFresh hrv hacc hβ hαβ hsub hss hal_l hal_c hwr hτ =>
      subst hrv; subst hτ
      exact rvShrBorrowFresh_sim hinv hacc hβ hαβ hsub hss hal_l hal_c hwr
  | shrBorrowBorrow hrv hacc hβ hαβ hproj hss hal_c hτ hΩ =>
      subst hrv; subst hτ; subst hΩ
      exact rvShrBorrowBorrow_sim hinv hacc hproj hβ hαβ hss hal_c
  | shrBorrowLoan hrv hacc hβ hαβ hproj hss hal_c hτ hΩ =>
      subst hrv; subst hτ; subst hΩ
      exact rvShrBorrowLoan_sim hinv hacc hproj hβ hαβ hss hal_c
  | boolNeg hrv ho hτ =>
      subst hrv; subst hτ
      exact rvBoolNeg_sim hinv ho
  | u32Add hrv ho₁ ho₂ hτ =>
      subst hrv; subst hτ
      exact rvU32Add_sim hinv ho₁ ho₂
  | new hrv ho hτ =>
      subst hrv; subst hτ
      exact rvNew_sim hinv ho

end BorrowCheck.LLBCA
