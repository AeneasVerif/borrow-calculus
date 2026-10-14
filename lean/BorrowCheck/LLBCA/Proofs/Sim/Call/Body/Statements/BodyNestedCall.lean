module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Body.Operations.BodyRvalue
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Body.Statements.BodyInstantiation

@[expose] public section

namespace BorrowCheck.LLBCA.Call

/-- A nested call transports its actual rule premises, including the nested
declaration's input/output substitution. -/
theorem evalCall_subst {D : BC.DeclCtx} {Δ_d Δ : BC.TyVarCtx} {Ξ Γ : BC.LftCtx}
    {σ : BC.Subst} {Ω : BC.Env} {p : BC.Place} {f : String}
    {αs : List Lifetime} {τs : List BC.Value} {ops : List BC.Operand} {Out : Set BC.Outcome}
    (hD : D.WellFormed)
    (hm : FrozenForget.LftMorphism (Option.map σ.applyLft) Ξ Γ)
    (hlive : ∀ α, BC.LftLive Ξ α → BC.LftLive Γ (σ.applyLft α))
    (hwf : ∀ υ : BC.Value, υ.WellFormed D Δ_d → (υ.subst σ).WellFormed D Δ)
    (hvalid : ∀ υ : BC.Value, υ.AllLiveLifetimes Ξ → (υ.subst σ).AllLiveLifetimes Γ)
    (hmove : ∀ υ : BC.Value, υ.isMoveable D Δ_d → (υ.subst σ).isMoveable D Δ)
    (hcopy : ∀ υ υ', BC.Copy Δ_d υ υ' → BC.Copy Δ (υ.subst σ) (υ'.subst σ))
    (hsub : ∀ a b : BC.Value, a.WellFormedV D Δ_d → b.WellFormedV D Δ_d →
      BC.Subtype D Δ_d Ξ ∅ a b → BC.Subtype D Δ Γ ∅ (a.subst σ) (b.subst σ))
    (hforget : ∀ (a : BC.Value) inside, a.WellFormedV D Δ_d →
      BC.Forgettable D Δ_d Ξ ∅ inside a → BC.Forgettable D Δ Γ ∅ inside (a.subst σ))
    (hcallable : ∀ a : BC.Value, a.Callable D Δ_d Ξ → (a.subst σ).Callable D Δ Γ)
    (h : BC.EvalStmt D Δ_d Ξ Ω (.call p f αs τs ops) Out)
    (hw : ∀ q ∈ Ω.bindings, q.2.WellFormedV D Δ_d) :
    ∃ Ω', Out = {.abort, .state .unit Ξ Ω'} ∧
      BC.EvalStmt D Δ Γ (substEnv σ Ω)
        (.call p f (αs.map σ.applyLft) (τs.map (BC.Value.subst σ))
          (ops.map (BC.Operand.subst σ)))
        {.abort, .state .unit Γ (substEnv σ Ω')} ∧
      ∀ q ∈ Ω'.bindings, q.2.WellFormedV D Δ_d := by
  cases h with
  | call he hd hα hty hmops hinputs hαlive hargsLive hargsWF
      hconstraints hmv hfg hcl hzero hops hargs hout ha hdrop hc hwrite hOut =>
      injection he with hp hf hαeq hτeq hopeq
      subst hp; subst hf; subst hαeq; subst hτeq; subst hopeq
      rename_i f_d m τ_out τ_dest π_dest Ω' Ωs υs
      have hsteps : ∀ k < m, ∀ op, ops[k]? = some op →
          (∀ q ∈ (Ωs k).bindings, q.2.WellFormedV D Δ_d) →
          BC.EvalOp D Δ Γ (substEnv σ (Ωs k)) (op.subst σ) ((υs k).subst σ)
            (substEnv σ (Ωs (k + 1))) ∧
          (υs k).WellFormedV D Δ_d ∧
          ∀ q ∈ (Ωs (k + 1)).bindings, q.2.WellFormedV D Δ_d := by
        intro k hk op hget hprev
        exact evalOp_subst hD hm hlive hwf hmove hcopy (hops k hk op hget) hprev
      have hstates : ∀ k, k ≤ m → ∀ q ∈ (Ωs k).bindings, q.2.WellFormedV D Δ_d := by
        intro k
        induction k with
        | zero => intro hk; exact hzero ▸ hw
        | succ k ih =>
            intro hk
            exact (hsteps k (by omega) ops[k] (List.getElem?_eq_getElem (by omega))
              (ih (by omega))).2.2
      have hvals : ∀ k < m, (υs k).WellFormedV D Δ_d := by
        intro k hk
        exact (hsteps k hk ops[k] (List.getElem?_eq_getElem (by omega))
          (hstates k (by omega))).2.1
      have hwdest := envAccess_wellFormed (hstates m (by omega)) ha
      have hdecl := hD.2 _ _ hd
      obtain ⟨-, -, -, -, -, -, -, -, -, -, hdecltypes, -⟩ := hdecl
      have houtput : f_d.output.WellFormed D f_d.tyVarCtx :=
        hdecltypes _ (List.mem_append_right _ (List.mem_singleton_self _))
      have hwout : τ_out.WellFormed D Δ_d := by
        rw [hout]
        exact substFunDecl_wellFormed hD hty hargsWF houtput
      have houtputEq : τ_out.subst σ =
          f_d.output.substFunDecl f_d (αs.map σ.applyLft) (τs.map (BC.Value.subst σ)) := by
        rw [hout]
        exact substFunDecl_subst_of_wellFormed (Nat.le_of_eq hty.symm) houtput
      have ha' := envAccess_subst hm hlive ha
      simp only [substCapa] at ha'
      refine ⟨Ω', hOut, ?_, envWrite_wellFormed hD hwrite (envAccess_read ha)
        (hstates m (by omega)) hc hwout.1.toLCv⟩
      refine .call (Ωs := fun k => substEnv σ (Ωs k)) (υs := fun k => (υs k).subst σ)
        rfl hd (by simpa using hα) (by simpa using hty)
        (by simpa using hmops) hinputs ?_ ?_ ?_ ?_ ?_ ?_ ?_
        (congrArg (substEnv σ) hzero) ?_ ?_ houtputEq ha'
        (hforget _ false hwdest hdrop) (compat_subst hD hwout.arityOk hc)
        (envWrite_subst hwrite) rfl
      · intro α ha
        obtain ⟨β, hb, rfl⟩ := List.mem_map.mp ha
        exact hlive β (hαlive β hb)
      · intro τ hτ
        obtain ⟨υ, hυ, rfl⟩ := List.mem_map.mp hτ
        exact hvalid υ (hargsLive υ hυ)
      · intro τ hτ
        obtain ⟨υ, hυ, rfl⟩ := List.mem_map.mp hτ
        exact hwf υ (hargsWF υ hυ)
      · intro c hc
        have hdo : ∀ x : Option Lifetime,
            (do let a ← x; pure (BC.LftVar.free a)) = BC.LftVar.ofOpt x := by
          intro x
          cases x with
          | none => rfl
          | some _ => rfl
        have h := hm.le (hconstraints c hc)
        rw [hdo, hdo, FrozenForget.mapFree_ofOpt, FrozenForget.mapFree_ofOpt] at h
        rwa [lftSubst_map, lftSubst_map, hdo, hdo]
      · intro j τ hj hmj
        obtain ⟨υ, hυ, rfl⟩ := mapped_getElem hj
        exact hmove υ (hmv j υ hυ hmj)
      · intro j τ hj hfj
        obtain ⟨υ, hυ, rfl⟩ := mapped_getElem hj
        exact hforget υ false (hargsWF υ (List.mem_of_getElem? hυ)).toV (hfg j υ hυ hfj)
      · intro j τ hj hcj
        obtain ⟨υ, hυ, rfl⟩ := mapped_getElem hj
        exact hcallable υ (hcl j υ hυ hcj)
      · intro k hk op hget
        obtain ⟨op₀, hget₀, rfl⟩ := mapped_getElem hget
        exact (hsteps k hk op₀ hget₀ (hstates k (by omega))).1
      · intro k hk x τ hget
        have hτ : τ.WellFormed D f_d.tyVarCtx := by
          apply hdecltypes
          exact List.mem_append_left _
            (List.mem_map.mpr ⟨(x, τ), List.mem_append_left _ (List.mem_of_getElem? hget), rfl⟩)
        have hs := hargs k hk x τ hget
        have hinst := substFunDecl_wellFormed (αs := αs) hD hty hargsWF hτ
        have ht := hsub _ _ (hvals k hk) hinst.toV hs
        rwa [substFunDecl_subst_of_wellFormed (Nat.le_of_eq hty.symm) hτ] at ht
  | assign he => cases he
  | abort he => cases he
  | nop he => cases he
  | «return» he => cases he
  | «break» he => cases he
  | «continue» he => cases he
  | free he => cases he
  | switch he => cases he
  | switchSymbolic he => cases he
  | matchCons he => cases he
  | matchAdt he => cases he
  | loop he => cases he
  | callPtr he => cases he

/-- A nested call through a function pointer transports its actual rule
premises: the operands, the callability of the pointer type, and the subtyping
of each argument against the (substituted) parameter type. -/
theorem evalCallPtr_subst {D : BC.DeclCtx} {Δ_d Δ : BC.TyVarCtx} {Ξ Γ : BC.LftCtx}
    {σ : BC.Subst} {Ω : BC.Env} {p : BC.Place} {op : BC.Operand}
    {αs : List (Option Lifetime)} {ops : List BC.Operand} {Out : Set BC.Outcome}
    (hD : D.WellFormed)
    (hm : FrozenForget.LftMorphism (Option.map σ.applyLft) Ξ Γ)
    (hlive : ∀ α, BC.LftLive Ξ α → BC.LftLive Γ (σ.applyLft α))
    (hwf : ∀ υ : BC.Value, υ.WellFormed D Δ_d → (υ.subst σ).WellFormed D Δ)
    (hmove : ∀ υ : BC.Value, υ.isMoveable D Δ_d → (υ.subst σ).isMoveable D Δ)
    (hcopy : ∀ υ υ', BC.Copy Δ_d υ υ' → BC.Copy Δ (υ.subst σ) (υ'.subst σ))
    (hsub : ∀ a b : BC.Value, a.WellFormedV D Δ_d → b.WellFormedV D Δ_d →
      BC.Subtype D Δ_d Ξ ∅ a b → BC.Subtype D Δ Γ ∅ (a.subst σ) (b.subst σ))
    (hforget : ∀ (a : BC.Value) inside, a.WellFormedV D Δ_d →
      BC.Forgettable D Δ_d Ξ ∅ inside a → BC.Forgettable D Δ Γ ∅ inside (a.subst σ))
    (hcallable : ∀ a : BC.Value, a.Callable D Δ_d Ξ → (a.subst σ).Callable D Δ Γ)
    (hσlc : ∀ a, (σ.applyTy a).LC [])
    (h : BC.EvalStmt D Δ_d Ξ Ω (.callPtr p op αs ops) Out)
    (hw : ∀ q ∈ Ω.bindings, q.2.WellFormedV D Δ_d) :
    ∃ Ω', Out = {.abort, .state .unit Ξ Ω'} ∧
      BC.EvalStmt D Δ Γ (substEnv σ Ω)
        (.callPtr p (op.subst σ) (αs.map (Option.map σ.applyLft))
          (ops.map (BC.Operand.subst σ)))
        {.abort, .state .unit Γ (substEnv σ Ω')} ∧
      ∀ q ∈ Ω'.bindings, q.2.WellFormedV D Δ_d := by
  cases h with
  | @callPtr _ _ _ _ p₀ op₀ ops₀ m τ_out τ_fnout τ_dest π_dest Ω' n C αs₀ τs τs' Ωs υs
      he hzero hop hlen hαlive hsat hτlen hτs' hτout hcl hmops hmτs hops hargs ha hdrop hc
      hwrite hOut =>
      injection he with hp hopeq hαeq hopseq
      subst hp; subst hopeq; subst hαeq; subst hopseq
      have hσlc' : ∀ a, (σ.ty a).LC [] := hσlc
      have hsh := BC.Subst.shift_eq_of_LC hσlc'
      have hopen : ∀ τ : BC.Value, (τ.openBody αs).subst σ =
          (τ.subst σ).openBody (αs.map (Option.map σ.applyLft)) :=
        fun τ => BC.Value.subst_openLft hσlc' αs τ 0
      have hw₀ : ∀ q ∈ (Ωs 0).bindings, q.2.WellFormedV D Δ_d := hzero ▸ hw
      obtain ⟨hop', hwfn, hw₁⟩ := evalOp_subst hD hm hlive hwf hmove hcopy hop hw₀
      rw [BC.Value.WellFormedV.fnPtr_iff] at hwfn
      have hwopen : ∀ τ : BC.Value, τ.LCv [n] → τ.WellFormedRec D Δ_d →
          (τ.openBody αs).WellFormedV D Δ_d := fun τ h₁ h₂ =>
        ⟨BC.Value.LCv_openBody hlen h₁, (BC.Value.WellFormedRec.openLft_iff hD αs τ 0).mpr h₂⟩
      have hwout : τ_out.WellFormedV D Δ_d := hτout ▸ hwopen _ hwfn.1.2.2 hwfn.2.2
      have hτs'get : ∀ (k : Nat) (τ' : BC.Value), τs'[k]? = some τ' →
          ∃ τ_k : BC.Value, τs[k]? = some τ_k ∧ τ' = τ_k.openBody αs := by
        intro k τ' hk
        have hk' : k < τs.length := hτlen ▸ (List.getElem?_eq_some_iff.mp hk).1
        have hget : τs[k]? = some τs[k] := List.getElem?_eq_getElem hk'
        refine ⟨τs[k], hget, ?_⟩
        rw [hτs' k τs[k] hget] at hk
        exact (Option.some.inj hk).symm
      have hwτs' : ∀ τ' ∈ τs', τ'.WellFormedV D Δ_d := by
        intro τ' hτ'
        obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hτ'
        obtain ⟨τ_k, hk', rfl⟩ := hτs'get k τ' hk
        have hmem := List.mem_of_getElem? hk'
        exact hwopen _ (BC.Values.LCv_iff.mp hwfn.1.2.1 _ hmem) (hwfn.2.1 _ hmem)
      have hsteps : ∀ k < m, ∀ o, ops[k]? = some o →
          (∀ q ∈ (Ωs (k + 1)).bindings, q.2.WellFormedV D Δ_d) →
          BC.EvalOp D Δ Γ (substEnv σ (Ωs (k + 1))) (o.subst σ) ((υs k).subst σ)
            (substEnv σ (Ωs (k + 2))) ∧
          (υs k).WellFormedV D Δ_d ∧
          ∀ q ∈ (Ωs (k + 2)).bindings, q.2.WellFormedV D Δ_d := by
        intro k hk o hget hprev
        exact evalOp_subst hD hm hlive hwf hmove hcopy (hops k hk o hget) hprev
      have hstates : ∀ k, k ≤ m → ∀ q ∈ (Ωs (k + 1)).bindings, q.2.WellFormedV D Δ_d := by
        intro k
        induction k with
        | zero => intro _; exact hw₁
        | succ k ih =>
            intro hk
            exact (hsteps k (by omega) ops[k] (List.getElem?_eq_getElem (by omega))
              (ih (by omega))).2.2
      have hvals : ∀ k < m, (υs k).WellFormedV D Δ_d := by
        intro k hk
        exact (hsteps k hk ops[k] (List.getElem?_eq_getElem (by omega))
          (hstates k (by omega))).2.1
      have hwdest := envAccess_wellFormed (hstates m le_rfl) ha
      have ha' := envAccess_subst hm hlive ha
      simp only [substCapa] at ha'
      have hcl' := hcallable _ hcl
      simp only [BC.Value.subst, hsh, List.map_nil] at hop' hcl'
      refine ⟨Ω', hOut, ?_, envWrite_wellFormed hD hwrite (envAccess_read ha)
        (hstates m le_rfl) hc hwout.1⟩
      refine .callPtr (Ωs := fun k => substEnv σ (Ωs k)) (υs := fun k => (υs k).subst σ)
        (τs' := τs'.map (BC.Value.subst σ)) rfl (congrArg (substEnv σ) hzero) hop'
        (by simpa using hlen) ?_ ?_ (by simpa using hτlen) ?_ (by rw [hτout, hopen]) hcl'
        (by simpa using hmops) (by simpa using hmτs) ?_ ?_ ha' (hforget _ false hwdest hdrop)
        (compat_subst hD hwout.arityOk hc) (envWrite_subst hwrite) rfl
      · intro α hα
        obtain ⟨β, hβ, rfl⟩ := List.mem_map.mp hα
        rcases β with _ | β
        · trivial
        · exact hlive β (hαlive (some β) hβ)
      · intro c hc
        rw [BC.LftVarConstraint.openBody,
          show αs.map (Option.map σ.applyLft) = αs.map (·.map σ.lft) from rfl,
          ← BC.LftVarConstraint.openLft_rename] at hc
        obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
        have h := hm.le (hsat c₀ hc₀)
        simp only [BC.LftVar.mapFree_map] at h
        exact h
      · intro k τ_k hget
        obtain ⟨τ₀, hτ₀, rfl⟩ := mapped_getElem hget
        rw [List.getElem?_map, hτs' k τ₀ hτ₀, Option.map_some, hopen]
      · intro k hk o hget
        obtain ⟨o₀, hget₀, rfl⟩ := mapped_getElem hget
        exact (hsteps k hk o₀ hget₀ (hstates k (by omega))).1
      · intro k hk τ_k hget
        obtain ⟨υ, hυ, rfl⟩ := mapped_getElem hget
        exact hsub _ _ (hvals k hk) (hwτs' υ (List.mem_of_getElem? hυ)) (hargs k hk υ hυ)
  | assign he => cases he
  | abort he => cases he
  | nop he => cases he
  | «return» he => cases he
  | «break» he => cases he
  | «continue» he => cases he
  | free he => cases he
  | switch he => cases he
  | switchSymbolic he => cases he
  | matchCons he => cases he
  | matchAdt he => cases he
  | loop he => cases he
  | call he => cases he

end BorrowCheck.LLBCA.Call

end
