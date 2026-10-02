module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Source.PreparedStatements

@[expose] public section

namespace BorrowCheck.LLBCA.Call

def mappedCheckingOutcome (κ : BC.LftCtx → BC.LftCtx) (Φ : BC.Env → BC.Env) :
    BC.Outcome → BC.Outcome
  | .abort => .abort
  | .state r Ξ Ω => .state r (κ Ξ) (Φ Ω)

def MappedSourceOutcome (D : BC.DeclCtx) (Δ : BC.TyVarCtx) (f_d : BC.FunDecl)
    (κ : BC.LftCtx → BC.LftCtx) (Φ : BC.Env → BC.Env)
    (Out : Set BC.Outcome) (o : BC.Outcome) : Prop :=
  ∃ o_s ∈ Out,
    BC.Outcome.LayoutEquivalent D o (mappedCheckingOutcome κ Φ o_s) ∧
    (∀ r Ξ Ω, o_s = .state r Ξ Ω →
      (∀ α ∈ f_d.lifetimes, α ∈ Ξ.frozen) ∧
      (∀ p ∈ Ω.bindings, p.2.WellFormed D f_d.tyVarCtx)) ∧
    (∀ r Ξ Ω, o = .state r Ξ Ω → ∀ p ∈ Ω.bindings, p.2.WellFormed D Δ)

theorem MappedSourceOutcome.mono
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {f_d : BC.FunDecl}
    {κ : BC.LftCtx → BC.LftCtx} {Φ : BC.Env → BC.Env}
    {Out Out' : Set BC.Outcome} {o : BC.Outcome}
    (h : MappedSourceOutcome D Δ f_d κ Φ Out o) (hs : Out ⊆ Out') :
    MappedSourceOutcome D Δ f_d κ Φ Out' o := by
  obtain ⟨o_s, hm, hr, hw, hwa⟩ := h
  exact ⟨o_s, hs hm, hr, hw, hwa⟩

theorem MappedSourceOutcome.abort
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {f_d : BC.FunDecl}
    {κ : BC.LftCtx → BC.LftCtx} {Φ : BC.Env → BC.Env}
    {Out : Set BC.Outcome} (hm : BC.Outcome.abort ∈ Out) :
    MappedSourceOutcome D Δ f_d κ Φ Out .abort := by
  refine ⟨.abort, hm, trivial, ?_, ?_⟩
  · intro r Ξ Ω he
    cases he
  · intro r Ξ Ω he
    cases he

theorem MappedSourceOutcome.state
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {f_d : BC.FunDecl}
    {κ : BC.LftCtx → BC.LftCtx} {Φ : BC.Env → BC.Env}
    {Out : Set BC.Outcome} {r : BC.Result} {Ξ : BC.LftCtx} {Ω Ω_a : BC.Env}
    (hm : BC.Outcome.state r Ξ Ω ∈ Out)
    (hr : BC.Env.LayoutEquivalent D Ω_a (Φ Ω))
    (hsig : ∀ α ∈ f_d.lifetimes, α ∈ Ξ.frozen)
    (hw : ∀ p ∈ Ω.bindings, p.2.WellFormed D f_d.tyVarCtx)
    (hwa : ∀ p ∈ Ω_a.bindings, p.2.WellFormed D Δ) :
    MappedSourceOutcome D Δ f_d κ Φ Out (.state r (κ Ξ) Ω_a) := by
  refine ⟨.state r Ξ Ω, hm, ⟨rfl, rfl, hr⟩, ?_, ?_⟩
  · intro r' Ξ' E he
    cases he
    exact ⟨hsig, hw⟩
  · intro r' Ξ' E he
    cases he
    exact hwa

theorem MappedSourceOutcome.preimage
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {f_d : BC.FunDecl}
    {κ : BC.LftCtx → BC.LftCtx} {Φ : BC.Env → BC.Env}
    {Out : Set BC.Outcome} {r : BC.Result} {Ξ_a : BC.LftCtx} {Ω_a : BC.Env}
    (h : MappedSourceOutcome D Δ f_d κ Φ Out (.state r Ξ_a Ω_a)) :
    ∃ Ξ Ω, .state r Ξ Ω ∈ Out ∧ Ξ_a = κ Ξ ∧
      BC.Env.LayoutEquivalent D Ω_a (Φ Ω) ∧
      (∀ α ∈ f_d.lifetimes, α ∈ Ξ.frozen) ∧
      (∀ p ∈ Ω.bindings, p.2.WellFormed D f_d.tyVarCtx) ∧
      (∀ p ∈ Ω_a.bindings, p.2.WellFormed D Δ) := by
  obtain ⟨o_s, hm, hr, hw, hwa⟩ := h
  cases o_s with
  | abort => cases hr
  | state r_s Ξ Ω =>
      obtain ⟨hr, hΞ, hΩ⟩ := hr
      cases hr
      obtain ⟨hsig, hwΩ⟩ := hw r Ξ Ω rfl
      exact ⟨Ξ, Ω, hm, hΞ, hΩ, hsig, hwΩ, hwa r Ξ_a Ω_a rfl⟩

theorem blockSeq_mapped
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {f_d : BC.FunDecl}
    {κ : BC.LftCtx → BC.LftCtx} {Φ : BC.Env → BC.Env}
    {Ξ_a Ξ_h : BC.LftCtx} {Ω_a Ω_h : BC.Env}
    {s : BC.Statement} {b : BC.Block} {Out_s Out_a : Set BC.Outcome}
    {cont : BC.Outcome → Set BC.Outcome}
    (hpre : BC.Reorg D Δ Ξ_a Ω_a Ξ_h Ω_h)
    (hhead : BC.EvalStmt D Δ Ξ_h Ω_h s Out_a)
    (hwitness : ∀ o ∈ Out_a, MappedSourceOutcome D Δ f_d κ Φ Out_s o)
    (htail : ∀ Ξ Ω Ω_t, BC.Outcome.state .unit Ξ Ω ∈ Out_s →
      (∀ α ∈ f_d.lifetimes, α ∈ Ξ.frozen) →
      (∀ p ∈ Ω.bindings, p.2.WellFormed D f_d.tyVarCtx) →
      (∀ p ∈ Ω_t.bindings, p.2.WellFormed D Δ) →
      BC.Env.LayoutEquivalent D Ω_t (Φ Ω) →
      ∃ C, BC.EvalBlock D Δ (κ Ξ) Ω_t b C ∧
        ∀ o ∈ C, MappedSourceOutcome D Δ f_d κ Φ (cont (.state .unit Ξ Ω)) o)
    (hexit : ∀ o ∈ Out_s, (∀ Ξ Ω, o ≠ .state .unit Ξ Ω) → cont o = {o}) :
    ∃ C, BC.EvalBlock D Δ Ξ_a Ω_a (s :: b) C ∧
      ∀ o ∈ C, MappedSourceOutcome D Δ f_d κ Φ
        {q | ∃ p ∈ Out_s, q ∈ cont p} o := by
  classical
  have hchoose : ∀ o : BC.Outcome, ∃ C : Set BC.Outcome,
      (o ∈ Out_a → ∀ Ξ Ω, o = .state .unit Ξ Ω →
        BC.EvalBlock D Δ Ξ Ω b C) ∧
      (o ∈ Out_a → (∀ Ξ Ω, o ≠ .state .unit Ξ Ω) → C = {o}) ∧
      (o ∈ Out_a → ∀ q ∈ C,
        MappedSourceOutcome D Δ f_d κ Φ {q | ∃ p ∈ Out_s, q ∈ cont p} q) := by
    intro o
    by_cases ho : o ∈ Out_a
    · by_cases hu : ∃ Ξ Ω, o = .state .unit Ξ Ω
      · obtain ⟨Ξ, Ω, rfl⟩ := hu
        obtain ⟨Ξ_s, Ω_s, hmem, hΞ, hΩ, hsig, hw, hwa⟩ := (hwitness _ ho).preimage
        obtain ⟨C, heval, hC⟩ := htail Ξ_s Ω_s Ω hmem hsig hw hwa hΩ
        refine ⟨C, ?_, ?_, ?_⟩
        · intro hm Ξ₁ Ω₁ he
          cases he
          rw [hΞ]
          exact heval
        · intro hm hn
          exact (hn Ξ Ω rfl).elim
        · intro hm q hq
          exact (hC q hq).mono (fun r hr => ⟨.state .unit Ξ_s Ω_s, hmem, hr⟩)
      · obtain ⟨o_s, hmem, hr, hgood, hwa⟩ := hwitness o ho
        have hn : ∀ Ξ Ω, o_s ≠ .state .unit Ξ Ω := by
          intro Ξ Ω hs
          subst o_s
          cases o with
          | abort => cases hr
          | state r Ξ_a Ω_a =>
              obtain ⟨hr, hΞ, hΩ⟩ := hr
              cases hr
              exact hu ⟨Ξ_a, Ω_a, rfl⟩
        refine ⟨{o}, ?_, ?_, ?_⟩
        · intro hm Ξ Ω hs
          exact (hu ⟨Ξ, Ω, hs⟩).elim
        · intro hm hn'
          rfl
        · intro hm q hq
          obtain rfl := Set.mem_singleton_iff.mp hq
          refine ⟨o_s, ⟨o_s, hmem, ?_⟩, hr, hgood, hwa⟩
          rw [hexit o_s hmem hn]
          exact Set.mem_singleton _
    · refine ⟨∅, ?_, ?_, ?_⟩
      · intro hm
        exact (ho hm).elim
      · intro hm
        exact (ho hm).elim
      · intro hm
        exact (ho hm).elim
  choose cont' hcont' hexit' hout' using hchoose
  refine ⟨{q | ∃ o ∈ Out_a, q ∈ cont' o}, .seq rfl hpre hhead hcont' hexit' rfl, ?_⟩
  intro q hq
  obtain ⟨o, ho, hcont⟩ := hq
  exact hout' o ho q hcont

theorem MappedSourceOutcome.lift
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {f_d : BC.FunDecl}
    {κ : BC.LftCtx → BC.LftCtx} {Φ : BC.Env → BC.Env}
    {Out : Set BC.Outcome} {o o' : BC.Outcome}
    (h : MappedSourceOutcome D Δ f_d κ Φ Out o) (hl : o.lift = some o') :
    MappedSourceOutcome D Δ f_d κ Φ {q | ∃ p ∈ Out, p.lift = some q} o' := by
  cases o with
  | abort =>
      obtain ⟨o_s, hm, hr, hw, hwa⟩ := h
      cases o_s with
      | abort =>
          simp only [BC.Outcome.lift, Option.some.injEq] at hl
          subst o'
          exact .abort ⟨.abort, hm, rfl⟩
      | state r Ξ Ω => cases hr
  | state r Ξ_a Ω_a =>
      obtain ⟨Ξ, Ω, hm, hΞ, hΩ, hsig, hw, hwa⟩ := h.preimage
      subst Ξ_a
      cases r with
      | unit => cases hl
      | «return» =>
          simp only [BC.Outcome.lift, Option.some.injEq] at hl
          subst o'
          exact .state ⟨.state .return Ξ Ω, hm, rfl⟩ hΩ hsig hw hwa
      | «break» n =>
          cases n with
          | zero =>
              simp only [BC.Outcome.lift, Option.some.injEq] at hl
              subst o'
              exact .state ⟨.state (.break 0) Ξ Ω, hm, rfl⟩ hΩ hsig hw hwa
          | succ n =>
              simp only [BC.Outcome.lift, Option.some.injEq] at hl
              subst o'
              exact .state ⟨.state (.break (n + 1)) Ξ Ω, hm, rfl⟩ hΩ hsig hw hwa
      | «continue» n =>
          cases n with
          | zero => cases hl
          | succ n =>
              simp only [BC.Outcome.lift, Option.some.injEq] at hl
              subst o'
              exact .state ⟨.state (.continue (n + 1)) Ξ Ω, hm, rfl⟩ hΩ hsig hw hwa

theorem loop_mapped
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {f_d : BC.FunDecl}
    {κ : BC.LftCtx → BC.LftCtx} {Φ : BC.Env → BC.Env}
    {Ξ_a Ξ_f : BC.LftCtx} {Ω_a Ω_f : BC.Env} {b : BC.Block}
    {Out_b C : Set BC.Outcome}
    (hctx : Ξ_a.Le (κ Ξ_f)) (hsub : BC.EnvSubtype D Δ Ξ_a Ω_a (Φ Ω_f))
    (hvalid : BC.Env.AllValidLifetimes (κ Ξ_f) (Φ Ω_f))
    (hbody : BC.EvalBlock D Δ (κ Ξ_f) (Φ Ω_f) b C)
    (hwitness : ∀ o ∈ C, MappedSourceOutcome D Δ f_d κ Φ Out_b o)
    (hnonunit : ∀ o ∈ Out_b, ∀ r Ξ Ω, o = .state r Ξ Ω → r ≠ .unit)
    (hback : ∀ Ξ Ω Ω_t, .state (.continue 0) Ξ Ω ∈ Out_b →
      (∀ α ∈ f_d.lifetimes, α ∈ Ξ.frozen) →
      (∀ p ∈ Ω.bindings, p.2.WellFormed D f_d.tyVarCtx) →
      (∀ p ∈ Ω_t.bindings, p.2.WellFormed D Δ) →
      BC.Env.LayoutEquivalent D Ω_t (Φ Ω) →
      (κ Ξ).Le (κ Ξ_f) ∧ BC.EnvSubtype D Δ (κ Ξ) Ω_t (Φ Ω_f)) :
    ∃ Out, BC.EvalStmt D Δ Ξ_a Ω_a (.loop b) Out ∧
      ∀ o ∈ Out, MappedSourceOutcome D Δ f_d κ Φ
        {q | ∃ p ∈ Out_b, p.lift = some q} o := by
  refine ⟨{q | ∃ p ∈ C, p.lift = some q}, ?_, ?_⟩
  · refine .loop rfl hctx hsub hvalid hbody ?_ ?_ rfl
    · intro o ho r Ξ Ω he
      subst o
      obtain ⟨Ξ_s, Ω_s, hm, hΞ, hΩ, hsig, hw, hwa⟩ := (hwitness _ ho).preimage
      exact hnonunit _ hm r Ξ_s Ω_s rfl
    · intro o ho Ξ Ω he
      subst o
      obtain ⟨Ξ_s, Ω_s, hm, hΞ, hΩ, hsig, hw, hwa⟩ := (hwitness _ ho).preimage
      rw [hΞ]
      exact hback Ξ_s Ω_s Ω hm hsig hw hwa hΩ
  · intro o ho
    obtain ⟨p, hp, hl⟩ := ho
    exact (hwitness p hp).lift hl

def compoundSourceStatement : BC.Statement → Bool
  | .switch .. | .match .. | .loop .. => true
  | _ => false

structure CheckingBodyMap (D : BC.DeclCtx) (Δ : BC.TyVarCtx) (f_d : BC.FunDecl)
    (κ : BC.LftCtx → BC.LftCtx) (Φ : BC.Env → BC.Env)
    (S : BC.Statement → BC.Statement) (B : BC.Block → BC.Block) : Prop where
  block_nil : B [] = []
  block_cons : ∀ s b, B (s :: b) = S s :: B b
  switch_eq : ∀ p bs fallback,
    S (.switch p bs fallback) =
      .switch p (bs.map (fun br => (br.1, B br.2))) (fallback.map B)
  match_eq : ∀ p bs, S (.match p bs) = .match p (bs.map (fun br => (br.1, B br.2)))
  loop_eq : ∀ b, S (.loop b) = .loop (B b)
  wellFormed : ∀ Ω, (∀ p ∈ Ω.bindings, p.2.WellFormed D f_d.tyVarCtx) →
    ∀ p ∈ (Φ Ω).bindings, p.2.WellFormed D Δ
  atomic : ∀ Ξ Ω Ω_a s Out,
    compoundSourceStatement s = false →
    BC.EvalStmt D f_d.tyVarCtx Ξ Ω s Out →
    (∀ α ∈ f_d.lifetimes, α ∈ Ξ.frozen) →
    (∀ p ∈ Ω.bindings, p.2.WellFormed D f_d.tyVarCtx) →
    (∀ p ∈ Ω_a.bindings, p.2.WellFormed D Δ) →
    BC.Env.LayoutEquivalent D Ω_a (Φ Ω) →
    ∃ C, BC.EvalStmt D Δ (κ Ξ) Ω_a (S s) C ∧
      ∀ o ∈ C, MappedSourceOutcome D Δ f_d κ Φ Out o
  reorg : ∀ Ξ Ξ' Ω Ω' Ω_a,
    BC.Reorg D f_d.tyVarCtx Ξ Ω Ξ' Ω' →
    (∀ α ∈ f_d.lifetimes, α ∈ Ξ.frozen) →
    (∀ p ∈ Ω.bindings, p.2.WellFormed D f_d.tyVarCtx) →
    (∀ p ∈ Ω_a.bindings, p.2.WellFormed D Δ) →
    BC.Env.LayoutEquivalent D Ω_a (Φ Ω) →
    ∃ Ω_a', BC.Reorg D Δ (κ Ξ) Ω_a (κ Ξ') Ω_a' ∧
      BC.Env.LayoutEquivalent D Ω_a' (Φ Ω') ∧
      (∀ p ∈ Ω_a'.bindings, p.2.WellFormed D Δ) ∧
      (∀ α ∈ f_d.lifetimes, α ∈ Ξ'.frozen) ∧
      (∀ p ∈ Ω'.bindings, p.2.WellFormed D f_d.tyVarCtx)
  subtype : ∀ Ξ Ω Ω' Ω_a,
    BC.EnvSubtype D f_d.tyVarCtx Ξ Ω Ω' →
    (∀ α ∈ f_d.lifetimes, α ∈ Ξ.frozen) →
    (∀ p ∈ Ω.bindings, p.2.WellFormed D f_d.tyVarCtx) →
    (∀ p ∈ Ω_a.bindings, p.2.WellFormed D Δ) →
    BC.Env.LayoutEquivalent D Ω_a (Φ Ω) →
    BC.EnvSubtype D Δ (κ Ξ) Ω_a (Φ Ω')
  context : ∀ Ξ Ξ', (∀ α ∈ f_d.lifetimes, α ∈ Ξ.frozen) →
    Ξ.Le Ξ' → (κ Ξ).Le (κ Ξ')
  valid : ∀ Ξ Ω, BC.Env.AllValidLifetimes Ξ Ω →
    BC.Env.AllValidLifetimes (κ Ξ) (Φ Ω)
  literal : ∀ Ξ Ω Ω_a p π τ,
    BC.EnvAccess Ξ Ω p .immut τ π → τ.IsLitType →
    (∀ α ∈ f_d.lifetimes, α ∈ Ξ.frozen) →
    (∀ p ∈ Ω.bindings, p.2.WellFormed D f_d.tyVarCtx) →
    (∀ p ∈ Ω_a.bindings, p.2.WellFormed D Δ) →
    BC.Env.LayoutEquivalent D Ω_a (Φ Ω) →
    BC.EnvAccess (κ Ξ) Ω_a p .immut τ π
  constructor : ∀ Ξ Ω Ω_a p π T n τs υs,
    BC.EnvAccess Ξ Ω p .immut (.cons T n τs υs) π →
    (∀ α ∈ f_d.lifetimes, α ∈ Ξ.frozen) →
    (∀ p ∈ Ω.bindings, p.2.WellFormed D f_d.tyVarCtx) →
    (∀ p ∈ Ω_a.bindings, p.2.WellFormed D Δ) →
    BC.Env.LayoutEquivalent D Ω_a (Φ Ω) →
    ∃ τs_a υs_a, BC.EnvAccess (κ Ξ) Ω_a p .immut (.cons T n τs_a υs_a) π
  folded : ∀ Ξ Ω Ω_a p π T αs τs T_d, ∀ (branches : List (Nat × BC.Block))
      (Ωs : Nat → BC.Env),
    BC.EnvAccess Ξ Ω p .immut (.adt T αs τs) π →
    D.HasTypeDecl T T_d →
    (∀ br ∈ branches, br.1 < T_d.constructors.length) →
    (∀ k br, branches[k]? = some br →
      BC.EnvWrite Ω π (.cons T br.1 τs (T_d.fieldTypes br.1 αs τs)) (Ωs k)) →
    (∀ α ∈ f_d.lifetimes, α ∈ Ξ.frozen) →
    (∀ p ∈ Ω.bindings, p.2.WellFormed D f_d.tyVarCtx) →
    (∀ p ∈ Ω_a.bindings, p.2.WellFormed D Δ) →
    BC.Env.LayoutEquivalent D Ω_a (Φ Ω) →
    ∃ αs_a τs_a, ∃ Es : Nat → BC.Env,
      BC.EnvAccess (κ Ξ) Ω_a p .immut (.adt T αs_a τs_a) π ∧
      ∀ k br, branches[k]? = some br →
        BC.EnvWrite Ω_a π (.cons T br.1 τs_a (T_d.fieldTypes br.1 αs_a τs_a)) (Es k) ∧
        BC.Env.LayoutEquivalent D (Es k) (Φ (Ωs k)) ∧
        (∀ p ∈ (Es k).bindings, p.2.WellFormed D Δ) ∧
        (∀ p ∈ (Ωs k).bindings, p.2.WellFormed D f_d.tyVarCtx)
  symbolic : ∀ Ξ Ω Ω_a p π symbol Ω_true Ω_false,
    BC.EnvAccess Ξ Ω p .immut (.symbolic symbol .bool) π →
    BC.EnvWrite Ω π (.lit (.val (.bool true))) Ω_true →
    BC.EnvWrite Ω π (.lit (.val (.bool false))) Ω_false →
    (∀ α ∈ f_d.lifetimes, α ∈ Ξ.frozen) →
    (∀ p ∈ Ω.bindings, p.2.WellFormed D f_d.tyVarCtx) →
    (∀ p ∈ Ω_a.bindings, p.2.WellFormed D Δ) →
    BC.Env.LayoutEquivalent D Ω_a (Φ Ω) →
    ∃ symbol_a E_true E_false,
      BC.EnvAccess (κ Ξ) Ω_a p .immut (.symbolic symbol_a .bool) π ∧
      BC.EnvWrite Ω_a π (.lit (.val (.bool true))) E_true ∧
      BC.EnvWrite Ω_a π (.lit (.val (.bool false))) E_false ∧
      BC.Env.LayoutEquivalent D (E_true.expandSymb symbol_a true)
        (Φ (Ω_true.expandSymb symbol true)) ∧
      BC.Env.LayoutEquivalent D (E_false.expandSymb symbol_a false)
        (Φ (Ω_false.expandSymb symbol false)) ∧
      (∀ p ∈ (E_true.expandSymb symbol_a true).bindings, p.2.WellFormed D Δ) ∧
      (∀ p ∈ (E_false.expandSymb symbol_a false).bindings, p.2.WellFormed D Δ) ∧
      (∀ p ∈ (Ω_true.expandSymb symbol true).bindings, p.2.WellFormed D f_d.tyVarCtx) ∧
      (∀ p ∈ (Ω_false.expandSymb symbol false).bindings, p.2.WellFormed D f_d.tyVarCtx)

private theorem mapped_branch_get {α : Type} {branches : List (α × BC.Block)}
    {B : BC.Block → BC.Block} {i : Nat} {br : α × BC.Block}
    (h : (branches.map (fun br => (br.1, B br.2)))[i]? = some br) :
    ∃ hi : i < branches.length, br = (branches[i].1, B branches[i].2) := by
  rw [List.getElem?_map] at h
  obtain ⟨br_s, hget, he⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨hi, hbr⟩ := List.getElem?_eq_some_iff.mp hget
  exact ⟨hi, he.symm.trans (congrArg (fun br => (br.1, B br.2)) hbr.symm)⟩

mutual

theorem CheckingBodyMap.statement
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {f_d : BC.FunDecl}
    {κ : BC.LftCtx → BC.LftCtx} {Φ : BC.Env → BC.Env}
    {S : BC.Statement → BC.Statement} {B : BC.Block → BC.Block}
    (hD : D.WellFormed) (M : CheckingBodyMap D Δ f_d κ Φ S B)
    {Ξ : BC.LftCtx} {Ω : BC.Env} {s : BC.Statement} {Out : Set BC.Outcome}
    (he : BC.EvalStmt D f_d.tyVarCtx Ξ Ω s Out)
    (hsig : ∀ α ∈ f_d.lifetimes, α ∈ Ξ.frozen)
    (hw : ∀ p ∈ Ω.bindings, p.2.WellFormed D f_d.tyVarCtx)
    (Ω_a : BC.Env) (hwa : ∀ p ∈ Ω_a.bindings, p.2.WellFormed D Δ)
    (hr : BC.Env.LayoutEquivalent D Ω_a (Φ Ω)) :
    ∃ C, BC.EvalStmt D Δ (κ Ξ) Ω_a (S s) C ∧
      ∀ o ∈ C, MappedSourceOutcome D Δ f_d κ Φ Out o := by
  classical
  by_cases hsimple : compoundSourceStatement s = false
  · exact M.atomic Ξ Ω Ω_a s Out hsimple he hsig hw hwa hr
  · cases he with
    | assign hs | abort hs | nop hs | «return» hs | «break» hs | «continue» hs
    | free hs | call hs =>
        subst s
        exact (hsimple rfl).elim
    | @switch Ξ Ω s Out p π τ_lit branches fallback outs out_other
        hs ha hlit hcover hbranches hsubsets hfallback hfsubset =>
        subst s
        have ha_a := M.literal Ξ Ω Ω_a p π τ_lit ha hlit hsig hw hwa hr
        have hbranches' : ∀ i : Fin branches.length, ∃ C,
            BC.EvalBlock D Δ (κ Ξ) Ω_a (B branches[i.val].2) C ∧
            ∀ o ∈ C, MappedSourceOutcome D Δ f_d κ Φ Out o := by
          intro i
          obtain ⟨C, he, hC⟩ := M.block hD
            (hbranches i.val branches[i.val] (List.getElem?_eq_getElem i.isLt))
            hsig hw Ω_a hwa hr
          exact ⟨C, he, fun o ho =>
            (hC o ho).mono (hsubsets i.val branches[i.val] (List.getElem?_eq_getElem i.isLt))⟩
        choose Cs hevals houts using hbranches'
        let outs_a : Nat → Set BC.Outcome :=
          fun i => if hi : i < branches.length then Cs ⟨i, hi⟩ else ∅
        have hother : ∃ C, ∀ b, fallback = some b →
            BC.EvalBlock D Δ (κ Ξ) Ω_a (B b) C ∧
            ∀ o ∈ C, MappedSourceOutcome D Δ f_d κ Φ Out o := by
          cases hfb : fallback with
          | none =>
              refine ⟨∅, ?_⟩
              intro b hb
              cases hb
          | some b =>
              obtain ⟨C, he, hC⟩ := M.block hD (hfallback b hfb) hsig hw Ω_a hwa hr
              refine ⟨C, ?_⟩
              intro b' hb'
              cases hb'
              exact ⟨he, fun o ho => (hC o ho).mono (hfsubset b hfb)⟩
        obtain ⟨C_other, hother⟩ := hother
        refine ⟨{o | MappedSourceOutcome D Δ f_d κ Φ Out o}, ?_, fun o ho => ho⟩
        rw [M.switch_eq]
        refine .switch (outs := outs_a) (out_other := C_other) rfl ha_a hlit ?_ ?_ ?_ ?_ ?_
        · intro hnone lv hlv
          have hf : fallback = none := by simpa only [Option.map_eq_none_iff] using hnone
          obtain ⟨br, hbr, heq⟩ := hcover hf lv hlv
          exact ⟨(br.1, B br.2), List.mem_map.mpr ⟨br, hbr, rfl⟩, heq⟩
        · intro i br hget
          obtain ⟨hi, rfl⟩ := mapped_branch_get hget
          simpa only [outs_a, dif_pos hi] using hevals ⟨i, hi⟩
        · intro i br hget o ho
          obtain ⟨hi, rfl⟩ := mapped_branch_get hget
          exact houts ⟨i, hi⟩ o (by simpa only [outs_a, dif_pos hi] using ho)
        · intro b hb
          obtain ⟨b_s, hb_s, rfl⟩ := Option.map_eq_some_iff.mp hb
          exact (hother b_s hb_s).1
        · intro b hb o ho
          obtain ⟨b_s, hb_s, rfl⟩ := Option.map_eq_some_iff.mp hb
          exact (hother b_s hb_s).2 o ho
    | @switchSymbolic Ξ Ω s Out p π symbol Ω_true Ω_false b_true b_false
        Out_true Out_false hs ha htrue hfalse hbody_true hbody_false hsubset =>
        subst s
        obtain ⟨symbol_a, E_true, E_false, ha_a, htrue_a, hfalse_a,
          hr_true, hr_false, hw_true, hw_false, hws_true, hws_false⟩ :=
          M.symbolic Ξ Ω Ω_a p π symbol Ω_true Ω_false ha htrue hfalse hsig hw hwa hr
        obtain ⟨C_true, he_true, hC_true⟩ := M.block hD hbody_true hsig hws_true
          (E_true.expandSymb symbol_a true) hw_true hr_true
        obtain ⟨C_false, he_false, hC_false⟩ := M.block hD hbody_false hsig hws_false
          (E_false.expandSymb symbol_a false) hw_false hr_false
        refine ⟨C_true ∪ C_false, ?_, ?_⟩
        · rw [M.switch_eq]
          simp only [List.map_cons, List.map_nil, Option.map_none]
          exact .switchSymbolic rfl ha_a htrue_a hfalse_a he_true he_false (fun _ h => h)
        · intro o ho
          rcases ho with ht | hf
          · exact (hC_true o ht).mono (fun _ h => hsubset (Or.inl h))
          · exact (hC_false o hf).mono (fun _ h => hsubset (Or.inr h))
    | @matchCons Ξ Ω s Out p π T n τs υs branches b_l l Out_l
        hs ha hget hbody hsubset =>
        subst s
        obtain ⟨τs_a, υs_a, ha_a⟩ := M.constructor Ξ Ω Ω_a p π T n τs υs
          ha hsig hw hwa hr
        obtain ⟨C, heval, hC⟩ := M.block hD hbody hsig hw Ω_a hwa hr
        refine ⟨C, ?_, fun o ho => (hC o ho).mono hsubset⟩
        rw [M.match_eq]
        refine .matchCons (l := l) rfl ha_a ?_ heval (fun _ h => h)
        rw [List.getElem?_map, hget]
        rfl
    | @matchAdt Ξ Ω s Out p π T αs τs T_d branches Ωs outs
        hs ha hd hbounds hcover hwrites hbranches hsubsets =>
        subst s
        obtain ⟨αs_a, τs_a, Es, ha_a, hEs⟩ := M.folded Ξ Ω Ω_a p π T αs τs T_d
          branches Ωs ha hd hbounds hwrites hsig hw hwa hr
        have hbranches' : ∀ i : Fin branches.length, ∃ C,
            BC.EvalBlock D Δ (κ Ξ) (Es i.val) (B branches[i.val].2) C ∧
            ∀ o ∈ C, MappedSourceOutcome D Δ f_d κ Φ Out o := by
          intro i
          have hget := List.getElem?_eq_getElem i.isLt
          obtain ⟨hwrite, hr_i, hwa_i, hw_i⟩ := hEs i.val branches[i.val] hget
          obtain ⟨C, he, hC⟩ := M.block hD (hbranches i.val branches[i.val] hget)
            hsig hw_i (Es i.val) hwa_i hr_i
          exact ⟨C, he, fun o ho => (hC o ho).mono (hsubsets i.val branches[i.val] hget)⟩
        choose Cs hevals houts using hbranches'
        let outs_a : Nat → Set BC.Outcome :=
          fun i => if hi : i < branches.length then Cs ⟨i, hi⟩ else ∅
        refine ⟨{o | MappedSourceOutcome D Δ f_d κ Φ Out o}, ?_, fun o ho => ho⟩
        rw [M.match_eq]
        refine .matchAdt (Ωs := Es) (outs := outs_a) rfl ha_a hd ?_ ?_ ?_ ?_ ?_
        · intro br hbr
          obtain ⟨br_s, hbr_s, rfl⟩ := List.mem_map.mp hbr
          exact hbounds br_s hbr_s
        · intro n hn
          obtain ⟨br, hbr, heq⟩ := hcover n hn
          exact ⟨(br.1, B br.2), List.mem_map.mpr ⟨br, hbr, rfl⟩, heq⟩
        · intro i br hget
          obtain ⟨hi, rfl⟩ := mapped_branch_get hget
          exact (hEs i branches[i] (List.getElem?_eq_getElem hi)).1
        · intro i br hget
          obtain ⟨hi, rfl⟩ := mapped_branch_get hget
          simpa only [outs_a, dif_pos hi] using hevals ⟨i, hi⟩
        · intro i br hget o ho
          obtain ⟨hi, rfl⟩ := mapped_branch_get hget
          exact houts ⟨i, hi⟩ o (by simpa only [outs_a, dif_pos hi] using ho)
    | @loop Ξ Ω s Out b Ξ_f Ω_f Out_b hs hctx hsub hvalid hbody hnonunit hback hOut =>
        subst s; subst Out
        have hsig_f : ∀ α ∈ f_d.lifetimes, α ∈ Ξ_f.frozen :=
          fun α ha => hctx.2.1 α (hsig α ha)
        have hw_f := envSubtype_wellFormed hD hsub hw
        obtain ⟨C, heval, hC⟩ := M.block hD hbody hsig_f hw_f
          (Φ Ω_f) (M.wellFormed Ω_f hw_f) (.refl _)
        rw [M.loop_eq]
        apply loop_mapped (M.context Ξ Ξ_f hsig hctx)
          (M.subtype Ξ Ω Ω_f Ω_a hsub hsig hw hwa hr)
          (M.valid Ξ_f Ω_f hvalid) heval hC hnonunit
        intro Ξ_s Ω_s Ω_t hm hsig_s hw_s hw_t hr_t
        obtain ⟨hle, hsub⟩ := hback _ hm Ξ_s Ω_s rfl
        exact ⟨M.context Ξ_s Ξ_f hsig_s hle,
          M.subtype Ξ_s Ω_s Ω_f Ω_t hsub hsig_s hw_s hw_t hr_t⟩
termination_by sizeOf s
decreasing_by
  all_goals
    remove_invImage_assumptions
    subst_vars
    first
      | decreasing_tactic
      | (have hmem : sizeOf branches[i.val] < sizeOf branches :=
           List.sizeOf_lt_of_mem (List.getElem_mem i.isLt)
         have hproj : sizeOf branches[i.val].2 < sizeOf branches[i.val] := by
           cases branches[i.val] with
           | mk a b =>
               simp only [Prod.mk.sizeOf_spec]
               omega
         first
           | (rw [BC.Statement.switch.sizeOf_spec]; omega)
           | (rw [BC.Statement.«match».sizeOf_spec]; omega))
      | (have hmem := List.sizeOf_lt_of_mem (List.mem_of_getElem? hget)
         simp only [Prod.mk.sizeOf_spec] at hmem
         rw [BC.Statement.«match».sizeOf_spec]
         omega)

theorem CheckingBodyMap.block
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {f_d : BC.FunDecl}
    {κ : BC.LftCtx → BC.LftCtx} {Φ : BC.Env → BC.Env}
    {S : BC.Statement → BC.Statement} {B : BC.Block → BC.Block}
    (hD : D.WellFormed) (M : CheckingBodyMap D Δ f_d κ Φ S B)
    {Ξ : BC.LftCtx} {Ω : BC.Env} {b : BC.Block} {Out : Set BC.Outcome}
    (he : BC.EvalBlock D f_d.tyVarCtx Ξ Ω b Out)
    (hsig : ∀ α ∈ f_d.lifetimes, α ∈ Ξ.frozen)
    (hw : ∀ p ∈ Ω.bindings, p.2.WellFormed D f_d.tyVarCtx)
    (Ω_a : BC.Env) (hwa : ∀ p ∈ Ω_a.bindings, p.2.WellFormed D Δ)
    (hr : BC.Env.LayoutEquivalent D Ω_a (Φ Ω)) :
    ∃ C, BC.EvalBlock D Δ (κ Ξ) Ω_a (B b) C ∧
      ∀ o ∈ C, MappedSourceOutcome D Δ f_d κ Φ Out o := by
  cases he with
  | empty hb hreorg hOut =>
      subst b; subst Out
      rename_i Ξ' Ω'
      obtain ⟨E, he, hr', hwE, hsig', hw'⟩ := M.reorg _ _ _ _ Ω_a hreorg hsig hw hwa hr
      refine ⟨{.state .unit (κ Ξ') E}, ?_, ?_⟩
      · rw [M.block_nil]
        exact .empty rfl he rfl
      · intro o ho
        obtain rfl := Set.mem_singleton_iff.mp ho
        exact .state (Set.mem_singleton _) hr' hsig' hw' hwE
  | seq hb hreorg hstmt htail hexit hOut =>
      subst b; subst Out
      obtain ⟨E, he, hr', hwE, hsig', hw'⟩ := M.reorg _ _ _ _ Ω_a hreorg hsig hw hwa hr
      obtain ⟨C, heval, hC⟩ := M.statement hD hstmt hsig' hw' E hwE hr'
      rw [M.block_cons]
      apply blockSeq_mapped he heval hC ?_ hexit
      intro Ξ_s Ω_s Ω_t hm hsig_s hw_s hw_t hr_t
      exact M.block hD (htail _ hm Ξ_s Ω_s rfl) hsig_s hw_s Ω_t hw_t hr_t
termination_by sizeOf b
decreasing_by
  all_goals
    remove_invImage_assumptions
    subst_vars
    decreasing_tactic

end

end BorrowCheck.LLBCA.Call
