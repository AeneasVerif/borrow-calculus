module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Source.PreparedStatements
public import BorrowCheck.BC.Proofs.PartialMap
public import BorrowCheck.BC.Proofs.StatementRank
public import BorrowCheck.BC.Proofs.ExpandGraph
public import BorrowCheck.BC.Proofs.ExpandAnnotations


@[expose] public section

namespace BorrowCheck.LLBCA.Call

def mappedCheckingOutcome (κ : BC.LftCtx → BC.LftCtx) (Φ : BC.Env → BC.Env) :
    BC.Outcome → BC.Outcome
  | .state r Ξ Ω => .state r (κ Ξ) (Φ Ω)

def MappedSourceOutcome (D : BC.DeclCtx) (Δ : BC.TyVarCtx) (f_d : BC.FunDecl)
    (κ : BC.LftCtx → BC.LftCtx) (Φ : BC.Env → BC.Env)
    (Out : Set BC.Outcome) (o : BC.Outcome) : Prop :=
  ∃ o_s ∈ Out,
    BC.Outcome.LayoutEquivalent D o (mappedCheckingOutcome κ Φ o_s) ∧
    (∀ r Ξ Ω, o_s = .state r Ξ Ω →
      (∀ α ∈ f_d.lifetimes, α ∈ Ξ.frozen) ∧
      (∀ p ∈ Ω.bindings, p.2.WellFormedV D f_d.tyVarCtx)) ∧
    (∀ r Ξ Ω, o = .state r Ξ Ω → ∀ p ∈ Ω.bindings, p.2.WellFormedV D Δ)

theorem MappedSourceOutcome.mono
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {f_d : BC.FunDecl}
    {κ : BC.LftCtx → BC.LftCtx} {Φ : BC.Env → BC.Env}
    {Out Out' : Set BC.Outcome} {o : BC.Outcome}
    (h : MappedSourceOutcome D Δ f_d κ Φ Out o) (hs : Out ⊆ Out') :
    MappedSourceOutcome D Δ f_d κ Φ Out' o := by
  obtain ⟨o_s, hm, hr, hw, hwa⟩ := h
  exact ⟨o_s, hs hm, hr, hw, hwa⟩

theorem MappedSourceOutcome.state
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {f_d : BC.FunDecl}
    {κ : BC.LftCtx → BC.LftCtx} {Φ : BC.Env → BC.Env}
    {Out : Set BC.Outcome} {r : BC.Result} {Ξ : BC.LftCtx} {Ω Ω_a : BC.Env}
    (hm : BC.Outcome.state r Ξ Ω ∈ Out)
    (hr : BC.Env.LayoutEquivalent D Ω_a (Φ Ω))
    (hsig : ∀ α ∈ f_d.lifetimes, α ∈ Ξ.frozen)
    (hw : ∀ p ∈ Ω.bindings, p.2.WellFormedV D f_d.tyVarCtx)
    (hwa : ∀ p ∈ Ω_a.bindings, p.2.WellFormedV D Δ) :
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
      (∀ p ∈ Ω.bindings, p.2.WellFormedV D f_d.tyVarCtx) ∧
      (∀ p ∈ Ω_a.bindings, p.2.WellFormedV D Δ) := by
  obtain ⟨o_s, hm, hr, hw, hwa⟩ := h
  cases o_s with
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
    {cont : (o : BC.Outcome) → o ∈ Out_s → Set BC.Outcome}
    (hpre : BC.Reorg D Δ Ξ_a Ω_a Ξ_h Ω_h)
    (hhead : BC.EvalStmt D Δ Ξ_h Ω_h s Out_a)
    (hwitness : ∀ o ∈ Out_a, MappedSourceOutcome D Δ f_d κ Φ Out_s o)
    (htail : ∀ Ξ Ω Ω_t (hm : BC.Outcome.state .unit Ξ Ω ∈ Out_s),
      (∀ α ∈ f_d.lifetimes, α ∈ Ξ.frozen) →
      (∀ p ∈ Ω.bindings, p.2.WellFormedV D f_d.tyVarCtx) →
      (∀ p ∈ Ω_t.bindings, p.2.WellFormedV D Δ) →
      BC.Env.LayoutEquivalent D Ω_t (Φ Ω) →
      ∃ C, BC.EvalBlock D Δ (κ Ξ) Ω_t b C ∧
        ∀ o ∈ C, MappedSourceOutcome D Δ f_d κ Φ (cont (.state .unit Ξ Ω) hm) o)
    (hexit : ∀ o (ho : o ∈ Out_s), (∀ Ξ Ω, o ≠ .state .unit Ξ Ω) → cont o ho = {o}) :
    ∃ C, BC.EvalBlock D Δ Ξ_a Ω_a (s :: b) C ∧
      ∀ o ∈ C, MappedSourceOutcome D Δ f_d κ Φ
        (⋃ (p) (hp : p ∈ Out_s), cont p hp) o := by
  classical
  have hchoose : ∀ o : BC.Outcome, ∃ C : Set BC.Outcome,
      (o ∈ Out_a → ∀ Ξ Ω, o = .state .unit Ξ Ω →
        BC.EvalBlock D Δ Ξ Ω b C) ∧
      (o ∈ Out_a → (∀ Ξ Ω, o ≠ .state .unit Ξ Ω) → C = {o}) ∧
      (o ∈ Out_a → ∀ q ∈ C,
        MappedSourceOutcome D Δ f_d κ Φ (⋃ (p) (hp : p ∈ Out_s), cont p hp) q) := by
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
          exact (hC q hq).mono (fun r hr => Set.mem_iUnion.mpr ⟨.state .unit Ξ_s Ω_s, Set.mem_iUnion.mpr ⟨hmem, hr⟩⟩)
      · obtain ⟨o_s, hmem, hr, hgood, hwa⟩ := hwitness o ho
        have hn : ∀ Ξ Ω, o_s ≠ .state .unit Ξ Ω := by
          intro Ξ Ω hs
          subst o_s
          cases o with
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
          refine ⟨o_s, Set.mem_iUnion.mpr ⟨o_s, Set.mem_iUnion.mpr ⟨hmem, ?_⟩⟩, hr, hgood, hwa⟩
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
  refine ⟨⋃ (o) (_ : o ∈ Out_a), cont' o,
    .seq (cont := fun o _ => cont' o) rfl hpre hhead hcont' hexit' rfl, ?_⟩
  intro q hq
  obtain ⟨o, hq⟩ := Set.mem_iUnion.mp hq
  obtain ⟨ho, hcont⟩ := Set.mem_iUnion.mp hq
  exact hout' o ho q hcont

theorem MappedSourceOutcome.lift
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {f_d : BC.FunDecl}
    {κ : BC.LftCtx → BC.LftCtx} {Φ : BC.Env → BC.Env}
    {Out : Set BC.Outcome} {o o' : BC.Outcome}
    (h : MappedSourceOutcome D Δ f_d κ Φ Out o) (hl : o.lift = some o') :
    MappedSourceOutcome D Δ f_d κ Φ {q | ∃ p ∈ Out, p.lift = some q} o' := by
  cases o with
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
    (hctx : Ξ_a.Le (κ Ξ_f)) (hsub : BC.Env.Subtype D Δ Ξ_a Ω_a (Φ Ω_f))
    (hvalid : BC.Env.ValidLifetimes (κ Ξ_f) (Φ Ω_f))
    (hbody : BC.EvalBlock D Δ (κ Ξ_f) (Φ Ω_f) b C)
    (hwitness : ∀ o ∈ C, MappedSourceOutcome D Δ f_d κ Φ Out_b o)
    (hnonunit : ∀ r Ξ Ω, .state r Ξ Ω ∈ Out_b → r ≠ .unit)
    (hback : ∀ Ξ Ω Ω_t, .state (.continue 0) Ξ Ω ∈ Out_b →
      (∀ α ∈ f_d.lifetimes, α ∈ Ξ.frozen) →
      (∀ p ∈ Ω.bindings, p.2.WellFormedV D f_d.tyVarCtx) →
      (∀ p ∈ Ω_t.bindings, p.2.WellFormedV D Δ) →
      BC.Env.LayoutEquivalent D Ω_t (Φ Ω) →
      (κ Ξ).Le (κ Ξ_f) ∧ BC.Env.Subtype D Δ (κ Ξ) Ω_t (Φ Ω_f)) :
    ∃ Out, BC.EvalStmt D Δ Ξ_a Ω_a (.loop b) Out ∧
      ∀ o ∈ Out, MappedSourceOutcome D Δ f_d κ Φ
        {q | ∃ p ∈ Out_b, p.lift = some q} o := by
  refine ⟨{q | ∃ p ∈ C, p.lift = some q}, ?_, ?_⟩
  · refine .loop rfl hctx hsub hvalid hbody ?_ rfl
    intro r Ξ Ω ho
    obtain ⟨Ξ_s, Ω_s, hm, hΞ, hΩ, hsig, hw, hwa⟩ := (hwitness _ ho).preimage
    refine ⟨hnonunit r Ξ_s Ω_s hm, fun hr => ?_⟩
    subst hr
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
      .switch p (bs.map B) (fallback.map B)
  match_eq : ∀ p bs, S (.match p bs) = .match p (bs.map B)
  loop_eq : ∀ b, S (.loop b) = .loop (B b)
  wellFormed : ∀ Ω, (∀ p ∈ Ω.bindings, p.2.WellFormedV D f_d.tyVarCtx) →
    ∀ p ∈ (Φ Ω).bindings, p.2.WellFormedV D Δ
  /-- The map respects layout equivalence. -/
  layout : ∀ Ω Ω', BC.Env.LayoutEquivalent D Ω Ω' →
    BC.Env.LayoutEquivalent D (Φ Ω) (Φ Ω')
  atomic : ∀ Ξ Ω Ω_a s Out,
    compoundSourceStatement s = false →
    statementSymbolicIds s = ∅ →
    BC.EvalStmt D f_d.tyVarCtx Ξ Ω s Out →
    (∀ α ∈ f_d.lifetimes, α ∈ Ξ.frozen) →
    (∀ p ∈ Ω.bindings, p.2.WellFormedV D f_d.tyVarCtx) →
    (∀ p ∈ Ω_a.bindings, p.2.WellFormedV D Δ) →
    BC.Env.LayoutEquivalent D Ω_a (Φ Ω) →
    ∃ C, BC.EvalStmt D Δ (κ Ξ) Ω_a (S s) C ∧
      ∀ o ∈ C, MappedSourceOutcome D Δ f_d κ Φ Out o
  reorg : ∀ Ξ Ξ' Ω Ω' Ω_a,
    BC.Reorg D f_d.tyVarCtx Ξ Ω Ξ' Ω' →
    (∀ α ∈ f_d.lifetimes, α ∈ Ξ.frozen) →
    (∀ p ∈ Ω.bindings, p.2.WellFormedV D f_d.tyVarCtx) →
    (∀ p ∈ Ω_a.bindings, p.2.WellFormedV D Δ) →
    BC.Env.LayoutEquivalent D Ω_a (Φ Ω) →
    ∃ Ω_a', BC.Reorg D Δ (κ Ξ) Ω_a (κ Ξ') Ω_a' ∧
      BC.Env.LayoutEquivalent D Ω_a' (Φ Ω') ∧
      (∀ p ∈ Ω_a'.bindings, p.2.WellFormedV D Δ) ∧
      (∀ α ∈ f_d.lifetimes, α ∈ Ξ'.frozen) ∧
      (∀ p ∈ Ω'.bindings, p.2.WellFormedV D f_d.tyVarCtx)
  subtype : ∀ Ξ Ω Ω' Ω_a,
    BC.Env.Subtype D f_d.tyVarCtx Ξ Ω Ω' → (∀ p ∈ Ω'.bindings, p.2.LCv []) →
    (∀ α ∈ f_d.lifetimes, α ∈ Ξ.frozen) →
    (∀ p ∈ Ω.bindings, p.2.WellFormedV D f_d.tyVarCtx) →
    (∀ p ∈ Ω_a.bindings, p.2.WellFormedV D Δ) →
    BC.Env.LayoutEquivalent D Ω_a (Φ Ω) →
    BC.Env.Subtype D Δ (κ Ξ) Ω_a (Φ Ω')
  context : ∀ Ξ Ξ', (∀ α ∈ f_d.lifetimes, α ∈ Ξ.frozen) →
    Ξ.Le Ξ' → (κ Ξ).Le (κ Ξ')
  extend : ∀ Ξ (γs : List BC.Lifetime), κ (Ξ.extend γs []) = (κ Ξ).extend γs []
  fresh : ∀ Ξ n (γs : List BC.Lifetime), BC.Fresh n γs Ξ.lifetimes →
    BC.Fresh n γs (κ Ξ).lifetimes
  valid : ∀ Ξ Ω, BC.Env.ValidLifetimes Ξ Ω →
    BC.Env.ValidLifetimes (κ Ξ) (Φ Ω)
  literal : ∀ Ξ Ω Ω_a p π τ,
    BC.Env.PlaceProj Ξ Ω p .immut τ π → τ.IsLitType →
    (∀ α ∈ f_d.lifetimes, α ∈ Ξ.frozen) →
    (∀ p ∈ Ω.bindings, p.2.WellFormedV D f_d.tyVarCtx) →
    (∀ p ∈ Ω_a.bindings, p.2.WellFormedV D Δ) →
    BC.Env.LayoutEquivalent D Ω_a (Φ Ω) →
    BC.Env.PlaceProj (κ Ξ) Ω_a p .immut τ π
  constructor : ∀ Ξ Ω Ω_a p π T n τs υs,
    BC.Env.PlaceProj Ξ Ω p .immut (.cons T n τs υs) π →
    (∀ α ∈ f_d.lifetimes, α ∈ Ξ.frozen) →
    (∀ p ∈ Ω.bindings, p.2.WellFormedV D f_d.tyVarCtx) →
    (∀ p ∈ Ω_a.bindings, p.2.WellFormedV D Δ) →
    BC.Env.LayoutEquivalent D Ω_a (Φ Ω) →
    ∃ τs_a υs_a, BC.Env.PlaceProj (κ Ξ) Ω_a p .immut (.cons T n τs_a υs_a) π
  folded : ∀ Ξ Ω Ω_a p π T (αs : List (Option BC.Lifetime)) τs T_d,
      ∀ (branches : BC.PartialMap Nat BC.Block) (γs : Nat → List BC.Lifetime)
        (Ωs : Nat → BC.Env),
    BC.Env.PlaceProj Ξ Ω p .immut (.adt T (αs.map BC.LftVar.ofOpt) τs) π →
    D.HasTypeDecl T T_d →
    (∀ k ∈ branches, k < T_d.constructors.length) →
    (∀ k b, branches[k]? = some b → T_d.ctorExists k ≠ [] → BC.EnvNoShared Ω π) →
    (∀ k b, branches[k]? = some b →
      BC.Env.Write Ω π (.cons T k τs (T_d.fieldTypesExists k αs τs ((γs k).map some))) (Ωs k)) →
    (∀ α ∈ f_d.lifetimes, α ∈ Ξ.frozen) →
    (∀ p ∈ Ω.bindings, p.2.WellFormedV D f_d.tyVarCtx) →
    (∀ p ∈ Ω_a.bindings, p.2.WellFormedV D Δ) →
    BC.Env.LayoutEquivalent D Ω_a (Φ Ω) →
    ∃ αs_a : List (Option BC.Lifetime), ∃ τs_a, ∃ Es : Nat → BC.Env,
      BC.Env.PlaceProj (κ Ξ) Ω_a p .immut (.adt T (αs_a.map BC.LftVar.ofOpt) τs_a) π ∧
      ∀ k b, branches[k]? = some b →
        (T_d.ctorExists k ≠ [] → BC.EnvNoShared Ω_a π) ∧
        BC.Env.Write Ω_a π (.cons T k τs_a (T_d.fieldTypesExists k αs_a τs_a ((γs k).map some)))
          (Es k) ∧
        BC.Env.LayoutEquivalent D (Es k) (Φ (Ωs k)) ∧
        (∀ p ∈ (Es k).bindings, p.2.WellFormedV D Δ) ∧
        (∀ p ∈ (Ωs k).bindings, p.2.WellFormedV D f_d.tyVarCtx)
  variants : ∀ Ξ Ω Ω_a p π T τs T_d (V : List (Option (List BC.Ty))),
      ∀ (branches : BC.PartialMap Nat BC.Block) (Ωs : Nat → BC.Env),
    BC.Env.PlaceProj Ξ Ω p .immut (.variants T τs V) π →
    D.HasTypeDecl T T_d →
    (∀ k ∈ branches, k < T_d.constructors.length) →
    (∀ k b υs, branches[k]? = some b → BC.Variants.lookup V k = some υs →
      BC.Env.Write Ω π (.cons T k τs υs) (Ωs k)) →
    (∀ α ∈ f_d.lifetimes, α ∈ Ξ.frozen) →
    (∀ p ∈ Ω.bindings, p.2.WellFormedV D f_d.tyVarCtx) →
    (∀ p ∈ Ω_a.bindings, p.2.WellFormedV D Δ) →
    BC.Env.LayoutEquivalent D Ω_a (Φ Ω) →
    ∃ τs_a, ∃ V_a : List (Option (List BC.Ty)), ∃ Es : Nat → BC.Env,
      BC.Env.PlaceProj (κ Ξ) Ω_a p .immut (.variants T τs_a V_a) π ∧
      (∀ k, BC.Variants.lookup V k = none ↔ BC.Variants.lookup V_a k = none) ∧
      ∀ k b υs_a, branches[k]? = some b → BC.Variants.lookup V_a k = some υs_a →
        BC.Env.Write Ω_a π (.cons T k τs_a υs_a) (Es k) ∧
        BC.Env.LayoutEquivalent D (Es k) (Φ (Ωs k)) ∧
        (∀ p ∈ (Es k).bindings, p.2.WellFormedV D Δ) ∧
        (∀ p ∈ (Ωs k).bindings, p.2.WellFormedV D f_d.tyVarCtx)
  symbolic : ∀ Ξ Ω Ω_a p π symbol,
    BC.Env.PlaceProj Ξ Ω p .immut (.symbolic symbol .bool) π →
    (∀ α ∈ f_d.lifetimes, α ∈ Ξ.frozen) →
    (∀ p ∈ Ω.bindings, p.2.WellFormedV D f_d.tyVarCtx) →
    (∀ p ∈ Ω_a.bindings, p.2.WellFormedV D Δ) →
    BC.Env.LayoutEquivalent D Ω_a (Φ Ω) →
    ∃ symbol_a,
      BC.Env.PlaceProj (κ Ξ) Ω_a p .immut (.symbolic symbol_a .bool) π ∧
      ∀ b : Bool,
        BC.Env.LayoutEquivalent D (Ω_a.expandFn symbol_a b)
          (Φ (Ω.expandFn symbol b)) ∧
        (∀ p ∈ (Ω_a.expandFn symbol_a b).bindings,
          p.2.WellFormedV D Δ) ∧
        (∀ p ∈ (Ω.expandFn symbol b).bindings,
          p.2.WellFormedV D f_d.tyVarCtx)

theorem literalBranchSymbolicIds_get {bs : BC.PartialMap BC.Literal.Val BC.Block}
    {lv : BC.Literal.Val} {b : BC.Block} (h : literalBranchSymbolicIds bs = ∅)
    (hg : bs[lv]? = some b) : blockSymbolicIds b = ∅ := by
  obtain ⟨hk, rfl⟩ := BC.PartialMap.getElem?_eq_some_iff.mp hg
  cases bs with
  | mk dom get =>
      rw [literalBranchSymbolicIds] at h
      apply Finset.subset_empty.mp
      rw [← h]
      exact Finset.le_sup (f := fun k : {x // x ∈ dom} => blockSymbolicIds (get k.1 k.2))
        (Finset.mem_attach _ ⟨lv, hk⟩)

theorem constructorBranchSymbolicIds_get {bs : BC.PartialMap Nat BC.Block}
    {k : Nat} {b : BC.Block} (h : constructorBranchSymbolicIds bs = ∅)
    (hg : bs[k]? = some b) : blockSymbolicIds b = ∅ := by
  obtain ⟨hk, rfl⟩ := BC.PartialMap.getElem?_eq_some_iff.mp hg
  cases bs with
  | mk dom get =>
      rw [constructorBranchSymbolicIds] at h
      apply Finset.subset_empty.mp
      rw [← h]
      exact Finset.le_sup (f := fun k : {x // x ∈ dom} => blockSymbolicIds (get k.1 k.2))
        (Finset.mem_attach _ ⟨k, hk⟩)

mutual

theorem CheckingBodyMap.statement
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {f_d : BC.FunDecl}
    {κ : BC.LftCtx → BC.LftCtx} {Φ : BC.Env → BC.Env}
    {S : BC.Statement → BC.Statement} {B : BC.Block → BC.Block}
    (hD : D.WellFormed) (M : CheckingBodyMap D Δ f_d κ Φ S B)
    {Ξ : BC.LftCtx} {Ω : BC.Env} {s : BC.Statement} {Out : Set BC.Outcome}
    (he : BC.EvalStmt D f_d.tyVarCtx Ξ Ω s Out) (hsym : statementSymbolicIds s = ∅)
    (hsig : ∀ α ∈ f_d.lifetimes, α ∈ Ξ.frozen)
    (hw : ∀ p ∈ Ω.bindings, p.2.WellFormedV D f_d.tyVarCtx)
    (Ω_a : BC.Env) (hwa : ∀ p ∈ Ω_a.bindings, p.2.WellFormedV D Δ)
    (hr : BC.Env.LayoutEquivalent D Ω_a (Φ Ω)) :
    ∃ C, BC.EvalStmt D Δ (κ Ξ) Ω_a (S s) C ∧
      ∀ o ∈ C, MappedSourceOutcome D Δ f_d κ Φ Out o := by
  classical
  by_cases hsimple : compoundSourceStatement s = false
  · exact M.atomic Ξ Ω Ω_a s Out hsimple hsym he hsig hw hwa hr
  · cases he with
    | assign hs | abort hs | nop hs | «return» hs | «break» hs | «continue» hs
    | free hs | call hs | callPtr hs =>
        subst s
        exact (hsimple rfl).elim
    | @switch Ξ Ω s Out p π τ_lit branches fallback outs out_other
        hs ha hlit hcover hbranches hsubsets hfallback hfsubset =>
        subst s
        simp only [statementSymbolicIds, Finset.union_eq_empty] at hsym
        have ha_a := M.literal Ξ Ω Ω_a p π τ_lit ha hlit hsig hw hwa hr
        have hbranches' : ∀ lv (hlv : lv ∈ branches), ∃ C,
            BC.EvalBlock D Δ (κ Ξ) Ω_a (B branches[lv]) C ∧
            ∀ o ∈ C, MappedSourceOutcome D Δ f_d κ Φ Out o := by
          intro lv hlv
          have hget : branches[lv]? = some branches[lv] :=
            BC.PartialMap.getElem?_eq_some_iff.2 ⟨hlv, rfl⟩
          obtain ⟨C, he, hC⟩ := M.block hD (hbranches lv hlv)
            (literalBranchSymbolicIds_get hsym.1 hget) hsig hw Ω_a hwa hr
          exact ⟨C, he, fun o ho => (hC o ho).mono (hsubsets lv hlv)⟩
        choose Cs hCs using hbranches'
        have hother : ∃ C, ∀ b, fallback = some b →
            BC.EvalBlock D Δ (κ Ξ) Ω_a (B b) C ∧
            ∀ o ∈ C, MappedSourceOutcome D Δ f_d κ Φ Out o := by
          cases hfb : fallback with
          | none =>
              refine ⟨∅, ?_⟩
              intro b hb
              cases hb
          | some b =>
              obtain ⟨C, he, hC⟩ := M.block hD (hfallback b hfb)
                (by simpa only [hfb, fallbackSymbolicIds] using hsym.2) hsig hw Ω_a hwa hr
              refine ⟨C, ?_⟩
              intro b' hb'
              cases hb'
              exact ⟨he, fun o ho => (hC o ho).mono (hfsubset b hfb)⟩
        obtain ⟨C_other, hother⟩ := hother
        refine ⟨{o | MappedSourceOutcome D Δ f_d κ Φ Out o}, ?_, fun o ho => ho⟩
        rw [M.switch_eq]
        refine .switch (Outs := fun lv hlv => Cs lv (BC.PartialMap.mem_map.mp hlv))
          (Out_other := C_other) rfl ha_a hlit ?_ ?_ ?_ ?_ ?_
        · intro hnone lv hlv
          have hf : fallback = none := by simpa only [Option.map_eq_none_iff] using hnone
          exact BC.PartialMap.mem_map.mpr (hcover hf lv hlv)
        · intro lv hlv
          exact (hCs lv (BC.PartialMap.mem_map.mp hlv)).1
        · intro lv hlv o ho
          exact (hCs lv (BC.PartialMap.mem_map.mp hlv)).2 o ho
        · intro b hb
          obtain ⟨b_s, hb_s, rfl⟩ := Option.map_eq_some_iff.mp hb
          exact (hother b_s hb_s).1
        · intro b hb o ho
          obtain ⟨b_s, hb_s, rfl⟩ := Option.map_eq_some_iff.mp hb
          exact (hother b_s hb_s).2 o ho
    | @switchSymbolic Ξ Ω s Out p π symbol branches b_true b_false Ω_true Ω_false
        Out_true Out_false hs hdom htrue hfalse ha hexp_true hbody_true hexp_false hbody_false
        hsubset =>
        subst s
        simp only [statementSymbolicIds, Finset.union_eq_empty] at hsym
        obtain ⟨symbol_a, ha_a, hbranch⟩ :=
          M.symbolic Ξ Ω Ω_a p π symbol ha hsig hw hwa hr
        obtain ⟨hr_true, hw_true, -⟩ := hbranch true
        obtain ⟨hr_false, hw_false, -⟩ := hbranch false
        -- The expansions chosen by the source only differ from the structural ones in
        -- their layout annotations.
        have hr_true' := hr_true.trans
          (M.layout _ _ (hexp_true.layoutEquivalent_expandFn hD hw))
        have hr_false' := hr_false.trans
          (M.layout _ _ (hexp_false.layoutEquivalent_expandFn hD hw))
        obtain ⟨C_true, he_true, hC_true⟩ := M.block hD hbody_true
          (literalBranchSymbolicIds_get hsym.1 htrue) hsig (hexp_true.wellFormedV hD hw)
          _ hw_true hr_true'
        obtain ⟨C_false, he_false, hC_false⟩ := M.block hD hbody_false
          (literalBranchSymbolicIds_get hsym.1 hfalse) hsig (hexp_false.wellFormedV hD hw)
          _ hw_false hr_false'
        refine ⟨C_true ∪ C_false, ?_, ?_⟩
        · rw [M.switch_eq]
          have hlc : ∀ q ∈ Ω_a.bindings, q.2.LCv [] := fun q hq => (hwa q hq).1.toLCv
          refine .switchSymbolic (b_true := B b_true) (b_false := B b_false) rfl ?_ ?_ ?_
            ha_a (BC.Env.Expand.expandFn _ true Ω_a hlc) he_true
            (BC.Env.Expand.expandFn _ false Ω_a hlc) he_false (fun _ h => h)
          · rw [BC.PartialMap.map_dom]
            exact hdom
          · exact BC.PartialMap.getElem?_map_of_getElem? htrue
          · exact BC.PartialMap.getElem?_map_of_getElem? hfalse
        · intro o ho
          rcases ho with ht | hf
          · exact (hC_true o ht).mono (fun _ h => hsubset (Or.inl h))
          · exact (hC_false o hf).mono (fun _ h => hsubset (Or.inr h))
    | @matchCons Ξ Ω s Out p π T n τs υs branches b_l Out_l
        hs ha hn hgetn hbody hsubset =>
        subst s
        have hget : branches[n]? = some b_l :=
          BC.PartialMap.getElem?_eq_some_iff.2 ⟨hn, hgetn⟩
        obtain ⟨τs_a, υs_a, ha_a⟩ := M.constructor Ξ Ω Ω_a p π T n τs υs
          ha hsig hw hwa hr
        obtain ⟨C, heval, hC⟩ := M.block hD hbody
          (constructorBranchSymbolicIds_get (by simpa only [statementSymbolicIds] using hsym) hget)
          hsig hw Ω_a hwa hr
        refine ⟨C, ?_, fun o ho => (hC o ho).mono hsubset⟩
        rw [M.match_eq]
        refine .matchCons rfl ha_a (BC.PartialMap.mem_map.mpr hn) ?_ heval (fun _ h => h)
        rw [← hgetn]
        rfl
    | @matchAdt Ξ Ω s Out p π T τs T_d branches αs γs Γs σs Ωs outs
        hs ha hd hbounds hcover hfresh hΓs hnoshared hσs hwrites hbranches hsubsets =>
        subst s
        let Ωs' : Nat → BC.Env := fun k => if h : k ∈ branches then Ωs k h else Ω
        have hΩs' : ∀ k (hk : k ∈ branches), Ωs' k = Ωs k hk := fun k hk => dif_pos hk
        obtain ⟨αs_a, τs_a, Es, ha_a, hEs⟩ := M.folded Ξ Ω Ω_a p π T αs τs T_d
          branches γs Ωs' ha hd hbounds
          (fun k _ hget => hnoshared k (BC.PartialMap.getElem?_eq_some_iff.1 hget).1)
          (fun k _ hget => by
            obtain ⟨hk, -⟩ := BC.PartialMap.getElem?_eq_some_iff.1 hget
            have hf : T_d.fieldTypesExists k αs τs ((γs k).map some) =
                (T_d.ctor k).types.map (BC.Ty.subst (σs k)) := by
              rw [hσs k hk]
              rfl
            rw [hΩs' k hk, hf]
            exact hwrites k hk) hsig hw hwa hr
        have hbranches' : ∀ k (hk : k ∈ branches), ∃ C,
            BC.EvalBlock D Δ (κ (Γs k)) (Es k) (B branches[k]) C ∧
            ∀ o ∈ C, MappedSourceOutcome D Δ f_d κ Φ Out o := by
          intro k hk
          have hget : branches[k]? = some branches[k] :=
            BC.PartialMap.getElem?_eq_some_iff.2 ⟨hk, rfl⟩
          obtain ⟨-, -, hr_k, hwa_k, hw_k⟩ := hEs k _ hget
          rw [hΩs' k hk] at hr_k hw_k
          have hsig_k : ∀ α ∈ f_d.lifetimes, α ∈ (Γs k).frozen := by
            rw [hΓs k hk, BC.LftCtx.extend_nil_frozen]
            exact hsig
          obtain ⟨C, he, hC⟩ := M.block hD (hbranches k hk)
            (constructorBranchSymbolicIds_get (by simpa only [statementSymbolicIds] using hsym) hget)
            hsig_k hw_k (Es k) hwa_k hr_k
          exact ⟨C, he, fun o ho => (hC o ho).mono (hsubsets k hk)⟩
        choose Cs hCs using hbranches'
        refine ⟨{o | MappedSourceOutcome D Δ f_d κ Φ Out o}, ?_, fun o ho => ho⟩
        rw [M.match_eq]
        refine .matchAdt (γs := γs) (Γs := fun k => κ (Γs k))
          (σs := fun k => T_d.substParamsExists k αs_a τs_a ((γs k).map some))
          (Ωs := fun k _ => Es k)
          (Outs := fun k hk => Cs k (BC.PartialMap.mem_map.mp hk))
          rfl ha_a hd ?_ ?_ ?_ ?_ ?_ (fun _ _ => rfl) ?_ ?_ ?_
        · intro k hk
          exact hbounds k (BC.PartialMap.mem_map.mp hk)
        · intro n hn
          exact BC.PartialMap.mem_map.mpr (hcover n hn)
        · intro k hk
          exact M.fresh Ξ _ _ (hfresh k (BC.PartialMap.mem_map.mp hk))
        · intro k hk
          show κ (Γs k) = _
          rw [hΓs k (BC.PartialMap.mem_map.mp hk), M.extend]
        · intro k hk hne
          exact (hEs k _ (BC.PartialMap.getElem?_eq_some_iff.2
            ⟨BC.PartialMap.mem_map.mp hk, rfl⟩)).1 hne
        · intro k hk
          exact (hEs k _ (BC.PartialMap.getElem?_eq_some_iff.2
            ⟨BC.PartialMap.mem_map.mp hk, rfl⟩)).2.1
        · intro k hk
          exact (hCs k (BC.PartialMap.mem_map.mp hk)).1
        · intro k hk o ho
          exact (hCs k (BC.PartialMap.mem_map.mp hk)).2 o ho
    | @matchVariants Ξ Ω s Out p π T τs T_d branches V Ωs outs
        hs ha hd hbounds hcover hwrites hbranches hsubsets =>
        subst s
        let Ωs' : Nat → BC.Env := fun k => if h : k ∈ branches then Ωs k h else Ω
        have hΩs' : ∀ k (hk : k ∈ branches), Ωs' k = Ωs k hk := fun k hk => dif_pos hk
        obtain ⟨τs_a, V_a, Es, ha_a, hnone, hEs⟩ := M.variants Ξ Ω Ω_a p π T τs T_d V
          branches Ωs' ha hd hbounds (fun k b υs hget hυ => by
            obtain ⟨hk, -⟩ := BC.PartialMap.getElem?_eq_some_iff.1 hget
            rw [hΩs' k hk]
            exact hwrites k hk υs hυ) hsig hw hwa hr
        have hsrc : ∀ k υs_a, BC.Variants.lookup V_a k = some υs_a →
            ∃ υs, BC.Variants.lookup V k = some υs := by
          intro k υs_a h
          cases h' : BC.Variants.lookup V k with
          | none =>
              rw [(hnone k).mp h'] at h
              cases h
          | some υs => exact ⟨υs, rfl⟩
        have hbranches' : ∀ k (hk : k ∈ branches), ∃ C,
            (∀ υs_a, BC.Variants.lookup V_a k = some υs_a →
              BC.EvalBlock D Δ (κ Ξ) (Es k) (B branches[k]) C) ∧
            ∀ o ∈ C, MappedSourceOutcome D Δ f_d κ Φ Out o := by
          intro k hk
          cases hυa : BC.Variants.lookup V_a k with
          | none =>
              refine ⟨∅, fun υs_a h => ?_, fun o ho => absurd ho (Set.notMem_empty o)⟩
              cases h
          | some υs_a =>
              obtain ⟨υs, hυ⟩ := hsrc k υs_a hυa
              have hget : branches[k]? = some branches[k] :=
                BC.PartialMap.getElem?_eq_some_iff.2 ⟨hk, rfl⟩
              obtain ⟨-, hr_k, hwa_k, hw_k⟩ := hEs k _ υs_a hget hυa
              rw [hΩs' k hk] at hr_k hw_k
              obtain ⟨C, he, hC⟩ := M.block hD (hbranches k hk υs hυ)
                (constructorBranchSymbolicIds_get
                  (by simpa only [statementSymbolicIds] using hsym) hget)
                hsig hw_k (Es k) hwa_k hr_k
              exact ⟨C, fun _ _ => he, fun o ho => (hC o ho).mono (hsubsets k hk υs hυ)⟩
        choose Cs hCs using hbranches'
        refine ⟨{o | MappedSourceOutcome D Δ f_d κ Φ Out o}, ?_, fun o ho => ho⟩
        rw [M.match_eq]
        refine .matchVariants (Ωs := fun k _ => Es k)
          (Outs := fun k hk => Cs k (BC.PartialMap.mem_map.mp hk)) rfl ha_a hd ?_ ?_ ?_ ?_ ?_
        · intro k hk
          exact hbounds k (BC.PartialMap.mem_map.mp hk)
        · intro n υs_a hn
          obtain ⟨υs, hυ⟩ := hsrc n υs_a hn
          exact BC.PartialMap.mem_map.mpr (hcover n υs hυ)
        · intro k hk υs_a hυa
          exact (hEs k _ υs_a (BC.PartialMap.getElem?_eq_some_iff.2
            ⟨BC.PartialMap.mem_map.mp hk, rfl⟩) hυa).1
        · intro k hk υs_a hυa
          exact (hCs k (BC.PartialMap.mem_map.mp hk)).1 υs_a hυa
        · intro k hk υs_a hυa o ho
          exact (hCs k (BC.PartialMap.mem_map.mp hk)).2 o ho
    | @loop Ξ Ω s Out b Ξ_f Ω_f Out_b hs hctx hsub hvalid hbody hloop hOut =>
        subst s; subst Out
        have hsig_f : ∀ α ∈ f_d.lifetimes, α ∈ Ξ_f.frozen :=
          fun α ha => hctx.2.1 α (hsig α ha)
        have hw_f := envSubtype_wellFormed hD hsub hw
        obtain ⟨C, heval, hC⟩ := M.block hD hbody
          (by simpa only [statementSymbolicIds] using hsym) hsig_f hw_f
          (Φ Ω_f) (M.wellFormed Ω_f hw_f) (.refl _)
        rw [M.loop_eq]
        apply loop_mapped (M.context Ξ Ξ_f hsig hctx)
          (M.subtype Ξ Ω Ω_f Ω_a hsub (fun p hp => (hw_f p hp).1.toLCv) hsig hw hwa hr)
          (M.valid Ξ_f Ω_f hvalid) heval hC (fun r Ξ' Ω' hm => (hloop r Ξ' Ω' hm).1)
        intro Ξ_s Ω_s Ω_t hm hsig_s hw_s hw_t hr_t
        obtain ⟨hle, hsub⟩ := (hloop _ Ξ_s Ω_s hm).2 rfl
        exact ⟨M.context Ξ_s Ξ_f hsig_s hle,
          M.subtype Ξ_s Ω_s Ω_f Ω_t hsub (fun p hp => (hw_f p hp).1.toLCv) hsig_s hw_s hw_t
            hr_t⟩
termination_by BC.Statement.rank s
decreasing_by
  all_goals
    remove_invImage_assumptions
    statement_rank_decreasing

theorem CheckingBodyMap.block
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {f_d : BC.FunDecl}
    {κ : BC.LftCtx → BC.LftCtx} {Φ : BC.Env → BC.Env}
    {S : BC.Statement → BC.Statement} {B : BC.Block → BC.Block}
    (hD : D.WellFormed) (M : CheckingBodyMap D Δ f_d κ Φ S B)
    {Ξ : BC.LftCtx} {Ω : BC.Env} {b : BC.Block} {Out : Set BC.Outcome}
    (he : BC.EvalBlock D f_d.tyVarCtx Ξ Ω b Out) (hsym : blockSymbolicIds b = ∅)
    (hsig : ∀ α ∈ f_d.lifetimes, α ∈ Ξ.frozen)
    (hw : ∀ p ∈ Ω.bindings, p.2.WellFormedV D f_d.tyVarCtx)
    (Ω_a : BC.Env) (hwa : ∀ p ∈ Ω_a.bindings, p.2.WellFormedV D Δ)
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
      simp only [blockSymbolicIds, Finset.union_eq_empty] at hsym
      obtain ⟨E, he, hr', hwE, hsig', hw'⟩ := M.reorg _ _ _ _ Ω_a hreorg hsig hw hwa hr
      obtain ⟨C, heval, hC⟩ := M.statement hD hstmt hsym.1 hsig' hw' E hwE hr'
      rw [M.block_cons]
      apply blockSeq_mapped he heval hC ?_ hexit
      intro Ξ_s Ω_s Ω_t hm hsig_s hw_s hw_t hr_t
      exact M.block hD (htail _ hm Ξ_s Ω_s rfl) hsym.2 hsig_s hw_s Ω_t hw_t hr_t
termination_by BC.Statement.blockRank b
decreasing_by
  all_goals
    remove_invImage_assumptions
    statement_rank_decreasing

end

end BorrowCheck.LLBCA.Call
