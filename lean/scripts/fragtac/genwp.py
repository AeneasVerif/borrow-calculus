import re
wp=open('BorrowCheck/BC/Proofs/Tactics/WP.lean').read()
jn=open('BorrowCheck/BC/Proofs/Tactics/Join.lean').read()
def body(s):
    i=s.index('namespace BorrowCheck.BC.Tactics'); j=s.rindex('end BorrowCheck.BC.Tactics')
    return s[i+len('namespace BorrowCheck.BC.Tactics'):j]
t=body(wp)
jb=body(jn)
jb=jb[:jb.index('/-! ### Inclusion of lifetime contexts')]
t=t+jb
for a in ['EvalStmt','EvalBlock','EvalOp','EvalRv']:
    t=re.sub(r'\b'+a+r'\b(?!s)',a+'F',t)
t=t.replace('Env.PlaceProj Γ','Env.PlaceProjF D Γ')
t=re.sub(r'\bReorg D Δ','ReorgF D Δ',t)
t=t.replace('Reorg.trans','ReorgF.trans')
t=t.replace('hr.toReorg','hr')
t=t.replace('(hr : DirectReorg D Δ Γ Ω Γ\' Ω\')','(hr : ReorgF D Δ Γ Ω Γ\' Ω\')')
# matchAdt condition
t=t.replace("""    (hbranches : ∀ (k : Nat) b, branches[k]? = some b → WPBlock D Δ Γ (Ωs k) b Q) :
    WPStmt D Δ Γ Ω (.match p branches) Q := by""","""    (hbranches : ∀ (k : Nat) b, branches[k]? = some b → WPBlock D Δ Γ (Ωs k) b Q)
    (hcond : Env.NoShrAt Ω π ∨ MatchShrOk (Env.PlaceProjF D) D Γ Ω p π (.adt T (αs.map LftVar.ofOpt) τs) ∨
      MatchOwnOk (Env.PlaceProjF D) D Δ Γ Ω p π T_d (.adt T (αs.map LftVar.ofOpt) τs)) :
    WPStmt D Δ Γ Ω (.match p branches) Q := by""")
t=t.replace("""  exact ⟨{o | Q o}, EvalStmtF.matchAdt (Ωs := fun k _ => Ωs k)
    (Outs := fun k h => Classical.choose (hb k h)) rfl hacc hdecl hlt hcover rfl
    (fun k h => hwrite k _ (partialMap_getElem?_of_mem h))
    (fun k h => (Classical.choose_spec (hb k h)).1)
    (fun k h o ho => (Classical.choose_spec (hb k h)).2 o ho), fun o ho => ho⟩""","""  exact ⟨{o | Q o}, EvalStmtF.matchAdt (Ωs := fun k _ => Ωs k)
    (Outs := fun k h => Classical.choose (hb k h)) rfl hacc hdecl hlt hcover rfl
    (fun k h => hwrite k _ (partialMap_getElem?_of_mem h))
    (fun k h => (Classical.choose_spec (hb k h)).1)
    (fun k h o ho => (Classical.choose_spec (hb k h)).2 o ho) hcond, fun o ho => ho⟩""")
t=t.replace("""        WPBlock D Δ Γ Ω_k b Q) :
    WPStmt D Δ Γ Ω (.match p branches) Q := by""","""        WPBlock D Δ Γ Ω_k b Q)
    (hcond : Env.NoShrAt Ω π ∨ MatchShrOk (Env.PlaceProjF D) D Γ Ω p π (.adt T (αs.map LftVar.ofOpt) τs) ∨
      MatchOwnOk (Env.PlaceProjF D) D Δ Γ Ω p π T_d (.adt T (αs.map LftVar.ofOpt) τs)) :
    WPStmt D Δ Γ Ω (.match p branches) Q := by""")
t=t.replace("""    (fun k b hb => (hΩs k b hb).2)""","""    (fun k b hb => (hΩs k b hb).2) hcond""")
# FunPost names
t=t.replace("""        Subtype D f_d.tyVarCtx Γ' ∅ τ_out f_d.output) ∧
      Γ'.Le Γ_f
""","""        Subtype D f_d.tyVarCtx Γ' ∅ τ_out f_d.output) ∧
      Γ'.Le Γ_f ∧ Ω'.bindings.map Prod.fst = f_d.env.bindings.map Prod.fst
""")
t=t.replace("""    (hle : Γ'.Le Γ_f) :
    FunPost D f_d Γ_f (.state .return Γ' Ω') := by
  refine ⟨Γ', Ω', rfl, ?_, hout, hle⟩""","""    (hle : Γ'.Le Γ_f) (hnames : Ω'.bindings.map Prod.fst = f_d.env.bindings.map Prod.fst) :
    FunPost D f_d Γ_f (.state .return Γ' Ω') := by
  refine ⟨Γ', Ω', rfl, ?_, hout, hle, hnames⟩""")
t=t.replace("f_d.BorrowChecks D hwf","f_d.BorrowChecksF D hwf")
t=t.replace("""    D.BorrowChecks :=
  ⟨hD, fun _ f_d hf => h f_d (List.mem_of_find?_eq_some hf) _⟩""","""    D.FragChecks :=
  ⟨hD, fun _ f_d hf => (h f_d (List.mem_of_find?_eq_some hf) _).plain⟩""")
t=t.replace("""    (hτlive : ∀ τ_k ∈ τs, Ty.LiveLifetimes Γ (τ_k.open (αs.map some)))""","""    (hτlive : ∀ k (hk : k < τs.length), Ty.LiveLifetimes Γ (τs[k].open (αs.map some)))""",1)
t=t.replace("""    exact hτlive _ (List.getElem_mem (by simpa using hk))""","""    exact hτlive k (by simpa using hk)""",1)
hdr='''import BorrowCheck.BL.Typing.FragI
import BorrowCheck.BC.Proofs.Tactics.WP
import BorrowCheck.BC.Proofs.Tactics.Join

set_option linter.concreteInstances false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.deprecated false

/-! The weakest preconditions of `BorrowCheck.BC.Proofs.Tactics.WP` on the fragment judgements, under the same
    names in `BorrowCheck.BC.Tactics.Frag`, so that the copied driver resolves to them. -/

namespace BorrowCheck.BC.Tactics.Frag

open BorrowCheck.BC BorrowCheck.BL.RulesI BorrowCheck.BL.RawI

/-- No rule of the fragment: the name of the BC rule outside it. -/
inductive FragNoRule : String → Prop

/-- The reorganisations the driver performs, as rules of `ReorgF` (BC's `DirectReorg` shapes). -/
theorem DirectReorg.endLifetimes {D : DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx} {Ω Ω' : Env}
    {Alpha : Finset Lifetime} (h₁ : NoOutliveFrozen Γ Alpha) (h₂ : Env.Endable D Δ (Γ.kill Alpha) Ω)
    (h₃ : Env.EndLifetimes D (Γ.kill Alpha) Ω Ω') (h₄ : Γ' = Γ.kill Alpha) : ReorgF D Δ Γ Ω Γ' Ω' :=
  .endLifetimes h₁ h₂ h₃ h₄

theorem DirectReorg.equiv {D : DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx} {Ω Ω' : Env}
    (h₁ : LftCtx.Le Γ Γ') (h₂ : LftCtx.Le Γ' Γ) (h₃ : Ω' = Ω) : ReorgF D Δ Γ Ω Γ' Ω' := by
  subst h₃; exact .equiv h₁ h₂

theorem DirectReorg.freshLifetime {D : DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx} {Ω Ω' : Env} {α : Lifetime}
    (hfresh : Γ.fresh α) (hΓ : Γ' = Γ.addLive α) (hΩ : Ω' = Ω) : ReorgF D Δ Γ Ω Γ' Ω' := by
  subst hΓ hΩ; exact .freshLifetime (LftCtx.fresh_iff.mp hfresh)

theorem DirectReorg.addConstraint {D : DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx} {Ω Ω' : Env} {α β : Lifetime}
    (hα : LftLive Γ α) (hβ : LftLive Γ β) (hΓ : Γ' = Γ.addConstraint ⟨α, β⟩) (hΩ : Ω' = Ω) :
    ReorgF D Δ Γ Ω Γ' Ω' := by
  subst hΓ hΩ; exact .addConstraint hα hβ

theorem DirectReorg.collapseLifetimes {D : DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx} {Ω Ω' : Env}
    {σ : Lifetime → Lifetime} {α β : Lifetime} (hmap : σ α = β) (heq : LftEq Γ (some α) (some β))
    (hfr : α ∉ Γ.frozen) (hfixed : ∀ α' ≠ α, σ α' = α') (hΓ : Γ' = LftCtx.substLifetimes σ Γ)
    (hΩ : Ω' = Env.substLifetimes σ Ω) : ReorgF D Δ Γ Ω Γ' Ω' := by
  subst hΓ hΩ; exact .collapseLifetimes hmap heq hfr hfixed

theorem DirectReorg.subtype {D : DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx} {Ω Ω' : Env}
    (hΓ : Γ' = Γ) (h : Env.Subtype D Δ Γ Ω Ω') (hv : Env.ValidLifetimes Γ Ω') : ReorgF D Δ Γ Ω Γ' Ω' := by
  subst hΓ; exact .subtype h hv
'''
lm=open('BorrowCheck/BC/Proofs/Tactics/Lemmas.lean').read()
a=lm.index('theorem evalOp_tuple_inv'); b=lm.index('/-! ### Lifetime ordering -/')
ops=lm[a:b]
ops=re.sub(r'\bEvalOp\b','EvalOpF',ops)
for n in ['evalOp_tuple_inv','evalOp_tuple_nil','evalOp_tuple_cons',"evalOp_cons'"]:
    ops=ops.replace(n,n.replace('evalOp','evalOpF'))
t=t+open('scripts/fragtac/old.lean').read()+'\n/-! ### Tuples and constructors of operands, element by element -/\n\n'+ops
open('BorrowCheck/BL/Typing/FragTac/WP.lean','w').write(hdr+t+'\nend BorrowCheck.BC.Tactics.Frag\n')
