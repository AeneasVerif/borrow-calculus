import re
d=open('BorrowCheck/BC/Tactics/Driver.lean').read()
i=d.index('namespace BorrowCheck.BC.Tactics'); j=d.rindex('end BorrowCheck.BC.Tactics')
t=d[i+len('namespace BorrowCheck.BC.Tactics'):j]
# drop ToExpr derivations and the BitVec instance
t=re.sub(r'deriving instance ToExpr for \w+\n','',t)
t=t.replace('''instance (n : Nat) : ToExpr (BitVec n) where
  toExpr v := mkApp2 (mkConst ``BitVec.ofNat) (toExpr n) (toExpr v.toNat)
  toTypeExpr := mkApp (mkConst ``BitVec) (toExpr n)
''','')
for k in ['bc_step','bc_join','bc_reorg','bc_loop','bc_fresh','bc_constraint','bc_drop_glue','bc_drop','bc_collapse','bc_end','bc_forget','bc_clean','bc_storage_dead','bc_run','bc_unfold']:
    t=re.sub(r'\b'+k+r'\b(?!_)', 'bcf_'+k[3:], t)
t=re.sub(r'\bbc_solve\b','bcf_solve',t)
t=t.replace('''      | hacc :: hdecl :: hlt :: hcover :: hbranches :: _ =>
        solveTop hacc
        solveTop hdecl
        let _ ← runOn hlt (← `(tactic| bc_decide))
        let _ ← runOn hcover (← `(tactic| bc_decide))''','''      | hacc :: hdecl :: hlt :: hcover :: hbranches :: hcond :: _ =>
        solveTop hacc
        solveTop hdecl
        let _ ← runOn hlt (← `(tactic| bc_decide))
        let _ ← runOn hcover (← `(tactic| bc_decide))
        solveTop hcond''')
t=t.replace('BorrowCheck.BC.Reorg.refl','BorrowCheck.BC.ReorgF.refl')
t=re.sub(r'\bEvalRv\.','EvalRvF.',t)
t=t.replace('apply funPost_of (by bc_decide)','apply funPost_of (by bc_decide)')
w=open('BorrowCheck/BC/Tactics/WellFormed.lean').read()
k=w.index('/-- `bc_borrow_checks`'); l=w.rindex('end BorrowCheck.BC.Tactics')
wt=w[k:l]
wt=wt.replace('"bc_borrow_checks"','"bcf_frag_checks"').replace('bc_borrow_checks $','bcf_frag_checks $').replace('"bc_function"','"bcf_function"')
wt=wt.replace('(name := bcBorrowChecks)','(name := bcfFragChecks)')
wt=wt.replace('''    unless t.isAppOfArity ``DeclCtx.BorrowChecks 1 do
      throwError "bc_borrow_checks: the goal is not `𝒟.BorrowChecks`"
    let D := t.appArg!''','''    unless t.isAppOfArity ``DeclCtx.FragChecks 2 do
      throwError "bcf_frag_checks: the goal is not `𝒟.FragChecks`"
    let D := t.appArg!''')
wt=wt.replace('let [g] ← g.apply (mkApp2 (mkConst ``declCtx_borrowChecks_of) D hD)','let [g] ← g.apply (← mkAppOptM ``declCtx_borrowChecks_of #[D, hD])')
wt=wt.replace('unless t.isAppOfArity ``DeclCtx.FragChecks 2 do','unless t.isAppOf ``DeclCtx.FragChecks do')
hdr='''import Lean
import BorrowCheck.BL.Typing.FragTac.Solve
import BorrowCheck.BL.Typing.FragTac.Derived
import BorrowCheck.BC.Tactics.Driver
import BorrowCheck.BC.Tactics.WellFormed

set_option linter.unusedVariables false

/-! BC's borrow-checking driver (`BorrowCheck.BC.Tactics.Driver`) copied onto the fragment judgements: the
    names it applies resolve to the lemmas of `FragTac/WP.lean` (`BorrowCheck.BC.Tactics.Frag`), the side
    conditions and the conditions of the fragment rules are proved by BC's `bc_solve`. Tactics `bcf_…`. -/

namespace BorrowCheck.BC.Tactics.Frag

open Lean Meta Elab Tactic
open BorrowCheck.BC
'''
open('BorrowCheck/BL/Typing/FragTac/Tactic.lean','w').write(hdr+t+'\n'+wt+'\nend BorrowCheck.BC.Tactics.Frag\n')
