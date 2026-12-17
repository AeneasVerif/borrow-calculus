import re,os,sys,glob
root=sys.argv[1]   # Examples or Tests/Borrowck
out=sys.argv[2]
for p in sorted(glob.glob(f'BorrowCheck/{root}/**/Proofs.lean',recursive=True)):
    s=open(p).read()
    mod=p[:-len('.lean')].replace('/','.')
    m=re.search(r'namespace (\S+)',s); ns=m.group(1)
    body=s[s.index('\n',m.end())+1:s.rindex('end '+ns)]
    body=body.replace('open BorrowCheck.BC.Tactics\n','open BorrowCheck.BC.Tactics.Frag\n')
    body=re.sub(r"theorem wellFormed' : decls.WellFormed := by bc_wf\n","",body)
    body=re.sub(r"theorem (\S+) : decls.BorrowChecks :=",r"theorem frag_\1 : decls.FragChecks :=",body)
    body=re.sub(r"(Fn\.\S+)\.BorrowChecks decls hwf",r"\1.BorrowChecksF decls hwf",body)
    names=re.findall(r"theorem (\S+) :\s*∀ hwf",body)
    for n in names:
        body=re.sub(r'\b'+re.escape(n)+r'(?=[\s,]|$)','frag_'+n,body)
    body=re.sub(r'\bbc_borrow_checks\b','bcf_frag_checks',body)
    body=re.sub(r'\bbc_function\b','bcf_function',body)
    for k in ['step','join','reorg','loop','fresh','constraint','drop_glue','drop','collapse','end','forget','clean','storage_dead','run','unfold','solve']:
        body=re.sub(r'\bbc_'+k+r'\b(?!_)','bcf_'+k,body)
    crate=open(p.replace('Proofs.lean','Crate.lean')).read() if os.path.exists(p.replace('Proofs.lean','Crate.lean')) else ''
    if True:
        m3=re.search(r'fn main\(([^)]*)\)',crate)
        lt={'bool':'.bool','u8':'.int .u8','u16':'.int .u16','u32':'.int .u32','u64':'.int .u64','usize':'.int .usize','i8':'.int .i8','i16':'.int .i16','i32':'.int .i32','i64':'.int .i64','isize':'.int .isize'}
        if m3 and not re.search(r"fn main<",crate):
            ps=[x.strip() for x in m3.group(1).split(',') if x.strip()]
            tys=[x.split(':')[1].strip() for x in ps]
            if all(t in lt for t in tys):
                lits='['+', '.join('('+lt[t]+' : BorrowCheck.BC.Literal.Ty)' for t in tys)+']'
                body+=f'''/-- The crate's `main` is safe from its first frame, and ends by a `return`: `bc_sound_frag_entry_closed`. -/
theorem safe {{vs : List BorrowCheck.BC.Literal.Val}} {{S_e : BorrowCheck.PL.State}}
    (hvs : List.Forall₂ (fun (c : BorrowCheck.BC.Literal.Val) (l : BorrowCheck.BC.Literal.Ty) => c.HasType (.lit l)) vs
      {lits})
    (h : BorrowCheck.PL.AllocFrame ⟨∅, []⟩ (BorrowCheck.BL.AdequacyI.entryVars Fn.main vs).reverse S_e) :
    BorrowCheck.PL.Safe decls (BorrowCheck.PL.Cfg.init Fn.main.body, S_e) ∧
      ∀ r S', BorrowCheck.PL.Steps decls (BorrowCheck.PL.Cfg.init Fn.main.body, S_e) (⟨.fin (.res r), []⟩, S') →
        r = .return :=
  BorrowCheck.BL.AdequacyI.bc_sound_frag_entry_closed decls wellFormed' frag_borrowChecks' (f := "main")
    (.init (f_d := Fn.main) (lits := {lits}) rfl rfl rfl rfl hvs h rfl)

'''
    rel=os.path.relpath(p,f'BorrowCheck/{root}')[:-len('/Proofs.lean')]
    name=rel.replace('/','_')
    txt=f'''import {mod}
import BorrowCheck.BL.Typing.FragTac.Tactic
import BorrowCheck.BL.Typing.AdequacyEntryI
import BorrowCheck.BL.Spec.SoundForgAdt

namespace {ns}

{body}
end {ns}
'''
    os.makedirs(out,exist_ok=True)
    open(f'{out}/{name}.lean','w').write(txt)
    print(name)
