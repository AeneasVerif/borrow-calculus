import re,os,sys,glob
out=sys.argv[1]
for p in sorted(glob.glob('BorrowCheck/Tests/**/Proofs.lean',recursive=True)):
    s=open(p).read()
    mod=p[:-len('.lean')].replace('/','.')
    m=re.search(r'namespace (\S+)',s); ns=m.group(1)
    body=s[s.index('\n',m.end())+1:s.rindex('end '+ns)]
    body=body.replace('open BorrowCheck.BC.Tactics\n','open BorrowCheck.BC.Tactics.Frag\n')
    # split into chunks at top-level theorem / set_option lines
    chunks=re.split(r'\n(?=(?:set_option [^\n]* in\n)?theorem )',body)
    keep=[]
    for c in chunks:
        if re.search(r"theorem wellFormed'",c): continue
        if re.search(r"\.BorrowChecks :=",c) or re.search(r"\)\.BorrowChecks :=",c): continue
        if 'theorem ' in c:
            c=re.sub(r"theorem (\S+)",r"theorem frag_\1",c,count=1)
            c=re.sub(r"\.BorrowChecks (\(decls ext\)|decls) hwf",r".BorrowChecksF \1 hwf",c)
        keep.append(c)
    body='\n'.join(keep)
    for n in re.findall(r"theorem frag_((?:wp|env)\w*)",body):
        body=re.sub(r"(?<![\w.])"+n+r"\b","frag_"+n,body)
    body=body.replace('BorrowCheck.BC.Env.PlaceProj Γ','BorrowCheck.BC.Env.PlaceProjF D Γ')
    body=body.replace('BorrowCheck.BC.Reorg.refl','BorrowCheck.BC.ReorgF.refl')
    body=re.sub(r'BorrowCheck\.BC\.Eval(Rv|Op|Stmt|Block)\.',r'BorrowCheck.BC.Eval\1F.',body)
    body=re.sub(r'(?m)^  case hvalid => bc_solve\n','  case hvalid => bc_solve\n  case hcond => bc_solve\n',body)
    lines=body.split('\n'); kept=[]
    for i,l in enumerate(lines):
        if l.strip()=='case hcond => bc_solve':
            j=i-1
            while j>=0 and 'apply ' not in lines[j] and 'refine ' not in lines[j]: j-=1
            if '?hcond' not in '\n'.join(lines[max(j,0):i]): continue
        kept.append(l)
    body='\n'.join(kept)
    body=body.replace('BorrowCheck.BC.DirectReorg.','BorrowCheck.BC.Tactics.Frag.DirectReorg.')
    body=re.sub(r'(?<![\w.])(EvalStmt|EvalBlock|EvalRv|EvalOp)\.',r'BorrowCheck.BC.\1F.',body)
    body=body.replace('open BorrowCheck.BC.Tactics.Frag\n','open BorrowCheck.BC.Tactics.Frag\nopen BorrowCheck.BC.Tactics (killSetB killSet_eq_killSetB)\n')
    body=re.sub(r'\bbc_function\b','bcf_function',body)
    for k in ['drop_large','step','join','reorg','loop','fresh','constraint','drop_glue','drop','collapse','end','forget','clean','storage_dead','run','unfold','solve']:
        body=re.sub(r'\bbc_'+k+r'\b(?!_)','bcf_'+k,body)
    rel=os.path.relpath(p,'BorrowCheck/Tests')[:-len('/Proofs.lean')]
    name=rel.replace('/','_')
    txt=f'''import {mod}
import BorrowCheck.BL.Typing.FragTac.Tactic

namespace {ns}

{body}
end {ns}
'''
    os.makedirs(out,exist_ok=True)
    open(f'{out}/{name}.lean','w').write(txt)
    print(name)
