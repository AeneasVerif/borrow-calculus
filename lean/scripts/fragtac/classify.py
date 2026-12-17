import re,sys
res=dict(l.split() for l in open(sys.argv[1]))
logdir=sys.argv[2]
for n in sorted(res):
    if res[n]=='0': print(n+'\tin the fragment'); continue
    t=open(f'{logdir}/{n}.log').read()
    i=t.find('error'); e=t[i:i+6000]
    first=e.split('\n')[0]
    if 'Function expected' in first or 'nknown identifier' in first or 'Application type mismatch' in first: why='proof script with its own lemmas over BC'+"'"+'s WPBlock (not ported to the fragment)'
    elif 'timeout' in res[n] or res[n]=='124': why='timeout (500 s, drop glue step by step)'
    elif re.search(r'\(&res ',e[:2500]) and 'EvalRvF.resBorrow' in e[:4000]:
        k=e.find('EvalRvF.resBorrow'); seg=e[k:k+600]
        m2=re.search(r'(?:no rule applies to|cannot prove)[^\n]*\n\s*([^\n]*)',seg)
        why='Rv-ReservedBorrow: condition fails at '+(m2.group(1).strip()[:60] if m2 else '?')
    elif re.search(r'CellHead(?:[^\n]*\n){0,6}?[^\n]*\(⊥\(',e[:4000]) or ('unsolved goals' in first and re.search(r'storage_dead|drop_glue',e) and re.search(r'↦ ⊥\(',e)): why='Rv-MutableBorrow (storage_dead / drop borrow): CellOrBot fails (a tuple holding ⊥ or a loan)'
    elif 'PlainTy' in e[:3000]: why='Rv-SharedBorrow-Fresh: Ty.PlainTy fails'
    elif 'FirmTy' in e[:3000]: why='a shared reference read at a non-firm type: Ty.FirmTy fails'
    elif re.search(r'CellHead(?:[^\n]*\n){0,6}?[^\n]*\(⌊[^⌋]* res ',e[:4000]): why='Rv-SharedBorrow-Fresh / Rv-MutableBorrow: CellHead fails (a place holding a reserved loan)'
    elif 'CellHead' in e[:3000]: why='Rv-MutableBorrow / Rv-SharedBorrow-Fresh: CellHead fails (place of loan type)'
    elif 'not a drop_glue' in first: why='bcf_drop_glue (driver): derived rule not ported, fallback fails'
    elif 'DirectReorg' in e[:800]: why='proof script names BC lemmas (DirectReorg) directly: not ported'
    else: why='other: '+first[first.find('error'):][:100]
    print(n+'\t'+why)
