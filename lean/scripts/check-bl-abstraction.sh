#!/bin/bash
# Layer discipline of the new stack: files of L4 (Sem over the registry interface) and L6 (rules)
# must not name what lies below their interface.
cd "$(dirname "$0")/.." || exit 1
B=BorrowCheck/BL
# L4 by pattern: every Sem file named *I (located-code files are named *Loc*; RealI is adequacy glue).
L4="$(ls $B/Sem/*I.lean | grep -v '/RealI.lean$' | tr '\n' ' ')"
L6=$(ls $B/Typing/Rule*I.lean $B/Typing/CopyZI.lean $B/Typing/FieldsI*.lean $B/Typing/Frag*I.lean $B/Typing/PlaceOracleI.lean 2>/dev/null | grep -vE '/Frag(Prog|Prog2|Teeth|Example)I\.lean$')
FORBID='\bWorld\b|\.dead\b|\.kill\b|\bSlot\b|\bholds\b|\bClosed\b|\bU w\b|Islands2\.|\bReg\b|\bupdI\b|ModelI2|RegI'
FORBID6="$FORBID|\\bView\\b|w₀"
fail=0
# `Γ.kill Α` is BC's own operation on lifetime contexts (the rule Reorg-EndLifetimes), not the model's kill.
strip() { sed -e 's/--.*$//' -e 's/Γ\.kill /Γ.bcKill /g' -e 's/\[LeafLe World [^]]*\]//g' -e 's/\[Worlds World [^]]*\]//g' -e 's/\[Codes World [^]]*\]//g' -e 's/\[Laws World [^]]*\]//g' "$1" | awk 'BEGIN{c=0} { line=$0; out=""; while (length(line)>0) { if (c==0) { i=index(line,"/-"); if (i==0) { out=out line; line="" } else { out=out substr(line,1,i-1); line=substr(line,i+2); c=1 } } else { j=index(line,"-/"); if (j==0) { line="" } else { line=substr(line,j+2); c=0 } } } print out }'; }
for f in $L4; do [ -f "$f" ] || continue; if strip "$f" | grep -nE "$FORBID" >/tmp/bl-abs.$$; then echo "LEAK (L4) in $f:"; head -5 /tmp/bl-abs.$$; fail=1; fi; done
for f in $L6; do [ -f "$f" ] || continue; if strip "$f" | grep -nE "$FORBID6" >/tmp/bl-abs.$$; then echo "LEAK (L6) in $f:"; head -5 /tmp/bl-abs.$$; fail=1; fi; done
# imports: L4 / L6 must not import the model
for f in $L4 $L6; do [ -f "$f" ] || continue; if grep -nE "^(public )?import .*(ModelI2|RegI|IslandsModel|Logic\.World$|Logic\.Model|Sem\.RealI$)" "$f"; then echo "MODEL IMPORT in $f"; fail=1; fi; done
rm -f /tmp/bl-abs.$$
[ $fail = 0 ] && echo "BL abstraction: ok" || exit 1
