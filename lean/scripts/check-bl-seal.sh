#!/bin/bash
cd "$(dirname "$0")/.." || exit 2
B=BorrowCheck/BL
reader=$(grep -lE '\b(CertAtO|Cz|CzRes|CzAt|CzAtC|RsTop|SubD|shrD|shrZ|zS|seenZ|lerD)\b|\bRs\.' $B/Sem/*Loc*.lean | grep -v 'CertSwitchLoc' | sort)
bad=0
for f in $(grep -rlE '(unfold|simp|rw|dsimp|delta|simp only)[^]]*\b(CertAt|shrD|shrZ|zS)\b' $B); do
  case " $(echo $reader) $B/Sem/CertSwitchLoc.lean " in *" $f "*) ;; *) echo "UNFOLD OUTSIDE THE READER: $f"; bad=1;; esac
done
for t in $B/Typing/*.lean; do
  for m in $(grep -oE '^(public )?import BorrowCheck\.BL\.Sem\.\S+' $t | sed 's/.*BorrowCheck\.BL\.Sem\.//'); do
    case " $(echo $reader) " in *" $B/Sem/$m.lean "*) echo "TYPING IMPORTS THE OLD READER: $t -> $m"; bad=1;; esac
  done
done
echo "old-reader files: $(echo "$reader" | wc -l | tr -d ' ')"
[ $bad = 0 ] && echo "seal grep: ok"
exit $bad
