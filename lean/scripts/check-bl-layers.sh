#!/bin/sh
# Layer discipline of BorrowCheck/BL: directory-level imports, every file in the stack,
# then the layer of every file and the direction of every import (scripts/check-bl-layers.py).
cd "$(dirname "$0")/.." || exit 1
bad=0
chk() { # chk <dir> <forbidden import regex>
  [ -d "BorrowCheck/BL/$1" ] || return 0
  if grep -rnE "^(public )?import ($2)" "BorrowCheck/BL/$1" 2>/dev/null; then bad=1; fi
}
chk Algebra 'BorrowCheck\.(BC|PL|LR|BL\.(Spec|Logic|Sem|Typing))'
chk Spec    'Iris|BorrowCheck\.(PL|LR|BL\.(Logic|Sem|Typing))'
chk Logic   'BorrowCheck\.(BC|LR|BL\.(Spec|Sem|Typing))'
chk Sem     'BorrowCheck\.(LR|BL\.Typing)'
# Every file under BL is in the import closure of the roots below or is one of the KEPT checks / examples over Spec.
ROOTS="Typing/InvWf Typing/SoundTypeHf Typing/HeapPLSub Typing/CopyZI Logic/Timed Sem/IslandsReal $(cd BorrowCheck/BL && ls \
  Logic/Islands*.lean Logic/Model*.lean Sem/*I.lean Sem/*Loc*.lean Typing/ClockI.lean Typing/View*.lean Typing/Adequacy*I.lean Typing/FieldsI*.lean \
  Typing/Rule*I.lean Typing/Sound*I.lean Typing/TrimI.lean Typing/ResultI.lean Typing/ExampleI.lean 2>/dev/null | sed 's/\.lean$//' | sort -u | tr '\n' ' ')"
# every file of Spec/ is L0, in the closure of the result or a check / example over Spec (no list to maintain)
KEPT="$(cd BorrowCheck/BL && ls Spec/*.lean | sed 's/\.lean$//' | tr '\n' ' ')"
todo="$ROOTS $KEPT"; seen=" "
while [ -n "$todo" ]; do
  set -- $todo; m=$1; shift; todo="$*"
  case "$seen" in *" $m "*) continue;; esac
  seen="$seen$m "
  [ -f "BorrowCheck/BL/$m.lean" ] || { echo "MISSING: $m"; bad=1; continue; }
  todo="$todo $(grep -E '^(public )?(meta )?import BorrowCheck\.BL\.' "BorrowCheck/BL/$m.lean" | sed -E 's/^(public )?(meta )?import BorrowCheck\.BL\.//; s/\./\//g' | tr '\n' ' ')"
done
for f in $(cd BorrowCheck/BL && find . -name '*.lean' | sed 's#^\./##; s/\.lean$//' | sort); do
  case "$seen" in *" $f "*) ;; *) echo "OUTSIDE THE NEW STACK: $f"; bad=1;; esac
done
# every file in exactly one layer of the README's table, every import towards its own layer or a layer above,
# the model imported by the model and by adequacy only
python3 scripts/check-bl-layers.py || bad=1
bash scripts/check-bl-seal.sh || bad=1
[ $bad -eq 0 ] && echo "BL layers: ok" || { echo "BL layers: forbidden imports above"; exit 1; }
