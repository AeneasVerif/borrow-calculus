#!/bin/bash
# BC's own crates on the fragment: per crate, `in the fragment` (a file BorrowCheck/BL/Corpus/<set>/<crate>.lean
# proving `decls.FragChecks` by BC's tactic script run with the fragment driver `bcf_*`, built by `lake build BL`) or
# the first rule / condition that fails (recorded by scripts/fragtac/gencorpus.py runs). The table is checked
# against the files: a crate marked in the fragment must have its file, a failing one must not. Examples: `closed`
# counts the rows "end-to-end corollary" (a closed run, `theorem safe`), `contract` the rows "contract corollary"
# (a library entry with reference inputs: `theorem contract`, every function meets its contract); disjoint.
cd "$(dirname "$0")/.." || exit 1
bad=0
for set in examples tests; do
  T=scripts/fragtac/corpus-$set.tsv
  [ -f "$T" ] || continue
  dir=BorrowCheck/BL/Corpus/$( [ $set = examples ] && echo Examples || echo Tests )
  n=0; ok=0; cor=0; con=0
  while IFS=$'\t' read -r c why; do
    n=$((n+1))
    printf "%-70s %s\n" "$c" "$why"
    if [ "${why#in the fragment}" != "$why" ]; then
      ok=$((ok+1)); [ -f "$dir/$c.lean" ] || { echo "MISSING FILE: $dir/$c.lean"; bad=1; }
      if [ "$why" = "in the fragment, end-to-end corollary" ]; then
        cor=$((cor+1)); grep -q "^theorem safe" "$dir/$c.lean" || { echo "NO COROLLARY IN: $dir/$c.lean"; bad=1; }
      fi
      if [ "$why" = "in the fragment, contract corollary" ]; then
        con=$((con+1)); grep -q "^theorem contract" "$dir/$c.lean" || { echo "NO CONTRACT IN: $dir/$c.lean"; bad=1; }
      fi
    else
      [ -f "$dir/$c.lean" ] && { echo "FAILING CRATE IN THE BUILD: $c"; bad=1; }
    fi
  done < "$T"
  if [ $set = examples ]; then
    echo "$set: $ok of $n crates in the fragment, $cor with the end-to-end corollary (closed: $cor, contract: $con)"
  else
    echo "$set: $ok of $n crates with every function in the fragment"
  fi
done
[ $bad -eq 0 ] && echo "BL corpus: ok" || { echo "BL corpus: mismatch"; exit 1; }
