#!/bin/bash
# The assembly (Typing/RuleAllI.lean): no field of an open record has a theorem filling it in Typing/Rule*I.lean,
# and the count of fields per record, proved / with an open part, read from the files.
# Naming: a field f of a record is filled by <prefix><f>; a place field open at one capability (fImmut, fMut) by
# placeI_<f>_immut / placeI_<f>_mut / placeI_<f>_nds (fNds, at noDerefShr); a field open only on a complement carries its own name, mapped to its field in COMPL.
cd "$(dirname "$0")/.." || exit 1
T=BorrowCheck/BL/Typing
ALL=$T/RuleAllI.lean
fields() { # fields <file> <structure>
  awk -v s="structure $2 " 'index($0, s)==1 && /Prop where$/ {on=1; next} on && /^  [^ ]+ :/ {print $1; next} on && !/^    / && !/^  [^ ]+ :/ {on=0}' "$1"
}
COMPL='callSymbolic:call matchAdtShr:matchAdt mutBorrowConsField:mutBorrow shrBorrowFreshConsField:shrBorrowFresh'
bad=0
rf=0; rp=0; ro=0
printf "%-12s %6s %8s %6s\n" rule fields proved open
for r in Place Op Rv Reorg Stmt; do
  case $r in Place) pre="placeI_";; Op) pre="opI_";; Rv) pre="rv_";; Reorg) pre="reorgI_";; Stmt) pre="stmtI_ stmt_";; esac
  full=$(fields $T/FieldsI.lean ${r}LawsI | wc -l | tr -d ' ')
  opens=$(fields $ALL ${r}LawsIOpen)
  [ "$full" -gt 0 ] || { echo "no record ${r}LawsI in FieldsI.lean"; bad=1; }
  base=""
  for f in $opens; do
    names=""
    cm=$(echo $COMPL | tr ' ' '\n' | grep "^$f:" | cut -d: -f2)
    case $f in
      *) [ -n "$cm" ] && { b=$cm; names=""; } ;;
    esac
    [ -n "$cm" ] || case $f in
      *Immut) b=${f%Immut}; names="placeI_${b}_immut";;
      *Mut) b=${f%Mut}; names="placeI_${b}_mut";;
      *Nds) b=${f%Nds}; names="placeI_${b}_nds";;
      *) b=$f; for p in $pre; do names="$names ${p}$f"; done;;
    esac
    bb=$b
    fields $T/FieldsI.lean ${r}LawsI | grep -qx "$bb" || { echo "OPEN FIELD NOT IN ${r}LawsI: $f"; bad=1; }
    for n in $names; do
      if grep -lE "^(private )?theorem $n( |$)" $T/Rule*I.lean >/dev/null 2>&1; then
        echo "PROVED BUT OPEN: ${r}LawsIOpen.$f is filled by $n ($(grep -lE "^theorem $n( |$)" $T/Rule*I.lean))"; bad=1
      fi
    done
    base="$base $bb"
  done
  nopen=$(echo $base | tr ' ' '\n' | grep -v '^$' | sort -u | wc -l | tr -d ' ')
  printf "%-12s %6s %8s %6s   open: %s\n" "$r" "$full" "$((full - nopen))" "$nopen" "$(echo $opens)"
  rf=$((rf + full)); rp=$((rp + full - nopen)); ro=$((ro + nopen))
done
# The type level (Spec/): the full records of Spec/Sound.lean and Spec/SoundMove.lean, the open records of
# Spec/SoundSub.lean (empty), SoundForgAdt.lean (asked by bc_sound_open). An open field is matched to
# the longest full field its name starts with; its side condition is read off its statement.
S=BorrowCheck/BL/Spec
sfields() { # sfields <file> <structure>: fields of `structure <structure> ... : Prop where`
  awk -v s="structure $2 " 'index($0, s)==1 && /Prop where$/ {on=1; next} on && /^  [^ ]+ :/ {print $1; next} on && !/^    / && !/^  [^ ]+ :/ {on=0}' "$1"
}
cond() { # cond <file> <structure> <field>: the side condition of an open field
  awk -v s="structure $2 " -v f="  $3 :" 'index($0, s)==1 && /Prop where$/ {on=1; next} on && index($0, f)==1 {print; exit} on && !/^    / && !/^  [^ ]+ :/ {on=0}' "$1" |
  { read -r l
    case "$l" in
      *"¬ D."*) echo "$l" | grep -oE '¬ D\.[A-Za-z]+' | head -1 | sed 's/¬ D\./¬ /';;
      *"m = .shared"*) echo "shared mode";;
      *) echo "-";; esac; }
}
tf=$((0)); tp=$((0)); to=$((0))
echo
printf "%-12s %6s %8s %6s\n" type fields proved open
for r in Subtype:SubtypeLaws:SoundSub.lean:SubtypeLawsOpen Forgettable:ForgettableLaws:SoundForgAdt.lean:ForgettableLawsOpen \
    Endable:EndableLaws:: EndLft:EndLftLaws:: Moveable:MoveableLaws:: Copy:CopyLaws::; do
  IFS=: read -r name full ofile orec <<< "$r"
  ffile=$S/Sound.lean; case $full in MoveableLaws|CopyLaws) ffile=$S/SoundMove.lean;; esac
  fl=$(sfields $ffile $full)
  n=$(echo "$fl" | grep -c .)
  [ "$n" -gt 0 ] || { echo "no record $full in $ffile"; bad=1; }
  base=""; desc=""
  if [ -n "$orec" ]; then
    for f in $(sfields $S/$ofile $orec); do
      b=$(echo "$fl" | awk -v f="$f" 'index(f, $0)==1 && length($0) > length(m) {m=$0} END {print m}')
      [ -n "$b" ] || { echo "OPEN FIELD NOT IN $full: $f"; bad=1; }
      base="$base $b"
      c=$(cond $S/$ofile $orec $f)
      desc="$desc $f[$c]"
    done
  fi
  no=$(echo $base | tr ' ' '\n' | grep -v '^$' | sort -u | wc -l | tr -d ' ')
  printf "%-12s %6s %8s %6s   open:%s\n" "$name" "$n" "$((n - no))" "$no" "$desc"
  tf=$((tf + n)); tp=$((tp + n - no)); to=$((to + no))
done
printf "%-12s %6s %8s %6s\n" "type total" "$tf" "$tp" "$to"
printf "%-12s %6s %8s %6s\n" "rule total" "$rf" "$rp" "$ro"
printf "%-12s %6s %8s %6s\n" "TOTAL" "$((tf + rf))" "$((tp + rp))" "$((to + ro))"
[ $bad -eq 0 ] && echo "BL open records: ok" || { echo "BL open records: FAILED"; exit 1; }
