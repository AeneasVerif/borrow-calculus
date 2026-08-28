#import "../helpers.typ": *
== Statement Evaluation <sec-statements>

TODO:
- nil
- sequence
- assignment
- if then else
- match
- drop
- TODO: add switch integer
- function call (TODO: add regions and types to grammar)
- return
- panic
- loop
- break
- continue

$
  s ::=& &"               "& "statement" \
    & emptyset && "empty statement (nil)" \
    & #eseq($s$, $s$) && "sequence (cons)" \
    & #eassign($p$, $r v$) && "assignment" \
    & #eite($o p$, $s$, $s$) && "conditional" \
    & #ematch($p$, $#ov($C arrow.r s$)$) && "data type case analysis" \
    & #eswitch($p$, $#ov($n arrow.r s$)$) && "integer switch" \
    & #edrop($p$) && "drop" \
    & #ereturn && "function exit" \
    & #epanic && "unrecoverable error" \
    & #eloop($s$) && "loop" \
    & #ebreak($i$) | #econtinue($i$) && "break, continue to an outer loop" \
    & p := f chevron.l #ov($rho$), #ov($tau$) chevron.r (#ov($o p$)) && "function call" \
$

== Borrow-checking a function

TODO:

