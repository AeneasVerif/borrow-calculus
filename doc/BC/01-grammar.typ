#import "../helpers.typ": *
= Grammar

*Types:*
$
  tau ::=& &"               "& "types" \
    & tau_"lit" && "literal types (including singletons)" \
    & a, b, ... && "type variables" \
    & #tmutb($alpha^?$, $tau$, $tau$) && "mutable borrow" \
    & #tmutl($alpha^?$, $tau$) && "mutable loan" \
    & #tshrb($alpha^?$, $tau$) && "shared borrow" \
    & #tshrl($alpha^?$, $tau$) && "shared loan" \
    & #tresb($alpha^?$, $tau$, $beta^?$, $tau$) && "reserved borrow" \
    & #tresl($alpha^?$, $tau$, $tau$, $beta^?$, $tau$) && "reserved loan" \
    & #tbox($tau$) && "box" \
    & (#ov($tau$)) && "tuple (or unit)" \
    & #tadt[$Tau$][$#ov($alpha^?$)$][$#ov($tau$)$] && "ADT" \
    & #tcons($Tau$, $n$, $#ov($tau$)$, $#ov($tau$)$) && "ADT constructor application" \
    & #tbot($tau$) && "bottom (invalid) value" \
    & #tfnptr($n$, $cal(C)$, $#ov($tau$)$, $tau$) && "function pointer" \
    & #tsymb($s$, $tau_"lit"$) && "symbolic literal" \
    & #tite($s$, $tau$, $tau$) && "conditional type" \
    & #tvariantsset($Tau$, $#ov($tau$)$, $C_n #ov($tau$), ...$) && "subset of ADT constructors" \
$
where:
$
  tau_"lit" ::= #tbool | tau_"int" | l i t \
  tau_"int" ::= #tu8 | #tu16 | #tu32 | #tu64 | #tu128 | #tusize | #ti8 | #ti16 | #ti32 | #ti64 | #ti128 | #tisize \
  l i t ::= #ktrue | #kfalse | n : tau_"int" quad (n in #bitvec($#pwidth($tau_"int"$)$)) \
  alpha, beta ::= "free lifetimes" | #lbound($d$, $i$) "bound lifetime variables" \
  alpha^?, beta^? ::= alpha | emptyset "optional lifetime variables" \
  cal(C) ::= {#ov($alpha^? <= beta^?$)} "lifetime constraints (for function pointers)" \
  s "symbolic identifier (distinct from program variables, used for drop flags)"
$

$
  & #pwidth($#tu8$) = #pwidth($#ti8$) = 8 \
  & #pwidth($#tu16$) = #pwidth($#ti16$) = 16 \
  & #pwidth($#tu32$) = #pwidth($#ti32$) = 32 \
  & #pwidth($#tu64$) = #pwidth($#ti64$) = 64 \
  & #pwidth($#tu128$) = #pwidth($#ti128$) = 128 \
  & #pwidth($#tusize$) = #pwidth($#tisize$) = w \
  & #psigned($#tu8$) = #psigned($#tu16$) = #psigned($#tu32$) = #psigned($#tu64$)
    = #psigned($#tu128$) = #psigned($#tusize$) = bot \
  & #psigned($#ti8$) = #psigned($#ti16$) = #psigned($#ti32$) = #psigned($#ti64$)
    = #psigned($#ti128$) = #psigned($#tisize$) = top
$
where $w in {32, 64}$ is the word size of the target platform.

#info[
⚠ *Convention:* function pointers can locally bind lifetimes, meaning we need
to handle both free lifetimes and bound lifetimes.
A bound lifetime is a pair #lbound($d$, $i$), where $d$ is a de Bruijn index
identifying the binder group (the #kw("for") group) and $i$ identifies the
lifetime index in this group.
As bound variables can be annoying to manipulate, we adopt the following convention.

We only implicitly use bound variables in the grammar, that is the grammar for
types (and values) above and the syntax for
function pointer creation (where the lifetime arguments $#ov($alpha$)$ can refer to
lifetimes bound by the #kw("for")), where $alpha$ and $beta$ designate _lifetime variables_,
that can be either free or bound.

In all the other places, we use notation $alpha$ (and $beta$, etc.) to
designate a _free_ lifetime, and
bound lifetimes are written explicitly #lbound($d$, $i$) (or $ell^?$, when an optional lifetime may
be bound, see @sec-bound-lifetimes).

In the definitions that we fully formalize in this
document, for the purpose of always manipulating free lifetimes, we systematically open (then eventually
close) binders whenever we need to dive into a function pointer, including in situations
where it would be simpler or more natural to not open binders (this is for instance the case of
the compatibility relation).
]

#info[The same symbolic id $s$ can be used at the same time for literals of
different types (e.g., #tbool and #tu32): we consider that symbolic ids used for
different types belong to different namespaces.]

The first types are the obvious Rust types: literal types, variables, tuples, borrows, box, ADTs,
and function pointers (we described function pointer below).
We write $#pislit($tau$)$ when $tau$ is one of the literal types:
$
  #pislit($#tbool$) &::= top \
  #pislit($tau_"int"$) &::= top \
  #pislit($l i t$) &::= top \
  #pislit($tau$) &::= bot quad "otherwise."
$
The types specific to our system:
- #tmutb($alpha^?$, $tau_"promised"$, $tau_"current"$): mutable borrow. It differs from Rust's borrows in that it takes two types: $ tau_"current"$ is the type of the value currently hold by the mutable borrow while $tau_"promised"$ is the type that must hold upon ending the borrow. The Rust type #stmutb($alpha$, $tau$) is syntactic sugar for #tmutb($alpha$, $tau$, $tau$): the currently held value has the same type as the promised value.
  The lifetime is optional; ending the borrow sets it to $emptyset$.
- #tshrb($alpha^?$, $tau$): shared borrow. Its lifetime is optional; $emptyset$ denotes an ended borrow.
- #tmutl($alpha^?$, $tau$): mutable loan. The place is mutably loaned for the optional lifetime $alpha^?$; ending the loan sets this lifetime to $emptyset$.
- #tshrl($alpha^?$, $tau$): shared loan for the optional lifetime $alpha^?$; ending the loan sets this lifetime to $emptyset$.
- #tresb($alpha^?$, $tau_p$, $beta^?$, $tau_f$): reserved borrow.
  Turns into a #tmutb($beta^?$, $tau_f$, $tau_p$) at activation time,
  when lifetime $alpha^?$ ends.
- #tresl($alpha^?$, $tau_p$, $tau_c$, $beta^?$, $tau_f$): reserved loan.
  Holds the current type $tau_c$ that must be a subtype of the promised type
  $tau_p$ upon activation (when lifetime $alpha^?$ ends), at which point it turns
  into a #tmutl($beta^?$, $tau_f$).
- #tbot($tau$): bottom, invalid value. For instance, a borrow that was ended or a value that was moved. We need bottom values to keep track of their type to prevent illegal transmuations (we musn't allow writing a `u32` to an uninitialized `bool`).
- #tcons($Tau$, $n$, $#ov($tau$)$, $#ov($upsilon$)$): constructor. Note that the types #ov($tau$) are only used for layout information (and in contrast to folded ADTs, constructors do not receive lifetime parameters).
- #tfnptr($n$, $cal(C)$, $#ov($tau$)$, $tau$): function pointer, with input types $#ov($tau$)$ and
  output type $tau$, binding $n$ lifetimes subject to the constraints $cal(C)$
  (@sec-bound-lifetimes).
- #tvariantsset($Tau$, $#ov($tau$)$, $C_n #ov($upsilon$), ...$): set of variants.
  We use this when dropping values: some fields of a variant may have been dropped
  and thus become invalid, forbidding us from folding the ADT: sets of
  variants allow us to precisely keep track of the dropped fields.
  Note that we allow the set to be empty, in
  which case the value is actually not constructible (like enumerations with no variants).
  We represent the set as a partial function $V$ from constructor indices to optional
  lists of fields, and use the alternative notation
  #tvariants($Tau$, $#ov($tau$)$, $#vlookup($V$, $n$)$)
  to refer to this function.

*Static lifetime*: it is straightforward to model the #lstatic lifetime by selecting a lifetime
identifier that we mark as #lfrozen(lstatic) in the lifetime context for the duration of
the program execution, meaning we can never end it. We leave this outside of the formalism.

*Symbolic values*:
We introduce singleton literal types, symbolic annotations and conditional types
purely to reason about drop flags.
The singleton type $l i t$ contains exactly that literal value; $tau_(l i t)$
denotes a scalar type, such as #tbool or #tu32.

We write $#symbof($tau$)$ for the symbolic identifiers occurring in $tau$,
ignoring layout annotations (bottom annotations and the type arguments of
unfolded constructors and sets of variants). For instance:
$
  #symbof($tau_"lit"$) &::= emptyset \
  #symbof($a$) &::= emptyset \
  #symbof($#tsymb($s$, $tau_"lit"$)$) &::= {s} \
  #symbof($#tite($s$, $tau_0$, $tau_1$)$)
    &::= {s} union #symbof($tau_0$) union #symbof($tau_1$).
$
We lift this definition to environments (we define environments later).

Variables and places:
$
  x &&& "variable" \
  p ::=& (x, P) && "place (variable and projections)" \
$

*Place projections:*
$
  P ::=& &"               "& "place projection sequence" \
    & #pempty && "empty" \
    & * :: P && "deref" \
    & .i :: P && "tuple field selection" \
    & #pconsfield($Tau$, $n$, $f$) :: P && "constructor field selection" \
$

Notations like $(*x).i$ are syntactic sugar for $(x, * :: .i :: #pempty)$.

*Operands:*
$
  o p ::=& &"               "& "operand" \
    & #emove($p$) && "move" \
    & #ecopy($p$) && "copy" \
    & l i t && "literal" \
    & (#ov($o p$)) && "tuple (len > 0) or unit (len = 0)" \
    & #ocons($Tau$, $n$, $#ov($tau$)$, $#ov($o p$)$) && "ADT constructor" \
$

*Rvalues:*
$
  r v ::=& &"               "& "assignable r-values" \
    & o p && "operand" \
    & #embrw($p$) | #ebrw($p$) && "mutable, immutable (shared) borrow" \
    & #tpbrw($p$) && "reserved (two-phase) borrow" \
    & !o p | -o p | o p dot.o o p && "operators" \
    & #ecast($o p$, $tau_"int"$) && "cast" \
    & #enew($o p$) && "new" \
    & #efnptr($f$, $n$, $#ov($alpha$)$, $#ov($tau$)$) && "function pointer creation" \
$
where:
$
  dot.o &::= dot.o_"arith" | dot.o_"cmp" | dot.o_"bit" | dot.o_"shift" & quad "binary operators" \
  dot.o_"arith" &::= #badd | #bsub | #bmul | #bdiv | #brem \
  dot.o_"cmp" &::= med #blt | #ble | #bgt | #bge | #beq | #bne \
  dot.o_"bit" &::= med #band | #bor | #bxor \
  dot.o_"shift" &::= med #bshl | #bshr
$

*Statements:*
$
  s ::=& &"               "& "statement" \
    & #eassign($p$, $r v$) && "assignment" \
    & #eabort && "stop the execution of the program" \
    & #efree($p$) && "free a box" \
    & #ecall($p$, $f$, $#ov($alpha$)$, $#ov($tau$)$, $#ov($o p$)$) && "function call" \
    & #ecallptr($p$, $o p$, $#ov($alpha$)$, $#ov($o p$)$) && "function pointer call" \
    & #ereturn && "return" \
    & #ebreak($n$) && "break out of the " n "-th enclosing loop" \
    & #econtinue($n$) && "continue the " n "-th enclosing loop" \
    & #enop && "no-op" \
    & #eswitch($p$, $| #ov($l i t arrow.r #sblock$)$, $(| \_ arrow.r #sblock)^?$)
      && "switch (includes if-then-else)" \
    & #ematch($p$, $| #ov($#dcons($Tau$, $n$) arrow.r #sblock$)$)
      && "match over an ADT" \
    & #eloop($#sblock$) && "loop" \
$

*Blocks:* a block is a list of statements.
$
  #sblock ::=& &"               "& "block" \
    & #bnil && "empty" \
    & #bcons($s$, $#sblock$) && "sequence (cons)" \
$

The #kw("switch") carries an optional default branch.
The literals $l i t_i$ of the arms of a #kw("switch") (resp. the constructor
indices $n_k$ of the arms of a #kw("match")) are pairwise distinct: the arms form
a finite partial map from literals (resp. constructor indices) to blocks.
Statement and block evaluation are defined in @sec-statements.

*Declarations:*
$
  cal(d) ::=& &"      "& "declaration" \
    & #kw("fn") f chevron.l #ov($alpha$), #ov($a$) chevron.r
      (#ov($x$)_(#kw("arg")) : #ov($tau$)) arrow.r tau
      \{ #kw("let") (#ov($x$)_(#kw("local")) : #ov($tau$)); b \}
      thin #kw("where") thin ...
    && "function declaration" \
    & #kw("type") Tau chevron.l #ov($alpha^#kw("variance")$), #ov($a^#kw("variance")$) chevron.r
      = C^?_0 chevron.l #ov($gamma$) chevron.r (#ov($x^? : tau$)) | ...
      | C^?_m chevron.l #ov($gamma$) chevron.r (#ov($x^? : tau$)) thin #kw("where") thin ...
    && "type declaration" \
$

The lifetimes $#ov($gamma$)$ of a constructor are lifetimes existentially quantified in its fields
(we use them for self-referential types).

We defer the complete definition of type and function declarations (type variable
and lifetime constraints, well-formedness conditions, etc.)
to @sec-type-declarations and @sec-function-declarations, respectively.

*Declaration Context:*
$
  cal(D) ::=& (#ov($T_d$), #ov($f_d$)) &"               "& "declaration context" \
$

A declaration context contains a list of type declarations and a list of
function declarations; $#dlookup($cal(D)$, $Tau$)$ (resp. $#dlookup($cal(D)$, $f$)$)
lookups type declaration $Tau$ (resp. function declaration $f$).

The declaration context is threaded explicitly through every judgement that needs
to look declarations up.
