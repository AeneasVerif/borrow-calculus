TODO:
  LLBC^alpha is LLBC but with type annotations.
  The types we refer to by tau are BC types.

  The grammar is:
v ::=
  true | false | 0u32 | 1u32 | ... | 0u64 | 1u64 | ... | 0usize | 1usize | ... -- literal values
  x, y, ... -- symbolic values
  (v, v, ...) -- tuple values (use the arrow notation like with BC)
  ML l alpha tau -- mutable loan (l is a unique loan identifier - you should use ell)
  MB l alpha (tau_promised|v_current) -- mutable borrow (l is a unique loan identifier)
  RB l -- reserved borrow (l is a unique loan identifier)
  SL l alpha v -- shared loan (l is a unique loan identifier)
  SB l alpha (v_promised|v_current) -- shared borrow (l is a unique loan identifier)
  Box v -- box
  Cons (v, v, ...) -- ADT constructor (use the arrow notation like with BC)
  bottom(tau) -- bottom
]

TODO: define read and write judgements
TODO: define evaluation of operands and rvalues in LLBC^alpha (it's very similar to what LLBC and BC do)
TODO: evaluation of assignment