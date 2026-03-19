TODO: we forgot the type variables in the rules
TODO: define the compatibility rule. This one essentially checks that types are equivalent modulo erasing lifetimes (i.e., we compare the types but ignore lifetimes because those do not have an effect on the size of the compiled type). There is one subtlelty: we 

TODO: external/axiomatized definitions

TODO: add lifetime constraints to type and function declarations

TODO: stack?

TODO: arrays/slices:
- drop: use symbolic values?
- access to field of structure

TODO: closures
TODO: constants
TODO: may_dangle
TODO: function pointers. Do we want to talk about them? Probably not.

TODO: update the statements: we have a CFG, not an AST!