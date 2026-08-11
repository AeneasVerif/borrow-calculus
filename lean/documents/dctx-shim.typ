// AUTO-GENERATED COMPATIBILITY SHIM — TEMPORARY.
//
// The Typst reference now threads the declaration context 𝒟 through every
// judgement that looks declarations up, but the Lean mechanization does not
// carry 𝒟 yet (it arrives with the ADT port). Until then, the document
// generated from Lean emits these judgements without their leading 𝒟, so we
// re-export the affected helpers with 𝒟 supplied.
//
// DELETE THIS FILE (and its import in DocGen/ToTypst.lean) once the Lean
// judgements take the declaration context.

#import "../../doc/helpers.typ"

#let jssubtype(..args) = helpers.jssubtype($cal(D)$, ..args)
#let jforgetbc(..args) = helpers.jforgetbc($cal(D)$, ..args)
#let jforgetv(..args) = helpers.jforgetv($cal(D)$, ..args)
#let jreorg(..args) = helpers.jreorg($cal(D)$, ..args)
#let jcompat(..args) = helpers.jcompat($cal(D)$, ..args)
#let pendable(..args) = helpers.pendable($cal(D)$, ..args)
#let jsubenv(..args) = helpers.jsubenv($cal(D)$, ..args)
#let psubtype_sequence(..args) = helpers.psubtype_sequence($cal(D)$, ..args)
#let psubtyped_val_sequence(..args) = helpers.psubtyped_val_sequence($cal(D)$, ..args)
#let vmoveable(..args) = helpers.vmoveable($cal(D)$, ..args)
#let jsubtype(..args) = helpers.jsubtype($cal(D)$, ..args)
#let jshared_type(..args) = helpers.jshared_type($cal(D)$, ..args)
#let jsubv(..args) = helpers.jsubv($cal(D)$, ..args)
#let jevalop(..args) = helpers.jevalop($cal(D)$, ..args)
#let jevalrv(..args) = helpers.jevalrv($cal(D)$, ..args)
#let jevalstmt(..args) = helpers.jevalstmt($cal(D)$, ..args)
