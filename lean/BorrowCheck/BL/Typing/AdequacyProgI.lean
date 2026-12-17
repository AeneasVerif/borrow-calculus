module

public import BorrowCheck.BL.Typing.AdequacyEntryI
public import BorrowCheck.PL.Proofs.Bridge

@[expose] public noncomputable section

/-! L7: the two closed theorems without the redundant `D.WellFormed` (it is inside `D.FragChecks`), and PL's own
    big-step program form `EvalProgram` by the bridge `evalProgram_of_safe`. -/

namespace BorrowCheck.BL.AdequacyI

open BorrowCheck.BC FromBC BorrowCheck.BL.RulesI

theorem bc_sound_frag_top (D : DeclCtx) :
    letI : Adts := Adts.ofDeclsNom D
    haveI : AdtsDecls D := AdtsDecls.ofDeclsNom D
    D.FragChecks →
    ∀ {f : String} {v : UInt32} {S_e : PL.State} {b : Block}, PL.ProgramInit D f v S_e b →
    PL.Safe D (PL.Cfg.init b, S_e) ∧
      ∀ res S', PL.Steps D (PL.Cfg.init b, S_e) (⟨.fin (.res res), []⟩, S') →
        res = .return ∧ ∃ v' : UInt32, PL.EvalOp D S' (.move outPlace) (.lit (.int .u32 v'.toBitVec)) :=
  fun hF => bc_sound_frag_closed D hF.1 hF

theorem bc_sound_frag_entry_top (D : DeclCtx) :
    letI : Adts := Adts.ofDeclsNom D
    haveI : AdtsDecls D := AdtsDecls.ofDeclsNom D
    D.FragChecks →
    ∀ {f : String} {vs : List BC.Literal.Val} {S_e : PL.State} {b : Block}, ProgramInitG D f vs S_e b →
    PL.Safe D (PL.Cfg.init b, S_e) ∧
      ∀ res S', PL.Steps D (PL.Cfg.init b, S_e) (⟨.fin (.res res), []⟩, S') → res = .return :=
  fun hF => bc_sound_frag_entry_closed D hF.1 hF

/-- PL's big-step form: a fragment-checked program started at `f(u32) -> u32` has, at every fuel, a program
    outcome. -/
theorem bc_program_frag_closed (D : DeclCtx) :
    letI : Adts := Adts.ofDeclsNom D
    haveI : AdtsDecls D := AdtsDecls.ofDeclsNom D
    D.FragChecks →
    ∀ {f : String} {v : UInt32} {S_e : PL.State} {b : Block}, PL.ProgramInit D f v S_e b →
    ∀ n : Nat, ∃ o_p, PL.EvalProgram D n f v o_p :=
  fun hF _ _ _ _ hinit n =>
    let h := bc_sound_frag_top D hF hinit
    PL.evalProgram_of_safe hinit h.1 h.2 n

end BorrowCheck.BL.AdequacyI
