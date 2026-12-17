module

public import BorrowCheck.BL.Typing.AdequacyProgI

@[expose] public noncomputable section

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
set_option linter.unusedVariables false

/-! L7: BC's own judgements are the fragment's (it has BC's premises): every derivation converts, with no side
    condition; the closed theorems stated on BC's judgement `D.BorrowChecks`. -/

namespace BorrowCheck.BC

variable [BorrowCheck.BL.Adts]

theorem EvalOp.toF {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω Ω' : Env} {op : Operand} {τ : Ty}
    (h : EvalOp D Δ Γ Ω op τ Ω') : EvalOpF D Δ Γ Ω op τ Ω' := by
  induction h using EvalOp.rec with
  | move h₁ hp hm hw => exact .move h₁ (hp.toF D) hm hw
  | copy h₁ hp hc => exact .copy h₁ (hp.toF D) hc
  | literal h₁ h₂ => exact .literal h₁ h₂
  | literalValue h₁ h₂ => exact .literalValue h₁ h₂
  | tuple h₁ h₂ hops hτs hΩs h0 hn _ ih => exact .tuple h₁ h₂ hops hτs hΩs h0 hn ih
  | cons h₁ h₂ hT hn hl hwf hm hops hυs hΩs h0 hm' _ hσ hc ih =>
    exact .cons h₁ h₂ hT hn hl hwf hm hops hυs hΩs h0 hm' ih hσ hc

theorem Reorg.toF {D : DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx} {Ω Ω' : Env} (h : Reorg D Δ Γ Ω Γ' Ω') :
    ReorgF D Δ Γ Ω Γ' Ω' := by
  induction h using Reorg.rec with
  | refl => exact .refl
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
  | endLifetimes h₁ h₂ h₃ h₄ => exact .endLifetimes h₁ h₂ h₃ h₄
  | equiv h₁ h₂ => exact .equiv h₁ h₂
  | freshLifetime h => exact .freshLifetime h
  | addConstraint h₁ h₂ => exact .addConstraint h₁ h₂
  | collapseLifetimes h₁ h₂ h₃ h₄ => exact .collapseLifetimes h₁ h₂ h₃ h₄
  | substLifetimes h₁ h₂ h₃ h₄ => exact .substLifetimes h₁ h₂ h₃ h₄
  | subtype h₁ h₂ => exact .subtype h₁ h₂
  | freshSymbolic h₁ h₂ h₃ => exact .freshSymbolic h₁ (h₂.toF D) h₃
  | addIfThenElseTrue h₁ h₂ h₃ h₄ h₅ h₆ => exact .addIfThenElseTrue (h₁.toF D) (h₂.toF D) h₃ h₄ h₅ h₆
  | addIfThenElseFalse h₁ h₂ h₃ h₄ h₅ h₆ => exact .addIfThenElseFalse (h₁.toF D) (h₂.toF D) h₃ h₄ h₅ h₆

theorem EvalRv.toF {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω Ω' : Env} {rv : Rvalue} {τ : Ty}
    (h : EvalRv D Δ Γ Ω rv τ Ω') : EvalRvF D Δ Γ Ω rv τ Ω' := by
  cases h using EvalRv.casesOn with
  | op h₁ h => exact .op h₁ h.toF
  | mutBorrow h₁ hp hc hv hβ hl hw e => exact .mutBorrow h₁ (hp.toF D) hc hv hβ hl hw e
  | resBorrow h₁ hp hα hl hc hcf hvp hvf hw e => exact .resBorrow h₁ (hp.toF D) hα hl hc hcf hvp hvf hw e
  | shrBorrowFresh h₁ hp hβ hl hv hw e => exact .shrBorrowFresh h₁ (hp.toF D) hβ hl hv hw e
  | shrBorrowBorrow h₁ hp hβ hl hτ hv e => exact .shrBorrowBorrow h₁ (hp.toF D) hβ hl (hτ.toF D) hv e
  | shrBorrowLoan h₁ hp hβ hl hτ hv e => exact .shrBorrowLoan h₁ (hp.toF D) hβ hl (hτ.toF D) hv e
  | boolNot h₁ h e => exact .boolNot h₁ h.toF e
  | binOpArith h₁ h h' e => exact .binOpArith h₁ h.toF h'.toF e
  | binOpCmp h₁ h h' e => exact .binOpCmp h₁ h.toF h'.toF e
  | binOpBoolCmp h₁ h h' e => exact .binOpBoolCmp h₁ h.toF h'.toF e
  | intNot h₁ h e => exact .intNot h₁ h.toF e
  | intNeg h₁ h hs e => exact .intNeg h₁ h.toF hs e
  | binOpBit h₁ h h' e => exact .binOpBit h₁ h.toF h'.toF e
  | binOpBoolBit h₁ h h' e => exact .binOpBoolBit h₁ h.toF h'.toF e
  | binOpShift h₁ h h' e => exact .binOpShift h₁ h.toF h'.toF e
  | intCast h₁ h e => exact .intCast h₁ h.toF e
  | boolCast h₁ h e => exact .boolCast h₁ h.toF e
  | new h₁ h e => exact .new h₁ h.toF e
  | fnPtr a b c d e f g h i j k l m n o p => exact .fnPtr a b c d e f g h i j k l m n o p

mutual

theorem EvalStmt.toF {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} {s : Statement} {Out : Set Outcome} :
    EvalStmt D Δ Γ Ω s Out → EvalStmtF D Δ Γ Ω s Out
  | .abort h₁ h₂ => .abort h₁ h₂
  | .nop h₁ h₂ => .nop h₁ h₂
  | .return h₁ h₂ => .return h₁ h₂
  | .break h₁ h₂ => .break h₁ h₂
  | .continue h₁ h₂ => .continue h₁ h₂
  | .assign h₁ hrv hp hf hc hw hO => .assign h₁ hrv.toF (hp.toF D) hf hc hw hO
  | .free h₁ hp hf hc hw hO => .free h₁ (hp.toF D) hf hc hw hO
  | .switch h₁ hp hlt hcov hb hsub hbo hsubo =>
    .switch h₁ (hp.toF D) hlt hcov (fun lit hlit => (hb lit hlit).toF) hsub (fun b e => (hbo b e).toF) hsubo
  | .matchCons h₁ hp hn hbl hb hsub => .matchCons h₁ (hp.toF D) hn hbl hb.toF hsub
  | .matchAdt h₁ hp hT hk hcov hσ hw hb hsub =>
    .matchAdt h₁ (hp.toF D) hT hk hcov hσ hw (fun k hk => (hb k hk).toF) hsub
  | .loop h₁ hle hsub hv hb hout hO => .loop h₁ hle hsub hv hb.toF hout hO
  | .call h₁ hf hα hτl hm hin hσ hαl hlive hwf hlc hmv hcp hfg hΩs h0 hυs hev hsub hout hp hfd hcd hw hO =>
    .call h₁ hf hα hτl hm hin hσ hαl hlive hwf hlc hmv hcp hfg hΩs h0 hυs (fun k hk => (hev k hk).toF) hsub hout
      (hp.toF D) hfd hcd hw hO
  | .callPtr h₁ hΩs hop c d e f g h i j hm hτs hτs' hυs hev hsub hp hfd hcd hw hO =>
    .callPtr h₁ hΩs hop.toF c d e f g h i j hm hτs hτs' hυs (fun k hk => (hev k hk).toF) hsub (hp.toF D) hfd
      hcd hw hO
  | .switchSymbolic h₁ hdom ht hf hp het hbt hef hbf hsub =>
    .switchSymbolic h₁ hdom ht hf (hp.toF D) het hbt.toF hef hbf.toF hsub

theorem EvalBlock.toF {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} {b : Block} {Out : Set Outcome} :
    EvalBlock D Δ Γ Ω b Out → EvalBlockF D Δ Γ Ω b Out
  | .empty h₁ hr hO => .empty h₁ hr.toF hO
  | .seq h₁ hr hs hb hc hO => .seq h₁ hr.toF hs.toF (fun o ho Γ_o Ω_o e => (hb o ho Γ_o Ω_o e).toF) hc hO

end

/-- Every BC derivation is a fragment derivation: no side condition. -/
theorem DeclCtx.BorrowChecks.toF {D : DeclCtx} (h : D.BorrowChecks) : D.FragChecks :=
  let ⟨hD, hf⟩ := h
  ⟨hD, fun f f_d hfd => let ⟨Out, hb, ho⟩ := hf f f_d hfd; ⟨Out, hb.toF, ho⟩⟩

end BorrowCheck.BC

namespace BorrowCheck.BL.AdequacyI

open BorrowCheck.BC BorrowCheck.BL.RulesI

/-- BC IS SOUND ON ITS OWN JUDGEMENT: a program that borrow-checks by BC's rules, started at `f(u32) -> u32`, never
    gets stuck, and if it stops it has returned with a `u32` in its output variable. -/
theorem bc_sound_closed (D : DeclCtx) :
    D.BorrowChecks →
    ∀ {f : String} {v : UInt32} {S_e : PL.State} {b : Block}, PL.ProgramInit D f v S_e b →
    PL.Safe D (PL.Cfg.init b, S_e) ∧
      ∀ res S', PL.Steps D (PL.Cfg.init b, S_e) (⟨.fin (.res res), []⟩, S') →
        res = .return ∧ ∃ v' : UInt32, PL.EvalOp D S' (.move outPlace) (.lit (.int .u32 v'.toBitVec)) :=
  fun hB _ _ _ _ hinit => bc_sound_frag_top D (@DeclCtx.BorrowChecks.toF (Adts.ofDeclsNom D) D hB) hinit

/-- `bc_sound_closed` from a general entry: no lifetime or type parameter, literal inputs. -/
theorem bc_sound_entry_closed (D : DeclCtx) :
    D.BorrowChecks →
    ∀ {f : String} {vs : List BC.Literal.Val} {S_e : PL.State} {b : Block}, ProgramInitG D f vs S_e b →
    PL.Safe D (PL.Cfg.init b, S_e) ∧
      ∀ res S', PL.Steps D (PL.Cfg.init b, S_e) (⟨.fin (.res res), []⟩, S') → res = .return :=
  fun hB _ _ _ _ hinit => bc_sound_frag_entry_top D (@DeclCtx.BorrowChecks.toF (Adts.ofDeclsNom D) D hB) hinit

/-- PL's big-step form on BC's judgement. -/
theorem bc_program_closed (D : DeclCtx) :
    D.BorrowChecks →
    ∀ {f : String} {v : UInt32} {S_e : PL.State} {b : Block}, PL.ProgramInit D f v S_e b →
    ∀ n : Nat, ∃ o_p, PL.EvalProgram D n f v o_p :=
  fun hB _ _ _ _ hinit => bc_program_frag_closed D (@DeclCtx.BorrowChecks.toF (Adts.ofDeclsNom D) D hB) hinit

/-- The old proof's top-level theorem (`Sim/Program.lean`, branch `main`), statement verbatim; `hD` is redundant
    (`D.BorrowChecks` contains `D.WellFormed`). -/
theorem program_eval {D : BC.DeclCtx} {f : String} {f_d : BC.FunDecl}
    {x_input : String} (hD : D.WellFormed)
    (hbchk : D.BorrowChecks)
    (hf : D.HasFunDecl f f_d) (hlft : f_d.lifetimes = []) (hty : f_d.typeVars = [])
    (hin : f_d.inputs = [(x_input, .lit (.int .u32))]) (hout : f_d.output = .lit (.int .u32))
    (v_u32 : UInt32) (n : Nat) :
    ∃ o_p, PL.EvalProgram D n f v_u32 o_p := by
  have _ := hD
  obtain ⟨S_e, hal⟩ := PL.Logic.AllocFrame.exists ⟨∅, []⟩
    ((BC.outVar, PL.Value.bot (.lit (.int .u32))) ::
      (x_input, .lit (.int .u32 v_u32.toBitVec)) ::
      f_d.locals.map (fun p => (p.1, .bot p.2))).reverse
  exact bc_program_closed D hbchk (PL.ProgramInit.init hf hlft hty hin hout rfl rfl hal rfl) n

end BorrowCheck.BL.AdequacyI
