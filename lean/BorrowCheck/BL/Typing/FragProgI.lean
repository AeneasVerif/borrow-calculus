import BorrowCheck.BL.Typing.FragExampleI
import BorrowCheck.BL.Typing.AdequacyFragI
import BorrowCheck.BC.Syntax.Elab
import BorrowCheck.BC.Tactics.WellFormed
import BorrowCheck.BC.Tactics.Driver
import BorrowCheck.BL.Spec.SoundForgAdt

set_option linter.concreteInstances false

/-! Concrete programs inside the fragment, fitting `PL.ProgramInit`: `P1` moves its input out; `P2` writes
    through a mutable borrow, ends it and moves the input out; `P3` reads through a shared borrow; `P4` is the
    overview's program (`p = &mut x; t = move *p; *p = 7; end α`). -/

crate BorrowCheck.BL.FragProg.P1 begin
  fn main(x: u32) -> u32 {
    @out = move x;
    return;
  }
end

crate BorrowCheck.BL.FragProg.P2 begin
  fn main(x: u32) -> u32 {
    let p: &'a mut u32;

    p = &mut x;
    *p = 7u32;
    @out = move x;
    return;
  }
end

crate BorrowCheck.BL.FragProg.P3 begin
  fn main(x: u32) -> u32 {
    let p: &'a u32;

    p = &x;
    @out = copy *p;
    return;
  }
end

crate BorrowCheck.BL.FragProg.P4 begin
  fn main(x: u32) -> u32 {
    let p: &'a mut u32;
    let t: u32;

    p = &mut x;
    t = move *p;
    *p = 7u32;
    @out = move t;
    return;
  }
end

namespace BorrowCheck.BL.FragProg

open BorrowCheck.BC BorrowCheck.BC.Tactics

theorem p1_wf : P1.decls.WellFormed := by bc_wf

theorem p1_main_frag [BorrowCheck.BL.Adts] (hwf : P1.Fn.main.WellFormed P1.decls) : P1.Fn.main.BorrowChecksF P1.decls hwf := by
  refine ⟨_, .seq (cont := fun o _ => match o with | .state _ Γ Ω => {Outcome.state .return Γ Ω}) rfl .refl
    (.assign rfl (.op rfl (.move rfl (.base rfl rfl rfl rfl (.base rfl rfl)) (.lit rfl)
      (.base rfl rfl rfl (.empty rfl)))) (.base rfl rfl rfl rfl (.base rfl rfl)) (.bot rfl)
      (.symm (.bot rfl .refl)) (.base rfl rfl rfl (.empty rfl)) rfl) ?_ ?_ rfl, ?_⟩
  · intro o ho Γ_o Ω_o e
    subst e
    exact evalBlockF_return _ _ _ _
  · intro o ho hne
    simp only [Set.mem_singleton_iff] at ho
    exact absurd ho (hne _ _)
  · intro o ho
    simp only [Set.mem_iUnion, Set.mem_singleton_iff] at ho
    obtain ⟨_, rfl, rfl⟩ := ho
    refine ⟨_, _, rfl, ?_, ⟨_, rfl, .refl⟩, ⟨fun _ h => h, fun _ h => h, fun _ _ h => h⟩, rfl⟩
    intro x τ h
    simp at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨_, rfl⟩

theorem p1_frag [BorrowCheck.BL.Adts] : P1.decls.FragChecks := by
  refine ⟨p1_wf, fun f f_d hf => ?_⟩
  have : f_d = P1.Fn.main := by
    simp [DeclCtx.HasFunDecl, List.find?] at hf
    split at hf <;> simp_all
  subst this
  exact (p1_main_frag _).plain

/-- `PL.ProgramInit` for `P1`, from the allocation of its frame. -/
theorem p1_init {v : UInt32} {S_e : PL.State}
    (h : PL.AllocFrame ⟨∅, []⟩ [(outVar, PL.Value.bot (.lit (.int .u32))), ("x", .lit (.int .u32 v.toBitVec))].reverse S_e) :
    PL.ProgramInit P1.decls "main" v S_e P1.Fn.main.body :=
  .init rfl rfl rfl rfl rfl rfl (by simp) h rfl

theorem p2_wf : P2.decls.WellFormed := by bc_wf

/-- A statement with one successful outcome, then the rest of the block. -/
theorem seqF [BorrowCheck.BL.Adts] {D : DeclCtx} {Δ : TyVarCtx} {Γ Γ' Γ₁ : LftCtx} {Ω Ω' Ω₁ : Env} {s : Statement} {b : Block}
    {Out : Set Outcome} (hr : ReorgF D Δ Γ Ω Γ' Ω') (hs : EvalStmtF D Δ Γ' Ω' s {.state .unit Γ₁ Ω₁})
    (hb : EvalBlockF D Δ Γ₁ Ω₁ b Out) : EvalBlockF D Δ Γ Ω (s :: b) Out :=
  .seq (cont := fun _ _ => Out) rfl hr hs
    (fun o ho Γ_o Ω_o e => by
      simp only [Set.mem_singleton_iff] at ho
      subst ho; cases e; exact hb)
    (fun o ho hne => by simp only [Set.mem_singleton_iff] at ho; exact absurd ho (hne _ _))
    (by ext; simp)

/-- `return` after a reorganisation. -/
theorem retF [BorrowCheck.BL.Adts] {D : DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx} {Ω Ω' : Env} (hr : ReorgF D Δ Γ Ω Γ' Ω') :
    EvalBlockF D Δ Γ Ω [.return] {.state .return Γ' Ω'} :=
  .seq (cont := fun o _ => {o}) rfl hr (.return rfl rfl)
    (fun o ho Γ_o Ω_o e => by subst e; simp at ho) (fun _ _ _ => rfl) (by ext; simp)

theorem p2_main_frag [BorrowCheck.BL.Adts] (hwf : P2.Fn.main.WellFormed P2.decls) : P2.Fn.main.BorrowChecksF P2.decls hwf := by
  refine ⟨?Out, ?blk, ?fin⟩
  case blk =>
    apply seqF
    · exact .freshLifetime (α := ⟨"a"⟩) (LftCtx.fresh_iff.mp (by simp only [LftCtx.fresh]; bc_decide))
    · refine .assign rfl (.mutBorrow (α := ⟨"a"⟩) (β := ⟨"a"⟩) rfl (.base rfl rfl rfl rfl (.base rfl rfl)) .refl ?_ ?_
        .refl (.base rfl rfl rfl (.empty rfl)) rfl) (.base rfl rfl rfl rfl (.base rfl rfl)) (.bot rfl)
        (.symm (.bot rfl .refl)) (.base rfl rfl rfl (.empty rfl)) rfl
      · bc_solve
      · simp only [LftLive]; bc_decide
    apply seqF .refl
    · exact .assign rfl (.op rfl (.literal rfl rfl))
        (.base rfl rfl rfl rfl (.derefMutBorrow rfl rfl rfl (.base rfl rfl) (.inl (by decide))))
        (.lit rfl) .refl (.base rfl rfl rfl (.mutBorrow (α := some ⟨"a"⟩) rfl rfl rfl (.empty rfl))) rfl
    show EvalBlockF _ _ _ (⟨[("p", .mutBorrow (some (.free ⟨"a"⟩)) (.lit (.int .u32)) (.lit (.int .u32))),
      ("x", .mutLoan (some (.free ⟨"a"⟩)) (.lit (.int .u32))), (outVar, .bot (.lit (.int .u32)))]⟩ : Env) _ _
    apply seqF
    · refine ReorgF.trans (Ω₁ := ?Ωe) (ReorgF.endLifetimes (Α := {⟨"a"⟩}) ?nf ?ea ?el rfl)
        (ReorgF.subtype (Ω' := ⟨[("p", .bot (.mutBorrow none (.lit (.int .u32)) (.lit (.int .u32)))),
          ("x", .lit (.int .u32)), (outVar, .bot (.lit (.int .u32)))]⟩) ?sb ?vl)
      case el => rw [killSet_eq_killSetB]; bc_solve
      case nf => simp only [NoOutliveFrozen, killSet_eq_killSetB, LftLive, LftFrozen]; bc_decide
      case ea => rw [killSet_eq_killSetB]; bc_solve
      case sb => exact Env.Subtype.iff_forall₂.mpr (by bc_solve)
      case vl => bc_solve
    · exact .assign rfl (.op rfl (.move rfl (.base rfl rfl rfl rfl (.base rfl rfl)) (.lit rfl)
        (.base rfl rfl rfl (.empty rfl)))) (.base rfl rfl rfl rfl (.base rfl rfl)) (.bot rfl)
        (.symm (.bot rfl .refl)) (.base rfl rfl rfl (.empty rfl)) rfl
    exact retF .refl
  case fin =>
    intro o ho
    simp only [Set.mem_singleton_iff] at ho
    subst ho
    refine ⟨_, _, rfl, ?_, ⟨_, rfl, .refl⟩, ?_, rfl⟩
    · intro x τ h
      simp at h
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ⟨_, rfl⟩
    · bc_solve

theorem p2_frag [BorrowCheck.BL.Adts] : P2.decls.FragChecks := by
  refine ⟨p2_wf, fun f f_d hf => ?_⟩
  have : f_d = P2.Fn.main := by
    simp [DeclCtx.HasFunDecl, List.find?] at hf
    split at hf <;> simp_all
  subst this
  exact (p2_main_frag _).plain

/-- `PL.ProgramInit` for `P2`, from the allocation of its frame. -/
theorem p2_init {v : UInt32} {S_e : PL.State}
    (h : PL.AllocFrame ⟨∅, []⟩ [(outVar, PL.Value.bot (.lit (.int .u32))), ("x", .lit (.int .u32 v.toBitVec)),
      ("p", .bot (.mutBorrow (some (.free ⟨"a"⟩)) (.lit (.int .u32)) (.lit (.int .u32))))].reverse S_e) :
    PL.ProgramInit P2.decls "main" v S_e P2.Fn.main.body :=
  .init rfl rfl rfl rfl rfl rfl (by simp) h rfl

theorem p3_wf : P3.decls.WellFormed := by bc_wf

theorem p3_main_frag [BorrowCheck.BL.Adts] (hwf : P3.Fn.main.WellFormed P3.decls) : P3.Fn.main.BorrowChecksF P3.decls hwf := by
  refine ⟨?Out, ?blk, ?fin⟩
  case blk =>
    apply seqF
    · exact .freshLifetime (α := ⟨"a"⟩) (LftCtx.fresh_iff.mp (by simp only [LftCtx.fresh]; bc_decide))
    · refine .assign rfl (.shrBorrowFresh (α := ⟨"a"⟩) (β := ⟨"a"⟩) rfl (.base rfl rfl rfl rfl (.base rfl rfl)) ?_ .refl
        ?_ (.base rfl rfl rfl (.empty rfl)) rfl) (.base rfl rfl rfl rfl (.base rfl rfl)) (.bot rfl)
        (.symm (.bot rfl .refl)) (.base rfl rfl rfl (.empty rfl)) rfl
      · simp only [LftLive]; bc_decide
      · bc_solve
    apply seqF .refl
    · exact .assign rfl (.op rfl (.copy rfl
        (.base rfl rfl rfl rfl (.derefShrBorrow rfl rfl rfl (.base rfl rfl) (.inl rfl)))
        (.lit rfl rfl))) (.base rfl rfl rfl rfl (.base rfl rfl)) (.bot rfl)
        (.symm (.bot rfl .refl)) (.base rfl rfl rfl (.empty rfl)) rfl
    show EvalBlockF _ _ _ (⟨[("p", .shrBorrow (some (.free ⟨"a"⟩)) (.lit (.int .u32))),
      ("x", .shrLoan (some (.free ⟨"a"⟩)) (.lit (.int .u32))), (outVar, .lit (.int .u32))]⟩ : Env) _ _
    refine retF (ReorgF.trans (Ω₁ := ?Ωe) (ReorgF.endLifetimes (Α := {⟨"a"⟩}) ?nf ?ea ?el rfl)
        (ReorgF.subtype (Ω' := ⟨[("p", .bot (.shrBorrow none (.lit (.int .u32)))),
          ("x", .bot (.lit (.int .u32))), (outVar, .lit (.int .u32))]⟩) ?sb ?vl))
    case el => rw [killSet_eq_killSetB]; bc_solve
    case nf => simp only [NoOutliveFrozen, killSet_eq_killSetB, LftLive, LftFrozen]; bc_decide
    case ea => rw [killSet_eq_killSetB]; bc_solve
    case sb => exact Env.Subtype.iff_forall₂.mpr (by bc_solve)
    case vl => bc_solve
  case fin =>
    intro o ho
    simp only [Set.mem_singleton_iff] at ho
    subst ho
    refine ⟨_, _, rfl, ?_, ⟨_, rfl, .refl⟩, ?_, rfl⟩
    · intro x τ h
      simp at h
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ⟨_, rfl⟩
    · bc_solve

theorem p3_frag [BorrowCheck.BL.Adts] : P3.decls.FragChecks := by
  refine ⟨p3_wf, fun f f_d hf => ?_⟩
  have : f_d = P3.Fn.main := by
    simp [DeclCtx.HasFunDecl, List.find?] at hf
    split at hf <;> simp_all
  subst this
  exact (p3_main_frag _).plain

/-- `PL.ProgramInit` for `P3`, from the allocation of its frame. -/
theorem p3_init {v : UInt32} {S_e : PL.State}
    (h : PL.AllocFrame ⟨∅, []⟩ [(outVar, PL.Value.bot (.lit (.int .u32))), ("x", .lit (.int .u32 v.toBitVec)),
      ("p", .bot (.shrBorrow (some (.free ⟨"a"⟩)) (.lit (.int .u32))))].reverse S_e) :
    PL.ProgramInit P3.decls "main" v S_e P3.Fn.main.body :=
  .init rfl rfl rfl rfl rfl rfl (by simp) h rfl

theorem p4_wf : P4.decls.WellFormed := by bc_wf

theorem p4_main_frag [BorrowCheck.BL.Adts] (hwf : P4.Fn.main.WellFormed P4.decls) : P4.Fn.main.BorrowChecksF P4.decls hwf := by
  refine ⟨?Out, ?blk, ?fin⟩
  case blk =>
    apply seqF
    · exact .freshLifetime (α := ⟨"a"⟩) (LftCtx.fresh_iff.mp (by simp only [LftCtx.fresh]; bc_decide))
    · refine .assign rfl (.mutBorrow (α := ⟨"a"⟩) (β := ⟨"a"⟩) rfl (.base rfl rfl rfl rfl (.base rfl rfl)) .refl ?_ ?_
        .refl (.base rfl rfl rfl (.empty rfl)) rfl) (.base rfl rfl rfl rfl (.base rfl rfl)) (.bot rfl)
        (.symm (.bot rfl .refl)) (.base rfl rfl rfl (.empty rfl)) rfl
      · bc_solve
      · simp only [LftLive]; bc_decide
    apply seqF .refl
    · exact .assign rfl (.op rfl (.move rfl
        (.base rfl rfl rfl rfl (.derefMutBorrow rfl rfl rfl (.base rfl rfl) (.inl (by decide))))
        (.lit rfl) (.base rfl rfl rfl (.mutBorrow (α := some ⟨"a"⟩) rfl rfl rfl (.empty rfl)))))
        (.base rfl rfl rfl rfl (.base rfl rfl)) (.bot rfl) (.symm (.bot rfl .refl)) (.base rfl rfl rfl (.empty rfl)) rfl
    apply seqF .refl
    · exact .assign rfl (.op rfl (.literal rfl rfl))
        (.base rfl rfl rfl rfl (.derefMutBorrow rfl rfl rfl (.base rfl rfl) (.inl (by decide))))
        (.bot rfl) (.symm (.bot rfl .refl)) (.base rfl rfl rfl (.mutBorrow (α := some ⟨"a"⟩) rfl rfl rfl (.empty rfl))) rfl
    apply seqF .refl
    · exact .assign rfl (.op rfl (.move rfl (.base rfl rfl rfl rfl (.base rfl rfl)) (.lit rfl)
        (.base rfl rfl rfl (.empty rfl)))) (.base rfl rfl rfl rfl (.base rfl rfl)) (.bot rfl)
        (.symm (.bot rfl .refl)) (.base rfl rfl rfl (.empty rfl)) rfl
    show EvalBlockF _ _ _ (⟨[("t", .bot (.lit (.int .u32))),
      ("p", .mutBorrow (some (.free ⟨"a"⟩)) (.lit (.int .u32)) (.lit (.int .u32))),
      ("x", .mutLoan (some (.free ⟨"a"⟩)) (.lit (.int .u32))), (outVar, .lit (.int .u32))]⟩ : Env) _ _
    refine retF (ReorgF.trans (Ω₁ := ?Ωe) (ReorgF.endLifetimes (Α := {⟨"a"⟩}) ?nf ?ea ?el rfl)
        (ReorgF.subtype (Ω' := ⟨[("t", .bot (.lit (.int .u32))),
          ("p", .bot (.mutBorrow none (.lit (.int .u32)) (.lit (.int .u32)))),
          ("x", .bot (.lit (.int .u32))), (outVar, .lit (.int .u32))]⟩) ?sb ?vl))
    case el => rw [killSet_eq_killSetB]; bc_solve
    case nf => simp only [NoOutliveFrozen, killSet_eq_killSetB, LftLive, LftFrozen]; bc_decide
    case ea => rw [killSet_eq_killSetB]; bc_solve
    case sb => exact Env.Subtype.iff_forall₂.mpr (by bc_solve)
    case vl => bc_solve
  case fin =>
    intro o ho
    simp only [Set.mem_singleton_iff] at ho
    subst ho
    refine ⟨_, _, rfl, ?_, ⟨_, rfl, .refl⟩, ?_, rfl⟩
    · intro x τ h
      simp at h
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ⟨_, rfl⟩
    · bc_solve

theorem p4_frag [BorrowCheck.BL.Adts] : P4.decls.FragChecks := by
  refine ⟨p4_wf, fun f f_d hf => ?_⟩
  have : f_d = P4.Fn.main := by
    simp [DeclCtx.HasFunDecl, List.find?] at hf
    split at hf <;> simp_all
  subst this
  exact (p4_main_frag _).plain

/-- `PL.ProgramInit` for `P4`, from the allocation of its frame. -/
theorem p4_init {v : UInt32} {S_e : PL.State}
    (h : PL.AllocFrame ⟨∅, []⟩ [(outVar, PL.Value.bot (.lit (.int .u32))), ("x", .lit (.int .u32 v.toBitVec)),
      ("p", .bot (.mutBorrow (some (.free ⟨"a"⟩)) (.lit (.int .u32)) (.lit (.int .u32)))),
      ("t", .bot (.lit (.int .u32)))].reverse S_e) :
    PL.ProgramInit P4.decls "main" v S_e P4.Fn.main.body :=
  .init rfl rfl rfl rfl rfl rfl (by simp) h rfl


/-! ## The end-to-end corollaries -/

/-- `P1` started from its frame is safe and, when it ends, returns a `u32`. -/
theorem p1_safe {v : UInt32} {S_e : PL.State}
    (h : PL.AllocFrame ⟨∅, []⟩ [(outVar, PL.Value.bot (.lit (.int .u32))), ("x", .lit (.int .u32 v.toBitVec))].reverse S_e) :
    PL.Safe P1.decls (PL.Cfg.init P1.Fn.main.body, S_e) ∧
      ∀ r S', PL.Steps P1.decls (PL.Cfg.init P1.Fn.main.body, S_e) (⟨.fin (.res r), []⟩, S') →
        r = .return ∧ ∃ v' : UInt32, PL.EvalOp P1.decls S' (.move outPlace) (.lit (.int .u32 v'.toBitVec)) :=
  AdequacyI.bc_sound_frag_closed P1.decls p1_wf (@p1_frag (Adts.ofDeclsNom P1.decls)) (p1_init h)

/-- `P2` started from its frame is safe and, when it ends, returns a `u32`. -/
theorem p2_safe {v : UInt32} {S_e : PL.State}
    (h : PL.AllocFrame ⟨∅, []⟩ [(outVar, PL.Value.bot (.lit (.int .u32))), ("x", .lit (.int .u32 v.toBitVec)),
      ("p", .bot (.mutBorrow (some (.free ⟨"a"⟩)) (.lit (.int .u32)) (.lit (.int .u32))))].reverse S_e) :
    PL.Safe P2.decls (PL.Cfg.init P2.Fn.main.body, S_e) ∧
      ∀ r S', PL.Steps P2.decls (PL.Cfg.init P2.Fn.main.body, S_e) (⟨.fin (.res r), []⟩, S') →
        r = .return ∧ ∃ v' : UInt32, PL.EvalOp P2.decls S' (.move outPlace) (.lit (.int .u32 v'.toBitVec)) :=
  AdequacyI.bc_sound_frag_closed P2.decls p2_wf (@p2_frag (Adts.ofDeclsNom P2.decls)) (p2_init h)

/-- `P3` started from its frame is safe and, when it ends, returns a `u32`. -/
theorem p3_safe {v : UInt32} {S_e : PL.State}
    (h : PL.AllocFrame ⟨∅, []⟩ [(outVar, PL.Value.bot (.lit (.int .u32))), ("x", .lit (.int .u32 v.toBitVec)),
      ("p", .bot (.shrBorrow (some (.free ⟨"a"⟩)) (.lit (.int .u32))))].reverse S_e) :
    PL.Safe P3.decls (PL.Cfg.init P3.Fn.main.body, S_e) ∧
      ∀ r S', PL.Steps P3.decls (PL.Cfg.init P3.Fn.main.body, S_e) (⟨.fin (.res r), []⟩, S') →
        r = .return ∧ ∃ v' : UInt32, PL.EvalOp P3.decls S' (.move outPlace) (.lit (.int .u32 v'.toBitVec)) :=
  AdequacyI.bc_sound_frag_closed P3.decls p3_wf (@p3_frag (Adts.ofDeclsNom P3.decls)) (p3_init h)

/-- `P4` started from its frame is safe and, when it ends, returns a `u32`. -/
theorem p4_safe {v : UInt32} {S_e : PL.State}
    (h : PL.AllocFrame ⟨∅, []⟩ [(outVar, PL.Value.bot (.lit (.int .u32))), ("x", .lit (.int .u32 v.toBitVec)),
      ("p", .bot (.mutBorrow (some (.free ⟨"a"⟩)) (.lit (.int .u32)) (.lit (.int .u32)))),
      ("t", .bot (.lit (.int .u32)))].reverse S_e) :
    PL.Safe P4.decls (PL.Cfg.init P4.Fn.main.body, S_e) ∧
      ∀ r S', PL.Steps P4.decls (PL.Cfg.init P4.Fn.main.body, S_e) (⟨.fin (.res r), []⟩, S') →
        r = .return ∧ ∃ v' : UInt32, PL.EvalOp P4.decls S' (.move outPlace) (.lit (.int .u32 v'.toBitVec)) :=
  AdequacyI.bc_sound_frag_closed P4.decls p4_wf (@p4_frag (Adts.ofDeclsNom P4.decls)) (p4_init h)

/-- The initial state of `P1` on the input `v`. -/
def p1State (v : UInt32) : PL.State :=
  ⟨((∅ : PL.Heap).update ⟨0⟩ (.value (.bot (.lit (.int .u32))))).update ⟨1⟩ (.value (.lit (.int .u32 v.toBitVec))),
    [.binding "x" ⟨1⟩, .binding outVar ⟨0⟩, .frame]⟩

theorem p1_alloc (v : UInt32) :
    PL.AllocFrame ⟨∅, []⟩ [(outVar, PL.Value.bot (.lit (.int .u32))), ("x", .lit (.int .u32 v.toBitVec))].reverse
      (p1State v) :=
  .cons rfl rfl (.cons rfl rfl (.empty rfl rfl rfl) (by simp [PL.Heap.dom]) rfl rfl rfl)
    (by simp [PL.Heap.dom, PL.Heap.update, Finmap.mem_keys]; exact Finmap.notMem_empty) rfl rfl rfl

/-- `P1` on any input is safe and, when it ends, returns a `u32`: no hypothesis. -/
theorem p1_safe_closed (v : UInt32) :
    PL.Safe P1.decls (PL.Cfg.init P1.Fn.main.body, p1State v) ∧
      ∀ r S', PL.Steps P1.decls (PL.Cfg.init P1.Fn.main.body, p1State v) (⟨.fin (.res r), []⟩, S') →
        r = .return ∧ ∃ v' : UInt32, PL.EvalOp P1.decls S' (.move outPlace) (.lit (.int .u32 v'.toBitVec)) :=
  p1_safe (p1_alloc v)

end BorrowCheck.BL.FragProg

