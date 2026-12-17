import BorrowCheck.BL.Typing.FragProgI

set_option linter.concreteInstances false

/-! More concrete programs through `bc_sound_frag_closed`, one per rule family of the fragment. -/

crate BorrowCheck.BL.FragProg.P7 begin
  fn main(x: u32) -> u32 {
    let a: &'a u32;
    let b: &'a u32;

    a = &x;
    b = &*a;
    @out = copy *b;
    return;
  }
end

crate BorrowCheck.BL.FragProg.P6 begin
  fn main(x: u32) -> u32 {
    let a: &'a u32;
    let b: &'a u32;

    a = &x;
    b = &x;
    @out = copy x;
    return;
  }
end

crate BorrowCheck.BL.FragProg.P5 begin
  fn main(x: u32) -> u32 {
    let p: &'a mut u32;
    let n: u32;

    p = &two_phase x;
    n = copy x;
    *p = move n;
    @out = move x;
    return;
  }
end

crate BorrowCheck.BL.FragProg.P8 begin
  fn id(y: u32) -> u32 {
    @out = move y;
    return;
  }

  fn main(x: u32) -> u32 {
    @out = id(move x);
    return;
  }
end

crate BorrowCheck.BL.FragProg.P9 begin
  enum E {
    A(u32),
    B(u32),
  }

  fn main(x: u32) -> u32 {
    let e: E;

    e = E::A(move x);
    match e {
      E::A => {
        @out = move (e as E::A).0;
        return;
      }
      E::B => {
        @out = move (e as E::B).0;
        return;
      }
    }
  }
end

crate BorrowCheck.BL.FragProg.P10 begin
  enum E {
    A(u32),
    B(u32),
  }

  fn main(x: u32) -> u32 {
    let e: E;
    let r: &'a E;

    e = E::A(move x);
    r = &e;
    match *r {
      E::A => {
        @out = copy (*r as E::A).0;
        return;
      }
      E::B => {
        @out = copy (*r as E::B).0;
        return;
      }
    }
  }
end

crate BorrowCheck.BL.FragProg.P11 begin
  fn first<'a>(r: &'a u32) -> u32 {
    @out = copy *r;
    return;
  }

  fn main(x: u32) -> u32 {
    let p: &'b u32;

    p = &x;
    @out = first::<'b>(move p);
    return;
  }
end

crate BorrowCheck.BL.FragProg.P12 begin
  enum E {
    A(u32),
    B(u32),
  }

  fn main(x: u32) -> u32 {
    let e: E;
    let r: &'a E;
    let s: &'a u32;

    e = E::A(move x);
    r = &e;
    match *r {
      E::A => {
        s = &(*r as E::A).0;
        @out = copy *s;
        return;
      }
      E::B => {
        s = &(*r as E::B).0;
        @out = copy *s;
        return;
      }
    }
  }
end

crate BorrowCheck.BL.FragProg.P13 begin
  fn main(x: u32) -> u32 {
    let b: Box<u32>;
    let r: &'a Box<u32>;
    let s: &'a u32;

    b = Box::new(move x);
    r = &b;
    s = &* *r;
    @out = copy *s;
    free b;
    return;
  }
end

namespace BorrowCheck.BL.FragProg

open BorrowCheck.BC BorrowCheck.BC.Tactics

theorem p5_wf : P5.decls.WellFormed := by bc_wf

theorem p5_main_frag [BorrowCheck.BL.Adts] (hwf : P5.Fn.main.WellFormed P5.decls) : P5.Fn.main.BorrowChecksF P5.decls hwf := by
  refine ⟨?Out, ?blk, ?fin⟩
  case blk =>
    apply seqF
    · refine .trans (.freshLifetime (α := ⟨"a"⟩) (LftCtx.fresh_iff.mp (by simp only [LftCtx.fresh]; bc_decide)))
        (.trans (.freshLifetime (α := ⟨"b"⟩) (LftCtx.fresh_iff.mp (by simp only [LftCtx.fresh]; bc_decide)))
          (.addConstraint (α := ⟨"a"⟩) (β := ⟨"b"⟩) ?_ ?_))
      · simp only [LftLive]; bc_decide
      · simp only [LftLive]; bc_decide
    · refine .assign rfl (.resBorrow (α := ⟨"a"⟩) (β := ⟨"b"⟩) (τ_p := .lit (.int .u32)) (τ_f := .lit (.int .u32)) rfl
        (.base rfl rfl rfl rfl (.base rfl rfl)) ?_ (.assum ?_) .refl .refl ?_ ?_ (.base rfl rfl rfl (.empty rfl)) rfl) (.base rfl rfl rfl rfl (.base rfl rfl)) (.bot rfl)
        (.resBorrow (α := some ⟨"a"⟩) (β := some ⟨"b"⟩) rfl (.symm (.bot rfl (.mutBorrow (α := some ⟨"a"⟩) (β := some ⟨"b"⟩) rfl rfl .refl .refl)))) (.base rfl rfl rfl (.empty rfl)) rfl
      · simp only [LftLive]; bc_decide
      · simp [LftCtx.addConstraint]
      · bc_solve
      · bc_solve
    apply seqF .refl
    · refine .assign rfl (.op rfl (.copy rfl
        (.base rfl rfl rfl rfl (.enterResLoan (α := some ⟨"a"⟩) (β := some ⟨"b"⟩) rfl rfl ?_ (.inl (by decide)) (.base rfl rfl)))
        (.lit rfl rfl))) (.base rfl rfl rfl rfl (.base rfl rfl)) (.bot rfl)
        (.symm (.bot rfl .refl)) (.base rfl rfl rfl (.empty rfl)) rfl
      · simp only [LftLiveOpt]; bc_decide
    show EvalBlockF _ _ _ (⟨[("n", .lit (.int .u32)),
      ("p", .resBorrow (some (.free ⟨"a"⟩)) (.lit (.int .u32)) (some (.free ⟨"b"⟩)) (.lit (.int .u32))),
      ("x", .resLoan (some (.free ⟨"a"⟩)) (.lit (.int .u32)) (.lit (.int .u32)) (some (.free ⟨"b"⟩)) (.lit (.int .u32))),
      (outVar, .bot (.lit (.int .u32)))]⟩ : Env) _ _
    apply seqF
    · refine ReorgF.trans (Ω₁ := ⟨[("n", .lit (.int .u32)),
          ("p", .resBorrow none (.lit (.int .u32)) (some (.free ⟨"b"⟩)) (.lit (.int .u32))),
          ("x", .resLoan none (.lit (.int .u32)) (.lit (.int .u32)) (some (.free ⟨"b"⟩)) (.lit (.int .u32))),
          (outVar, .bot (.lit (.int .u32)))]⟩) (ReorgF.endLifetimes (Α := {⟨"a"⟩}) ?nf ?ea ?el rfl)
        (ReorgF.subtype (Ω' := ⟨[("n", .lit (.int .u32)),
          ("p", .mutBorrow (some (.free ⟨"b"⟩)) (.lit (.int .u32)) (.lit (.int .u32))),
          ("x", .mutLoan (some (.free ⟨"b"⟩)) (.lit (.int .u32))), (outVar, .bot (.lit (.int .u32)))]⟩) ?sb ?vl)
      case el =>
        rw [killSet_eq_killSetB]
        refine .cons ⟨rfl, .lit rfl rfl⟩ (.cons ⟨rfl, .resBorrow (α := some ⟨"a"⟩) (β := some ⟨"b"⟩) (α' := none) (β' := some ⟨"b"⟩) rfl rfl ?_ ?_ (.lit rfl rfl) (.lit rfl rfl)⟩
          (.cons ⟨rfl, .resLoan (α := some ⟨"a"⟩) (β := some ⟨"b"⟩) (α' := none) (β' := some ⟨"b"⟩) rfl rfl ?_ ?_ (.lit rfl rfl) (.lit rfl rfl) (.lit rfl rfl)⟩
            (.cons ⟨rfl, .bot rfl rfl .refl⟩ .nil)))
        all_goals (rw [endLft_eq_endLftB]; bc_decide)
      case nf => simp only [NoOutliveFrozen, killSet_eq_killSetB, LftLive, LftFrozen]; bc_decide
      case ea => rw [killSet_eq_killSetB]; bc_solve
      case sb =>
        refine Env.Subtype.iff_forall₂.mpr ?_
        rw [killSet_eq_killSetB]
        bc_solve
      case vl => bc_solve
    · exact .assign rfl (.op rfl (.move rfl (.base rfl rfl rfl rfl (.base rfl rfl)) (.lit rfl)
        (.base rfl rfl rfl (.empty rfl))))
        (.base rfl rfl rfl rfl (.derefMutBorrow rfl rfl rfl (.base rfl rfl) (.inl (by decide))))
        (.lit rfl) .refl (.base rfl rfl rfl (.mutBorrow (α := some ⟨"b"⟩) rfl rfl rfl (.empty rfl))) rfl
    apply seqF
    · refine ReorgF.trans (Ω₁ := ?Ωe) (ReorgF.endLifetimes (Α := {⟨"b"⟩}) ?nf ?ea ?el rfl)
        (ReorgF.subtype (Ω' := ⟨[("n", .bot (.lit (.int .u32))),
          ("p", .bot (.mutBorrow none (.lit (.int .u32)) (.lit (.int .u32)))),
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
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ⟨_, rfl⟩
    · bc_solve


theorem p5_frag [BorrowCheck.BL.Adts] : P5.decls.FragChecks := by
  refine ⟨p5_wf, fun f f_d hf => ?_⟩
  have : f_d = P5.Fn.main := by
    simp [DeclCtx.HasFunDecl, List.find?] at hf
    split at hf <;> simp_all
  subst this
  exact (p5_main_frag _).plain

theorem p5_init {v : UInt32} {S_e : PL.State}
    (h : PL.AllocFrame ⟨∅, []⟩ [(outVar, PL.Value.bot (.lit (.int .u32))), ("x", .lit (.int .u32 v.toBitVec)),
      ("p", .bot (.mutBorrow (some (.free ⟨"a"⟩)) (.lit (.int .u32)) (.lit (.int .u32)))),
      ("n", .bot (.lit (.int .u32)))].reverse S_e) :
    PL.ProgramInit P5.decls "main" v S_e P5.Fn.main.body :=
  .init rfl rfl rfl rfl rfl rfl (by simp) h rfl

/-- `P5` (a two-phase borrow, the place read during the reservation, then written through the activated borrow)
    started from its frame is safe and, when it ends, returns a `u32`. -/
theorem p5_safe {v : UInt32} {S_e : PL.State}
    (h : PL.AllocFrame ⟨∅, []⟩ [(outVar, PL.Value.bot (.lit (.int .u32))), ("x", .lit (.int .u32 v.toBitVec)),
      ("p", .bot (.mutBorrow (some (.free ⟨"a"⟩)) (.lit (.int .u32)) (.lit (.int .u32)))),
      ("n", .bot (.lit (.int .u32)))].reverse S_e) :
    PL.Safe P5.decls (PL.Cfg.init P5.Fn.main.body, S_e) ∧
      ∀ r S', PL.Steps P5.decls (PL.Cfg.init P5.Fn.main.body, S_e) (⟨.fin (.res r), []⟩, S') →
        r = .return ∧ ∃ v' : UInt32, PL.EvalOp P5.decls S' (.move outPlace) (.lit (.int .u32 v'.toBitVec)) :=
  AdequacyI.bc_sound_frag_closed P5.decls p5_wf (@p5_frag (Adts.ofDeclsNom P5.decls)) (p5_init h)

theorem p6_wf : P6.decls.WellFormed := by bc_wf

theorem p6_main_frag [BorrowCheck.BL.Adts] (hwf : P6.Fn.main.WellFormed P6.decls) : P6.Fn.main.BorrowChecksF P6.decls hwf := by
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
    · refine .assign rfl (.shrBorrowLoan (α := ⟨"a"⟩) (β := ⟨"a"⟩) (P := []) rfl
        (.base rfl rfl rfl rfl (.base rfl rfl)) ?_ .refl (.base rfl rfl) ?_ rfl)
        (.base rfl rfl rfl rfl (.base rfl rfl)) (.bot rfl)
        (.symm (.bot rfl .refl)) (.base rfl rfl rfl (.empty rfl)) rfl
      · simp only [LftLive]; bc_decide
      · bc_solve
    apply seqF .refl
    · refine .assign rfl (.op rfl (.copy rfl (.base rfl rfl rfl rfl (.base rfl rfl))
        (.shrLoan (α := some ⟨"a"⟩) rfl (.lit rfl rfl))
        )) (.base rfl rfl rfl rfl (.base rfl rfl)) (.bot rfl)
        (.symm (.bot rfl .refl)) (.base rfl rfl rfl (.empty rfl)) rfl
    show EvalBlockF _ _ _ (⟨[("b", .shrBorrow (some (.free ⟨"a"⟩)) (.lit (.int .u32))),
      ("a", .shrBorrow (some (.free ⟨"a"⟩)) (.lit (.int .u32))),
      ("x", .shrLoan (some (.free ⟨"a"⟩)) (.lit (.int .u32))), (outVar, .lit (.int .u32))]⟩ : Env) _ _
    refine retF (ReorgF.trans (Ω₁ := ?Ωe) (ReorgF.endLifetimes (Α := {⟨"a"⟩}) ?nf ?ea ?el rfl)
        (ReorgF.subtype (Ω' := ⟨[("b", .bot (.shrBorrow none (.lit (.int .u32)))),
          ("a", .bot (.shrBorrow none (.lit (.int .u32)))),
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

theorem p6_frag [BorrowCheck.BL.Adts] : P6.decls.FragChecks := by
  refine ⟨p6_wf, fun f f_d hf => ?_⟩
  have : f_d = P6.Fn.main := by
    simp [DeclCtx.HasFunDecl, List.find?] at hf
    split at hf <;> simp_all
  subst this
  exact (p6_main_frag _).plain

theorem p6_init {v : UInt32} {S_e : PL.State}
    (h : PL.AllocFrame ⟨∅, []⟩ [(outVar, PL.Value.bot (.lit (.int .u32))), ("x", .lit (.int .u32 v.toBitVec)),
      ("a", .bot (.shrBorrow (some (.free ⟨"a"⟩)) (.lit (.int .u32)))),
      ("b", .bot (.shrBorrow (some (.free ⟨"a"⟩)) (.lit (.int .u32))))].reverse S_e) :
    PL.ProgramInit P6.decls "main" v S_e P6.Fn.main.body :=
  .init rfl rfl rfl rfl rfl rfl (by simp) h rfl

/-- `P6` (shared-borrowing a lent place, reading it while lent) started from its frame is safe and returns a `u32`. -/
theorem p6_safe {v : UInt32} {S_e : PL.State}
    (h : PL.AllocFrame ⟨∅, []⟩ [(outVar, PL.Value.bot (.lit (.int .u32))), ("x", .lit (.int .u32 v.toBitVec)),
      ("a", .bot (.shrBorrow (some (.free ⟨"a"⟩)) (.lit (.int .u32)))),
      ("b", .bot (.shrBorrow (some (.free ⟨"a"⟩)) (.lit (.int .u32))))].reverse S_e) :
    PL.Safe P6.decls (PL.Cfg.init P6.Fn.main.body, S_e) ∧
      ∀ r S', PL.Steps P6.decls (PL.Cfg.init P6.Fn.main.body, S_e) (⟨.fin (.res r), []⟩, S') →
        r = .return ∧ ∃ v' : UInt32, PL.EvalOp P6.decls S' (.move outPlace) (.lit (.int .u32 v'.toBitVec)) :=
  AdequacyI.bc_sound_frag_closed P6.decls p6_wf (@p6_frag (Adts.ofDeclsNom P6.decls)) (p6_init h)

theorem p7_wf : P7.decls.WellFormed := by bc_wf

theorem p7_main_frag [BorrowCheck.BL.Adts] (hwf : P7.Fn.main.WellFormed P7.decls) : P7.Fn.main.BorrowChecksF P7.decls hwf := by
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
    · refine .assign rfl (.shrBorrowBorrow (α := ⟨"a"⟩) (β := ⟨"a"⟩) (P := []) rfl
        (.base rfl rfl rfl rfl (.base rfl rfl)) ?_ .refl (.base rfl rfl) ?_ rfl)
        (.base rfl rfl rfl rfl (.base rfl rfl)) (.bot rfl)
        (.symm (.bot rfl .refl)) (.base rfl rfl rfl (.empty rfl)) rfl
      · simp only [LftLive]; bc_decide
      · bc_solve
    apply seqF .refl
    · exact .assign rfl (.op rfl (.copy rfl
        (.base rfl rfl rfl rfl (.derefShrBorrow rfl rfl rfl (.base rfl rfl) (.inl rfl)))
        (.lit rfl rfl))) (.base rfl rfl rfl rfl (.base rfl rfl)) (.bot rfl)
        (.symm (.bot rfl .refl)) (.base rfl rfl rfl (.empty rfl)) rfl
    show EvalBlockF _ _ _ (⟨[("b", .shrBorrow (some (.free ⟨"a"⟩)) (.lit (.int .u32))),
      ("a", .shrBorrow (some (.free ⟨"a"⟩)) (.lit (.int .u32))),
      ("x", .shrLoan (some (.free ⟨"a"⟩)) (.lit (.int .u32))), (outVar, .lit (.int .u32))]⟩ : Env) _ _
    refine retF (ReorgF.trans (Ω₁ := ?Ωe) (ReorgF.endLifetimes (Α := {⟨"a"⟩}) ?nf ?ea ?el rfl)
        (ReorgF.subtype (Ω' := ⟨[("b", .bot (.shrBorrow none (.lit (.int .u32)))),
          ("a", .bot (.shrBorrow none (.lit (.int .u32)))),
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

theorem p7_frag [BorrowCheck.BL.Adts] : P7.decls.FragChecks := by
  refine ⟨p7_wf, fun f f_d hf => ?_⟩
  have : f_d = P7.Fn.main := by
    simp [DeclCtx.HasFunDecl, List.find?] at hf
    split at hf <;> simp_all
  subst this
  exact (p7_main_frag _).plain

theorem p7_init {v : UInt32} {S_e : PL.State}
    (h : PL.AllocFrame ⟨∅, []⟩ [(outVar, PL.Value.bot (.lit (.int .u32))), ("x", .lit (.int .u32 v.toBitVec)),
      ("a", .bot (.shrBorrow (some (.free ⟨"a"⟩)) (.lit (.int .u32)))),
      ("b", .bot (.shrBorrow (some (.free ⟨"a"⟩)) (.lit (.int .u32))))].reverse S_e) :
    PL.ProgramInit P7.decls "main" v S_e P7.Fn.main.body :=
  .init rfl rfl rfl rfl rfl rfl (by simp) h rfl

/-- `P7` (a re-borrow through `&`) started from its frame is safe and, when it ends, returns a `u32`. -/
theorem p7_safe {v : UInt32} {S_e : PL.State}
    (h : PL.AllocFrame ⟨∅, []⟩ [(outVar, PL.Value.bot (.lit (.int .u32))), ("x", .lit (.int .u32 v.toBitVec)),
      ("a", .bot (.shrBorrow (some (.free ⟨"a"⟩)) (.lit (.int .u32)))),
      ("b", .bot (.shrBorrow (some (.free ⟨"a"⟩)) (.lit (.int .u32))))].reverse S_e) :
    PL.Safe P7.decls (PL.Cfg.init P7.Fn.main.body, S_e) ∧
      ∀ r S', PL.Steps P7.decls (PL.Cfg.init P7.Fn.main.body, S_e) (⟨.fin (.res r), []⟩, S') →
        r = .return ∧ ∃ v' : UInt32, PL.EvalOp P7.decls S' (.move outPlace) (.lit (.int .u32 v'.toBitVec)) :=
  AdequacyI.bc_sound_frag_closed P7.decls p7_wf (@p7_frag (Adts.ofDeclsNom P7.decls)) (p7_init h)

theorem p8_wf : P8.decls.WellFormed := by bc_wf

theorem p8_id_frag [BorrowCheck.BL.Adts] (hwf : P8.Fn.id.WellFormed P8.decls) : P8.Fn.id.BorrowChecksF P8.decls hwf := by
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

theorem p8_main_frag [BorrowCheck.BL.Adts] (hwf : P8.Fn.main.WellFormed P8.decls) :
    P8.Fn.main.BorrowChecksF P8.decls hwf := by
  refine ⟨?Out, ?blk, ?fin⟩
  case blk =>
    apply seqF .refl
    · refine .call (f_d := P8.Fn.id) (Ωs := [_, ⟨[("x", .bot (.lit (.int .u32))), (outVar, .bot (.lit (.int .u32)))]⟩]) (υs := [.lit (.int .u32)]) rfl ?hf rfl rfl rfl rfl rfl
        (fun i hi => by simp at hi) (fun j hj => by simp at hj) (fun j hj => by simp at hj) ?hc
        (fun j hj => by simp at hj) (fun j hj => by simp at hj) (fun j hj => by simp at hj) rfl rfl rfl
        (fun k hk => ?op) (fun k hk => ?sub) rfl (.base rfl rfl rfl rfl (.base rfl rfl)) (.bot rfl)
        (.symm (.bot rfl (by simp [P8.Fn.id, Ty.subst]; exact .refl))) (.base rfl rfl rfl (.empty rfl)) rfl
      case hf => rfl
      case hc => intro c hc; simp [P8.Fn.id] at hc
      case op =>
        obtain rfl : k = 0 := by simpa using hk
        exact .move rfl (.base rfl rfl rfl rfl (.base rfl rfl)) (.lit rfl) (.base rfl rfl rfl (.empty rfl))
      case sub =>
        obtain rfl : k = 0 := by simpa using hk
        bc_solve
    exact retF .refl
  case fin =>
    intro o ho
    simp only [Set.mem_singleton_iff] at ho
    subst ho
    refine ⟨_, _, rfl, ?_, ⟨_, rfl, by simp [P8.Fn.id, P8.Fn.main, Ty.subst]; exact .refl⟩, ?_, rfl⟩
    · intro x τ h
      simp at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨_, rfl⟩
    · bc_solve

theorem p8_frag [BorrowCheck.BL.Adts] : P8.decls.FragChecks := by
  refine ⟨p8_wf, fun f f_d hf => ?_⟩
  have : f_d = P8.Fn.id ∨ f_d = P8.Fn.main := by
    simp [DeclCtx.HasFunDecl, List.find?] at hf
    split at hf <;> simp_all
    split at hf <;> simp_all
  rcases this with rfl | rfl
  · exact (p8_id_frag _).plain
  · exact (p8_main_frag _).plain

theorem p8_init {v : UInt32} {S_e : PL.State}
    (h : PL.AllocFrame ⟨∅, []⟩ [(outVar, PL.Value.bot (.lit (.int .u32))), ("x", .lit (.int .u32 v.toBitVec))].reverse S_e) :
    PL.ProgramInit P8.decls "main" v S_e P8.Fn.main.body :=
  .init rfl rfl rfl rfl rfl rfl (by simp) h rfl

/-- `P8` (a call of a second function) started from its frame is safe and, when it ends, returns a `u32`. -/
theorem p8_safe {v : UInt32} {S_e : PL.State}
    (h : PL.AllocFrame ⟨∅, []⟩ [(outVar, PL.Value.bot (.lit (.int .u32))), ("x", .lit (.int .u32 v.toBitVec))].reverse S_e) :
    PL.Safe P8.decls (PL.Cfg.init P8.Fn.main.body, S_e) ∧
      ∀ r S', PL.Steps P8.decls (PL.Cfg.init P8.Fn.main.body, S_e) (⟨.fin (.res r), []⟩, S') →
        r = .return ∧ ∃ v' : UInt32, PL.EvalOp P8.decls S' (.move outPlace) (.lit (.int .u32 v'.toBitVec)) :=
  AdequacyI.bc_sound_frag_closed P8.decls p8_wf (@p8_frag (Adts.ofDeclsNom P8.decls)) (p8_init h)

theorem p9_wf : P9.decls.WellFormed := by bc_wf

/-- The final environment of both branches of `P9`. -/
abbrev p9Fin : Env := ⟨[("e", .bot (.adt "E" [] [])), ("x", .bot (.lit (.int .u32))), (outVar, .lit (.int .u32))]⟩

theorem p9_branch [BorrowCheck.BL.Adts] {Γ : LftCtx} (k : Nat) (hk : k < 2) :
    EvalBlockF P9.decls P9.Fn.main.tyVarCtx Γ ⟨[("e", .cons "E" k [] [.lit (.int .u32)]), ("x", .bot (.lit (.int .u32))),
      (outVar, .bot (.lit (.int .u32)))]⟩
      [.assign outPlace (.op (.move ⟨"e", [.consField "E" k 0]⟩)), .return] {.state .return Γ p9Fin} := by
  obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
  all_goals
  apply seqF .refl
  · exact .assign rfl (.op rfl (.move rfl (.base rfl rfl rfl rfl (.fieldCons rfl rfl rfl (by simp) (.base rfl rfl)))
      (.lit rfl) (.base rfl rfl rfl (.fieldCons rfl rfl rfl (by simp) (.empty rfl)))))
      (.base rfl rfl rfl rfl (.base rfl rfl)) (.bot rfl) (.symm (.bot rfl .refl)) (.base rfl rfl rfl (.empty rfl)) rfl
  exact retF (ReorgF.subtype (Env.Subtype.iff_forall₂.mpr (by bc_solve)) (by bc_solve))

theorem p9_main_frag [BorrowCheck.BL.Adts] (hwf : P9.Fn.main.WellFormed P9.decls) :
    P9.Fn.main.BorrowChecksF P9.decls hwf := by
  refine ⟨{.state .return (P9.Fn.main.lftCtx hwf.validLftCtx) p9Fin}, ?blk, ?fin⟩
  case blk =>
    apply seqF .refl
    · refine .assign rfl (.op rfl (.cons (T_d := P9.Ty.E) (Ωs := [_, ⟨[("e", .bot (.adt "E" [] [])),
          ("x", .bot (.lit (.int .u32))), (outVar, .bot (.lit (.int .u32)))]⟩]) (υs := [.lit (.int .u32)])
          rfl rfl rfl (by decide) rfl (fun j hj => by simp at hj) rfl rfl rfl rfl rfl rfl (fun k hk => ?op) rfl
          (fun k hk => ?cp))) (.base rfl rfl rfl rfl (.base rfl rfl)) (.bot rfl) ?compat
          (.base rfl rfl rfl (.empty rfl)) rfl
      case op =>
        obtain rfl : k = 0 := by have := hk; simp [TypeDecl.ctor] at this; omega
        exact .move rfl (.base rfl rfl rfl rfl (.base rfl rfl)) (.lit rfl) (.base rfl rfl rfl (.empty rfl))
      case cp =>
        obtain rfl : k = 0 := by have := hk; simp [TypeDecl.ctor] at this; omega
        bc_solve
      case compat => bc_solve
    show EvalBlockF _ _ _ (⟨[("e", .cons "E" 0 [] [.lit (.int .u32)]), ("x", .bot (.lit (.int .u32))),
      (outVar, .bot (.lit (.int .u32)))]⟩ : Env) _ _
    refine .seq (cont := fun o _ => {o}) rfl
      (ReorgF.subtype (Ω' := ⟨[("e", .adt "E" [] []), ("x", .bot (.lit (.int .u32))),
        (outVar, .bot (.lit (.int .u32)))]⟩) (Env.Subtype.iff_forall₂.mpr (by bc_solve)) (by bc_solve))
      (.matchAdt (T_d := P9.Ty.E) (αs := []) (π := ⟨0, []⟩)
        (Ωs := fun k _ => ⟨[("e", .cons "E" k [] [.lit (.int .u32)]), ("x", .bot (.lit (.int .u32))),
          (outVar, .bot (.lit (.int .u32)))]⟩)
        (Out := {Outcome.state .return (P9.Fn.main.lftCtx hwf.validLftCtx) p9Fin}) (Outs := fun _ _ => {Outcome.state .return (P9.Fn.main.lftCtx hwf.validLftCtx) p9Fin}) rfl
        (.base rfl rfl rfl rfl (.base rfl rfl)) rfl ?hk ?hcov rfl (fun k hk => ?wr)
        (fun k hk => ?br) (fun _ _ => Set.Subset.refl _))
      (fun o ho Γ_o Ω_o e => by subst e; simp at ho) (fun _ _ _ => rfl) (by ext; simp)
    case hk =>
      intro k hk
      have h2 : P9.Ty.E.constructors.length = 2 := rfl
      simp [PartialMap.ofList] at hk
      omega
    case hcov =>
      intro n hn
      have h2 : P9.Ty.E.constructors.length = 2 := rfl
      simp [PartialMap.ofList]
      omega
    case wr =>
      have hk2 : k < 2 := by simp [PartialMap.ofList] at hk; omega
      obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
      all_goals
        refine .base rfl rfl rfl ?_
        simp [TypeDecl.ctor, Constructor.types, Ty.subst]
        exact .empty rfl
    case br =>
      have hk2 : k < 2 := by simp [PartialMap.ofList] at hk; omega
      obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
      · exact p9_branch 0 (by decide)
      · exact p9_branch 1 (by decide)
  case fin =>
    intro o ho
    simp only [Set.mem_singleton_iff] at ho
    subst ho
    refine ⟨_, _, rfl, ?_, ⟨_, rfl, .refl⟩, ?_, rfl⟩
    · intro x τ h
      simp at h
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ⟨_, rfl⟩
    · bc_solve

theorem p9_frag [BorrowCheck.BL.Adts] : P9.decls.FragChecks := by
  refine ⟨p9_wf, fun f f_d hf => ?_⟩
  have : f_d = P9.Fn.main := by
    simp [DeclCtx.HasFunDecl, List.find?] at hf
    split at hf <;> simp_all
  subst this
  exact (p9_main_frag _).plain

theorem p9_init {v : UInt32} {S_e : PL.State}
    (h : PL.AllocFrame ⟨∅, []⟩ [(outVar, PL.Value.bot (.lit (.int .u32))), ("x", .lit (.int .u32 v.toBitVec)),
      ("e", .bot (.adt "E" [] []))].reverse S_e) :
    PL.ProgramInit P9.decls "main" v S_e P9.Fn.main.body :=
  .init rfl rfl rfl rfl rfl rfl (by simp) h rfl

/-- `P9` (an enum built and matched at its declared type) started from its frame is safe and returns a `u32`. -/
theorem p9_safe {v : UInt32} {S_e : PL.State}
    (h : PL.AllocFrame ⟨∅, []⟩ [(outVar, PL.Value.bot (.lit (.int .u32))), ("x", .lit (.int .u32 v.toBitVec)),
      ("e", .bot (.adt "E" [] []))].reverse S_e) :
    PL.Safe P9.decls (PL.Cfg.init P9.Fn.main.body, S_e) ∧
      ∀ r S', PL.Steps P9.decls (PL.Cfg.init P9.Fn.main.body, S_e) (⟨.fin (.res r), []⟩, S') →
        r = .return ∧ ∃ v' : UInt32, PL.EvalOp P9.decls S' (.move outPlace) (.lit (.int .u32 v'.toBitVec)) :=
  AdequacyI.bc_sound_frag_closed P9.decls p9_wf (@p9_frag (Adts.ofDeclsNom P9.decls)) (p9_init h)

theorem p10_wf : P10.decls.WellFormed := by bc_wf

theorem p10_firmDecls : P10.decls.FirmDecls := by
  intro T T_d h n υ hυ
  simp [DeclCtx.HasTypeDecl] at h
  obtain ⟨rfl, rfl⟩ := h
  simp [TypeDecl.ctor, Constructor.types] at hυ
  rcases n with _ | _ | n <;> simp at hυ <;> subst hυ <;> simp [Ty.FirmField]

theorem p10_firmE {Γ : LftCtx} : Ty.FirmTy P10.decls Γ (.adt "E" [] []) :=
  .adt (αs := []) rfl rfl (by simp) p10_firmDecls (by simp) (by simp)

/-- The lifetime context of `P10` after its lifetime `'a` ends. -/
noncomputable abbrev p10Γ : LftCtx := let Γ := (P10.Fn.main.lftCtx).addLive ⟨"a"⟩; Γ.kill {⟨"a"⟩}

/-- The final environment of both branches of `P10`. -/
abbrev p10Fin (k : Nat) : Env := ⟨[("r", .bot (.shrBorrow none (.cons "E" k [] [.lit (.int .u32)]))), ("e", .bot (.adt "E" [] [])),
  ("x", .bot (.lit (.int .u32))), (outVar, .lit (.int .u32))]⟩

theorem p10_branch [BorrowCheck.BL.Adts] (k : Nat) (hk : k < 2) :
    EvalBlockF P10.decls P10.Fn.main.tyVarCtx ((P10.Fn.main.lftCtx).addLive ⟨"a"⟩)
      ⟨[("r", .shrBorrow (some (.free ⟨"a"⟩)) (.cons "E" k [] [.lit (.int .u32)])),
        ("e", .shrLoan (some (.free ⟨"a"⟩)) (.adt "E" [] [])), ("x", .bot (.lit (.int .u32))),
        (outVar, .bot (.lit (.int .u32)))]⟩
      [.assign outPlace (.op (.copy ⟨"r", [.deref, .consField "E" k 0]⟩)), .return]
      {.state .return p10Γ (p10Fin k)} := by
  obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
  · apply seqF .refl
    · exact .assign rfl (.op rfl (.copy rfl
        (.base rfl rfl rfl rfl (.derefShrBorrow rfl rfl rfl (.fieldCons rfl rfl rfl (by simp) (.base rfl rfl)) (.inl rfl)))
        (.lit rfl rfl))) (.base rfl rfl rfl rfl (.base rfl rfl)) (.bot rfl)
        (.symm (.bot rfl .refl)) (.base rfl rfl rfl (.empty rfl)) rfl
    refine retF (ReorgF.trans (Ω₁ := ?Ωe) (ReorgF.endLifetimes (Α := {⟨"a"⟩}) ?nf ?ea ?el rfl)
        (ReorgF.subtype (Ω' := p10Fin _) ?sb ?vl))
    case el => rw [killSet_eq_killSetB]; bc_solve
    case nf => simp only [NoOutliveFrozen, killSet_eq_killSetB, LftLive, LftFrozen]; bc_decide
    case ea => rw [killSet_eq_killSetB]; bc_solve
    case sb => exact Env.Subtype.iff_forall₂.mpr (by rw [killSet_eq_killSetB]; bc_solve)
    case vl => bc_solve
  · apply seqF .refl
    · exact .assign rfl (.op rfl (.copy rfl
        (.base rfl rfl rfl rfl (.derefShrBorrow rfl rfl rfl (.fieldCons rfl rfl rfl (by simp) (.base rfl rfl)) (.inl rfl)))
        (.lit rfl rfl))) (.base rfl rfl rfl rfl (.base rfl rfl)) (.bot rfl)
        (.symm (.bot rfl .refl)) (.base rfl rfl rfl (.empty rfl)) rfl
    refine retF (ReorgF.trans (Ω₁ := ?Ωe1) (ReorgF.endLifetimes (Α := {⟨"a"⟩}) ?nf1 ?ea1 ?el1 rfl)
        (ReorgF.subtype (Ω' := p10Fin _) ?sb1 ?vl1))
    case el1 => rw [killSet_eq_killSetB]; bc_solve
    case nf1 => simp only [NoOutliveFrozen, killSet_eq_killSetB, LftLive, LftFrozen]; bc_decide
    case ea1 => rw [killSet_eq_killSetB]; bc_solve
    case sb1 => exact Env.Subtype.iff_forall₂.mpr (by rw [killSet_eq_killSetB]; bc_solve)
    case vl1 => bc_solve

theorem p10_main_frag [BorrowCheck.BL.Adts] (hwf : P10.Fn.main.WellFormed P10.decls) :
    P10.Fn.main.BorrowChecksF P10.decls hwf := by
  refine ⟨{.state .return p10Γ (p10Fin 0),
    .state .return p10Γ (p10Fin 1)}, ?blk, ?fin⟩
  case blk =>
    apply seqF .refl
    · refine .assign rfl (.op rfl (.cons (T_d := P10.Ty.E) (Ωs := [_, ⟨[("r", .bot (.shrBorrow (some (.free ⟨"a"⟩))
          (.adt "E" [] []))), ("e", .bot (.adt "E" [] [])),
          ("x", .bot (.lit (.int .u32))), (outVar, .bot (.lit (.int .u32)))]⟩]) (υs := [.lit (.int .u32)])
          rfl rfl rfl (by decide) rfl (fun j hj => by simp at hj) rfl rfl rfl rfl rfl rfl (fun k hk => ?op) rfl
          (fun k hk => ?cp))) (.base rfl rfl rfl rfl (.base rfl rfl)) (.bot rfl) ?compat
          (.base rfl rfl rfl (.empty rfl)) rfl
      case op =>
        obtain rfl : k = 0 := by have := hk; simp [TypeDecl.ctor] at this; omega
        exact .move rfl (.base rfl rfl rfl rfl (.base rfl rfl)) (.lit rfl) (.base rfl rfl rfl (.empty rfl))
      case cp =>
        obtain rfl : k = 0 := by have := hk; simp [TypeDecl.ctor] at this; omega
        bc_solve
      case compat => bc_solve
    show EvalBlockF _ _ _ (⟨[("r", .bot (.shrBorrow (some (.free ⟨"a"⟩)) (.adt "E" [] []))),
      ("e", .cons "E" 0 [] [.lit (.int .u32)]), ("x", .bot (.lit (.int .u32))),
      (outVar, .bot (.lit (.int .u32)))]⟩ : Env) _ _
    apply seqF (ReorgF.trans
      (ReorgF.subtype (Ω' := ⟨[("r", .bot (.shrBorrow (some (.free ⟨"a"⟩)) (.adt "E" [] []))),
        ("e", .adt "E" [] []), ("x", .bot (.lit (.int .u32))), (outVar, .bot (.lit (.int .u32)))]⟩)
        (Env.Subtype.iff_forall₂.mpr (by bc_solve)) (by bc_solve))
      (.freshLifetime (α := ⟨"a"⟩) (LftCtx.fresh_iff.mp (by simp only [LftCtx.fresh]; bc_decide))))
    · refine .assign rfl (.shrBorrowFresh (α := ⟨"a"⟩) (β := ⟨"a"⟩) rfl (.base rfl rfl rfl rfl (.base rfl rfl)) ?_ .refl
        ?_ (.base rfl rfl rfl (.empty rfl)) rfl)
        (.base rfl rfl rfl rfl (.base rfl rfl)) (.bot rfl)
        (.symm (.bot rfl .refl)) (.base rfl rfl rfl (.empty rfl)) rfl
      · simp only [LftLive]; bc_decide
      · bc_solve
    show EvalBlockF _ _ _ (⟨[("r", .shrBorrow (some (.free ⟨"a"⟩)) (.adt "E" [] [])),
      ("e", .shrLoan (some (.free ⟨"a"⟩)) (.adt "E" [] [])), ("x", .bot (.lit (.int .u32))),
      (outVar, .bot (.lit (.int .u32)))]⟩ : Env) _ _
    refine .seq (cont := fun o _ => {o}) rfl .refl
      (.matchAdt (T_d := P10.Ty.E) (αs := []) (π := ⟨0, [.deref]⟩)
        (Out := {Outcome.state .return p10Γ (p10Fin 0),
          Outcome.state .return p10Γ (p10Fin 1)})
        (Ωs := fun k _ => ⟨[("r", .shrBorrow (some (.free ⟨"a"⟩)) (.cons "E" k [] [.lit (.int .u32)])),
          ("e", .shrLoan (some (.free ⟨"a"⟩)) (.adt "E" [] [])), ("x", .bot (.lit (.int .u32))),
          (outVar, .bot (.lit (.int .u32)))]⟩)
        (Outs := fun k _ => {Outcome.state .return p10Γ (p10Fin k)})
        rfl (.base rfl rfl rfl rfl (.derefShrBorrow rfl rfl rfl (.base rfl rfl) (.inl rfl)))
        rfl ?hk ?hcov rfl (fun k hk => ?wr) (fun k hk => ?br) (fun k hk => ?sub))
      (fun o ho Γ_o Ω_o e => by subst e; simp at ho) (fun _ _ _ => rfl) (by ext; simp; tauto)
    case hk =>
      intro k hk
      have h2 : P10.Ty.E.constructors.length = 2 := rfl
      simp [PartialMap.ofList] at hk
      omega
    case hcov =>
      intro n hn
      have h2 : P10.Ty.E.constructors.length = 2 := rfl
      simp [PartialMap.ofList]
      omega
    case wr =>
      have hk2 : k < 2 := by simp [PartialMap.ofList] at hk; omega
      obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
      all_goals
        refine .base rfl rfl rfl (.shrBorrow (α := some ⟨"a"⟩) rfl rfl rfl ?_)
        simp [TypeDecl.ctor, Constructor.types, Ty.subst]
        exact .empty rfl
    case sub =>
      have hk2 : k < 2 := by simp [PartialMap.ofList] at hk; omega
      obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
      · intro o ho; simp at ho; simp [ho]
      · intro o ho; simp at ho; simp [ho]
    case br =>
      have hk2 : k < 2 := by simp [PartialMap.ofList] at hk; omega
      obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
      · exact p10_branch 0 (by decide)
      · exact p10_branch 1 (by decide)
  case fin =>
    intro o ho
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ho
    rcases ho with rfl | rfl
    all_goals
      refine ⟨_, _, rfl, ?_, ⟨_, rfl, .refl⟩, ?_, rfl⟩
      · intro x τ h
        simp at h
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ⟨_, rfl⟩
      · simp only [p10Γ]; bc_solve

theorem p10_frag [BorrowCheck.BL.Adts] : P10.decls.FragChecks := by
  refine ⟨p10_wf, fun f f_d hf => ?_⟩
  have : f_d = P10.Fn.main := by
    simp [DeclCtx.HasFunDecl, List.find?] at hf
    split at hf <;> simp_all
  subst this
  exact (p10_main_frag _).plain

theorem p10_init {v : UInt32} {S_e : PL.State}
    (h : PL.AllocFrame ⟨∅, []⟩ [(outVar, PL.Value.bot (.lit (.int .u32))), ("x", .lit (.int .u32 v.toBitVec)),
      ("e", .bot (.adt "E" [] [])), ("r", .bot (.shrBorrow (some (.free ⟨"a"⟩)) (.adt "E" [] [])))].reverse S_e) :
    PL.ProgramInit P10.decls "main" v S_e P10.Fn.main.body :=
  .init rfl rfl rfl rfl rfl rfl (by simp) h rfl

/-- `P10` (an enum matched through a shared reference to it) started from its frame is safe and returns a `u32`. -/
theorem p10_safe {v : UInt32} {S_e : PL.State}
    (h : PL.AllocFrame ⟨∅, []⟩ [(outVar, PL.Value.bot (.lit (.int .u32))), ("x", .lit (.int .u32 v.toBitVec)),
      ("e", .bot (.adt "E" [] [])), ("r", .bot (.shrBorrow (some (.free ⟨"a"⟩)) (.adt "E" [] [])))].reverse S_e) :
    PL.Safe P10.decls (PL.Cfg.init P10.Fn.main.body, S_e) ∧
      ∀ r S', PL.Steps P10.decls (PL.Cfg.init P10.Fn.main.body, S_e) (⟨.fin (.res r), []⟩, S') →
        r = .return ∧ ∃ v' : UInt32, PL.EvalOp P10.decls S' (.move outPlace) (.lit (.int .u32 v'.toBitVec)) :=
  AdequacyI.bc_sound_frag_closed P10.decls p10_wf (@p10_frag (Adts.ofDeclsNom P10.decls)) (p10_init h)

theorem p11_wf : P11.decls.WellFormed := by bc_wf

theorem p11_first_frag [BorrowCheck.BL.Adts] (hwf : P11.Fn.first.WellFormed P11.decls) :
    P11.Fn.first.BorrowChecksF P11.decls hwf := by
  refine ⟨?Out, ?blk, ?fin⟩
  case blk =>
    apply seqF .refl
    · refine .assign rfl (.op rfl (.copy rfl
        (.base rfl rfl rfl rfl (.derefShrBorrow rfl rfl rfl (.base rfl rfl) (.inl rfl)))
        (.lit rfl rfl))) (.base rfl rfl rfl rfl (.base rfl rfl)) (.bot rfl)
        (.symm (.bot rfl .refl)) (.base rfl rfl rfl (.empty rfl)) rfl
    refine retF (ReorgF.subtype (Ω' := ⟨[("r", .bot (.shrBorrow (some (.free ⟨"a"⟩)) (.lit (.int .u32)))),
      (outVar, .lit (.int .u32))]⟩) ?sb ?vl)
    case sb => exact Env.Subtype.iff_forall₂.mpr (by bc_solve)
    case vl => bc_solve
  case fin =>
    intro o ho
    simp only [Set.mem_singleton_iff] at ho
    subst ho
    refine ⟨_, _, rfl, ?_, ⟨_, rfl, .refl⟩, ?_, rfl⟩
    · intro x τ h
      simp at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨_, rfl⟩
    · bc_solve

theorem p11_main_frag [BorrowCheck.BL.Adts] (hwf : P11.Fn.main.WellFormed P11.decls) :
    P11.Fn.main.BorrowChecksF P11.decls hwf := by
  refine ⟨?Out, ?blk, ?fin⟩
  case blk =>
    apply seqF
    · exact .freshLifetime (α := ⟨"b"⟩) (LftCtx.fresh_iff.mp (by simp only [LftCtx.fresh]; bc_decide))
    · refine .assign rfl (.shrBorrowFresh (α := ⟨"b"⟩) (β := ⟨"b"⟩) rfl (.base rfl rfl rfl rfl (.base rfl rfl)) ?_ .refl
        ?_ (.base rfl rfl rfl (.empty rfl)) rfl) (.base rfl rfl rfl rfl (.base rfl rfl)) (.bot rfl)
        (.symm (.bot rfl .refl)) (.base rfl rfl rfl (.empty rfl)) rfl
      · simp only [LftLive]; bc_decide
      · bc_solve
    apply seqF .refl
    · refine .call (f_d := P11.Fn.first) (Ωs := [_, ⟨[("p", .bot (.shrBorrow (some (.free ⟨"b"⟩)) (.lit (.int .u32)))),
          ("x", .shrLoan (some (.free ⟨"b"⟩)) (.lit (.int .u32))), (outVar, .bot (.lit (.int .u32)))]⟩])
        (υs := [.shrBorrow (some (.free ⟨"b"⟩)) (.lit (.int .u32))]) rfl ?hf rfl rfl rfl rfl rfl
        (fun i hi => ?live) (fun j hj => by simp at hj) (fun j hj => by simp at hj) ?hc
        (fun j hj => by simp at hj) (fun j hj => by simp at hj) (fun j hj => by simp at hj) rfl rfl rfl
        (fun k hk => ?op) (fun k hk => ?sub) rfl (.base rfl rfl rfl rfl (.base rfl rfl)) (.bot rfl)
        (.symm (.bot rfl (by simp [P11.Fn.first, Ty.subst]; exact .refl))) (.base rfl rfl rfl (.empty rfl)) rfl
      case hf => rfl
      case live =>
        obtain rfl : i = 0 := by simpa using hi
        simp only [LftLive]; bc_decide
      case hc => intro c hc; simp [P11.Fn.first] at hc
      case op =>
        obtain rfl : k = 0 := by simpa using hk
        exact .move rfl (.base rfl rfl rfl rfl (.base rfl rfl)) (.shrBorrow (α := some ⟨"b"⟩) rfl) (.base rfl rfl rfl (.empty rfl))
      case sub =>
        obtain rfl : k = 0 := by simpa using hk
        bc_solve
    have eo : Ty.subst (P11.Fn.first.substParams (List.map some [⟨"b"⟩]) []) P11.Fn.first.output = .lit (.int .u32) := by
      simp [P11.Fn.first, Ty.subst]
    rw [eo]
    show EvalBlockF _ _ _ (⟨[("p", .bot (.shrBorrow (some (.free ⟨"b"⟩)) (.lit (.int .u32)))),
      ("x", .shrLoan (some (.free ⟨"b"⟩)) (.lit (.int .u32))), (outVar, .lit (.int .u32))]⟩ : Env) _ _
    refine retF (ReorgF.trans (Ω₁ := ?Ωe) (ReorgF.endLifetimes (Α := {⟨"b"⟩}) ?nf ?ea ?el rfl)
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
    refine ⟨_, _, rfl, ?_, ⟨_, rfl, by simp [P11.Fn.main]; exact .refl⟩, ?_, rfl⟩
    · intro x τ h
      simp at h
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ⟨_, rfl⟩
    · bc_solve

theorem p11_frag [BorrowCheck.BL.Adts] : P11.decls.FragChecks := by
  refine ⟨p11_wf, fun f f_d hf => ?_⟩
  have : f_d = P11.Fn.first ∨ f_d = P11.Fn.main := by
    simp [DeclCtx.HasFunDecl, List.find?] at hf
    split at hf <;> simp_all
    split at hf <;> simp_all
  rcases this with rfl | rfl
  · exact (p11_first_frag _).plain
  · exact (p11_main_frag _).plain

theorem p11_init {v : UInt32} {S_e : PL.State}
    (h : PL.AllocFrame ⟨∅, []⟩ [(outVar, PL.Value.bot (.lit (.int .u32))), ("x", .lit (.int .u32 v.toBitVec)),
      ("p", .bot (.shrBorrow (some (.free ⟨"b"⟩)) (.lit (.int .u32))))].reverse S_e) :
    PL.ProgramInit P11.decls "main" v S_e P11.Fn.main.body :=
  .init rfl rfl rfl rfl rfl rfl (by simp) h rfl

/-- `P11` (a call of a function with a lifetime parameter, passed a shared borrow) started from its frame is safe
    and returns a `u32`. -/
theorem p11_safe {v : UInt32} {S_e : PL.State}
    (h : PL.AllocFrame ⟨∅, []⟩ [(outVar, PL.Value.bot (.lit (.int .u32))), ("x", .lit (.int .u32 v.toBitVec)),
      ("p", .bot (.shrBorrow (some (.free ⟨"b"⟩)) (.lit (.int .u32))))].reverse S_e) :
    PL.Safe P11.decls (PL.Cfg.init P11.Fn.main.body, S_e) ∧
      ∀ r S', PL.Steps P11.decls (PL.Cfg.init P11.Fn.main.body, S_e) (⟨.fin (.res r), []⟩, S') →
        r = .return ∧ ∃ v' : UInt32, PL.EvalOp P11.decls S' (.move outPlace) (.lit (.int .u32 v'.toBitVec)) :=
  AdequacyI.bc_sound_frag_closed P11.decls p11_wf (@p11_frag (Adts.ofDeclsNom P11.decls)) (p11_init h)

theorem p12_wf : P12.decls.WellFormed := by bc_wf

theorem p12_firmDecls : P12.decls.FirmDecls := by
  intro T T_d h n υ hυ
  simp [DeclCtx.HasTypeDecl] at h
  obtain ⟨rfl, rfl⟩ := h
  simp [TypeDecl.ctor, Constructor.types] at hυ
  rcases n with _ | _ | n <;> simp at hυ <;> subst hυ <;> simp [Ty.FirmField]

theorem p12_firmE {Γ : LftCtx} : Ty.FirmTy P12.decls Γ (.adt "E" [] []) :=
  .adt (αs := []) rfl rfl (by simp) p12_firmDecls (by simp) (by simp)

/-- The lifetime context of `P12` after its lifetime `'a` ends. -/
noncomputable abbrev p12Γ : LftCtx := let Γ := (P12.Fn.main.lftCtx).addLive ⟨"a"⟩; Γ.kill {⟨"a"⟩}

/-- The final environment of both branches of `P12`. -/
abbrev p12Fin (k : Nat) : Env := ⟨[("s", .bot (.shrBorrow none (.lit (.int .u32)))), ("r", .bot (.shrBorrow none (.cons "E" k [] [.lit (.int .u32)]))), ("e", .bot (.adt "E" [] [])),
  ("x", .bot (.lit (.int .u32))), (outVar, .lit (.int .u32))]⟩

theorem p12_branch [BorrowCheck.BL.Adts] (k : Nat) (hk : k < 2) :
    EvalBlockF P12.decls P12.Fn.main.tyVarCtx ((P12.Fn.main.lftCtx).addLive ⟨"a"⟩)
      ⟨[("s", .bot (.shrBorrow (some (.free ⟨"a"⟩)) (.lit (.int .u32)))),
        ("r", .shrBorrow (some (.free ⟨"a"⟩)) (.cons "E" k [] [.lit (.int .u32)])),
        ("e", .shrLoan (some (.free ⟨"a"⟩)) (.adt "E" [] [])), ("x", .bot (.lit (.int .u32))),
        (outVar, .bot (.lit (.int .u32)))]⟩
      [.assign ⟨"s", []⟩ (.shrBorrow ⟨"r", [.deref, .consField "E" k 0]⟩),
        .assign outPlace (.op (.copy ⟨"s", [.deref]⟩)), .return]
      {.state .return p12Γ (p12Fin k)} := by
  obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
  · apply seqF .refl
    · refine .assign rfl (.shrBorrowBorrow (α := ⟨"a"⟩) (β := ⟨"a"⟩) (τ := .lit (.int .u32)) rfl
        (.base rfl rfl rfl rfl (.base rfl rfl)) ?_ .refl (.fieldCons rfl rfl rfl (by simp) (.base rfl rfl)) ?_ rfl)
        (.base rfl rfl rfl rfl (.base rfl rfl)) (.bot rfl)
        (.symm (.bot rfl .refl)) (.base rfl rfl rfl (.empty rfl)) rfl
      · simp only [LftLive]; bc_decide
      · bc_solve
    apply seqF .refl
    · exact .assign rfl (.op rfl (.copy rfl
        (.base rfl rfl rfl rfl (.derefShrBorrow rfl rfl rfl (.base rfl rfl) (.inl rfl)))
        (.lit rfl rfl))) (.base rfl rfl rfl rfl (.base rfl rfl)) (.bot rfl)
        (.symm (.bot rfl .refl)) (.base rfl rfl rfl (.empty rfl)) rfl
    refine retF (ReorgF.trans (Ω₁ := ?Ωe) (ReorgF.endLifetimes (Α := {⟨"a"⟩}) ?nf ?ea ?el rfl)
        (ReorgF.subtype (Ω' := p12Fin _) ?sb ?vl))
    case el => rw [killSet_eq_killSetB]; bc_solve
    case nf => simp only [NoOutliveFrozen, killSet_eq_killSetB, LftLive, LftFrozen]; bc_decide
    case ea => rw [killSet_eq_killSetB]; bc_solve
    case sb => exact Env.Subtype.iff_forall₂.mpr (by rw [killSet_eq_killSetB]; bc_solve)
    case vl => bc_solve
  · apply seqF .refl
    · refine .assign rfl (.shrBorrowBorrow (α := ⟨"a"⟩) (β := ⟨"a"⟩) (τ := .lit (.int .u32)) rfl
        (.base rfl rfl rfl rfl (.base rfl rfl)) ?_ .refl (.fieldCons rfl rfl rfl (by simp) (.base rfl rfl)) ?_ rfl)
        (.base rfl rfl rfl rfl (.base rfl rfl)) (.bot rfl)
        (.symm (.bot rfl .refl)) (.base rfl rfl rfl (.empty rfl)) rfl
      · simp only [LftLive]; bc_decide
      · bc_solve
    apply seqF .refl
    · exact .assign rfl (.op rfl (.copy rfl
        (.base rfl rfl rfl rfl (.derefShrBorrow rfl rfl rfl (.base rfl rfl) (.inl rfl)))
        (.lit rfl rfl))) (.base rfl rfl rfl rfl (.base rfl rfl)) (.bot rfl)
        (.symm (.bot rfl .refl)) (.base rfl rfl rfl (.empty rfl)) rfl
    refine retF (ReorgF.trans (Ω₁ := ?Ωe1) (ReorgF.endLifetimes (Α := {⟨"a"⟩}) ?nf1 ?ea1 ?el1 rfl)
        (ReorgF.subtype (Ω' := p12Fin _) ?sb1 ?vl1))
    case el1 => rw [killSet_eq_killSetB]; bc_solve
    case nf1 => simp only [NoOutliveFrozen, killSet_eq_killSetB, LftLive, LftFrozen]; bc_decide
    case ea1 => rw [killSet_eq_killSetB]; bc_solve
    case sb1 => exact Env.Subtype.iff_forall₂.mpr (by rw [killSet_eq_killSetB]; bc_solve)
    case vl1 => bc_solve

theorem p12_main_frag [BorrowCheck.BL.Adts] (hwf : P12.Fn.main.WellFormed P12.decls) :
    P12.Fn.main.BorrowChecksF P12.decls hwf := by
  refine ⟨{.state .return p12Γ (p12Fin 0),
    .state .return p12Γ (p12Fin 1)}, ?blk, ?fin⟩
  case blk =>
    apply seqF .refl
    · refine .assign rfl (.op rfl (.cons (T_d := P12.Ty.E) (Ωs := [_, ⟨[("s", .bot (.shrBorrow (some (.free ⟨"a"⟩)) (.lit (.int .u32)))),
          ("r", .bot (.shrBorrow (some (.free ⟨"a"⟩))
          (.adt "E" [] []))), ("e", .bot (.adt "E" [] [])),
          ("x", .bot (.lit (.int .u32))), (outVar, .bot (.lit (.int .u32)))]⟩]) (υs := [.lit (.int .u32)])
          rfl rfl rfl (by decide) rfl (fun j hj => by simp at hj) rfl rfl rfl rfl rfl rfl (fun k hk => ?op) rfl
          (fun k hk => ?cp))) (.base rfl rfl rfl rfl (.base rfl rfl)) (.bot rfl) ?compat
          (.base rfl rfl rfl (.empty rfl)) rfl
      case op =>
        obtain rfl : k = 0 := by have := hk; simp [TypeDecl.ctor] at this; omega
        exact .move rfl (.base rfl rfl rfl rfl (.base rfl rfl)) (.lit rfl) (.base rfl rfl rfl (.empty rfl))
      case cp =>
        obtain rfl : k = 0 := by have := hk; simp [TypeDecl.ctor] at this; omega
        bc_solve
      case compat => bc_solve
    show EvalBlockF _ _ _ (⟨[("s", .bot (.shrBorrow (some (.free ⟨"a"⟩)) (.lit (.int .u32)))),
      ("r", .bot (.shrBorrow (some (.free ⟨"a"⟩)) (.adt "E" [] []))),
      ("e", .cons "E" 0 [] [.lit (.int .u32)]), ("x", .bot (.lit (.int .u32))),
      (outVar, .bot (.lit (.int .u32)))]⟩ : Env) _ _
    apply seqF (ReorgF.trans
      (ReorgF.subtype (Ω' := ⟨[("s", .bot (.shrBorrow (some (.free ⟨"a"⟩)) (.lit (.int .u32)))), ("r", .bot (.shrBorrow (some (.free ⟨"a"⟩)) (.adt "E" [] []))),
        ("e", .adt "E" [] []), ("x", .bot (.lit (.int .u32))), (outVar, .bot (.lit (.int .u32)))]⟩)
        (Env.Subtype.iff_forall₂.mpr (by bc_solve)) (by bc_solve))
      (.freshLifetime (α := ⟨"a"⟩) (LftCtx.fresh_iff.mp (by simp only [LftCtx.fresh]; bc_decide))))
    · refine .assign rfl (.shrBorrowFresh (α := ⟨"a"⟩) (β := ⟨"a"⟩) rfl (.base rfl rfl rfl rfl (.base rfl rfl)) ?_ .refl
        ?_ (.base rfl rfl rfl (.empty rfl)) rfl)
        (.base rfl rfl rfl rfl (.base rfl rfl)) (.bot rfl)
        (.symm (.bot rfl .refl)) (.base rfl rfl rfl (.empty rfl)) rfl
      · simp only [LftLive]; bc_decide
      · bc_solve
    show EvalBlockF _ _ _ (⟨[("s", .bot (.shrBorrow (some (.free ⟨"a"⟩)) (.lit (.int .u32)))),
      ("r", .shrBorrow (some (.free ⟨"a"⟩)) (.adt "E" [] [])),
      ("e", .shrLoan (some (.free ⟨"a"⟩)) (.adt "E" [] [])), ("x", .bot (.lit (.int .u32))),
      (outVar, .bot (.lit (.int .u32)))]⟩ : Env) _ _
    refine .seq (cont := fun o _ => {o}) rfl .refl
      (.matchAdt (T_d := P12.Ty.E) (αs := []) (π := ⟨1, [.deref]⟩)
        (Out := {Outcome.state .return p12Γ (p12Fin 0),
          Outcome.state .return p12Γ (p12Fin 1)})
        (Ωs := fun k _ => ⟨[("s", .bot (.shrBorrow (some (.free ⟨"a"⟩)) (.lit (.int .u32)))), ("r", .shrBorrow (some (.free ⟨"a"⟩)) (.cons "E" k [] [.lit (.int .u32)])),
          ("e", .shrLoan (some (.free ⟨"a"⟩)) (.adt "E" [] [])), ("x", .bot (.lit (.int .u32))),
          (outVar, .bot (.lit (.int .u32)))]⟩)
        (Outs := fun k _ => {Outcome.state .return p12Γ (p12Fin k)})
        rfl (.base rfl rfl rfl rfl (.derefShrBorrow rfl rfl rfl (.base rfl rfl) (.inl rfl)))
        rfl ?hk ?hcov rfl (fun k hk => ?wr) (fun k hk => ?br) (fun k hk => ?sub))
      (fun o ho Γ_o Ω_o e => by subst e; simp at ho) (fun _ _ _ => rfl) (by ext; simp; tauto)
    case hk =>
      intro k hk
      have h2 : P12.Ty.E.constructors.length = 2 := rfl
      simp [PartialMap.ofList] at hk
      omega
    case hcov =>
      intro n hn
      have h2 : P12.Ty.E.constructors.length = 2 := rfl
      simp [PartialMap.ofList]
      omega
    case wr =>
      have hk2 : k < 2 := by simp [PartialMap.ofList] at hk; omega
      obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
      all_goals
        refine .base rfl rfl rfl (.shrBorrow (α := some ⟨"a"⟩) rfl rfl rfl ?_)
        simp [TypeDecl.ctor, Constructor.types, Ty.subst]
        exact .empty rfl
    case sub =>
      have hk2 : k < 2 := by simp [PartialMap.ofList] at hk; omega
      obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
      · intro o ho; simp at ho; simp [ho]
      · intro o ho; simp at ho; simp [ho]
    case br =>
      have hk2 : k < 2 := by simp [PartialMap.ofList] at hk; omega
      obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
      · exact p12_branch 0 (by decide)
      · exact p12_branch 1 (by decide)
  case fin =>
    intro o ho
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ho
    rcases ho with rfl | rfl
    all_goals
      refine ⟨_, _, rfl, ?_, ⟨_, rfl, .refl⟩, ?_, rfl⟩
      · intro x τ h
        simp at h
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ⟨_, rfl⟩
      · simp only [p12Γ]; bc_solve

theorem p12_frag [BorrowCheck.BL.Adts] : P12.decls.FragChecks := by
  refine ⟨p12_wf, fun f f_d hf => ?_⟩
  have : f_d = P12.Fn.main := by
    simp [DeclCtx.HasFunDecl, List.find?] at hf
    split at hf <;> simp_all
  subst this
  exact (p12_main_frag _).plain

theorem p12_init {v : UInt32} {S_e : PL.State}
    (h : PL.AllocFrame ⟨∅, []⟩ [(outVar, PL.Value.bot (.lit (.int .u32))), ("x", .lit (.int .u32 v.toBitVec)),
      ("e", .bot (.adt "E" [] [])), ("r", .bot (.shrBorrow (some (.free ⟨"a"⟩)) (.adt "E" [] []))),
      ("s", .bot (.shrBorrow (some (.free ⟨"a"⟩)) (.lit (.int .u32))))].reverse S_e) :
    PL.ProgramInit P12.decls "main" v S_e P12.Fn.main.body :=
  .init rfl rfl rfl rfl rfl rfl (by simp) h rfl

/-- `P12` (an enum matched through a shared reference, a field re-borrowed through it) started from its frame is safe and returns a `u32`. -/
theorem p12_safe {v : UInt32} {S_e : PL.State}
    (h : PL.AllocFrame ⟨∅, []⟩ [(outVar, PL.Value.bot (.lit (.int .u32))), ("x", .lit (.int .u32 v.toBitVec)),
      ("e", .bot (.adt "E" [] [])), ("r", .bot (.shrBorrow (some (.free ⟨"a"⟩)) (.adt "E" [] []))),
      ("s", .bot (.shrBorrow (some (.free ⟨"a"⟩)) (.lit (.int .u32))))].reverse S_e) :
    PL.Safe P12.decls (PL.Cfg.init P12.Fn.main.body, S_e) ∧
      ∀ r S', PL.Steps P12.decls (PL.Cfg.init P12.Fn.main.body, S_e) (⟨.fin (.res r), []⟩, S') →
        r = .return ∧ ∃ v' : UInt32, PL.EvalOp P12.decls S' (.move outPlace) (.lit (.int .u32 v'.toBitVec)) :=
  AdequacyI.bc_sound_frag_closed P12.decls p12_wf (@p12_frag (Adts.ofDeclsNom P12.decls)) (p12_init h)

theorem p13_wf : P13.decls.WellFormed := by bc_wf

theorem p13_main_frag [BorrowCheck.BL.Adts] (hwf : P13.Fn.main.WellFormed P13.decls) :
    P13.Fn.main.BorrowChecksF P13.decls hwf := by
  refine ⟨?Out, ?blk, ?fin⟩
  case blk =>
    apply seqF .refl
    · exact .assign rfl (.new rfl (.move rfl (.base rfl rfl rfl rfl (.base rfl rfl)) (.lit rfl)
        (.base rfl rfl rfl (.empty rfl))) rfl) (.base rfl rfl rfl rfl (.base rfl rfl)) (.bot rfl)
        (.symm (.bot rfl .refl)) (.base rfl rfl rfl (.empty rfl)) rfl
    apply seqF
    · exact .freshLifetime (α := ⟨"a"⟩) (LftCtx.fresh_iff.mp (by simp only [LftCtx.fresh]; bc_decide))
    · refine .assign rfl (.shrBorrowFresh (α := ⟨"a"⟩) (β := ⟨"a"⟩) rfl (.base rfl rfl rfl rfl (.base rfl rfl)) ?_ .refl
        ?_ (.base rfl rfl rfl (.empty rfl)) rfl) (.base rfl rfl rfl rfl (.base rfl rfl)) (.bot rfl)
        (.symm (.bot rfl .refl)) (.base rfl rfl rfl (.empty rfl)) rfl
      · simp only [LftLive]; bc_decide
      · bc_solve
    apply seqF .refl
    · refine .assign rfl (.shrBorrowBorrow (α := ⟨"a"⟩) (β := ⟨"a"⟩) (τ := .lit (.int .u32)) (P := [.deref]) rfl
        (.base rfl rfl rfl rfl (.base rfl rfl)) ?_ .refl (.derefBox rfl rfl rfl (.base rfl rfl))
        ?_ rfl)
        (.base rfl rfl rfl rfl (.base rfl rfl)) (.bot rfl)
        (.symm (.bot rfl .refl)) (.base rfl rfl rfl (.empty rfl)) rfl
      · simp only [LftLive]; bc_decide
      · bc_solve
    apply seqF .refl
    · exact .assign rfl (.op rfl (.copy rfl
        (.base rfl rfl rfl rfl (.derefShrBorrow rfl rfl rfl (.base rfl rfl) (.inl rfl)))
        (.lit rfl rfl))) (.base rfl rfl rfl rfl (.base rfl rfl)) (.bot rfl)
        (.symm (.bot rfl .refl)) (.base rfl rfl rfl (.empty rfl)) rfl
    show EvalBlockF _ _ _ (⟨[("s", .shrBorrow (some (.free ⟨"a"⟩)) (.lit (.int .u32))),
      ("r", .shrBorrow (some (.free ⟨"a"⟩)) (.box (.lit (.int .u32)))),
      ("b", .shrLoan (some (.free ⟨"a"⟩)) (.box (.lit (.int .u32)))), ("x", .bot (.lit (.int .u32))),
      (outVar, .lit (.int .u32))]⟩ : Env) _ _
    apply seqF
    · refine ReorgF.trans (Ω₁ := ?Ωe) (ReorgF.endLifetimes (Α := {⟨"a"⟩}) ?nf ?ea ?el rfl)
        (ReorgF.subtype (Ω' := ⟨[("s", .bot (.shrBorrow none (.lit (.int .u32)))),
          ("r", .bot (.shrBorrow none (.box (.lit (.int .u32))))),
          ("b", .box (.lit (.int .u32))), ("x", .bot (.lit (.int .u32))), (outVar, .lit (.int .u32))]⟩) ?sb ?vl)
      case el => rw [killSet_eq_killSetB]; bc_solve
      case nf => simp only [NoOutliveFrozen, killSet_eq_killSetB, LftLive, LftFrozen]; bc_decide
      case ea => rw [killSet_eq_killSetB]; bc_solve
      case sb => exact Env.Subtype.iff_forall₂.mpr (by bc_solve)
      case vl => bc_solve
    · exact .free rfl (.base rfl rfl rfl rfl (.base rfl rfl)) (by bc_solve) .refl (.base rfl rfl rfl (.empty rfl)) rfl
    exact retF .refl
  case fin =>
    intro o ho
    simp only [Set.mem_singleton_iff] at ho
    subst ho
    refine ⟨_, _, rfl, ?_, ⟨_, rfl, .refl⟩, ?_, rfl⟩
    · intro x τ h
      simp at h
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ⟨_, rfl⟩
    · bc_solve

theorem p13_frag [BorrowCheck.BL.Adts] : P13.decls.FragChecks := by
  refine ⟨p13_wf, fun f f_d hf => ?_⟩
  have : f_d = P13.Fn.main := by
    simp [DeclCtx.HasFunDecl, List.find?] at hf
    split at hf <;> simp_all
  subst this
  exact (p13_main_frag _).plain

theorem p13_init {v : UInt32} {S_e : PL.State}
    (h : PL.AllocFrame ⟨∅, []⟩ [(outVar, PL.Value.bot (.lit (.int .u32))), ("x", .lit (.int .u32 v.toBitVec)),
      ("b", .bot (.box (.lit (.int .u32)))), ("r", .bot (.shrBorrow (some (.free ⟨"a"⟩)) (.box (.lit (.int .u32))))),
      ("s", .bot (.shrBorrow (some (.free ⟨"a"⟩)) (.lit (.int .u32))))].reverse S_e) :
    PL.ProgramInit P13.decls "main" v S_e P13.Fn.main.body :=
  .init rfl rfl rfl rfl rfl rfl (by simp) h rfl

/-- `P13` (a box shared, its content re-borrowed through the reference and the box, then freed) started from its
    frame is safe and returns a `u32`. -/
theorem p13_safe {v : UInt32} {S_e : PL.State}
    (h : PL.AllocFrame ⟨∅, []⟩ [(outVar, PL.Value.bot (.lit (.int .u32))), ("x", .lit (.int .u32 v.toBitVec)),
      ("b", .bot (.box (.lit (.int .u32)))), ("r", .bot (.shrBorrow (some (.free ⟨"a"⟩)) (.box (.lit (.int .u32))))),
      ("s", .bot (.shrBorrow (some (.free ⟨"a"⟩)) (.lit (.int .u32))))].reverse S_e) :
    PL.Safe P13.decls (PL.Cfg.init P13.Fn.main.body, S_e) ∧
      ∀ r S', PL.Steps P13.decls (PL.Cfg.init P13.Fn.main.body, S_e) (⟨.fin (.res r), []⟩, S') →
        r = .return ∧ ∃ v' : UInt32, PL.EvalOp P13.decls S' (.move outPlace) (.lit (.int .u32 v'.toBitVec)) :=
  AdequacyI.bc_sound_frag_closed P13.decls p13_wf (@p13_frag (Adts.ofDeclsNom P13.decls)) (p13_init h)

end BorrowCheck.BL.FragProg
