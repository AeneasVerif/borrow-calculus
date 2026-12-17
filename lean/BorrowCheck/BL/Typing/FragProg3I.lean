import BorrowCheck.BL.Typing.FragProg2I

set_option linter.concreteInstances false

/-! Concrete programs through the provenance of shared references. -/

crate BorrowCheck.BL.FragProg.P14 begin
  fn first<'a, 'b>(r: &'a (&'b mut u32, u32)) -> u32 {
    let s: &'a u32;

    s = &(*r).1;
    @out = copy *s;
    return;
  }

  fn main(x: u32) -> u32 {
    @out = move x;
    return;
  }
end

crate BorrowCheck.BL.FragProg.P15 begin
  fn first<'a, 'b>(r: &'a Box<(&'b mut u32, u32)>) -> u32 {
    let s: &'a u32;

    s = &(*(*r)).1;
    @out = copy *s;
    return;
  }

  fn main(x: u32) -> u32 {
    @out = move x;
    return;
  }
end

crate BorrowCheck.BL.FragProg.P16 begin
  enum E {
    A(u32),
    B(u32),
  }

  fn f<'a, 'b>(r: &'a &'b E) -> u32 {
    match *(*r) {
      E::A => {
        @out = copy (*(*r) as E::A).0;
        return;
      }
      E::B => {
        @out = copy (*(*r) as E::B).0;
        return;
      }
    }
  }

  fn main(x: u32) -> u32 {
    @out = move x;
    return;
  }
end

crate BorrowCheck.BL.FragProg.P17 begin
  enum E {
    A(u32),
    B(u32),
  }

  fn f<'a, 'b>(r: &'a &'b E) -> u32 {
    match *(*r) {
      E::A => {
        @out = copy (*(*r) as E::A).0;
        return;
      }
      E::B => {
        @out = copy (*(*r) as E::B).0;
        return;
      }
    }
  }

  fn main(x: u32) -> u32 {
    let e: E;
    let p: &'b E;
    let q: &'a &'b E;

    e = E::A(move x);
    p = &e;
    q = &p;
    @out = f::<'a, 'b>(move q);
    return;
  }
end

namespace BorrowCheck.BL.FragProg

open BorrowCheck.BC BorrowCheck.BC.Tactics

theorem p14_wf : P14.decls.WellFormed := by bc_wf

/-- `first` re-borrows a field of a tuple that is not firm (it holds a mutable borrow) through a shared reference:
    `Field-Tuple` at `deref β` with no condition. -/
theorem p14_first_frag [BorrowCheck.BL.Adts] (hwf : P14.Fn.first.WellFormed P14.decls) :
    P14.Fn.first.BorrowChecksF P14.decls hwf := by
  refine ⟨?Out, ?blk, ?fin⟩
  case blk =>
    apply seqF .refl
    · refine .assign rfl (.shrBorrowBorrow (α := ⟨"a"⟩) (β := ⟨"a"⟩) (τ := .lit (.int .u32)) (P := [.tupleField 1]) rfl
        (.base rfl rfl rfl rfl (.base rfl rfl)) ?_ .refl (.fieldTuple rfl rfl rfl (by simp) (.base rfl rfl)) ?_ rfl)
        (.base rfl rfl rfl rfl (.base rfl rfl)) (.bot rfl)
        (.symm (.bot rfl .refl)) (.base rfl rfl rfl (.empty rfl)) rfl
      · simp only [LftLive]; bc_decide
      · bc_solve
    apply seqF .refl
    · exact .assign rfl (.op rfl (.copy rfl
        (.base rfl rfl rfl rfl (.derefShrBorrow rfl rfl rfl (.base rfl rfl) (.inl rfl)))
        (.lit rfl rfl))) (.base rfl rfl rfl rfl (.base rfl rfl)) (.bot rfl)
        (.symm (.bot rfl .refl)) (.base rfl rfl rfl (.empty rfl)) rfl
    refine retF (ReorgF.subtype (Ω' := ⟨[("s", .bot (.shrBorrow (some (.free ⟨"a"⟩)) (.lit (.int .u32)))),
      ("r", .bot (.shrBorrow (some (.free ⟨"a"⟩)) (.tuple [.mutBorrow (some (.free ⟨"b"⟩)) (.lit (.int .u32))
        (.lit (.int .u32)), .lit (.int .u32)]))), (outVar, .lit (.int .u32))]⟩) ?sb ?vl)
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

theorem p14_main_frag [BorrowCheck.BL.Adts] (hwf : P14.Fn.main.WellFormed P14.decls) :
    P14.Fn.main.BorrowChecksF P14.decls hwf := by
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

theorem p14_frag [BorrowCheck.BL.Adts] : P14.decls.FragChecks := by
  refine ⟨p14_wf, fun f f_d hf => ?_⟩
  have : f_d = P14.Fn.first ∨ f_d = P14.Fn.main := by
    simp [DeclCtx.HasFunDecl, List.find?] at hf
    split at hf <;> simp_all
    split at hf <;> simp_all
  rcases this with rfl | rfl
  · exact (p14_first_frag _).plain
  · exact (p14_main_frag _).plain

theorem p14_init {v : UInt32} {S_e : PL.State}
    (h : PL.AllocFrame ⟨∅, []⟩ [(outVar, PL.Value.bot (.lit (.int .u32))), ("x", .lit (.int .u32 v.toBitVec))].reverse S_e) :
    PL.ProgramInit P14.decls "main" v S_e P14.Fn.main.body :=
  .init rfl rfl rfl rfl rfl rfl (by simp) h rfl

/-- `P14` (every function, among them `first`, in the fragment) started from its frame is safe and returns a
    `u32`. -/
theorem p14_safe {v : UInt32} {S_e : PL.State}
    (h : PL.AllocFrame ⟨∅, []⟩ [(outVar, PL.Value.bot (.lit (.int .u32))), ("x", .lit (.int .u32 v.toBitVec))].reverse S_e) :
    PL.Safe P14.decls (PL.Cfg.init P14.Fn.main.body, S_e) ∧
      ∀ r S', PL.Steps P14.decls (PL.Cfg.init P14.Fn.main.body, S_e) (⟨.fin (.res r), []⟩, S') →
        r = .return ∧ ∃ v' : UInt32, PL.EvalOp P14.decls S' (.move outPlace) (.lit (.int .u32 v'.toBitVec)) :=
  AdequacyI.bc_sound_frag_closed P14.decls p14_wf (@p14_frag (Adts.ofDeclsNom P14.decls)) (p14_init h)


theorem p15_wf : P15.decls.WellFormed := by bc_wf

/-- `first` re-borrows a field of a boxed tuple that is not firm (it holds a mutable borrow) through a shared reference:
    `Deref-Box` at `deref β` on a solid pointee head. -/
theorem p15_first_frag [BorrowCheck.BL.Adts] (hwf : P15.Fn.first.WellFormed P15.decls) :
    P15.Fn.first.BorrowChecksF P15.decls hwf := by
  refine ⟨?Out, ?blk, ?fin⟩
  case blk =>
    apply seqF .refl
    · refine .assign rfl (.shrBorrowBorrow (α := ⟨"a"⟩) (β := ⟨"a"⟩) (τ := .lit (.int .u32)) (P := [.deref, .tupleField 1]) rfl
        (.base rfl rfl rfl rfl (.base rfl rfl)) ?_ .refl (.derefBox rfl rfl rfl (.fieldTuple rfl rfl rfl (by simp) (.base rfl rfl))) ?_ rfl)
        (.base rfl rfl rfl rfl (.base rfl rfl)) (.bot rfl)
        (.symm (.bot rfl .refl)) (.base rfl rfl rfl (.empty rfl)) rfl
      · simp only [LftLive]; bc_decide
      · bc_solve
    apply seqF .refl
    · exact .assign rfl (.op rfl (.copy rfl
        (.base rfl rfl rfl rfl (.derefShrBorrow rfl rfl rfl (.base rfl rfl) (.inl rfl)))
        (.lit rfl rfl))) (.base rfl rfl rfl rfl (.base rfl rfl)) (.bot rfl)
        (.symm (.bot rfl .refl)) (.base rfl rfl rfl (.empty rfl)) rfl
    refine retF (ReorgF.subtype (Ω' := ⟨[("s", .bot (.shrBorrow (some (.free ⟨"a"⟩)) (.lit (.int .u32)))),
      ("r", .bot (.shrBorrow (some (.free ⟨"a"⟩)) (.box (.tuple [.mutBorrow (some (.free ⟨"b"⟩)) (.lit (.int .u32))
        (.lit (.int .u32)), .lit (.int .u32)])))), (outVar, .lit (.int .u32))]⟩) ?sb ?vl)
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

theorem p15_main_frag [BorrowCheck.BL.Adts] (hwf : P15.Fn.main.WellFormed P15.decls) :
    P15.Fn.main.BorrowChecksF P15.decls hwf := by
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

theorem p15_frag [BorrowCheck.BL.Adts] : P15.decls.FragChecks := by
  refine ⟨p15_wf, fun f f_d hf => ?_⟩
  have : f_d = P15.Fn.first ∨ f_d = P15.Fn.main := by
    simp [DeclCtx.HasFunDecl, List.find?] at hf
    split at hf <;> simp_all
    split at hf <;> simp_all
  rcases this with rfl | rfl
  · exact (p15_first_frag _).plain
  · exact (p15_main_frag _).plain

theorem p15_init {v : UInt32} {S_e : PL.State}
    (h : PL.AllocFrame ⟨∅, []⟩ [(outVar, PL.Value.bot (.lit (.int .u32))), ("x", .lit (.int .u32 v.toBitVec))].reverse S_e) :
    PL.ProgramInit P15.decls "main" v S_e P15.Fn.main.body :=
  .init rfl rfl rfl rfl rfl rfl (by simp) h rfl

/-- `P15` (every function, among them `first`, in the fragment) started from its frame is safe and returns a
    `u32`. -/
theorem p15_safe {v : UInt32} {S_e : PL.State}
    (h : PL.AllocFrame ⟨∅, []⟩ [(outVar, PL.Value.bot (.lit (.int .u32))), ("x", .lit (.int .u32 v.toBitVec))].reverse S_e) :
    PL.Safe P15.decls (PL.Cfg.init P15.Fn.main.body, S_e) ∧
      ∀ r S', PL.Steps P15.decls (PL.Cfg.init P15.Fn.main.body, S_e) (⟨.fin (.res r), []⟩, S') →
        r = .return ∧ ∃ v' : UInt32, PL.EvalOp P15.decls S' (.move outPlace) (.lit (.int .u32 v'.toBitVec)) :=
  AdequacyI.bc_sound_frag_closed P15.decls p15_wf (@p15_frag (Adts.ofDeclsNom P15.decls)) (p15_init h)

theorem p16_wf : P16.decls.WellFormed := by bc_wf

theorem p16_firmDecls : P16.decls.FirmDecls := by
  intro T T_d h n υ hυ
  simp [DeclCtx.HasTypeDecl] at h
  obtain ⟨rfl, rfl⟩ := h
  simp [TypeDecl.ctor, Constructor.types] at hυ
  rcases n with _ | _ | n <;> simp at hυ <;> subst hυ <;> simp [Ty.FirmField]

theorem p16_firmE {Γ : LftCtx} : Ty.FirmTy P16.decls Γ (.adt "E" [] []) :=
  .adt (αs := []) rfl rfl (by simp) p16_firmDecls (by simp) (by simp)

/-- The environment of `f` once the scrutinee is narrowed to the constructor `k`. -/
abbrev p16Ω (k : Nat) : Env := ⟨[("r", .shrBorrow (some (.free ⟨"a"⟩)) (.shrBorrow (some (.free ⟨"b"⟩))
  (.cons "E" k [] [.lit (.int .u32)]))), (outVar, .bot (.lit (.int .u32)))]⟩

/-- The final environment of both branches of `f`. -/
abbrev p16Fin (k : Nat) : Env := ⟨[("r", .bot (.shrBorrow (some (.free ⟨"a"⟩)) (.shrBorrow (some (.free ⟨"b"⟩))
  (.cons "E" k [] [.lit (.int .u32)])))), (outVar, .lit (.int .u32))]⟩

theorem p16_branch [BorrowCheck.BL.Adts] (k : Nat) (hk : k < 2) :
    EvalBlockF P16.decls P16.Fn.f.tyVarCtx P16.Fn.f.lftCtx (p16Ω k)
      [.assign outPlace (.op (.copy ⟨"r", [.deref, .deref, .consField "E" k 0]⟩)), .return]
      {.state .return P16.Fn.f.lftCtx (p16Fin k)} := by
  obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
  all_goals
    apply seqF .refl
    · refine .assign rfl (.op rfl (.copy rfl
        (.base rfl rfl rfl rfl (.derefShrBorrow rfl rfl rfl (.derefShrBorrow rfl rfl rfl
          (.fieldCons rfl rfl rfl (by simp) (.base rfl rfl)) (.inl rfl)) (.inl rfl)))
        (.lit rfl rfl))) (.base rfl rfl rfl rfl (.base rfl rfl)) (.bot rfl)
        (.symm (.bot rfl .refl)) (.base rfl rfl rfl (.empty rfl)) rfl
    refine retF (ReorgF.subtype (Ω' := p16Fin _) ?sb ?vl)
    case sb => exact Env.Subtype.iff_forall₂.mpr (by bc_solve)
    case vl => bc_solve

theorem p16_f_frag [BorrowCheck.BL.Adts] (hwf : P16.Fn.f.WellFormed P16.decls) :
    P16.Fn.f.BorrowChecksF P16.decls hwf := by
  refine ⟨{.state .return P16.Fn.f.lftCtx (p16Fin 0), .state .return P16.Fn.f.lftCtx (p16Fin 1)}, ?blk, ?fin⟩
  case blk =>
    refine .seq (cont := fun o _ => {o}) rfl .refl
      (.matchAdt (T_d := P16.Ty.E) (αs := []) (π := ⟨0, [.deref, .deref]⟩)
        (Out := {Outcome.state .return P16.Fn.f.lftCtx (p16Fin 0), Outcome.state .return P16.Fn.f.lftCtx (p16Fin 1)})
        (Ωs := fun k _ => p16Ω k)
        (Outs := fun k _ => {Outcome.state .return P16.Fn.f.lftCtx (p16Fin k)})
        rfl (.base rfl rfl rfl rfl (.derefShrBorrow rfl rfl rfl (.derefShrBorrow rfl rfl rfl (.base rfl rfl) (.inl rfl)) (.inl rfl)))
        rfl ?hk ?hcov rfl (fun k hk => ?wr) (fun k hk => ?br) (fun k hk => ?sub))
      (fun o ho Γ_o Ω_o e => by subst e; simp at ho) (fun _ _ _ => rfl) (by ext; simp; tauto)
    case hk =>
      intro k hk
      have h2 : P16.Ty.E.constructors.length = 2 := rfl
      simp [PartialMap.ofList] at hk
      omega
    case hcov =>
      intro n hn
      have h2 : P16.Ty.E.constructors.length = 2 := rfl
      simp [PartialMap.ofList]
      omega
    case wr =>
      have hk2 : k < 2 := by simp [PartialMap.ofList] at hk; omega
      obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
      all_goals
        refine .base rfl rfl rfl (.shrBorrow (α := some ⟨"a"⟩) rfl rfl rfl (.shrBorrow (α := some ⟨"b"⟩) rfl rfl rfl ?_))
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
      · exact p16_branch 0 (by decide)
      · exact p16_branch 1 (by decide)
  case fin =>
    intro o ho
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ho
    rcases ho with rfl | rfl
    all_goals
      refine ⟨_, _, rfl, ?_, ⟨_, rfl, .refl⟩, ?_, rfl⟩
      · intro x τ h
        simp at h
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ⟨_, rfl⟩
      · bc_solve

theorem p16_main_frag [BorrowCheck.BL.Adts] (hwf : P16.Fn.main.WellFormed P16.decls) :
    P16.Fn.main.BorrowChecksF P16.decls hwf := by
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

theorem p16_frag [BorrowCheck.BL.Adts] : P16.decls.FragChecks := by
  refine ⟨p16_wf, fun f f_d hf => ?_⟩
  have : f_d = P16.Fn.f ∨ f_d = P16.Fn.main := by
    simp [DeclCtx.HasFunDecl, List.find?] at hf
    split at hf <;> simp_all
    split at hf <;> simp_all
  rcases this with rfl | rfl
  · exact (p16_f_frag _).plain
  · exact (p16_main_frag _).plain

theorem p16_init {v : UInt32} {S_e : PL.State}
    (h : PL.AllocFrame ⟨∅, []⟩ [(outVar, PL.Value.bot (.lit (.int .u32))), ("x", .lit (.int .u32 v.toBitVec))].reverse S_e) :
    PL.ProgramInit P16.decls "main" v S_e P16.Fn.main.body :=
  .init rfl rfl rfl rfl rfl rfl (by simp) h rfl

/-- `P16` (every function, among them `f`, a `match` through two shared references, in the fragment) started from its frame is safe and returns a
    `u32`. -/
theorem p16_safe {v : UInt32} {S_e : PL.State}
    (h : PL.AllocFrame ⟨∅, []⟩ [(outVar, PL.Value.bot (.lit (.int .u32))), ("x", .lit (.int .u32 v.toBitVec))].reverse S_e) :
    PL.Safe P16.decls (PL.Cfg.init P16.Fn.main.body, S_e) ∧
      ∀ r S', PL.Steps P16.decls (PL.Cfg.init P16.Fn.main.body, S_e) (⟨.fin (.res r), []⟩, S') →
        r = .return ∧ ∃ v' : UInt32, PL.EvalOp P16.decls S' (.move outPlace) (.lit (.int .u32 v'.toBitVec)) :=
  AdequacyI.bc_sound_frag_closed P16.decls p16_wf (@p16_frag (Adts.ofDeclsNom P16.decls)) (p16_init h)

theorem p17_wf : P17.decls.WellFormed := by bc_wf

theorem p17_firmDecls : P17.decls.FirmDecls := by
  intro T T_d h n υ hυ
  simp [DeclCtx.HasTypeDecl] at h
  obtain ⟨rfl, rfl⟩ := h
  simp [TypeDecl.ctor, Constructor.types] at hυ
  rcases n with _ | _ | n <;> simp at hυ <;> subst hυ <;> simp [Ty.FirmField]

theorem p17_firmE {Γ : LftCtx} : Ty.FirmTy P17.decls Γ (.adt "E" [] []) :=
  .adt (αs := []) rfl rfl (by simp) p17_firmDecls (by simp) (by simp)

/-- The environment of `f` once the scrutinee is narrowed to the constructor `k`. -/
abbrev p17Ω (k : Nat) : Env := ⟨[("r", .shrBorrow (some (.free ⟨"a"⟩)) (.shrBorrow (some (.free ⟨"b"⟩))
  (.cons "E" k [] [.lit (.int .u32)]))), (outVar, .bot (.lit (.int .u32)))]⟩

/-- The final environment of both branches of `f`. -/
abbrev p17Fin (k : Nat) : Env := ⟨[("r", .bot (.shrBorrow (some (.free ⟨"a"⟩)) (.shrBorrow (some (.free ⟨"b"⟩))
  (.cons "E" k [] [.lit (.int .u32)])))), (outVar, .lit (.int .u32))]⟩

theorem p17_branch [BorrowCheck.BL.Adts] (k : Nat) (hk : k < 2) :
    EvalBlockF P17.decls P17.Fn.f.tyVarCtx P17.Fn.f.lftCtx (p17Ω k)
      [.assign outPlace (.op (.copy ⟨"r", [.deref, .deref, .consField "E" k 0]⟩)), .return]
      {.state .return P17.Fn.f.lftCtx (p17Fin k)} := by
  obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
  all_goals
    apply seqF .refl
    · refine .assign rfl (.op rfl (.copy rfl
        (.base rfl rfl rfl rfl (.derefShrBorrow rfl rfl rfl (.derefShrBorrow rfl rfl rfl
          (.fieldCons rfl rfl rfl (by simp) (.base rfl rfl)) (.inl rfl)) (.inl rfl)))
        (.lit rfl rfl))) (.base rfl rfl rfl rfl (.base rfl rfl)) (.bot rfl)
        (.symm (.bot rfl .refl)) (.base rfl rfl rfl (.empty rfl)) rfl
    refine retF (ReorgF.subtype (Ω' := p17Fin _) ?sb ?vl)
    case sb => exact Env.Subtype.iff_forall₂.mpr (by bc_solve)
    case vl => bc_solve

theorem p17_f_frag [BorrowCheck.BL.Adts] (hwf : P17.Fn.f.WellFormed P17.decls) :
    P17.Fn.f.BorrowChecksF P17.decls hwf := by
  refine ⟨{.state .return P17.Fn.f.lftCtx (p17Fin 0), .state .return P17.Fn.f.lftCtx (p17Fin 1)}, ?blk, ?fin⟩
  case blk =>
    refine .seq (cont := fun o _ => {o}) rfl .refl
      (.matchAdt (T_d := P17.Ty.E) (αs := []) (π := ⟨0, [.deref, .deref]⟩)
        (Out := {Outcome.state .return P17.Fn.f.lftCtx (p17Fin 0), Outcome.state .return P17.Fn.f.lftCtx (p17Fin 1)})
        (Ωs := fun k _ => p17Ω k)
        (Outs := fun k _ => {Outcome.state .return P17.Fn.f.lftCtx (p17Fin k)})
        rfl (.base rfl rfl rfl rfl (.derefShrBorrow rfl rfl rfl (.derefShrBorrow rfl rfl rfl (.base rfl rfl) (.inl rfl)) (.inl rfl)))
        rfl ?hk ?hcov rfl (fun k hk => ?wr) (fun k hk => ?br) (fun k hk => ?sub))
      (fun o ho Γ_o Ω_o e => by subst e; simp at ho) (fun _ _ _ => rfl) (by ext; simp; tauto)
    case hk =>
      intro k hk
      have h2 : P17.Ty.E.constructors.length = 2 := rfl
      simp [PartialMap.ofList] at hk
      omega
    case hcov =>
      intro n hn
      have h2 : P17.Ty.E.constructors.length = 2 := rfl
      simp [PartialMap.ofList]
      omega
    case wr =>
      have hk2 : k < 2 := by simp [PartialMap.ofList] at hk; omega
      obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
      all_goals
        refine .base rfl rfl rfl (.shrBorrow (α := some ⟨"a"⟩) rfl rfl rfl (.shrBorrow (α := some ⟨"b"⟩) rfl rfl rfl ?_))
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
      · exact p17_branch 0 (by decide)
      · exact p17_branch 1 (by decide)
  case fin =>
    intro o ho
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ho
    rcases ho with rfl | rfl
    all_goals
      refine ⟨_, _, rfl, ?_, ⟨_, rfl, .refl⟩, ?_, rfl⟩
      · intro x τ h
        simp at h
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ⟨_, rfl⟩
      · bc_solve

theorem p17_main_frag [BorrowCheck.BL.Adts] (hwf : P17.Fn.main.WellFormed P17.decls) :
    P17.Fn.main.BorrowChecksF P17.decls hwf := by
  refine ⟨?Out, ?blk, ?fin⟩
  case blk =>
    apply seqF .refl
    · refine .assign rfl (.op rfl (.cons (T_d := P17.Ty.E) (Ωs := [_, ⟨[("q", .bot (.shrBorrow (some (.free ⟨"a"⟩))
          (.shrBorrow (some (.free ⟨"b"⟩)) (.adt "E" [] [])))), ("p", .bot (.shrBorrow (some (.free ⟨"b"⟩)) (.adt "E" [] []))),
          ("e", .bot (.adt "E" [] [])), ("x", .bot (.lit (.int .u32))), (outVar, .bot (.lit (.int .u32)))]⟩])
          (υs := [.lit (.int .u32)])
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
    apply seqF (ReorgF.trans
      (ReorgF.subtype (Ω' := ⟨[("q", .bot (.shrBorrow (some (.free ⟨"a"⟩)) (.shrBorrow (some (.free ⟨"b"⟩)) (.adt "E" [] [])))),
        ("p", .bot (.shrBorrow (some (.free ⟨"b"⟩)) (.adt "E" [] []))),
        ("e", .adt "E" [] []), ("x", .bot (.lit (.int .u32))), (outVar, .bot (.lit (.int .u32)))]⟩)
        (Env.Subtype.iff_forall₂.mpr (by bc_solve)) (by bc_solve))
      (.freshLifetime (α := ⟨"b"⟩) (LftCtx.fresh_iff.mp (by simp only [LftCtx.fresh]; bc_decide))))
    · refine .assign rfl (.shrBorrowFresh (α := ⟨"b"⟩) (β := ⟨"b"⟩) rfl (.base rfl rfl rfl rfl (.base rfl rfl)) ?_ .refl
        ?_ (.base rfl rfl rfl (.empty rfl)) rfl)
        (.base rfl rfl rfl rfl (.base rfl rfl)) (.bot rfl)
        (.symm (.bot rfl .refl)) (.base rfl rfl rfl (.empty rfl)) rfl
      · simp only [LftLive]; bc_decide
      · bc_solve
    apply seqF (.freshLifetime (α := ⟨"a"⟩) (LftCtx.fresh_iff.mp (by simp only [LftCtx.fresh]; bc_decide)))
    · refine .assign rfl (.shrBorrowFresh (α := ⟨"a"⟩) (β := ⟨"a"⟩) rfl (.base rfl rfl rfl rfl (.base rfl rfl)) ?_ .refl
        ?_ (.base rfl rfl rfl (.empty rfl)) rfl)
        (.base rfl rfl rfl rfl (.base rfl rfl)) (.bot rfl)
        (.symm (.bot rfl .refl)) (.base rfl rfl rfl (.empty rfl)) rfl
      · simp only [LftLive]; bc_decide
      · bc_solve
    apply seqF .refl
    · refine .call (f_d := P17.Fn.f) (Ωs := [_, ⟨[("q", .bot (.shrBorrow (some (.free ⟨"a"⟩)) (.shrBorrow (some (.free ⟨"b"⟩))
          (.adt "E" [] [])))), ("p", .shrLoan (some (.free ⟨"a"⟩)) (.shrBorrow (some (.free ⟨"b"⟩)) (.adt "E" [] []))),
          ("e", .shrLoan (some (.free ⟨"b"⟩)) (.adt "E" [] [])), ("x", .bot (.lit (.int .u32))),
          (outVar, .bot (.lit (.int .u32)))]⟩])
        (υs := [.shrBorrow (some (.free ⟨"a"⟩)) (.shrBorrow (some (.free ⟨"b"⟩)) (.adt "E" [] []))]) rfl ?hf rfl rfl rfl rfl rfl
        (fun i hi => ?live) (fun j hj => by simp at hj) (fun j hj => by simp at hj) ?hc
        (fun j hj => by simp at hj) (fun j hj => by simp at hj) (fun j hj => by simp at hj) rfl rfl rfl
        (fun k hk => ?op) (fun k hk => ?sub) rfl (.base rfl rfl rfl rfl (.base rfl rfl)) (.bot rfl)
        (.symm (.bot rfl (by simp [P17.Fn.f, Ty.subst]; exact .refl))) (.base rfl rfl rfl (.empty rfl)) rfl
      case hf => rfl
      case live =>
        have : i = 0 ∨ i = 1 := by simp at hi; omega
        rcases this with rfl | rfl <;> (simp only [LftLive]; bc_decide)
      case hc => intro c hc; simp [P17.Fn.f] at hc
      case op =>
        obtain rfl : k = 0 := by simpa using hk
        exact .move rfl (.base rfl rfl rfl rfl (.base rfl rfl)) (.shrBorrow (α := some ⟨"a"⟩) rfl) (.base rfl rfl rfl (.empty rfl))
      case sub =>
        obtain rfl : k = 0 := by simpa using hk
        bc_solve
    have eo : Ty.subst (P17.Fn.f.substParams (List.map some [⟨"a"⟩, ⟨"b"⟩]) []) P17.Fn.f.output = .lit (.int .u32) := by
      simp [P17.Fn.f, Ty.subst]
    rw [eo]
    refine retF (ReorgF.trans (Ω₁ := ?Ωe) (ReorgF.endLifetimes (Α := {⟨"a"⟩, ⟨"b"⟩}) ?nf ?ea ?el rfl)
        (ReorgF.subtype (Ω' := ⟨[("q", .bot (.shrBorrow none (.shrBorrow none (.adt "E" [] [])))),
          ("p", .bot (.shrBorrow none (.adt "E" [] []))), ("e", .bot (.adt "E" [] [])),
          ("x", .bot (.lit (.int .u32))), (outVar, .lit (.int .u32))]⟩) ?sb ?vl))
    case el => rw [killSet_eq_killSetB]; bc_solve
    case nf => simp only [NoOutliveFrozen, killSet_eq_killSetB, LftLive, LftFrozen]; bc_decide
    case ea => rw [killSet_eq_killSetB]; bc_solve
    case sb => exact Env.Subtype.iff_forall₂.mpr (by rw [killSet_eq_killSetB]; bc_solve)
    case vl => bc_solve
  case fin =>
    intro o ho
    simp only [Set.mem_singleton_iff] at ho
    subst ho
    refine ⟨_, _, rfl, ?_, ⟨_, rfl, by simp [P17.Fn.main]; exact .refl⟩, ?_, rfl⟩
    · intro x τ h
      simp at h
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ⟨_, rfl⟩
    · bc_solve


theorem p17_frag [BorrowCheck.BL.Adts] : P17.decls.FragChecks := by
  refine ⟨p17_wf, fun f f_d hf => ?_⟩
  have : f_d = P17.Fn.f ∨ f_d = P17.Fn.main := by
    simp [DeclCtx.HasFunDecl, List.find?] at hf
    split at hf <;> simp_all
    split at hf <;> simp_all
  rcases this with rfl | rfl
  · exact (p17_f_frag _).plain
  · exact (p17_main_frag _).plain

theorem p17_init {v : UInt32} {S_e : PL.State}
    (h : PL.AllocFrame ⟨∅, []⟩ [(outVar, PL.Value.bot (.lit (.int .u32))), ("x", .lit (.int .u32 v.toBitVec)),
      ("e", .bot (.adt "E" [] [])), ("p", .bot (.shrBorrow (some (.free ⟨"b"⟩)) (.adt "E" [] []))),
      ("q", .bot (.shrBorrow (some (.free ⟨"a"⟩)) (.shrBorrow (some (.free ⟨"b"⟩)) (.adt "E" [] []))))].reverse S_e) :
    PL.ProgramInit P17.decls "main" v S_e P17.Fn.main.body :=
  .init rfl rfl rfl rfl rfl rfl (by simp) h rfl

/-- `P17` (`main` builds `&'a &'b E` and calls `f`, which matches `*(*r)`) started from its frame is safe and returns
    a `u32`. -/
theorem p17_safe {v : UInt32} {S_e : PL.State}
    (h : PL.AllocFrame ⟨∅, []⟩ [(outVar, PL.Value.bot (.lit (.int .u32))), ("x", .lit (.int .u32 v.toBitVec)),
      ("e", .bot (.adt "E" [] [])), ("p", .bot (.shrBorrow (some (.free ⟨"b"⟩)) (.adt "E" [] []))),
      ("q", .bot (.shrBorrow (some (.free ⟨"a"⟩)) (.shrBorrow (some (.free ⟨"b"⟩)) (.adt "E" [] []))))].reverse S_e) :
    PL.Safe P17.decls (PL.Cfg.init P17.Fn.main.body, S_e) ∧
      ∀ r S', PL.Steps P17.decls (PL.Cfg.init P17.Fn.main.body, S_e) (⟨.fin (.res r), []⟩, S') →
        r = .return ∧ ∃ v' : UInt32, PL.EvalOp P17.decls S' (.move outPlace) (.lit (.int .u32 v'.toBitVec)) :=
  AdequacyI.bc_sound_frag_closed P17.decls p17_wf (@p17_frag (Adts.ofDeclsNom P17.decls)) (p17_init h)

end BorrowCheck.BL.FragProg
