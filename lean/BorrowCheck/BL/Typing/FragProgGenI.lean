import BorrowCheck.BC.Syntax.Elab
import BorrowCheck.BC.Tactics.WellFormed
import BorrowCheck.BL.Typing.FragTac.Tactic
import BorrowCheck.BL.Typing.AdequacyGenI
import BorrowCheck.BL.Typing.FragProgI

set_option linter.concreteInstances false

/-! Programs through the general entry `bc_sound_frag_entryT_closed`: a type parameter, a tuple output, a box
    output; a reference input and output through a caller and `bc_sound_frag_closed`. -/

crate BorrowCheck.BL.FragProgGen.G1 begin
  fn id<T: Move>(x: T) -> T {
    @out = move x;
    return;
  }
end

crate BorrowCheck.BL.FragProgGen.G2 begin
  fn pair(x: u32) -> (u32, u32) {
    @out = (copy x, copy x);
    return;
  }
end

crate BorrowCheck.BL.FragProgGen.G3 begin
  fn mk(x: u32) -> Box<u32> {
    @out = Box::new(move x);
    return;
  }
end

crate BorrowCheck.BL.FragProgGen.G4 begin
  fn pick<'a>(x: &'a u32) -> &'a u32 {
    @out = move x;
    return;
  }

  fn main(y: u32) -> u32 {
    let p: &'a u32;
    let r: &'a u32;

    p = &y;
    r = pick::<'a>(move p);
    @out = copy *r;
    return;
  }
end

namespace BorrowCheck.BL.FragProgGen

open BorrowCheck.BC BorrowCheck.BC.Tactics.Frag BorrowCheck.BL.AdequacyI

theorem g1_wf : G1.decls.WellFormed := by bc_wf

theorem g1_frag : G1.decls.FragChecks := by
  bcf_frag_checks using g1_wf
  bcf_run

theorem g2_wf : G2.decls.WellFormed := by bc_wf

theorem g2_frag : G2.decls.FragChecks := by
  bcf_frag_checks using g2_wf
  bcf_run

theorem g3_wf : G3.decls.WellFormed := by bc_wf

theorem g3_frag : G3.decls.FragChecks := by
  bcf_frag_checks using g3_wf
  bcf_run

theorem g4_wf : G4.decls.WellFormed := by bc_wf

theorem g4_frag : G4.decls.FragChecks := by
  bcf_frag_checks using g4_wf
  · bcf_run
  · bcf_fresh 'a
    bcf_step with 'a 'a
    bcf_step
    bcf_step
    bcf_end 'a
    bcf_clean
    bcf_run

/-- What the general entry gives for a run started at `f` with type arguments `τs`. -/
abbrev TopOk (D : DeclCtx) (f : String) (τs : List Ty) (S_e : PL.State) (b : Block) : Prop :=
  PL.Safe D (PL.Cfg.init b, S_e) ∧
    ∀ r S', PL.Steps D (PL.Cfg.init b, S_e) (⟨.fin (.res r), []⟩, S') →
      r = .return ∧ ∃ f_d v, D.HasFunDecl f f_d ∧ PL.EvalOp D S' (.move outPlace) v ∧
        OutVal D (f_d.output.subst (f_d.substParams (f_d.lifetimes.map some) τs)) v

theorem g1_init {τ : Ty} {v : PL.Value} {S_e : PL.State} (hlive : ∀ Γ, Ty.LiveLifetimes Γ τ)
    (hwf : Ty.WellFormed G1.decls .empty τ) (hmove : τ.Moveable G1.decls .empty) (hsy : τ.symbolicIds = ∅)
    (hv : DataVal G1.decls v τ)
    (h : PL.AllocFrame ⟨∅, []⟩ (callVars G1.Fn.id (G1.Fn.id.substParams [] [τ]) [v]).reverse S_e) :
    ProgramInitT G1.decls "id" [τ] [v] S_e (Block.subst (G1.Fn.id.substParams [] [τ]) G1.Fn.id.body) := by
  have hf : G1.decls.HasFunDecl "id" G1.Fn.id := rfl
  have e : Ty.subst (G1.Fn.id.substParams [] [τ]) G1.Fn.id.inputs[0].2 = τ := by
    show Ty.subst _ (.var "T") = _
    simp only [Ty.subst]
    rfl
  have one : ∀ j, j < [τ].length → j = 0 := fun j hj => by simpa using hj
  refine .init (g1_wf.funDecl hf) hf rfl ?_ ?_ ?_ ?_ ?_ ?_ rfl rfl ?_ h rfl
  · intro j hj; obtain rfl := one j hj; exact hlive _
  · intro j hj; obtain rfl := one j hj; exact hwf
  · intro j hj _; obtain rfl := one j hj; exact hmove
  · intro j hj hc; obtain rfl := one j hj; exact absurd hc (by decide)
  · intro j hj hc; obtain rfl := one j hj; exact absurd hc (by decide)
  · intro j hj; obtain rfl := one j hj; exact hsy
  · intro k h₁ _
    obtain rfl : k = 0 := by simpa using h₁
    change DataVal _ v (Ty.subst (G1.Fn.id.substParams [] [τ]) G1.Fn.id.inputs[0].2)
    rw [e]
    exact hv

/-- `id<T: Move>` at `[u32]`. -/
theorem g1_u32 {v : UInt32} {S_e : PL.State}
    (h : PL.AllocFrame ⟨∅, []⟩ (callVars G1.Fn.id (G1.Fn.id.substParams [] [.lit (.int .u32)])
      [.lit (.int .u32 v.toBitVec)]).reverse S_e) :
    TopOk G1.decls "id" [.lit (.int .u32)] S_e (Block.subst (G1.Fn.id.substParams [] [.lit (.int .u32)]) G1.Fn.id.body) :=
  bc_sound_frag_entryT_closed G1.decls g1_frag
    (g1_init (fun _ => by simp [Ty.LiveLifetimes, Ty.allLifetimes]) (by bc_solve) (by bc_solve) (by simp [Ty.symbolicIds])
      (.lit (.inl rfl)) h)

/-- `id<T: Move>` at `[(u32, bool)]`. -/
theorem g1_tuple {v : UInt32} {c : Bool} {S_e : PL.State}
    (h : PL.AllocFrame ⟨∅, []⟩ (callVars G1.Fn.id (G1.Fn.id.substParams [] [.tuple [.lit (.int .u32), .lit .bool]])
      [.tuple [.lit (.int .u32 v.toBitVec), .lit (.bool c)]]).reverse S_e) :
    TopOk G1.decls "id" [.tuple [.lit (.int .u32), .lit .bool]] S_e
      (Block.subst (G1.Fn.id.substParams [] [.tuple [.lit (.int .u32), .lit .bool]]) G1.Fn.id.body) :=
  bc_sound_frag_entryT_closed G1.decls g1_frag
    (g1_init (fun _ => by simp [Ty.LiveLifetimes, Ty.allLifetimes]) (by bc_solve) (by bc_solve) (by simp [Ty.symbolicIds])
      (.tuple rfl fun i h₁ _ => by
        obtain rfl | rfl : i = 0 ∨ i = 1 := by simp at h₁; omega
        · exact .lit (.inl rfl)
        · exact .lit (.inl rfl)) h)

/-- `pair(x: u32) -> (u32, u32)`: a tuple output. -/
theorem g2_pair {v : UInt32} {S_e : PL.State}
    (h : PL.AllocFrame ⟨∅, []⟩ (callVars G2.Fn.pair ⟨some, Ty.var⟩ [.lit (.int .u32 v.toBitVec)]).reverse S_e) :
    TopOk G2.decls "pair" [] S_e G2.Fn.pair.body := by
  have hf : G2.decls.HasFunDecl "pair" G2.Fn.pair := rfl
  refine bc_sound_frag_entryT_closed G2.decls g2_frag (.init (g2_wf.funDecl hf) hf rfl (by simp) (by simp) (by simp)
    (by simp) (by simp) (by simp) (substParams_tyVars_nil rfl _).symm rfl (fun k h₁ _ => ?_) h (Block.subst_id _).symm)
  obtain rfl : k = 0 := by simpa using h₁
  rw [Ty.subst_id]
  exact .lit (.inl rfl)

/-- `mk(x: u32) -> Box<u32>`: a box output. -/
theorem g3_mk {v : UInt32} {S_e : PL.State}
    (h : PL.AllocFrame ⟨∅, []⟩ (callVars G3.Fn.mk ⟨some, Ty.var⟩ [.lit (.int .u32 v.toBitVec)]).reverse S_e) :
    TopOk G3.decls "mk" [] S_e G3.Fn.mk.body := by
  have hf : G3.decls.HasFunDecl "mk" G3.Fn.mk := rfl
  refine bc_sound_frag_entryT_closed G3.decls g3_frag (.init (g3_wf.funDecl hf) hf rfl (by simp) (by simp) (by simp)
    (by simp) (by simp) (by simp) (substParams_tyVars_nil rfl _).symm rfl (fun k h₁ _ => ?_) h (Block.subst_id _).symm)
  obtain rfl : k = 0 := by simpa using h₁
  rw [Ty.subst_id]
  exact .lit (.inl rfl)

/-- `pick<'a>(x: &'a u32) -> &'a u32`, a reference input and output, through a caller `main(u32) -> u32` and
    `bc_sound_frag_closed`. -/
theorem g4_safe {v : UInt32} {S_e : PL.State}
    (h : PL.AllocFrame ⟨∅, []⟩ [(outVar, PL.Value.bot (.lit (.int .u32))), ("y", .lit (.int .u32 v.toBitVec)),
      ("p", .bot (.shrBorrow (some (.free ⟨"a"⟩)) (.lit (.int .u32)))),
      ("r", .bot (.shrBorrow (some (.free ⟨"a"⟩)) (.lit (.int .u32))))].reverse S_e) :
    PL.Safe G4.decls (PL.Cfg.init G4.Fn.main.body, S_e) ∧
      ∀ r S', PL.Steps G4.decls (PL.Cfg.init G4.Fn.main.body, S_e) (⟨.fin (.res r), []⟩, S') →
        r = .return ∧ ∃ v' : UInt32, PL.EvalOp G4.decls S' (.move outPlace) (.lit (.int .u32 v'.toBitVec)) :=
  bc_sound_frag_closed G4.decls g4_wf g4_frag
    (show PL.ProgramInit G4.decls "main" v S_e G4.Fn.main.body from .init rfl rfl rfl rfl rfl rfl (by simp) h rfl)

end BorrowCheck.BL.FragProgGen
