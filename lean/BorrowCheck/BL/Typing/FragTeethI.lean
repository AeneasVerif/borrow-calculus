import BorrowCheck.BL.Typing.FragProgI

set_option linter.concreteInstances false

/-! The theorem has teeth: a program with the entry shape of the fragment's examples that BC rejects and that gets
    STUCK in PL, so `PL.Safe` is not true of every program and the hypothesis `FragChecks` of
    `bc_sound_frag_closed` is doing work. The program reads through a pointer that was never initialised. -/

crate BorrowCheck.BL.FragProg.Bad begin
  fn main(x: u32) -> u32 {
    let p: &'a u32;

    @out = copy *p;
    return;
  }
end

namespace BorrowCheck.BL.FragProg

open BorrowCheck.BC BorrowCheck.BC.Tactics

/-- The initial state of `Bad` on the input `v`: `@out` at block 0, `x` at 1, the uninitialised `p` at 2. -/
def badState (v : UInt32) : PL.State :=
  ⟨(((∅ : PL.Heap).update ⟨0⟩ (.value (.bot (.lit (.int .u32))))).update ⟨1⟩
      (.value (.lit (.int .u32 v.toBitVec)))).update ⟨2⟩ (.value (.bot (.shrBorrow (some (.free ⟨"a"⟩)) (.lit (.int .u32))))),
    [.binding "p" ⟨2⟩, .binding "x" ⟨1⟩, .binding outVar ⟨0⟩, .frame]⟩

theorem bad_alloc (v : UInt32) :
    PL.AllocFrame ⟨∅, []⟩ [(outVar, PL.Value.bot (.lit (.int .u32))), ("x", .lit (.int .u32 v.toBitVec)),
      ("p", .bot (.shrBorrow (some (.free ⟨"a"⟩)) (.lit (.int .u32))))].reverse (badState v) :=
  .cons rfl rfl (.cons rfl rfl (.cons rfl rfl (.empty rfl rfl rfl) (by simp [PL.Heap.dom]) rfl rfl rfl)
    (by simp [PL.Heap.dom, PL.Heap.update, Finmap.mem_keys]; exact Finmap.notMem_empty) rfl rfl rfl)
    (by simp [PL.Heap.dom, PL.Heap.update, Finmap.mem_keys]; exact Finmap.notMem_empty) rfl rfl rfl

theorem bad_init (v : UInt32) : PL.ProgramInit Bad.decls "main" v (badState v) Bad.Fn.main.body :=
  .init rfl rfl rfl rfl rfl rfl (by simp) (bad_alloc v) rfl

/-- In the initial state, `p` holds `⊥`: no pointer to dereference. -/
theorem bad_no_place (v : UInt32) {w : PL.Value} {π : PL.Path} :
    ¬ PL.Place Bad.decls (badState v) ⟨"p", [.deref]⟩ w π := by
  rintro ⟨e, hx, hr, he⟩
  simp only [BC.Place.mk.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  simp [badState, PL.Env.lookup] at hx
  subst hx
  obtain ⟨e, hl, hrd⟩ := hr
  simp only [PL.Path.mk.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  simp [badState, PL.Heap.lookup, PL.Heap.update] at hl
  subst hl
  cases hrd with
  | empty _ e => subst e; cases he with
    | base e => cases e
    | deref e => cases e
    | fieldTuple e => cases e
    | fieldAdt e => cases e
  | fieldTuple _ _ e => cases e
  | fieldAdt _ _ e => cases e

/-- The first statement, a read through `p`, cannot step: no rule of `Step` applies. -/
theorem bad_stuck (v : UInt32) :
    PL.Stuck Bad.decls (⟨.stmt (.assign outPlace (.op (.copy ⟨"p", [.deref]⟩))), [.seq [.return]]⟩, badState v) := by
  refine ⟨rfl, fun y h => ?_⟩
  cases h with
  | assign hrv _ _ _ =>
    cases hrv with
    | operand e hop _ =>
      cases e
      cases hop with
      | «copy» e hpl => cases e; exact bad_no_place v hpl
      | _ => simp_all
    | _ => simp_all
  | assignAbort ha => cases ha with | binOpAbort e => cases e

/-- `Bad` started from its frame is NOT safe: after one step it is stuck. -/
theorem bad_not_safe (v : UInt32) : ¬ PL.Safe Bad.decls (PL.Cfg.init Bad.Fn.main.body, badState v) :=
  fun h => h _ (Relation.ReflTransGen.single .blockSeq) (bad_stuck v)

theorem bad_wf : Bad.decls.WellFormed := by bc_wf

/-- Hence `Bad` is not in the fragment: by contraposition with `bc_sound_frag_closed`. -/
theorem bad_not_frag :
    letI : BorrowCheck.BL.Adts := Adts.ofDeclsNom Bad.decls
    ¬ Bad.decls.FragChecks := by
  intro hf
  exact bad_not_safe 0 (And.left (AdequacyI.bc_sound_frag_closed Bad.decls bad_wf hf (bad_init 0)))

end BorrowCheck.BL.FragProg
