import BorrowCheck.LLBCA.Proofs.RetargetLinks
import BorrowCheck.LLBCA.Proofs.Sim.Rvalue.SharedAccess
import BorrowCheck.LLBCA.Proofs.Sim.Operand.Exact

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

theorem Env.AnonDroppable.write_place_noShrDeref {Γ : LftCtx}
    {Ω Ω' : Env} {p : BC.Place} {v nv : Value} {π : BC.Path}
    (hdrop : Env.AnonDroppable Γ Ω)
    (hpl : Place Ω p .noShrDeref v π)
    (hwr : EnvWrite Ω π nv Ω') :
    Env.AnonDroppable Γ Ω' := by
  cases hpl with
  | base hfind hlook hpe =>
      obtain ⟨Pi, hpath, hread⟩ := placeEval_shared_read hpe rfl
      cases hwr with
      | @base old out hlook_w hwrite hΩ =>
          subst hΩ
          simp only [List.nil_append] at hpath
          obtain ⟨rfl, rfl⟩ := hpath
          obtain ⟨⟨b, old⟩, hget, hval⟩ := Option.map_eq_some_iff.mp hlook
          subst hval
          have hb : b.binder = .named p.var := by
            rw [Env.findVarPos, List.findIdx?_eq_some_iff_getElem] at hfind
            obtain ⟨hlt, hp, _⟩ := hfind
            have hentry :=
              Option.some.inj ((List.getElem?_eq_getElem hlt).symm.trans hget)
            rw [hentry] at hp
            simpa using hp
          intro b' v' hmem hAnon
          exact (Env.AnonDroppable.update_named (new := out) hdrop hget hb)
            hmem hAnon

theorem EnvWrite.read_written {Ω Ω' : Env} {π : BC.Path} {v : Value}
    (hwr : EnvWrite Ω π v Ω') : EnvRead Ω' π v := by
  cases hwr with
  | base hlook hwrite hΩ =>
      subst hΩ
      exact EnvRead.base (Env.lookup_update_self hlook)
        (Write.readback hwrite)

theorem Env.VmlTyped.consAnon_shrBorrow {Γ : LftCtx} {Ω : Env}
    {ℓ : LoanId} {P : Projs} {β : Lifetime} {τ_c : BC.Value}
    (hvml : Env.VmlTyped Γ Ω) :
    Env.VmlTyped Γ (Env.consAnon (.shrBorrow ℓ P β τ_c) Ω) := by
  intro π α v τ hread
  obtain ⟨i, Q⟩ := π
  cases i with
  | zero =>
      rw [consAnon_envRead_zero] at hread
      cases hread <;> simp_all
  | succ i =>
      rw [consAnon_envRead_succ] at hread
      exact hvml hread

theorem wf_consAnon_freshShrBorrow {Γ : LftCtx} {Ω Ω' : Env}
    {π : BC.Path} {v_l : Value} {ℓ : LoanId} {α β : Lifetime}
    {τ_l τ_c : BC.Value}
    (hwf : Env.WellFormed Γ Ω')
    (hwr : EnvWrite Ω π (.shrLoan ℓ α v_l) Ω')
    (hαβ : BC.LftGe Γ α β)
    (hto_l : ToBC v_l τ_l)
    (hss : BC.SharedSubtype Γ τ_l τ_c)
    (hal : Value.AllLive Γ (.shrBorrow ℓ [] β τ_c)) :
    Env.WellFormed Γ (Env.consAnon (.shrBorrow ℓ [] β τ_c) Ω') := by
  apply wf_consAnon_shrBorrow_existing hwf hal
  exact ⟨π, α, v_l, v_l, hwr.read_written, hαβ,
    Read.base rfl rfl, ⟨τ_l, hto_l, hss⟩⟩

theorem sharedLoan_write_preserves {Γ : LftCtx} {Ω Ω' : Env}
    {p : BC.Place} {π : BC.Path} {v_a v_l : Value}
    {ℓ : LoanId} {α : Lifetime} {τ_a τ_l : BC.Value}
    (hwf : Env.WellFormed Γ Ω)
    (hvml : Env.VmlTyped Γ Ω)
    (hpl : Place Ω p .noShrDeref v_a π)
    (hto_a : ToBC v_a τ_a)
    (hα : BC.LftLive Γ α)
    (hsub : Subtype Γ Ω.loanSet v_a v_l)
    (hto_l : ToBC v_l τ_l)
    (hal_l : Value.AllLive Γ v_l)
    (hwt_l : WellTyped Γ v_l)
    (hvml_l : v_l.VmlTyped Γ)
    (hlinked_l : v_l.SharedBorrowLinked Γ Ω)
    (hwr : EnvWrite Ω π (.shrLoan ℓ α v_l) Ω') :
    Env.WellFormed Γ Ω' ∧ Env.VmlTyped Γ Ω' := by
  /- The remaining relocation proof classifies reads around the noShrDeref write path.
     Old disjoint witnesses are preserved; reads below the replaced path come from `v_l`;
     ancestors retain box/mutable-borrow/shared-loan/pair wrappers. -/
  sorry

end BorrowCheck.LLBCA
