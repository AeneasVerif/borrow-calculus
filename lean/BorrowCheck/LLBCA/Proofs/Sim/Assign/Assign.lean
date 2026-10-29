module

public import BorrowCheck.BC.EvalStatement
public import BorrowCheck.LLBCA.Proofs.Sim.Assign.AssignReloc
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.Subtype
public import BorrowCheck.LLBCA.Proofs.Sim.Operand.ConsWf
public import BorrowCheck.LLBCA.Proofs.Sim.BorrowGraph.Acyclic
public import BorrowCheck.LLBCA.Proofs.Sim.Overwritable
public import BorrowCheck.LLBCA.Proofs.Symbols
public import BorrowCheck.BC.Proofs.SymbolsCompat
public import BorrowCheck.BC.Proofs.SymbolsSubtyping
public import BorrowCheck.LLBCA.Proofs.Sim.Core.RvalueNamespace
public import BorrowCheck.LLBCA.Proofs.Sim.Rvalue.RvalueHidden

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

/-- A destination read from a namespaced environment is well formed even when
the rvalue is held outside its named bindings. -/
theorem assign_target_wellFormed_of_namespace {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω : Env} {ν : SymbolId → SymbolId} {v : Value}
    {p : BC.Place} {τ : BC.Value} {π : BC.Path}
    (hinv : Env.SimInvariant D Δ Γ [v] Ω)
    (hacc : BC.EnvAccess Γ.toBC (Ω.toBCWithSymbols ν) p .mut τ π) :
    τ.WellFormedL D Δ.toBC := by
  cases hacc with
  | @base i root Pi hfind hlook haccess hpath =>
      have hfind₀ : Ω.toBC.findVarPos p.var = some i := by
        simpa only [Env.toBCWithSymbols, BC.Env.findVarPos_substSymbols] using hfind
      cases hlook₀ : Ω.toBC.lookup i with
      | none =>
          simp only [Env.toBCWithSymbols, BC.Env.lookup_substSymbols,
            hlook₀, Option.map_none, reduceCtorEq] at hlook
      | some raw =>
          have hroot : raw.substSymbols ν = root := by
            simpa only [Env.toBCWithSymbols, BC.Env.lookup_substSymbols,
              hlook₀, Option.map_some, Option.some.injEq] using hlook
          obtain ⟨j, w, hfind_w, hlook_w, hto⟩ := Env.toBC_resolve hfind₀ hlook₀
          obtain ⟨b, hmem⟩ := Env.mem_bindings_of_lookup hlook_w
          have hw := hinv.core.wellFormedAndLive.bindingsWf (b, w)
            (mem_consAnonList_of_mem hmem)
          have hD : D.WellFormed := hinv.core.wellFormedAndLive.declsWf
          have hraw : raw.WellFormedL D Δ.toBC := hto ▸ hw.toBC
          have hrawc : raw.LCv [] := hto ▸ BC.Value.ClosedIn.toLCv (hw.weak hD).toBC_closed
          exact haccess.wellFormed (hroot ▸ hraw.substSymbols hrawc ν)

/-- Pull back the destination premises after an actual rvalue has been realized.
The replacement is its raw image; write determinism recovers the exact checking
output after renaming forward, without requiring surjectivity of the namespace. -/
theorem assign_destination_of_namespace {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω : Env} {ν : SymbolId → SymbolId} {v : Value}
    {p : BC.Place} {τ_rv τ_dest : BC.Value} {π : BC.Path} {Ω_r' : BC.Env}
    (hinj : Function.Injective ν)
    (hinv : Env.SimInvariant D Δ Γ [v] Ω)
    (hto : v.toBCWithSymbols ν = τ_rv)
    (hacc : BC.EnvAccess Γ.toBC (Ω.toBCWithSymbols ν) p .mut τ_dest π)
    (hdrop : BC.Forgettable D Δ.toBC Γ.toBC ∅ false τ_dest)
    (hcompat : BC.Compat D τ_rv τ_dest)
    (hwr : BC.EnvWrite (Ω.toBCWithSymbols ν) π τ_rv Ω_r') :
    ∃ τ_dest₀ Ω_r₀,
      BC.EnvAccess Γ.toBC Ω.toBC p .mut τ_dest₀ π ∧
      BC.Forgettable D Δ.toBC Γ.toBC ∅ false τ_dest₀ ∧
      BC.Compat D v.toBC τ_dest₀ ∧
      BC.EnvWrite Ω.toBC π v.toBC Ω_r₀ ∧ Ω_r₀.substSymbols ν = Ω_r' := by
  classical
  obtain ⟨ρ, hρ⟩ := hinj.hasLeftInverse
  have hid : ρ ∘ ν = id := funext hρ
  have hto₀ : τ_rv.substSymbols ρ = v.toBC := by
    rw [← hto]
    simp only [Value.toBCWithSymbols, BC.Value.substSymbols_comp, hid,
      BC.Value.substSymbols_id]
  have ha : BC.EnvAccess Γ.toBC Ω.toBC p .mut (τ_dest.substSymbols ρ) π := by
    simpa only [Env.toBCWithSymbols, BC.Env.substSymbols_comp, hid,
      BC.Env.substSymbols_id] using hacc.substSymbols ρ
  have hw : BC.EnvWrite Ω.toBC π v.toBC (Ω_r'.substSymbols ρ) := by
    simpa only [Env.toBCWithSymbols, BC.Env.substSymbols_comp, hid,
      BC.Env.substSymbols_id, hto₀] using hwr.substSymbols ρ
  have hdest := assign_target_wellFormed_of_namespace hinv hacc
  have hvalue := hinv.core.wellFormedAndLive.bindingsWf (.anon, v)
    (by simp [Env.consAnonList, Env.consAnon])
  have hD : D.WellFormed := hinv.core.wellFormedAndLive.declsWf
  have hvc : v.toBC.LCv [] := BC.Value.ClosedIn.toLCv (hvalue.weak hD).toBC_closed
  have hrv : τ_rv.WellFormedL D Δ.toBC := by
    rw [← hto]
    exact hvalue.toBC.substSymbols hvc ν
  have hrvc : τ_rv.LCv [] := by
    rw [← hto]
    exact hvc.substSymbols ν
  have hρc : ∀ {Δ : BC.TyVarCtx} {τ : BC.Value}, τ.WellFormedL D Δ → τ.LCv [] →
      BC.Compat D τ (τ.substSymbols ρ) := fun hw hl => compat_substSymbols_wellFormedL ρ hw hl
  have hdestcl : τ_dest.Closed := by
    have hrvcl : τ_rv.Closed := by
      rw [← hto]
      exact BC.Value.ClosedIn.substSymbols ν (hvalue.weak hD).toBC_closed
    exact (hcompat.closed_iff hD).mp hrvcl
  have hdestc : τ_dest.LCv [] := BC.Value.ClosedIn.toLCv hdestcl
  have hd := BC.Forgettable.substSymbols_of_compatRec hD hρc hdrop hdest hdestcl
  have hc : BC.Compat D v.toBC (τ_dest.substSymbols ρ) := by
    simpa only [hto₀] using hcompat.substSymbolsRec hrv hdest hrvc hdestc ρ
  refine ⟨_, _, ha, hd, hc, hw, ?_⟩
  have hback : BC.EnvWrite (Ω.toBCWithSymbols ν) π τ_rv
      ((Ω_r'.substSymbols ρ).substSymbols ν) := by
    change v.toBC.substSymbols ν = τ_rv at hto
    exact hto ▸ hw.substSymbols ν
  exact BC.EnvWrite.det hback hwr

/-- Realize assignment using namespaced rvalue choices on the original runtime.
The destination write retains that same physical map and the proof-local
endpoint property, including arbitrary frozen-frame evidence. -/
theorem assign_sim_realization_of_namespace
    {Δ : TyVarCtx} {Γ : LftCtx} {n : Nat} {Ω : Env}
    {s : BC.Statement} {p₀ : BC.Place} {rv₀ : BC.Rvalue}
    {P : Env → Prop} {ν : SymbolId → SymbolId}
    (hinj : Function.Injective ν)
    (hchoose : ∀ {Ω rv τ Ω_r'},
      BC.EvalRv D Δ.toBC Γ.toBC (Ω.toBCWithSymbols ν) (rvalueWithSymbols ν rv) τ Ω_r' →
      RvalueFnArgsSymbolFree rv →
      Env.SimInvariant D Δ Γ [] Ω → HiddenSaturated Γ Ω → P Ω →
      (∃ Γ' Ω' v, EvalRv D Δ Γ Ω rv v Γ' Ω' ∧ Γ'.toBC = Γ.toBC ∧
        Env.SimInvariant D Δ Γ' [v] Ω' ∧
        Ω'.toBCWithSymbols ν = Ω_r' ∧ v.toBCWithSymbols ν = τ ∧
        P (Env.consAnon v Ω')) ∨ EvalRvAbort D Δ Γ Ω rv)
    (hfinish : ∀ {Γ' Ω Ω' p v old π},
      Env.SimInvariant D Δ Γ' [v] Ω → P (Env.consAnon v Ω) →
      Place Γ' Ω p .mut old π → EnvWrite Ω π v Ω' → P (Ω'.pushAnon old))
    (hs : s = .assign p₀ rv₀) (hsym : RvalueFnArgsSymbolFree rv₀) (hD : D.WellFormed) :
    Env.SimInvariant D Δ Γ [] Ω → HiddenSaturated Γ Ω →
    ∀ Out, BC.EvalStmt D Δ.toBC Γ.toBC (Ω.toBCWithSymbols ν)
      (statementWithSymbols ν s) Out → P Ω →
      (∃ Γ' Ω', EvalStmt D Δ Γ Ω n s (.state .unit Γ' Ω') ∧ Γ'.toBC = Γ.toBC ∧
        Outcome.Sim D Δ Out (.state .unit Γ' Ω') ∧
        BC.Outcome.state .unit Γ.toBC (Ω'.toBCWithSymbols ν) ∈ Out ∧ P Ω') ∨
        EvalStmt D Δ Γ Ω n s .abort := by
  intro hinv hsat Out hbc hP
  by_cases habort : EvalRvAbort D Δ Γ Ω rv₀
  · exact Or.inr (.assignAbort hs habort rfl)
  refine Or.inl ?_
  have hs_bc : statementWithSymbols ν s = .assign p₀ (rvalueWithSymbols ν rv₀) := by
    simp only [hs, statementWithSymbols]
  cases hbc with
  | switchSymbolic hs' => exact absurd (hs_bc.symm.trans hs') (by simp)
  | @abort _ _ _ _ hs' _ => exact absurd (hs_bc.symm.trans hs') (by simp)
  | @nop _ _ _ _ hs' _ => exact absurd (hs_bc.symm.trans hs') (by simp)
  | @«return» _ _ _ _ hs' _ => exact absurd (hs_bc.symm.trans hs') (by simp)
  | @«break» _ _ _ _ _ hs' _ => exact absurd (hs_bc.symm.trans hs') (by simp)
  | @«continue» _ _ _ _ _ hs' _ => exact absurd (hs_bc.symm.trans hs') (by simp)
  | @free _ _ _ _ _ _ _ _ _ hs' _ _ _ _ _ =>
      exact absurd (hs_bc.symm.trans hs') (by simp)
  | @switch _ _ _ _ _ _ _ _ _ _ _ hs' _ _ _ _ _ _ =>
      exact absurd (hs_bc.symm.trans hs') (by simp)
  | matchCons hs' _ _ _ _ =>
      exact absurd (hs_bc.symm.trans hs') (by simp)
  | matchAdt hs' _ _ _ _ _ _ _ _ =>
      exact absurd (hs_bc.symm.trans hs') (by simp)
  | @loop _ _ _ _ _ _ _ _ hs' _ _ _ _ _ _ =>
      exact absurd (hs_bc.symm.trans hs') (by simp)
  | @call _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hs'
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      exact absurd (hs_bc.symm.trans hs') (by simp)
  | callPtr hs' =>
      exact absurd (hs_bc.symm.trans hs') (by simp)
  | @assign _ _ _ _ p rv τ_rv Ω_r₁ τ_dest π_dest Ω_r₂
      hs' hrv hacc hdrop hcompat hwr hOut =>
      have he := hs_bc.symm.trans hs'
      injection he with hp hrv_eq
      subst p
      subst rv
      subst hOut
      obtain ⟨Γ₁, Ω₁, v_rv, hrv_l, hΓ₁, hinv₁, hΩ₁, hto_rv, hP₁⟩ :=
        (hchoose hrv hsym hinv hsat hP).resolve_right habort
      rw [← hΩ₁] at hacc hwr
      rw [← hΓ₁] at hacc hdrop
      obtain ⟨τ_dest₀, Ω_r₀, hacc, hdrop, hcompat, hwr, hback⟩ :=
        assign_destination_of_namespace hinj hinv₁ hto_rv hacc hdrop hcompat hwr
      replace hacc : BC.EnvAccess Γ₁ Ω₁.toBC p₀ .mut τ_dest₀ π_dest := by
        have h := hinv₁.envAccess_of_toBC (ν := id) (Or.inl rfl)
          (by simpa only [Env.toBCWithSymbols_id] using hacc)
        simpa only [Env.toBCWithSymbols_id] using h
      have hto_rv₀ : v_rv.toBC = v_rv.toBC := rfl
      have hcore₁ := hinv₁.core
      have hclosed₁ :
          Env.ClosedCycles (Env.consAnonList [v_rv] Ω₁) := hinv₁.closedCycles
      obtain ⟨hwf₁, hanon₁, hfrozen₁⟩ := hcore₁
      obtain ⟨i, Pi⟩ := π_dest
      obtain ⟨v_dest, i_l, Pi_l, hpl, hto_dest, hal_dest, hup, hmut, hreal⟩ :=
        access_toBC_mut_held_supported (held := [v_rv]) hwf₁
          (Env.ClosedCycles.tail_consAnon hclosed₁) hacc
      have hfindOut := hpl.findVarPos_of_closed (Env.ClosedCycles.tail_consAnon hclosed₁)
      cases hpl with
      | base hfind hlook_dest hpe =>
          rename_i rootPos root
          have hpos := Option.some.inj (hfind.symm.trans hfindOut)
          change rootPos = i_l at hpos
          subst rootPos
          have hread_dest := place_mut_read hmut hlook_dest
          have hlookHeld :
              (Env.consAnon v_rv Ω₁).lookup (i_l + 1) =
                some _ :=
            (consAnon_lookup_succ v_rv Ω₁ i_l).trans
              hlook_dest
          have hreadHeld :
              EnvRead (Env.consAnonList [v_rv] Ω₁)
                ⟨i_l + 1, Pi_l⟩ v_dest := by
            change EnvRead (Env.consAnon v_rv Ω₁)
              ⟨i_l + 1, Pi_l⟩ v_dest
            exact EnvRead.base hlookHeld hread_dest.toRead
          -- A `.mut` place never enters a shared loan, so the accessed value is
          -- well formed at the *ambient* index `∅`, not merely at some index;
          -- `Forgettable.of_toBC` ties the two indices, and `hdrop` is at `∅`.
          have hwf_dest : v_dest.WellFormed D Δ Γ₁ ∅ := by
            obtain ⟨p, hget, hvalue⟩ :=
              Option.map_eq_some_iff.mp hlook_dest
            have hrootWf := hwf₁.bindingsWf p (by
              simp only [Env.consAnonList, Env.consAnon,
                Env.bindings_cons_binding, List.mem_cons]
              exact Or.inr (List.mem_of_getElem? hget))
            rw [hvalue] at hrootWf
            exact hrootWf.mutRead hread_dest
          have hdrop_Γ : BC.Forgettable D Δ.toBC Γ₁ ∅ false τ_dest₀ := by
            have hfree := hinv₁.envAccess_hiddenFree (ν := id)
              (by simpa only [Env.toBCWithSymbols_id] using hacc)
            rw [← hto_dest] at hfree hdrop ⊢
            exact LftCtx.forgettable_of_toBC hD hfree (hwf_dest.toBC hD)
              (hwf_dest.weak hD).toBC_closed hdrop
          have hforget_dest : Forgettable₀ D Δ (.ext Γ₁) ∅ false v_dest :=
            Forgettable.of_toBC hD hwf_dest (hinv₁.hiddenWf.hiddenDistinct hreadHeld)
              (hinv₁.hiddenWf.hiddenOf_hidden hreadHeld) (fun _ h => by cases h)
              (hinv₁.envAccess_hiddenFree (ν := id)
                (by simpa only [Env.toBCWithSymbols_id] using hacc))
              hto_dest hdrop_Γ.toExt
          have hover_dest := hinv₁.overwritable_held_place
            (.base hfind hlook_dest hpe) hforget_dest
          have hcompat_l : Compat D v_rv v_dest := by
            simpa only [Compat, hto_dest] using hcompat
          obtain ⟨Ω₂, hwl⟩ :=
            writeExists_of_place
              (.base hfind hlook_dest hpe) v_rv
          have hΩ₂ :=
            envWrite_toBC
              (.base hfind hlook_dest hpe)
              hacc hwl hwr hto_rv₀
              hclosed₁.tail_consAnon hmut hup hreal
          have hwf_v : v_rv.WellFormed D Δ Γ₁ ∅ :=
            hwf₁.bindingsWf
              (.anon, v_rv)
              (by simp [Env.consAnonList, Env.consAnon])
          have hal_v : v_rv.AllValidLifetimes Γ₁ :=
            hwf₁.allLive
              (.anon, v_rv)
              (by simp [Env.consAnonList, Env.consAnon])
          obtain ⟨Ω_b, hbot⟩ :=
            writeExists_of_place
              (.base hfind hlook_dest hpe)
              (.bot none τ_dest₀)
          have hbotHeld :=
            hbot.consAnonList (held := [v_rv])
          have hwfMoved :
              Env.WellFormedAndLive D Δ Γ₁
                (Env.consAnon v_dest
                  (Env.consAnon v_rv Ω_b)) := by
            change WellFormedVal D Δ Γ₁ v_dest
              (Env.consAnonList [v_rv] Ω_b)
            exact wf_move_relocate hwf₁
              hto_dest (BC.Compat.refl rfl) (hto_dest ▸ (hwf_dest.weak hD).toBCWF) hbotHeld
              (Env.UnfoldedPath.consAnonList (held := [v_rv]) hup)
              (hmut.consAnonList (held := [v_rv]))
              ((hreal _ hlook_dest).bot_not_mem)
          have hwfSwapped := hwfMoved.swap_heads
          cases hwl with
          | @base old_new out_new hlook_new
              hwrite_new hΩ₂ =>
              have hrootNew :=
                Option.some.inj
                  (hlook_dest.symm.trans hlook_new)
              subst hrootNew
              cases hbot with
              | @base old_bot out_bot hlook_bot
                  hwrite_bot hΩ_b =>
                  have hrootBot :=
                    Option.some.inj
                      (hlook_dest.symm.trans hlook_bot)
                  subst hrootBot
                  subst hΩ₂
                  subst hΩ_b
                  have hreadNew :
                      MutRead out_new (Pi_l) v_rv :=
                    hread_dest.write_new hwrite_new
                  have hlookNew :
                      (Env.consAnon v_dest
                        (Ω₁.update i_l out_new)).lookup
                          (i_l + 1) = some out_new :=
                    (consAnon_lookup_succ v_dest
                      (Ω₁.update i_l out_new) i_l).trans
                      (Env.lookup_update_self hlook_dest)
                  have hwriteRestore :
                      Write out_new (Pi_l)
                        (.bot none τ_dest₀) out_bot :=
                    hwrite_new.replace hwrite_bot
                  have hrestore :
                      EnvWrite
                        (Env.consAnon v_dest
                          (Ω₁.update i_l out_new))
                        ⟨i_l + 1, Pi_l⟩
                        (.bot none τ_dest₀)
                        (Env.consAnon v_dest
                          (Ω₁.update i_l out_bot)) := by
                    exact EnvWrite.base hlookNew
                      hwriteRestore
                      (calc
                        Env.consAnon v_dest
                            (Ω₁.update i_l out_bot) =
                          Env.consAnon v_dest
                            ((Ω₁.update i_l out_new).update
                              i_l out_bot) := by
                                rw [Env.update_override]
                        _ =
                          (Env.consAnon v_dest
                            (Ω₁.update i_l out_new)).update
                              (i_l + 1) out_bot :=
                          (update_consAnon v_dest
                            (Ω₁.update i_l out_new)
                            i_l out_bot).symm)
                  have hwfRestored :=
                    wf_move_restore hwfSwapped hlookNew
                      hreadNew hto_rv₀
                      (BC.Compat.toShape hcompat).symm
                      hrestore ((hreal _ hlook_dest).bot_not_mem)
                      (Value.UnfoldedPath.write hwrite_new
                        (hup _ hlook_dest))
                  have hPOut := hfinish hinv₁ hP₁
                    (.base hfind hlook_dest hpe)
                    (EnvWrite.base hlook_new hwrite_new rfl)
                  have hmem : BC.Outcome.state .unit Γ₁.toBC
                      (((Ω₁.update i_l out_new).pushAnon v_dest).toBCWithSymbols ν) ∈
                      ({BC.Outcome.state .unit Γ.toBC Ω_r₂} : Set BC.Outcome) := by
                    simp only [Set.mem_singleton_iff, BC.Outcome.state.injEq, hΓ₁, true_and]
                    change ((Ω₁.update i_l out_new).pushAnon v_dest).toBC.substSymbols ν =
                      Ω_r₂
                    have hraw : ((Ω₁.update i_l out_new).pushAnon v_dest).toBC = Ω_r₀ := by
                      simpa using hΩ₂
                    rw [hraw]
                    exact hback
                  have hmem' : BC.Outcome.state .unit Γ.toBC
                      (((Ω₁.update i_l out_new).pushAnon v_dest).toBCWithSymbols ν) ∈
                      ({BC.Outcome.state .unit Γ.toBC Ω_r₂} : Set BC.Outcome) := by
                    rw [hΓ₁] at hmem
                    exact hmem
                  refine ⟨Γ₁,
                    (Ω₁.update i_l out_new).pushAnon v_dest,
                    EvalStmt.assign hs hrv_l
                      (.base hfind hlook_dest hpe)
                      hforget_dest hover_dest hcompat_l
                      (EnvWrite.base hlook_new hwrite_new rfl)
                      rfl rfl, hΓ₁,
                    ⟨?_, ν, hinj, hmem⟩, hmem', hPOut⟩
                  have hclosedDest : Value.ClosedCycles v_dest :=
                    (Place.base hfind hlook_dest hpe).closedCycles hclosed₁.tail_consAnon
                  have hclosedRv : Value.ClosedCycles v_rv :=
                    Env.ClosedCycles.head_consAnon hclosed₁
                  have hclosedUpdated :
                      Env.ClosedCycles (Ω₁.update i_l out_new) :=
                    Env.ClosedCycles.writeAt
                      (Env.ClosedCycles.tail_consAnon hclosed₁)
                      hlook_dest hwrite_new hclosedRv
                      ((Place.base hfind hlook_dest hpe).cycleFreePath
                        hclosed₁.tail_consAnon _ hlook_dest)
                  have hclosedOut :
                      Env.ClosedCycles
                        ((Ω₁.update i_l out_new).pushAnon
                          v_dest) := by
                    have hcons :
                        Env.ClosedCycles
                          (Env.consAnon v_dest
                            (Ω₁.update i_l out_new)) :=
                      Env.ClosedCycles.consAnon
                        hclosedUpdated hclosedDest
                    constructor
                    · intro π_l vis ℓ Α_c α τ_f τs hreadLoan
                      obtain ⟨π_b, β, τ_p_0, τ_p, τ_c_0, τ_c, v_c, hborrow, hpre⟩ :=
                        hcons.1 hreadLoan.pushAnon_to_consAnon
                      exact ⟨π_b, β, τ_p_0, τ_p, τ_c_0, τ_c, v_c,
                        hborrow.consAnon_to_pushAnon, hpre⟩
                    · intro π_b ℓ Α_c β₀ β τ_f_0 τ_f τ_p τs hreadBorrow
                      obtain ⟨π_l, vis, β_l, f, fs, c, hloan, hpre⟩ :=
                        hcons.2 hreadBorrow.pushAnon_to_consAnon
                      exact ⟨π_l, vis, β_l, f, fs, c,
                        hloan.consAnon_to_pushAnon, hpre⟩
                  refine ⟨⟨
                    Env.WellFormedAndLive.pushAnon_of_consAnon
                      hwfRestored,
                    Env.AnonDroppable.pushAnon
                      (hanon₁.write_place
                        (.base hfind hlook_dest hpe)
                        hclosed₁.tail_consAnon
                        (EnvWrite.base hlook_new
                          hwrite_new rfl))
                      hforget_dest,
                    Env.OuterFramesFrozen.pushAnon
                      (hfrozen₁.write_place
                        (.base hfind hlook_dest hpe)
                        hclosed₁.tail_consAnon
                        (EnvWrite.base hlook_new
                          hwrite_new rfl)) _⟩,
                    hclosedOut,
                    Env.BorrowDepAcyclic.assign_restore hrv_l
                      hinv₁ (.base hfind hlook_dest hpe)
                      (EnvWrite.base hlook_new hwrite_new rfl), ?_, ?_, ?_, ?_⟩
                  · exact HiddenWf.swap (Q := []) (EnvRead.base hlook_dest hread_dest.toRead)
                      (.base rfl rfl) (EnvWrite.base hlook_new hwrite_new rfl)
                      (hinv.evalRv_toBC_hiddenFree_of_toBC hrv hto_rv hΓ₁)
                      -- TODO(exadt-w3): future-view conjunct of `hidden_wf` after the
                      -- assignment: the assigned value (with its reserved borrows) is written
                      -- at the place, possibly in the content of a stored borrow whose latest
                      -- view must constrain the new reserved borrows. Missing: relating the
                      -- assigned value's reserved borrows to the views above the place (BC types
                      -- the place with the latest views).
                      sorry hinv₁.hiddenWf
                  · exact HiddenConstraintsValid.swap (Q := [])
                      hlook_dest hread_dest (.base rfl rfl) (fun S _ _ _ _ _ => ⟨S, rfl⟩)
                      (fun S _ _ _ _ _ _ _ _ _ => ⟨S, rfl⟩) (fun S _ _ _ _ _ _ _ _ _ => ⟨S, rfl⟩)
                      (EnvWrite.base hlook_new hwrite_new rfl) hinv₁.hiddenConstraintsValid
                  · exact CyclicSetsCovered.swap hlook_dest hread_dest
                      (EnvWrite.base hlook_new hwrite_new rfl) hinv₁.cyclicSetsCovered
                  · exact ShcClosed.swap hlook_dest hread_dest
                      (fun R _ _ _ _ _ hr => ⟨R, hr⟩) (fun R _ _ _ _ hr => ⟨R, hr⟩)
                      (EnvWrite.base hlook_new hwrite_new rfl) hinv₁.shcClosed

/-- The raw-image specialization preserves the existing primitive-choice API. -/
theorem assign_sim_realization {Δ : TyVarCtx} {Γ : LftCtx} {n : Nat} {Ω : Env}
    {s : BC.Statement} {p₀ : BC.Place} {rv₀ : BC.Rvalue}
    {P : Env → Prop}
    (hchoose : ∀ {Ω rv τ Ω_r'},
      BC.EvalRv D Δ.toBC Γ.toBC Ω.toBC rv τ Ω_r' →
      RvalueFnArgsSymbolFree rv →
      Env.SimInvariant D Δ Γ [] Ω → HiddenSaturated Γ Ω → P Ω →
      (∃ Γ' Ω' v, EvalRv D Δ Γ Ω rv v Γ' Ω' ∧ Γ'.toBC = Γ.toBC ∧
        Env.SimInvariant D Δ Γ' [v] Ω' ∧
        Ω'.toBC = Ω_r' ∧ v.toBC = τ ∧ P (Env.consAnon v Ω')) ∨
        EvalRvAbort D Δ Γ Ω rv)
    (hfinish : ∀ {Γ' Ω Ω' p v old π},
      Env.SimInvariant D Δ Γ' [v] Ω → P (Env.consAnon v Ω) →
      Place Γ' Ω p .mut old π → EnvWrite Ω π v Ω' → P (Ω'.pushAnon old))
    (hs : s = .assign p₀ rv₀) (hsym : RvalueFnArgsSymbolFree rv₀) (hD : D.WellFormed) :
    Env.SimInvariant D Δ Γ [] Ω → HiddenSaturated Γ Ω →
    ∀ Out, BC.EvalStmt D Δ.toBC Γ.toBC Ω.toBC s Out → P Ω →
      (∃ Γ' Ω', EvalStmt D Δ Γ Ω n s (.state .unit Γ' Ω') ∧ Γ'.toBC = Γ.toBC ∧
        Outcome.Sim D Δ Out (.state .unit Γ' Ω') ∧ P Ω') ∨
        EvalStmt D Δ Γ Ω n s .abort := by
  intro hinv hsat Out hbc hP
  have hchoose₀ : ∀ {Ω rv τ Ω_r'},
      BC.EvalRv D Δ.toBC Γ.toBC (Ω.toBCWithSymbols id) (rvalueWithSymbols id rv) τ Ω_r' →
      RvalueFnArgsSymbolFree rv →
      Env.SimInvariant D Δ Γ [] Ω → HiddenSaturated Γ Ω → P Ω →
      (∃ Γ' Ω' v, EvalRv D Δ Γ Ω rv v Γ' Ω' ∧ Γ'.toBC = Γ.toBC ∧
        Env.SimInvariant D Δ Γ' [v] Ω' ∧
        Ω'.toBCWithSymbols id = Ω_r' ∧ v.toBCWithSymbols id = τ ∧
        P (Env.consAnon v Ω')) ∨ EvalRvAbort D Δ Γ Ω rv := by
    simpa only [Env.toBCWithSymbols_id, Value.toBCWithSymbols_id,
      rvalueWithSymbols_eq_self] using @hchoose
  have hbc₀ : BC.EvalStmt D Δ.toBC Γ.toBC (Ω.toBCWithSymbols id)
      (statementWithSymbols id s) Out := by
    simpa only [hs, Env.toBCWithSymbols_id, statementWithSymbols,
      rvalueWithSymbols_eq_self] using hbc
  rcases assign_sim_realization_of_namespace Function.injective_id hchoose₀ hfinish
      hs hsym hD hinv hsat Out hbc₀ hP with ⟨Γ', Ω', he, hΓ', hi, hm, hP'⟩ | habort
  · exact Or.inl ⟨Γ', Ω', he, hΓ', hi, hP'⟩
  · exact Or.inr habort

/-- **`Eval-Assign` simulates.**

    BC statement evaluation produces a *set* of outcomes
    (`doc/BC/14-statements.typ`), and an assignment always succeeds with the
    singleton `{((), Γ, Ω₂)}`; the LLBC^α rule produces the single outcome
    `((), Γ, Ω')`, so the obligation is to land on that one BC outcome —
    unless the rvalue is a division or remainder that aborts in LLBC^α
    (Eval-Assign-Abort), an outcome every BC outcome set accepts.

    The hypothesis `hs` pins `s` down to an assignment, and the remaining BC
    statement rules are discharged by contradiction. The fuel index `n` is
    irrelevant here: an assignment neither loops nor calls. -/
theorem assign_sim {Δ : TyVarCtx} {Γ : LftCtx} {n : Nat} {Ω : Env}
    {s : BC.Statement} {p₀ : BC.Place} {rv₀ : BC.Rvalue}
    (hs : s = .assign p₀ rv₀) (hsym : RvalueFnArgsSymbolFree rv₀) (hD : D.WellFormed) :
    StmtSim D Δ Γ n Ω s := by
  intro ν hinj hinv hsat Out hbc
  obtain ⟨η, hη⟩ := exists_namespace_permutation hinj Ω.symbols
  have hinput : Ω.toBCWithSymbols η = Ω.toBCWithSymbols ν :=
    Ω.toBCWithSymbols_congr_of_symbols hη
  have hbcη : BC.EvalStmt D Δ.toBC Γ.toBC (Ω.toBCWithSymbols η)
      (statementWithSymbols η s) Out := by
    simpa only [hs, hinput, statementWithSymbols, rvalueWithSymbols_eq_self] using hbc
  have hchoose : ∀ {Ω rv τ Ω_r'},
      BC.EvalRv D Δ.toBC Γ.toBC (Ω.toBCWithSymbols η) (rvalueWithSymbols η rv) τ Ω_r' →
      RvalueFnArgsSymbolFree rv →
      Env.SimInvariant D Δ Γ [] Ω → HiddenSaturated Γ Ω → True →
      (∃ Γ' Ω' v, EvalRv D Δ Γ Ω rv v Γ' Ω' ∧ Γ'.toBC = Γ.toBC ∧
        Env.SimInvariant D Δ Γ' [v] Ω' ∧
        Ω'.toBCWithSymbols η = Ω_r' ∧ v.toBCWithSymbols η = τ ∧ True) ∨
        EvalRvAbort D Δ Γ Ω rv := by
    intro Ω rv τ Ω_r' hb hsymrv hi hsi hp
    rw [rvalueWithSymbols_eq_self] at hb
    rcases rvalue_sim_of_permutation η hb hi hsi hsymrv with
      ⟨Γ', Ω', v, he, hΓ', hi', hb', ht⟩ | habort
    · exact Or.inl ⟨Γ', Ω', v, he, hΓ', hi', hb', ht, trivial⟩
    · exact Or.inr habort
  rcases assign_sim_realization_of_namespace
    (P := fun _ => True) η.injective hchoose (fun _ _ _ _ => trivial)
    hs hsym hD hinv (hsat (fun b h => by rw [hs] at h; cases h)) Out hbcη trivial with ⟨Γ', Ω', he, hΓ', hi, hm, hp⟩ | habort
  · exact ⟨_, he, hi⟩
  · exact ⟨.abort, habort, trivial⟩

end BorrowCheck.LLBCA

end
