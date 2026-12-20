module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.RbHiddenEqInv418
public import BorrowCheck.LLBCA.Proofs.Sim.Rvalue.RvalueBorrowSim
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.VarFrozen
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.AnchorsContained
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
public import BorrowCheck.LLBCA.Proofs.Sim.Call.CallPtrReduction
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Source.SourceArguments
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.Stage7Env
public import BorrowCheck.LLBCA.Proofs.Sim.Operand.HeldPinned2
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.FksV2Transport
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.SimKitHTransports
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.PinnedFormSteps
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.FormTransfer
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.SimKitOuter
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.LandedWrite
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.FksCorr208
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.UpIsolated
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Framing.Operations.RvalueCarry
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.CarryR262

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

/-- Swapping the value `v` at `Pi` of binding `i` with the head anonymous value `nt` keeps the
    hidden lifetimes of the environment, as a set. -/
private theorem Env.hidden_pushAnon (Ω : Env) (v : Value) :
    (Ω.pushAnon v).hidden = v.hidden ++ Ω.hidden := by
  simp [Env.hidden, Env.bindings_pushAnon]

private theorem Env.mem_hidden_swap {Ω : Env} {i : Nat} {old v nt out : Value} {Pi : PathElems}
    (hl : Ω.lookup i = some old) (hr : Read old Pi v) (hw : Write old Pi nt out) :
    ∀ η, η ∈ (Env.consAnon v (Ω.update i out)).hidden ↔ η ∈ (Env.consAnon nt Ω).hidden := by
  intro η
  rw [Env.hidden_consAnon, Env.hidden_consAnon, List.mem_append, List.mem_append]
  constructor
  · rintro (h | h)
    · exact Or.inr (Env.mem_hidden_of_lookup hl η (hr.hidden_subset η h))
    · rcases Env.mem_hidden_update η h with h | h
      · exact Or.inr h
      · rcases hw.hidden_subset η h with h | h
        · exact Or.inr (Env.mem_hidden_of_lookup hl η h)
        · exact Or.inl h
  · rintro (h | h)
    · exact Or.inr (Env.mem_hidden_of_lookup (Env.lookup_update_self (t' := out) hl) η
        (hw.readback.hidden_subset η h))
    · rcases Env.mem_hidden_update_rev (w := out) hl η h with h | h
      · exact Or.inr h
      · obtain ⟨r, hr', hsup⟩ := hw.hidden_superset
        obtain rfl := Read.det hr hr'
        rcases hsup η h with h | h
        · exact Or.inr (Env.mem_hidden_of_lookup (Env.lookup_update_self hl) η h)
        · exact Or.inl h

/-- Eval-Assign keeps the contained fold anchors: the held value, whose fold anchors are hidden
    hence dead in every context, replaces the overwritten one, which is held. -/
private theorem Env.AnchorsContained.assign {Γ : LftCtx} {Ω : Env} {i : Nat}
    {old v nt out : Value} {Pi : PathElems}
    (h : Env.AnchorsContained Γ (Env.consAnon nt Ω)) (hhw : Env.HiddenWf Γ (Env.consAnon nt Ω))
    (hl : Ω.lookup i = some old) (hr : Read old Pi v) (hw : Write old Pi nt out) :
    Env.AnchorsContained Γ ((Ω.update i out).pushAnon v) := by
  have hK : Env.hctx Γ ((Ω.update i out).pushAnon v) = Env.hctx Γ (Env.consAnon nt Ω) := by
    apply Env.hctx_eq_of_folds_perm
    · have h := Env.folds_swap_perm hl hr hw
      simp only [Env.folds, Env.bindings_pushAnon, Env.bindings_consAnon, List.flatMap_cons] at h ⊢
      exact h
    · simp [Env.pushAnon, Env.consAnon]
  have hnt : nt.AnchorsContained (Env.hctx Γ (Env.consAnon nt Ω)) :=
    h .anon nt (List.mem_cons_self ..)
  have hΩ : ∀ b w, (b, w) ∈ Ω.bindings →
      w.AnchorsContained (Env.hctx Γ (Env.consAnon nt Ω)) :=
    fun b w hm => h b w (List.mem_cons_of_mem _ hm)
  obtain ⟨⟨b₀, r⟩, hget, hr₀⟩ := Option.map_eq_some_iff.mp hl
  simp only at hr₀
  subst hr₀
  have hroot := hΩ b₀ r (List.mem_of_getElem? hget)
  intro b u hu
  rw [hK]
  rw [Env.bindings_pushAnon] at hu
  rcases List.mem_cons.mp hu with he | hu
  · obtain ⟨-, rfl⟩ := Prod.mk.inj he
    exact hr.anchorsContained hroot
  · rw [Env.bindings_update _ _ _ hget] at hu
    rcases List.mem_or_eq_of_mem_set hu with hu | heq
    · exact hΩ b u hu
    · simp only [Prod.mk.injEq] at heq
      obtain ⟨-, rfl⟩ := heq
      exact hw.anchorsContained hr hnt
        (fun _ _ => (hhw.2.2.2 .anon nt (List.mem_cons_self ..)).anchorsDead) hroot

/-- Eval-Assign writes the held value `nt` into a named binding and holds the overwritten value
    `v`: the hidden list is permuted (`Env.hidden_swap_perm`), the anchors are kept
    (`Write.anchorsHidden`, and `Read.anchorsHidden` along a path without bottoms), and the new BC
    view of the binding avoids the hidden lifetimes by `Write.toBC_lifetimes_subset` and `hnv`. -/
private theorem Env.HiddenWf.assign {Γ : LftCtx} {Ω : Env} {i : Nat}
    {old v nt out : Value} {Pi : PathElems}
    (hhw : Env.HiddenWf Γ (Env.consAnon nt Ω)) (hl : Ω.lookup i = some old)
    (hr : Read old Pi v) (hw : Write old Pi nt out) (hP : PathElem.bot ∉ Pi)
    (hnv : (Env.consAnon nt Ω).hidden.toFinset ∩ nt.toBC.lifetimes = ∅) :
    Env.HiddenWf Γ ((Ω.update i out).pushAnon v) := by
  obtain ⟨hnd, hdisj, hnm, hanc⟩ := hhw
  have hperm : ((Ω.update i out).pushAnon v).hidden.Perm (Env.consAnon nt Ω).hidden := by
    rw [Env.hidden_pushAnon, Env.hidden_consAnon]
    exact Env.hidden_swap_perm hl hr hw
  have hfin : ((Ω.update i out).pushAnon v).hidden.toFinset =
      (Env.consAnon nt Ω).hidden.toFinset :=
    Finset.ext fun a => by simp only [List.mem_toFinset, hperm.mem_iff]
  obtain ⟨q, hq, hqv⟩ := Option.map_eq_some_iff.mp hl
  obtain ⟨b, w⟩ := q
  change w = old at hqv
  subst hqv
  have hget : Ω.bindings[i]? = some (b, w) := by simpa using hq
  have hmemC : ∀ p, p ∈ Ω.bindings → p ∈ (Env.consAnon nt Ω).bindings := fun p hp => by
    rw [Env.bindings_consAnon]
    exact List.mem_cons_of_mem _ hp
  have hntC : (BC.Binder.anon, nt) ∈ (Env.consAnon nt Ω).bindings := by
    rw [Env.bindings_consAnon]
    exact List.mem_cons_self
  have hwmem : (b, w) ∈ Ω.bindings := List.mem_of_getElem? hget
  refine ⟨hperm.nodup_iff.mpr hnd, hfin ▸ hdisj, ?_, ?_⟩
  · intro x u hu
    rw [hfin]
    rw [Env.bindings_pushAnon, Env.bindings_update Ω i out hget] at hu
    rcases List.mem_cons.mp hu with hu | hu
    · cases hu
    · rcases List.mem_or_eq_of_mem_set hu with hu | he
      · exact hnm x u (hmemC _ hu)
      · cases he
        have hold := hnm x w (hmemC _ hwmem)
        refine Finset.eq_empty_of_forall_notMem fun a ha => ?_
        obtain ⟨ha₁, ha₂⟩ := Finset.mem_inter.mp ha
        rcases Finset.mem_union.mp (hw.toBC_lifetimes_subset ha₂) with h | h
        · exact Finset.notMem_empty a (hold ▸ Finset.mem_inter.mpr ⟨ha₁, h⟩)
        · exact Finset.notMem_empty a (hnv ▸ Finset.mem_inter.mpr ⟨ha₁, h⟩)
  · intro b' u hu
    rw [Env.bindings_pushAnon, Env.bindings_update Ω i out hget] at hu
    have hwA : w.AnchorsHidden := hanc b w (hmemC _ hwmem)
    rcases List.mem_cons.mp hu with hu | hu
    · cases hu
      exact hr.anchorsHidden hP hwA
    · rcases List.mem_or_eq_of_mem_set hu with hu | he
      · exact hanc b' u (hmemC _ hu)
      · cases he
        exact hw.anchorsHidden (hanc _ _ hntC) hwA

/-- A destination read from a namespaced environment is well formed even when
the rvalue is held outside its named bindings. -/
theorem assign_target_wellFormed_of_namespace {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω : Env} {ν : SymbolicId → SymbolicId} {v : Value}
    {p : BC.Place} {τ : BC.Ty} {π : BC.Path}
    (hinv : Env.SimInvariant D Δ Γ [v] Ω)
    (hacc : BC.Env.PlaceProj Γ (Ω.toBCWithSymbolicIds ν) p .mut τ π) :
    τ.WellFormedL D Δ.toBC := by
  cases hacc with
  | @base i root Pi hfind hlook haccess hpath =>
      have hfind₀ : Ω.toBC.pos p.var = some i := by
        simpa only [Env.toBCWithSymbolicIds, BC.Env.findVarPos_substSymbolicIds] using hfind
      cases hlook₀ : Ω.toBC.lookup i with
      | none =>
          simp only [Env.toBCWithSymbolicIds, BC.Env.lookup_substSymbolicIds,
            hlook₀, Option.map_none, reduceCtorEq] at hlook
      | some raw =>
          have hroot : raw.substSymbolicIds ν = root := by
            simpa only [Env.toBCWithSymbolicIds, BC.Env.lookup_substSymbolicIds,
              hlook₀, Option.map_some, Option.some.injEq] using hlook
          obtain ⟨j, w, hfind_w, hlook_w, hto⟩ := Env.toBC_resolve hfind₀ hlook₀
          obtain ⟨b, hmem⟩ := Env.mem_bindings_of_lookup hlook_w
          have hw := hinv.core.wellFormedAndLive.bindingsWf (b, w)
            (mem_consAnonList_of_mem hmem)
          have hraw : raw.WellFormedL D Δ.toBC := hto ▸ hw.toBC
          have hrawc : raw.LCv [] := hto ▸ BC.Ty.ClosedIn.toLCv
            (hw.weak hinv.core.wellFormedAndLive.declsWf).toBC_closed
          exact haccess.wellFormed (hroot ▸ hraw.substSymbolicIds hrawc ν)

/-- Pull back the destination premises after an actual rvalue has been realized.
The replacement is its raw image; write determinism recovers the exact checking
output after renaming forward, without requiring surjectivity of the namespace. -/
theorem assign_destination_of_namespace {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω : Env} {ν : SymbolicId → SymbolicId} {v : Value}
    {p : BC.Place} {τ_rv τ_dest : BC.Ty} {π : BC.Path} {Ω_r' : BC.Env}
    (hinj : Function.Injective ν)
    (hinv : Env.SimInvariant D Δ Γ [v] Ω)
    (hto : v.toBCWithSymbolicIds ν = τ_rv)
    (hacc : BC.Env.PlaceProj Γ (Ω.toBCWithSymbolicIds ν) p .mut τ_dest π)
    (hdrop : BC.Forgettable D Δ.toBC Γ ∅ false τ_dest)
    (hcompat : BC.Compat D τ_rv τ_dest)
    (hwr : BC.Env.Write (Ω.toBCWithSymbolicIds ν) π τ_rv Ω_r') :
    ∃ τ_dest₀ Ω_r₀,
      BC.Env.PlaceProj Γ Ω.toBC p .mut τ_dest₀ π ∧
      BC.Forgettable D Δ.toBC Γ ∅ false τ_dest₀ ∧
      BC.Compat D v.toBC τ_dest₀ ∧
      BC.Env.Write Ω.toBC π v.toBC Ω_r₀ ∧ Ω_r₀.substSymbolicIds ν = Ω_r' := by
  classical
  obtain ⟨ρ, hρ⟩ := hinj.hasLeftInverse
  have hid : ρ ∘ ν = id := funext hρ
  have hto₀ : τ_rv.substSymbolicIds ρ = v.toBC := by
    rw [← hto]
    simp only [Value.toBCWithSymbolicIds, BC.Ty.substSymbolicIds_comp, hid,
      BC.Ty.substSymbolicIds_id]
  have ha : BC.Env.PlaceProj Γ Ω.toBC p .mut (τ_dest.substSymbolicIds ρ) π := by
    simpa only [Env.toBCWithSymbolicIds, BC.Env.substSymbolicIds_comp, hid,
      BC.Env.substSymbolicIds_id] using hacc.substSymbolicIds ρ
  have hw : BC.Env.Write Ω.toBC π v.toBC (Ω_r'.substSymbolicIds ρ) := by
    simpa only [Env.toBCWithSymbolicIds, BC.Env.substSymbolicIds_comp, hid,
      BC.Env.substSymbolicIds_id, hto₀] using hwr.substSymbolicIds ρ
  have hdest := assign_target_wellFormed_of_namespace hinv hacc
  have hvalue := hinv.core.wellFormedAndLive.bindingsWf (.anon, v)
    (by simp [Env.consAnonList, Env.consAnon])
  have hD : D.WellFormed := hinv.core.wellFormedAndLive.declsWf
  have hvc : v.toBC.LCv [] := BC.Ty.ClosedIn.toLCv (hvalue.weak hD).toBC_closed
  have hrv : τ_rv.WellFormedL D Δ.toBC := by
    rw [← hto]
    exact hvalue.toBC.substSymbolicIds hvc ν
  have hrvc : τ_rv.LCv [] := by
    rw [← hto]
    exact hvc.substSymbolicIds ν
  have hρc : ∀ {Δ : BC.TyVarCtx} {τ : BC.Ty}, τ.WellFormedL D Δ → τ.LCv [] →
      BC.Compat D τ (τ.substSymbolicIds ρ) := fun hw hl => compat_substSymbolicIds_wellFormedL ρ hw hl
  have hdestcl : τ_dest.Closed := by
    have hrvcl : τ_rv.Closed := by
      rw [← hto]
      exact BC.Ty.ClosedIn.substSymbolicIds ν (hvalue.weak hD).toBC_closed
    exact (hcompat.closed_iff hD).mp hrvcl
  have hdestc : τ_dest.LCv [] := BC.Ty.ClosedIn.toLCv hdestcl
  have hd := BC.Forgettable.substSymbolicIds_of_compatRec hD hρc hdrop hdest hdestcl
  have hc : BC.Compat D v.toBC (τ_dest.substSymbolicIds ρ) := by
    simpa only [hto₀] using hcompat.substSymbolicIdsRec hrv hdest hrvc hdestc ρ
  refine ⟨_, _, ha, hd, hc, hw, ?_⟩
  have hback : BC.Env.Write (Ω.toBCWithSymbolicIds ν) π τ_rv
      ((Ω_r'.substSymbolicIds ρ).substSymbolicIds ν) := by
    change v.toBC.substSymbolicIds ν = τ_rv at hto
    exact hto ▸ hw.substSymbolicIds ν
  exact BC.Env.Write.det hback hwr

private theorem Read.mutLoan_nil_assign {vis : Bool} {ℓ : LoanId} {α₀ α : Lifetime}
    {τ_f : BC.Ty} {τs : List BC.Ty} {S : PathElems} {r : Value}
    (h : Read (.mutLoan vis ℓ α₀ α τ_f τs) S r) : S = [] := by
  cases S with
  | nil => rfl
  | cons e S =>
      obtain ⟨c, hc, -⟩ := Read.cons_iff.mp h
      simp [Value.childAt] at hc

/-- Assignment (writing the rvalue at the destination and pushing the old destination value)
    preserves the self-referential invariants. The destination is a visible path of the current
    frame, and the written value carries no hidden initial lifetime (`hheld`): it becomes visible
    in a named binding. The old value moves to the stack, where the borrows that become subject
    to `frozen_kill_steps` have a hidden initial lifetime and were subject to it already. -/
theorem Env.selfrefFields_assign {Δ : TyVarCtx} {Γ : LftCtx} {Ω₁ : Env} {i_l : Nat}
    {root out_new v_rv v_dest : Value} {P : PathElems}
    (hlook : Ω₁.lookup i_l = some root) (hread : MutRead root P v_dest)
    (hwrite : Write root P v_rv out_new)
    (hvis : Ω₁.VisiblePath ⟨i_l, P⟩) (hcur : i_l < Ω₁.curFrame.bindings.length)
    (hheld : Env.HeldPinned Γ [v_rv] Ω₁)
    (h : (Env.consAnonList [v_rv] Ω₁).HiddenPinned Γ ∧
      Env.PinnedLinks D Δ Γ (Env.consAnonList [v_rv] Ω₁) ∧
      Env.FrozenKillStepsHeld D Δ Γ 1 (Env.consAnonList [v_rv] Ω₁)) :
    ((Ω₁.update i_l out_new).pushAnon v_dest).HiddenPinned Γ ∧
      Env.PinnedLinks D Δ Γ ((Ω₁.update i_l out_new).pushAnon v_dest) ∧
      Env.FrozenKillStepsHeld D Δ Γ 0 ((Ω₁.update i_l out_new).pushAnon v_dest) := by
  change (Env.consAnon v_rv Ω₁).HiddenPinned Γ ∧ Env.PinnedLinks D Δ Γ (Env.consAnon v_rv Ω₁) ∧
    Env.FrozenKillStepsHeld D Δ Γ 1 (Env.consAnon v_rv Ω₁) at h
  change (Env.consAnon v_dest (Ω₁.update i_l out_new)).HiddenPinned Γ ∧
    Env.PinnedLinks D Δ Γ (Env.consAnon v_dest (Ω₁.update i_l out_new)) ∧
    Env.FrozenKillStepsHeld D Δ Γ 0 (Env.consAnon v_dest (Ω₁.update i_l out_new))
  obtain ⟨hp, hl, hf⟩ := h
  set Ω' := Ω₁.update i_l out_new with hΩ'
  have hw : EnvWrite Ω₁ ⟨i_l, P⟩ v_rv Ω' := .base hlook hwrite rfl
  have hr : EnvRead Ω₁ ⟨i_l, P⟩ v_dest := .base hlook hread.toRead
  have hH : ∀ a, a ∈ (Env.consAnon v_dest Ω').hidden ↔ a ∈ (Env.consAnon v_rv Ω₁).hidden :=
    Env.mem_hidden_swap hlook hread.toRead hwrite
  have hA : ∀ p, p ∈ (Env.consAnon v_dest Ω').anchors ↔ p ∈ (Env.consAnon v_rv Ω₁).anchors :=
    fun p => by
      rw [Env.anchors_consAnon, Env.anchors_consAnon, List.mem_append, List.mem_append, or_comm,
        ← List.mem_append, (hw.anchors_perm hr).mem_iff, List.mem_append, or_comm]
  have hnoext : ∀ (e : PathElem) (S : PathElems),
      (Path.mk i_l P) ≠ (Path.mk i_l P) ++ (e :: S) := by
    intro e S he
    have h' : P = P ++ e :: S := congrArg Path.projs he
    simp at h'
  have hvis' : Ω'.VisiblePath ⟨i_l, P⟩ := (hw.visiblePath_iff _ hnoext).mpr hvis
  have hlen := hw.curFrame_bindings_length
  have hprefix : ∀ {q : Path} {S : PathElems} {r : Value}, (Path.mk i_l P) = q ++ S →
      EnvRead Ω' q r → Ω'.VisiblePath q ∧ r.VisibleAlong S := by
    intro q S r hπ hrq
    rw [hπ] at hvis'
    exact (hrq.visiblePath_append S).mp hvis'
  have hdisj : ∀ {q : Path}, Path.Disjoint ⟨i_l, P⟩ q →
      (Ω'.VisiblePath q ↔ Ω₁.VisiblePath q) ∧
        (Ω'.OutsideCurFrame q ↔ Ω₁.OutsideCurFrame q) := by
    intro q hd
    refine ⟨hw.visiblePath_iff q (fun e S he => hd.1 ⟨by rw [he]; rfl, ?_⟩), ?_⟩
    · rw [he]
      exact List.prefix_append _ _
    · unfold Env.OutsideCurFrame
      rw [hlen]
  have hvisPre : (Env.consAnon v_rv Ω₁).VisiblePath ⟨i_l + 1, P⟩ :=
    Env.visiblePath_consAnon_succ.mpr hvis
  have hrPre : EnvRead (Env.consAnon v_rv Ω₁) ⟨i_l + 1, P⟩ v_dest :=
    consAnon_envRead_succ.mpr hr
  have hnew : ∀ {S : PathElems} {r : Value}, Read v_rv S r →
      EnvRead (Env.consAnon v_dest Ω') ⟨i_l + 1, P ++ S⟩ r := fun hS =>
    consAnon_envRead_succ.mpr ((EnvWrite.read_append hw).mpr hS)
  have hPeq : Env.prot Γ (Env.consAnon v_dest Ω') = Env.prot Γ (Env.consAnon v_rv Ω₁) :=
    Env.prot_congr_perm rfl hA
  have hch := fun α₀ => Env.chain_mono (fun x hx => (hH x).mpr hx) (fun p hp => (hA p).mpr hp) α₀
  refine ⟨Env.HiddenPinned.transportProt hp (fun a => hH a) (fun p hp => (hA p).mpr hp) ?_,
    Env.selfrefLinks_transport (id (Env.hctx_eq_of_folds_mem fun f => by
      rw [Env.folds_consAnon, Env.folds_consAnon]
      exact (Env.folds_swap_perm hlook hread.toRead hwrite).mem_iff)) ?_ ?_ hPeq.symm.subset ?_
      ⟨hl, hf⟩⟩
  · intro x u hm
    rw [Env.bindings_consAnon] at hm
    rcases List.mem_cons.mp hm with he | hm
    · cases he
    · obtain ⟨q, hq, hqv⟩ := Option.map_eq_some_iff.mp hlook
      obtain ⟨b, r₀⟩ := q
      change r₀ = root at hqv
      subst hqv
      have hget : Ω₁.bindings[i_l]? = some (b, r₀) := hq
      rw [hΩ', Env.bindings_update Ω₁ i_l out_new hget] at hm
      rcases List.mem_or_eq_of_mem_set hm with hm | he
      · exact ⟨u, by rw [Env.bindings_consAnon]; exact List.mem_cons_of_mem _ hm,
          fun a ha => Or.inl ha⟩
      · simp only [Prod.mk.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        refine ⟨r₀, by rw [Env.bindings_consAnon]; exact
          List.mem_cons_of_mem _ (List.mem_of_getElem? hget), fun a ha => ?_⟩
        rcases Finset.mem_union.mp (hwrite.initLfts_subset_new ha) with ha | ha
        · exact Or.inl ha
        · exact Or.inr (hheld v_rv (List.mem_singleton_self _) a ha)
  · intro π' ℓ α₀ β_c τ_p_0 τ_p τ_c v_c hr'
    obtain ⟨k, Q⟩ := π'
    cases k with
    | zero =>
        exact ⟨⟨i_l + 1, P ++ Q⟩, consAnon_envRead_succ.mpr
          (hr.append (consAnon_envRead_zero.mp hr'))⟩
    | succ k =>
        have hr₁ := consAnon_envRead_succ.mp hr'
        rcases EnvWrite.read_cases hw hr₁ with ⟨-, hr₀⟩ | ⟨S, -, hS⟩ | ⟨S, hπ, hne, -, -, -⟩
        · exact ⟨_, consAnon_envRead_succ.mpr hr₀⟩
        · exact ⟨⟨0, S⟩, consAnon_envRead_zero.mpr hS⟩
        · obtain ⟨-, hvS⟩ := hprefix hπ hr₁
          cases S with
          | nil => exact absurd rfl hne
          | cons e S => simp [Value.VisibleAlong] at hvS
  · intro q vis ℓ α₀ α τ_f τs hq
    obtain ⟨k, Q⟩ := q
    cases k with
    | zero =>
        exact ⟨⟨i_l + 1, P ++ Q⟩, hnew (consAnon_envRead_zero.mp hq)⟩
    | succ k =>
        have hq₁ := consAnon_envRead_succ.mp hq
        by_cases h1 : (Path.mk i_l P).IsPrefix ⟨k, Q⟩
        · obtain ⟨hpos, S, hS⟩ := h1
          simp only at hpos hS
          subst hpos hS
          obtain ⟨m, hm, hmS⟩ := EnvRead.split hq₁
          have he := EnvRead.det hm hr
          subst he
          exact ⟨⟨0, S⟩, consAnon_envRead_zero.mpr hmS⟩
        · by_cases h2 : (⟨k, Q⟩ : Path).IsPrefix ⟨i_l, P⟩
          · obtain ⟨hpos, S, hS⟩ := h2
            exfalso
            simp only at hpos hS
            subst hpos hS
            obtain ⟨m, hm, hmS⟩ := EnvRead.split hr
            have he := EnvRead.det hm hq₁
            subst he
            have hnil := Read.mutLoan_nil_assign hmS
            subst hnil
            exact h1 ⟨rfl, by simp⟩
          · exact ⟨⟨k + 1, Q⟩, consAnon_envRead_succ.mpr
              ((EnvWrite.read_disjoint hw ⟨h1, h2⟩).mpr hq₁)⟩
  · intro π' ℓ α₀ α τ_p_0 τ_p w hr' hnv hcond hnp
    rw [hPeq] at hnp
    obtain ⟨k, Q⟩ := π'
    cases k with
    | zero =>
        have hread := consAnon_envRead_zero.mp hr'
        have hα : α₀ ∈ (Env.consAnon v_rv Ω₁).hidden := by
          rcases hcond with hα | ⟨hout, -⟩
          · exact (hH α₀).mp hα
          · exact absurd hout Env.not_outsideCurFrame_consAnon_zero
        have hrQ : EnvRead (Env.consAnon v_rv Ω₁) ⟨i_l + 1, P ++ Q⟩
            (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) := hrPre.append hread
        obtain ⟨hnv₀, hcond₀⟩ := Env.frozenKillPremise_of_unprotected (Γ := Γ) hp hrQ hα hnp
        refine ⟨⟨i_l + 1, P ++ Q⟩, hrQ, hnv₀, hcond₀, fun hi => ?_,
          fun hi => absurd hi Env.not_insideFoldedNotHiding_consAnon_zero,
          fun hi => absurd hi Env.not_insideFoldedNotHidingHeld_zero⟩
        refine Env.InsideFoldedHidingChain.transport (hch _) (fun _ hi => ?_) hi
        have h0 := Env.InsideFoldedHiding.of_visible_append
          (Ω' := Env.consAnon v_dest Ω') (π' := ⟨0, []⟩) (P := Q) hvisPre hrPre
          (fun Q r hQ => consAnon_envRead_zero.mpr (by simpa using hQ)) hi
        simpa using h0
    | succ k =>
        have hr₁ := consAnon_envRead_succ.mp hr'
        rw [Env.visiblePath_consAnon_succ] at hnv
        rw [Env.outsideCurFrame_consAnon_succ] at hcond
        rcases EnvWrite.read_cases hw hr₁ with ⟨hd, hr₀⟩ | ⟨S, hQ, hS⟩ | ⟨S, hπ, -, -, -, -⟩
        · obtain ⟨hv, ho⟩ := hdisj hd
          have hqext : ∀ (e : PathElem) (S : PathElems),
              (⟨k, Q⟩ : Path) ≠ (⟨i_l, P⟩ : Path) ++ (e :: S) :=
            fun e S he => hd.1 ⟨by rw [he]; rfl, by
              rw [he]
              exact List.prefix_append _ _⟩
          refine ⟨⟨k + 1, Q⟩, consAnon_envRead_succ.mpr hr₀,
            fun hvis₀ => hnv (hv.mpr (Env.visiblePath_consAnon_succ.mp hvis₀)), ?_,
            Env.InsideFoldedHidingChain.transport (hch _) fun _ hi =>
              Env.insideFoldedHiding_consAnon_succ.mpr
                (Env.InsideFoldedHiding.write_disjoint hw hvis hd
                  (Env.insideFoldedHiding_consAnon_succ.mp hi)),
            fun hi => Or.inl (Env.insideFoldedNotHiding_consAnon_succ.mpr
              ((hw.insideFoldedNotHiding_iff _ hqext).mp
                (Env.insideFoldedNotHiding_consAnon_succ.mp hi))),
            fun hi => absurd hi Env.not_insideFoldedNotHidingHeld_zero⟩
          rcases hcond with hα | ⟨hout, hfr⟩
          · exact Or.inl ((hH α₀).mp hα)
          · exact Or.inr ⟨Env.outsideCurFrame_consAnon_succ.mpr (ho.mp hout), hfr⟩
        · have hq : (⟨k, Q⟩ : Path) = ⟨i_l, P ++ S⟩ := hQ
          injection hq with hk hQS
          subst hk hQS
          have hα : α₀ ∈ (Env.consAnon v_rv Ω₁).hidden := by
            rcases hcond with hα | ⟨hout, -⟩
            · exact (hH α₀).mp hα
            · exfalso
              unfold Env.OutsideCurFrame at hout
              simp only at hout
              omega
          refine ⟨⟨0, S⟩, consAnon_envRead_zero.mpr hS, Env.not_visiblePath_consAnon_zero,
            Or.inl hα, fun hi => ?_, fun hi => Or.inr ?_,
            fun hi => absurd hi Env.not_insideFoldedNotHidingHeld_zero⟩
          · refine Env.InsideFoldedHidingChain.transport (hch _) (fun _ hi => ?_) hi
            obtain ⟨π_f, e, S', Tau, n, αs, τs, υs, ηs, ζ, φ, hpos, hprojs, hrf, hmem⟩ := hi
            obtain ⟨fp, fP⟩ := π_f
            simp only at hpos hprojs
            subst hpos
            refine ⟨⟨_, P ++ fP⟩, e, S', Tau, n, αs, τs, υs, ηs, ζ, φ, rfl,
              by simp [hprojs], hnew (consAnon_envRead_zero.mp hrf), hmem⟩
          · obtain ⟨⟨ρp, Q'⟩, k', S'', Tau, n, αs, τs, υs, ηs, ζ, φ, υ, hpos, hQ', hvf, hrQ, hη,
              hυ, hvυ⟩ := hi
            simp only at hpos hQ'
            subst hpos
            have hrΩ := consAnon_envRead_succ.mp hrQ
            have hvfΩ := Env.visiblePathUpToFolded_consAnon_succ.mp hvf
            have hin : ∀ {R : PathElems}, Q' = P ++ R → S = R ++ .field k' :: S'' →
                (Env.consAnon v_rv Ω₁).InsideFoldedNotHidingHeld 1 ⟨0, S⟩ α₀ := by
              intro R hR hS'
              subst hR
              exact Env.insideFoldedNotHidingHeld_consAnon_zero.mpr
                ⟨R, k', S'', Tau, n, αs, τs, υs, ηs, ζ, φ, υ, hS',
                  ((hw.visiblePathUpToFolded_append R).mp hvfΩ).2,
                  (EnvWrite.read_append hw).mp hrΩ, hη, hυ, hvυ⟩
            rcases List.append_eq_append_iff.mp hQ' with ⟨a', hQa, hSa⟩ | ⟨c', hPc, hc⟩
            · exact hin hQa hSa
            · cases c' with
              | nil =>
                  simp only [List.append_nil, List.nil_append] at hPc hc
                  exact hin (R := []) (by simp [hPc]) (by simp [hc])
              | cons e c'' =>
                  exfalso
                  simp only [List.cons_append, List.cons.injEq] at hc
                  obtain ⟨rfl, -⟩ := hc
                  obtain ⟨-, hvA⟩ := hprefix (q := ⟨k, Q'⟩) (S := .field k' :: c'')
                    (by rw [hPc]; rfl) hrΩ
                  simp [Value.VisibleAlong] at hvA
        · exact absurd (hprefix hπ hr₁).1 hnv


/-- `Env.selfrefFields_assign` for the held v2 body. -/
theorem Env.FrozenKillStepsHeld2.assign {Δ : TyVarCtx} {Γ : LftCtx} {Ω₁ : Env} {i_l : Nat}
    {root out_new v_rv v_dest : Value} {P : PathElems}
    (hlook : Ω₁.lookup i_l = some root) (hread : MutRead root P v_dest)
    (hwrite : Write root P v_rv out_new)
    (hvis : Ω₁.VisiblePath ⟨i_l, P⟩) (hcur : i_l < Ω₁.curFrame.bindings.length)
    (hp : (Env.consAnon v_rv Ω₁).HiddenPinned Γ)
    (hf : Env.FrozenKillStepsHeld2 D Δ Γ 1 (Env.consAnon v_rv Ω₁)) :
    Env.FrozenKillStepsHeld2 D Δ Γ 0 (Env.consAnon v_dest (Ω₁.update i_l out_new)) := by
  set Ω' := Ω₁.update i_l out_new with hΩ'
  have hw : EnvWrite Ω₁ ⟨i_l, P⟩ v_rv Ω' := .base hlook hwrite rfl
  have hr : EnvRead Ω₁ ⟨i_l, P⟩ v_dest := .base hlook hread.toRead
  have hH : ∀ a, a ∈ (Env.consAnon v_dest Ω').hidden ↔ a ∈ (Env.consAnon v_rv Ω₁).hidden :=
    Env.mem_hidden_swap hlook hread.toRead hwrite
  have hA : ∀ p, p ∈ (Env.consAnon v_dest Ω').anchors ↔ p ∈ (Env.consAnon v_rv Ω₁).anchors :=
    fun p => by
      rw [Env.anchors_consAnon, Env.anchors_consAnon, List.mem_append, List.mem_append, or_comm,
        ← List.mem_append, (hw.anchors_perm hr).mem_iff, List.mem_append, or_comm]
  have hnoext : ∀ (e : PathElem) (S : PathElems),
      (Path.mk i_l P) ≠ (Path.mk i_l P) ++ (e :: S) := by
    intro e S he
    have h' : P = P ++ e :: S := congrArg Path.projs he
    simp at h'
  have hvis' : Ω'.VisiblePath ⟨i_l, P⟩ := (hw.visiblePath_iff _ hnoext).mpr hvis
  have hlen := hw.curFrame_bindings_length
  have hprefix : ∀ {q : Path} {S : PathElems} {r : Value}, (Path.mk i_l P) = q ++ S →
      EnvRead Ω' q r → Ω'.VisiblePath q ∧ r.VisibleAlong S := by
    intro q S r hπ hrq
    rw [hπ] at hvis'
    exact (hrq.visiblePath_append S).mp hvis'
  have hdisj : ∀ {q : Path}, Path.Disjoint ⟨i_l, P⟩ q →
      (Ω'.VisiblePath q ↔ Ω₁.VisiblePath q) ∧
        (Ω'.OutsideCurFrame q ↔ Ω₁.OutsideCurFrame q) := by
    intro q hd
    refine ⟨hw.visiblePath_iff q (fun e S he => hd.1 ⟨by rw [he]; rfl, ?_⟩), ?_⟩
    · rw [he]
      exact List.prefix_append _ _
    · unfold Env.OutsideCurFrame
      rw [hlen]
  have hvisPre : (Env.consAnon v_rv Ω₁).VisiblePath ⟨i_l + 1, P⟩ :=
    Env.visiblePath_consAnon_succ.mpr hvis
  have hrPre : EnvRead (Env.consAnon v_rv Ω₁) ⟨i_l + 1, P⟩ v_dest :=
    consAnon_envRead_succ.mpr hr
  have hnew : ∀ {S : PathElems} {r : Value}, Read v_rv S r →
      EnvRead (Env.consAnon v_dest Ω') ⟨i_l + 1, P ++ S⟩ r := fun hS =>
    consAnon_envRead_succ.mpr ((EnvWrite.read_append hw).mpr hS)
  have hPeq : Env.prot Γ (Env.consAnon v_dest Ω') = Env.prot Γ (Env.consAnon v_rv Ω₁) :=
    Env.prot_congr_perm rfl hA
  have hch := fun α₀ => Env.chain_mono (fun x hx => (hH x).mpr hx) (fun p hp => (hA p).mpr hp) α₀
  have hPeq : Env.prot Γ (Env.consAnon v_dest Ω') = Env.prot Γ (Env.consAnon v_rv Ω₁) :=
    Env.prot_congr_perm rfl hA
  have hch := fun α₀ => Env.chain_mono (fun x hx => (hH x).mpr hx) (fun p hp => (hA p).mpr hp) α₀
  have hHf : ∀ a, a ∈ (Env.consAnon v_dest Ω').hidden.toFinset ↔
      a ∈ (Env.consAnon v_rv Ω₁).hidden.toFinset := fun a => by
    simp only [List.mem_toFinset, hH]
  have hsubj : ∀ {q q₀ : Path} {α₀ : Lifetime},
      ((Env.consAnon v_dest Ω').OutsideCurFrame q → (Env.consAnon v_rv Ω₁).OutsideCurFrame q₀) →
      Env.FksSubject Γ (Env.consAnon v_dest Ω') q α₀ →
      Env.FksSubject Γ (Env.consAnon v_rv Ω₁) q₀ α₀ := by
    intro q q₀ α₀ ho hc
    rcases hc with hc | ⟨hout, hn⟩
    · obtain ⟨h1, h2⟩ := Finset.mem_sdiff.mp hc
      exact .inl (Finset.mem_sdiff.mpr ⟨(hHf _).mp h1, fun hp' => h2 (hPeq ▸ hp')⟩)
    · refine .inr ⟨ho hout, fun hm => hn ?_⟩
      rcases Finset.mem_union.mp hm with hm | hm
      · exact Finset.mem_union_left _ hm
      · exact Finset.mem_union_right _ ((hHf _).mpr hm)
  refine hf.transport' (id (Env.hctx_eq_of_folds_mem fun f => by
      rw [Env.folds_consAnon, Env.folds_consAnon]
      exact (Env.folds_swap_perm hlook hread.toRead hwrite).mem_iff)) ?_ ?_
  · intro π' ℓ α₀ α τ_p_0 τ_p w hr' hnv hcond
    obtain ⟨k, Q⟩ := π'
    cases k with
    | zero =>
        have hread₀ := consAnon_envRead_zero.mp hr'
        have hα : α₀ ∈ (Env.consAnon v_rv Ω₁).hidden ∧
            α₀ ∉ Env.prot Γ (Env.consAnon v_rv Ω₁) := by
          rcases hcond with hα | ⟨hout, -⟩
          · obtain ⟨h1, h2⟩ := Finset.mem_sdiff.mp hα
            exact ⟨(hH α₀).mp (List.mem_toFinset.mp h1), hPeq ▸ h2⟩
          · exact absurd hout Env.not_outsideCurFrame_consAnon_zero
        have hrPre : EnvRead (Env.consAnon v_rv Ω₁) ⟨i_l + 1, P⟩ v_dest :=
          consAnon_envRead_succ.mpr hr
        have hvisPre : (Env.consAnon v_rv Ω₁).VisiblePath ⟨i_l + 1, P⟩ :=
          Env.visiblePath_consAnon_succ.mpr hvis
        have hrQ : EnvRead (Env.consAnon v_rv Ω₁) ⟨i_l + 1, P ++ Q⟩
            (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) := hrPre.append hread₀
        obtain ⟨hnv₀, -⟩ := Env.frozenKillPremise_of_unprotected (Γ := Γ) hp hrQ hα.1 hα.2
        refine ⟨⟨i_l + 1, P ++ Q⟩, w, hrQ, rfl, hnv₀,
          .inl (Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr hα.1, hα.2⟩), fun hi => ?_, ?_⟩
        · refine Env.InsideFoldedHidingChain.transport (hch _) (fun _ hi => ?_) hi
          have h0 := Env.InsideFoldedHiding.of_visible_append
            (Ω' := Env.consAnon v_dest Ω') (π' := ⟨0, []⟩) (P := Q) hvisPre hrPre
            (fun Q r hQ => consAnon_envRead_zero.mpr (by simpa using hQ)) hi
          simpa using h0
        · rintro (hl | hl | ⟨-, hl | hl⟩)
          · exact absurd hl Env.not_insideFoldedNotHiding_consAnon_zero
          · exact absurd hl Env.not_insideFoldedNotHidingHeld_zero
          · exact absurd hl Env.not_revealablePath_consAnon_zero
          · exact absurd hl Env.not_revealablePathHeld_zero
    | succ k =>
        have hr₁ := consAnon_envRead_succ.mp hr'
        have hnv₁ : ¬ Ω'.VisiblePath ⟨k, Q⟩ := fun h => hnv (Env.visiblePath_consAnon_succ.mpr h)
        rcases EnvWrite.read_cases hw hr₁ with ⟨hd, hr₀⟩ | ⟨S, hQ, hS⟩ | ⟨S, hπ, -, -, -, -⟩
        · obtain ⟨hv, ho⟩ := hdisj hd
          have hqext : ∀ (e : PathElem) (S : PathElems),
              (⟨k, Q⟩ : Path) ≠ (⟨i_l, P⟩ : Path) ++ (e :: S) :=
            fun e S he => hd.1 ⟨by rw [he]; rfl, by
              rw [he]
              exact List.prefix_append _ _⟩
          refine ⟨⟨k + 1, Q⟩, w, consAnon_envRead_succ.mpr hr₀, rfl,
            fun hvis₀ => hnv₁ (hv.mpr (Env.visiblePath_consAnon_succ.mp hvis₀)),
            hsubj (fun hout => Env.outsideCurFrame_consAnon_succ.mpr
              (ho.mp (Env.outsideCurFrame_consAnon_succ.mp hout))) hcond,
            Env.InsideFoldedHidingChain.transport (hch _) fun _ hi =>
              Env.insideFoldedHiding_consAnon_succ.mpr
                (Env.InsideFoldedHiding.write_disjoint hw hvis hd
                  (Env.insideFoldedHiding_consAnon_succ.mp hi)), ?_⟩
          rintro (hl | hl | ⟨hh, hl | hl⟩)
          · exact .inl (Env.insideFoldedNotHiding_consAnon_succ.mpr
              ((hw.insideFoldedNotHiding_iff _ hqext).mp
                (Env.insideFoldedNotHiding_consAnon_succ.mp hl)))
          · exact absurd hl Env.not_insideFoldedNotHidingHeld_zero
          · exact .inr (.inr ⟨(hHf _).mp hh, .inl (Env.revealablePath_consAnon_succ.mpr
              ((hw.revealablePath_iff _ hqext).mp (Env.revealablePath_consAnon_succ.mp hl)))⟩)
          · exact absurd hl Env.not_revealablePathHeld_zero
        · have hq : (⟨k, Q⟩ : Path) = ⟨i_l, P ++ S⟩ := hQ
          injection hq with hk hQS
          subst hk hQS
          refine ⟨⟨0, S⟩, w, consAnon_envRead_zero.mpr hS, rfl,
            Env.not_visiblePath_consAnon_zero,
            hsubj (fun hout => absurd hout (by
              rw [Env.outsideCurFrame_consAnon_succ]
              unfold Env.OutsideCurFrame
              rw [hlen]
              simp only
              omega)) hcond, fun hi => ?_, ?_⟩
          · refine Env.InsideFoldedHidingChain.transport (hch _) (fun _ hi => ?_) hi
            obtain ⟨π_f, e, S', Tau, n, αs, τs, υs, ηs, ζ, φ, hpos, hprojs, hrf, hmem⟩ := hi
            obtain ⟨fp, fP⟩ := π_f
            simp only at hpos hprojs
            subst hpos
            refine ⟨⟨_, P ++ fP⟩, e, S', Tau, n, αs, τs, υs, ηs, ζ, φ, rfl,
              by simp [hprojs], hnew (consAnon_envRead_zero.mp hrf), hmem⟩
          · rintro (hi | hl | ⟨hh, hl | hl⟩)
            · refine .inr (.inl ?_)
              obtain ⟨⟨ρp, Q'⟩, k', S'', Tau, n, αs, τs, υs, ηs, ζ, φ, υ, hpos, hQ', hvf, hrQ, hη,
                hυ, hvυ⟩ := hi
              simp only at hpos hQ'
              subst hpos
              have hrΩ := consAnon_envRead_succ.mp hrQ
              have hvfΩ := Env.visiblePathUpToFolded_consAnon_succ.mp hvf
              have hin : ∀ {R : PathElems}, Q' = P ++ R → S = R ++ .field k' :: S'' →
                  (Env.consAnon v_rv Ω₁).InsideFoldedNotHidingHeld 1 ⟨0, S⟩ α₀ := by
                intro R hR hS'
                subst hR
                exact Env.insideFoldedNotHidingHeld_consAnon_zero.mpr
                  ⟨R, k', S'', Tau, n, αs, τs, υs, ηs, ζ, φ, υ, hS',
                    ((hw.visiblePathUpToFolded_append R).mp hvfΩ).2,
                    (EnvWrite.read_append hw).mp hrΩ, hη, hυ, hvυ⟩
              rcases List.append_eq_append_iff.mp hQ' with ⟨a', hQa, hSa⟩ | ⟨c', hPc, hc⟩
              · exact hin hQa hSa
              · cases c' with
                | nil =>
                    simp only [List.append_nil, List.nil_append] at hPc hc
                    exact hin (R := []) (by simp [hPc]) (by simp [hc])
                | cons e c'' =>
                    exfalso
                    simp only [List.cons_append, List.cons.injEq] at hc
                    obtain ⟨rfl, -⟩ := hc
                    obtain ⟨-, hvA⟩ := hprefix (q := ⟨k, Q'⟩) (S := .field k' :: c'')
                      (by rw [hPc]; rfl) hrΩ
                    simp [Value.VisibleAlong] at hvA
            · exact absurd hl Env.not_insideFoldedNotHidingHeld_zero
            · refine .inr (.inr ⟨(hHf _).mp hh, .inr ⟨v_rv, Nat.zero_lt_one, rfl, ?_,
                fun hv => hnv₁ ?_⟩⟩)
              · obtain ⟨x', u, hu, hR⟩ := Env.revealablePath_consAnon_succ.mp hl
                obtain ⟨b, r, out, hb, hb', hW⟩ := hw.binding_cases
                change Ω'.bindings[k]? = _ at hu
                change Ω'.bindings[k]? = _ at hb'
                rw [hb'] at hu
                simp only [Option.some.injEq, Prod.mk.injEq] at hu
                obtain ⟨-, rfl⟩ := hu
                exact ((hW.readback.revealableAlong_append S).mp hR).2
              · exact (hw.visiblePath_append S).mpr ⟨hvis, hv⟩
            · exact absurd hl Env.not_revealablePathHeld_zero
        · exact absurd (hprefix hπ hr₁).1 hnv₁
  · intro π' ℓ α₀ α τ_p_0 τ_p w hr' hnv ho hh hhα
    obtain ⟨k, Q⟩ := π'
    cases k with
    | zero => exact absurd ho Env.not_outsideCurFrame_consAnon_zero
    | succ k =>
        have hr₁ := consAnon_envRead_succ.mp hr'
        have hnv₁ : ¬ Ω'.VisiblePath ⟨k, Q⟩ := fun h => hnv (Env.visiblePath_consAnon_succ.mpr h)
        rcases EnvWrite.read_cases hw hr₁ with ⟨hd, hr₀⟩ | ⟨S, hQ, hS⟩ | ⟨S, hπ, -, -, -, -⟩
        · obtain ⟨hv, hoc⟩ := hdisj hd
          exact ⟨⟨k + 1, Q⟩, w, consAnon_envRead_succ.mpr hr₀, rfl,
            fun hvis₀ => hnv₁ (hv.mpr (Env.visiblePath_consAnon_succ.mp hvis₀)),
            Env.outsideCurFrame_consAnon_succ.mpr
              (hoc.mp (Env.outsideCurFrame_consAnon_succ.mp ho)),
            fun hm => hh ((hHf _).mpr hm),
            fun hm => hhα ((hHf _).mpr hm)⟩
        · exfalso
          have hq : (⟨k, Q⟩ : Path) = ⟨i_l, P ++ S⟩ := hQ
          injection hq with hk hQS
          subst hk
          have ho' := Env.outsideCurFrame_consAnon_succ.mp ho
          unfold Env.OutsideCurFrame at ho'
          rw [hlen] at ho'
          simp only at ho'
          omega
        · exact absurd (hprefix hπ hr₁).1 hnv₁

/-- Realize assignment using namespaced rvalue choices on the original runtime.
The destination write retains that same physical map and the proof-local
endpoint property, including arbitrary frozen-frame evidence. -/
private theorem EvalOp.upConstraints_eq {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω Ω' : Env} {op : BC.Operand} {v : Value} (h : EvalOp D Δ Γ Ω op v Ω') :
    Ω'.upConstraints = Ω.upConstraints := by
  induction h with
  | move _ _ _ _ hw =>
      cases hw with | base _ _ hΩ => subst hΩ; rfl
  | copy _ _ _ hΩ | lit _ _ hΩ | literalValue _ _ hΩ =>
      exact congrArg Env.upConstraints hΩ
  | @tuple _ _ _ _ ops _ Ωs _ _ henvs h0 hlast _ _ ih =>
      subst h0 hlast
      have aux : ∀ k (hk : k < Ωs.length), Ωs[k].upConstraints = Ωs[0].upConstraints := by
        intro k
        induction k with
        | zero => intro _; rfl
        | succ k ihk =>
            intro hk
            have hs := ih k (by omega)
            simp only [Env.upConstraints_consAnonList] at hs
            exact hs.trans (ihk (by omega))
      exact aux ops.length (by omega)
  | @cons _ _ _ _ _ _ _ ops _ Ωs _ _ _ _ henvs h0 _ _ _ _ _ _ _ _ _ hlast ih =>
      subst h0 hlast
      have aux : ∀ k (hk : k < Ωs.length), Ωs[k].upConstraints = Ωs[0].upConstraints := by
        intro k
        induction k with
        | zero => intro _; rfl
        | succ k ihk =>
            intro hk
            have hs := ih k (by omega)
            simp only [Env.upConstraints_consAnonList] at hs
            exact hs.trans (ihk (by omega))
      exact aux ops.length (by omega)

private theorem EvalRv.upConstraints_eq {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω Ω' : Env} {rv : BC.Rvalue} {v : Value} (h : EvalRv D Δ Γ Ω rv v Ω') :
    Ω'.upConstraints = Ω.upConstraints := by
  cases h with
  | op _ hop | boolNot _ hop _ _ | intNot _ hop _ _ | intNeg _ hop _ _ _
  | intCast _ hop _ _ | boolCast _ hop _ _ | new _ hop _ =>
      exact EvalOp.upConstraints_eq hop
  | binOpArith _ h1 _ h2 _ _ _ | binOpCmp _ h1 _ h2 _ _ | binOpBoolCmp _ h1 _ h2 _ _
  | binOpBit _ h1 _ h2 _ _ | binOpBoolBit _ h1 _ h2 _ _ | binOpShift _ h1 _ h2 _ _ =>
      exact (EvalOp.upConstraints_eq h2).trans (EvalOp.upConstraints_eq h1)
  | mutBorrow _ _ _ _ _ _ _ hw _ | resBorrow _ _ _ _ _ _ _ _ _ _ hw _
  | shrBorrowFresh _ _ _ _ _ _ _ hw _ =>
      cases hw with | base _ _ hΩ => subst hΩ; rfl
  | shrBorrowBorrow _ hc _ _ _ _ _ _ _ _ hw _ | shrBorrowLoan _ hc _ _ _ _ _ _ _ hw _ =>
      have h1 : _ = _ := hc.cyclicSetsEq.upConstraints
      cases hw with | base _ _ hΩ => subst hΩ; exact h1
  | fnPtr =>
      rename_i hΩ
      exact congrArg Env.upConstraints hΩ

/-- BC rvalue evaluation preserves `BC.Env.ValidLifetimes`. -/
theorem BC.EvalRv.validLifetimes {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : LftCtx}
    {Ω Ω' : BC.Env} {rv : BC.Rvalue} {τ : BC.Ty}
    (hrv : BC.EvalRv D Δ Γ Ω rv τ Ω') (hΩ : BC.Env.ValidLifetimes Γ Ω) :
    BC.Env.ValidLifetimes Γ Ω' := by
  cases hrv with
  | op _ hop | boolNot _ hop _ | intNot _ hop _ | intNeg _ hop _ _ | intCast _ hop _
  | boolCast _ hop _ | new _ hop _ =>
      exact (BC.EvalOp.freshBelow (γ := ⟨""⟩) hop hΩ).2
  | binOpArith _ h1 h2 _ | binOpCmp _ h1 h2 _ | binOpBoolCmp _ h1 h2 _
  | binOpBit _ h1 h2 _ | binOpBoolBit _ h1 h2 _ | binOpShift _ h1 h2 _ =>
      exact (BC.EvalOp.freshBelow (γ := ⟨""⟩) h2 (BC.EvalOp.freshBelow (γ := ⟨""⟩) h1 hΩ).2).2
  | mutBorrow _ _ _ hvp hβ hge hw _ =>
      exact hw.allValid hΩ (.mutLoan rfl (BC.LftValid_some.mpr (hge.live hβ)) hvp)
  | resBorrow _ hacc hα hle _ _ hvp hvf hw _ =>
      exact hw.allValid hΩ (.resLoan rfl (BC.LftValid_some.mpr hα)
        (BC.LftValid_some.mpr (hle.live hα)) hvp (Call.envAccess_allValid hΩ hacc) hvf)
  | shrBorrowFresh _ hacc hβ hge _ hw _ =>
      exact hw.allValid hΩ (.shrLoan rfl (BC.LftValid_some.mpr (hge.live hβ))
        (Call.envAccess_allValid hΩ hacc))
  | shrBorrowBorrow | shrBorrowLoan | fnPtr => exact hΩ

/-- Single-step assignment realization from unpacked BC premises at a fixed rvalue choice. -/
theorem assign_sim_realization_step_of_namespace
    {Δ : TyVarCtx} {Γ : LftCtx} {n : Nat} {Ω : Env}
    {s : BC.Statement} {p₀ : BC.Place} {rv₀ : BC.Rvalue}
    {τ_rv : BC.Ty} {Ω_r₁ : BC.Env} {τ_dest : BC.Ty} {π_dest : BC.Path} {Ω_r₂ : BC.Env}
    {P : Env → Prop} {ν : SymbolicId → SymbolicId} {Q : Value → Env → Prop}
    (hinj : Function.Injective ν)
    (hchoose : (∃ Ω' v, EvalRv D Δ Γ Ω rv₀ v Ω' ∧ Env.SimInvariant D Δ Γ [v] Ω' ∧
      Env.HeldPinned Γ [v] Ω' ∧ Q v Ω' ∧
      Ω'.toBCWithSymbolicIds ν = Ω_r₁ ∧ v.toBCWithSymbolicIds ν = τ_rv ∧
      P (Env.consAnon v Ω')) ∨ EvalRvAbort D Δ Γ Ω rv₀)
    (hpin2 : ∀ {Ω₁ : Env} {v_rv : Value} {i : Nat} {root out v_dest : Value} {Pi : PathElems},
      Env.SimInvariant D Δ Γ [v_rv] Ω₁ → Q v_rv Ω₁ → Ω₁.lookup i = some root →
      Read root Pi v_dest → Write root Pi v_rv out →
      Env.HiddenPinned2W Γ (Env.consAnonList [] ((Ω₁.update i out).pushAnon v_dest)))
    (hfinish : ∀ {Ω Ω' p v old π},
      Env.SimInvariant D Δ Γ [v] Ω → P (Env.consAnon v Ω) →
      Place Γ Ω p .mut old π → EnvWrite Ω π v Ω' → P (Ω'.pushAnon old))
    (hs : s = .assign p₀ rv₀) (hD : D.WellFormed)
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hrv : BC.EvalRv D Δ.toBC Γ (Ω.toBCWithSymbolicIds ν) (rvalueWithSymbolicIds ν rv₀) τ_rv Ω_r₁)
    (hacc : BC.Env.PlaceProj Γ Ω_r₁ p₀ .mut τ_dest π_dest)
    (hdrop : BC.Forgettable D Δ.toBC Γ ∅ false τ_dest)
    (hcompat : BC.Compat D τ_rv τ_dest)
    (hwr : BC.Env.Write Ω_r₁ π_dest τ_rv Ω_r₂)
    (hup_out : ∀ c ∈ Ω.upConstraints, ∀ γ, BC.LftLe Γ (some c.longer) (some γ) →
      ∀ x τ', (x, τ') ∈ Ω_r₂.bindings → γ ∉ τ'.lifetimes) :
    (∃ Ω', EvalStmt D Δ Γ Ω n s (.state .unit Γ Ω') ∧
      Env.SimInvariant D Δ Γ [] Ω' ∧
      Ω'.upConstraints = Ω.upConstraints ∧
      (∀ a ∈ Ω'.hidden, a ∈ Ω.hidden) ∧
      (∀ p ∈ Ω'.anchors, p ∈ Ω.anchors) ∧
      Ω'.toBCWithSymbolicIds ν = Ω_r₂ ∧ P Ω') ∨
      EvalStmt D Δ Γ Ω n s .abort := by
  by_cases habort : EvalRvAbort D Δ Γ Ω rv₀
  · exact Or.inr (.assignAbort hs habort rfl)
  refine Or.inl ?_
  obtain ⟨Ω₁, v_rv, hrv_l, hinv₁, hheld₁, hQ₁, hΩ₁, hto_rv, hP₁⟩ :=
    hchoose.resolve_right habort
  rw [← hΩ₁] at hacc hwr
  obtain ⟨τ_dest₀, Ω_r₀, hacc, hdrop, hcompat, hwr, hback⟩ :=
    assign_destination_of_namespace hinj hinv₁ hto_rv hacc hdrop hcompat hwr
  have hto_rv₀ : v_rv.toBC = v_rv.toBC := rfl
  have hcore₁ := hinv₁.core
  have hvf₁ := hinv₁.varFrozen
  have hclosed₁ :
      Env.ClosedCycles (Env.consAnonList [v_rv] Ω₁) := hinv₁.closedCycles
  obtain ⟨hwf₁, hanon₁, hfrozen₁, hanch₁⟩ := hcore₁
  replace hfrozen₁ := hfrozen₁.stored
  replace hanch₁ := hanch₁.stored
  obtain ⟨i, Pi⟩ := π_dest
  obtain ⟨v_dest, i_l, hpl, hto_dest, hal_dest, hup, hmut⟩ :=
    access_toBC_mut_held_supported (held := [v_rv]) hwf₁ hinv₁.hiddenWf
      (Env.ClosedCycles.tail_consAnon hclosed₁) hacc
  have hfindOut := hpl.findVarPos_of_closed (Env.ClosedCycles.tail_consAnon hclosed₁)
  cases hpl with
  | base hfind hlook_dest hpe =>
      rename_i rootPos root
      have hpos := Option.some.inj (hfind.symm.trans hfindOut)
      change rootPos = i_l at hpos
      subst rootPos
      have hread_dest := place_mut_read hmut hlook_dest
      have hvisDest : Ω₁.VisiblePath ⟨i_l, BC.PathElems.toLLBCA Pi⟩ :=
        Env.visiblePath_of_mutable hfind hmut hup (BC.PathElems.bot_not_mem_toLLBCA Pi)
      have hcurDest := Env.lt_curFrame_length_of_findVarPos hfind
      have hlookHeld :
          (Env.consAnon v_rv Ω₁).lookup (i_l + 1) =
            some _ :=
        (consAnon_lookup_succ v_rv Ω₁ i_l).trans
          hlook_dest
      have hreadHeld :
          EnvRead (Env.consAnonList [v_rv] Ω₁)
            ⟨i_l + 1, BC.PathElems.toLLBCA Pi⟩ v_dest := by
        change EnvRead (Env.consAnon v_rv Ω₁)
          ⟨i_l + 1, BC.PathElems.toLLBCA Pi⟩ v_dest
        exact EnvRead.base hlookHeld hread_dest.toRead
      -- A `.mut` place never enters a shared loan, so the accessed value is
      -- well formed at the *ambient* index `∅`, not merely at some index;
      -- `Forgettable.of_toBC` ties the two indices, and `hdrop` is at `∅`.
      have hwf_dest : v_dest.WellFormed D Δ
          (Env.hctx Γ (Env.consAnonList [v_rv] Ω₁)) ∅ := by
        obtain ⟨p, hget, hvalue⟩ :=
          Option.map_eq_some_iff.mp hlook_dest
        have hrootWf := hwf₁.bindingsWf p (by
          simp only [Env.consAnonList, Env.consAnon,
            Env.bindings_cons_binding, List.mem_cons]
          exact Or.inr (List.mem_of_getElem? hget))
        rw [hvalue] at hrootWf
        exact hrootWf.mutRead hread_dest
      have hvis_dest := BC.EnvAccess.not_mem_hidden hinv₁.hiddenWf hacc
      have hforget_dest :
          Forgettable D Δ (Env.hctx Γ (Env.consAnonList [v_rv] Ω₁)) ∅ false v_dest :=
        Forgettable.of_toBC_hctx hD hwf_dest (hwf₁.allLive_read hreadHeld)
          hvis_dest hto_dest hdrop (hreadHeld.hiddenLive_hctx Γ)
          (hreadHeld.anchorsDead_of_hiddenWf hinv₁.hiddenWf
            (BC.PathElems.bot_not_mem_toLLBCA Pi))
      have hover_dest := hinv₁.overwritable_held_place_hctx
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
          hclosed₁.tail_consAnon hmut hup
      obtain ⟨Ω_b, hbot⟩ :=
        writeExists_of_place
          (.base hfind hlook_dest hpe)
          (.bot none τ_dest₀)
      have hbotHeld :=
        hbot.consAnonList (held := [v_rv])
      have hwfMoved :
          Env.WellFormedAndLive D Δ Γ
            (Env.consAnon v_dest
              (Env.consAnon v_rv Ω_b)) := by
        change WellFormedVal D Δ Γ v_dest
          (Env.consAnonList [v_rv] Ω_b)
        exact wf_move_relocate hwf₁
          hto_dest (BC.Compat.refl) (hto_dest ▸ (hwf_dest.weak hD).toBCWF) hbotHeld
          (Env.UnfoldedPath.consAnonList (held := [v_rv]) hup)
          (hmut.consAnonList (held := [v_rv]))
          (BC.PathElems.bot_not_mem_toLLBCA Pi)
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
                  MutRead out_new (BC.PathElems.toLLBCA Pi) v_rv :=
                hread_dest.write_new hwrite_new
              have hlookNew :
                  (Env.consAnon v_dest
                    (Ω₁.update i_l out_new)).lookup
                      (i_l + 1) = some out_new :=
                (consAnon_lookup_succ v_dest
                  (Ω₁.update i_l out_new) i_l).trans
                  (Env.lookup_update_self hlook_dest)
              have hwriteRestore :
                  Write out_new (BC.PathElems.toLLBCA Pi)
                    (.bot none τ_dest₀) out_bot :=
                hwrite_new.replace hwrite_bot
              have hrestore :
                  EnvWrite
                    (Env.consAnon v_dest
                      (Ω₁.update i_l out_new))
                    ⟨i_l + 1, BC.PathElems.toLLBCA Pi⟩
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
                  hrestore (BC.PathElems.bot_not_mem_toLLBCA Pi)
                  (Value.UnfoldedPath.write hwrite_new
                    (hup _ hlook_dest))
              have hPOut := hfinish hinv₁ hP₁
                (.base hfind hlook_dest hpe)
                (EnvWrite.base hlook_new hwrite_new rfl)
              have hfinal_bc :
                  ((Ω₁.update i_l out_new).pushAnon v_dest).toBCWithSymbolicIds ν = Ω_r₂ := by
                change ((Ω₁.update i_l out_new).pushAnon v_dest).toBC.substSymbolicIds ν = Ω_r₂
                have hraw : ((Ω₁.update i_l out_new).pushAnon v_dest).toBC = Ω_r₀ := by
                  simpa using hΩ₂
                rw [hraw]
                exact hback
              refine ⟨
                (Ω₁.update i_l out_new).pushAnon v_dest,
                EvalStmt.assign hs hrv_l
                  (.base hfind hlook_dest hpe)
                  (hforget_dest.mono (Env.hctx_le_hctx _ _) fun η _ hη =>
                    (Env.hctx_live_iff _ _ η).mpr
                      ((BC.LftCtx.extend_nil_live _ _ η).mpr ((Env.hctx_live_mem_iff _ _ η).mp hη)))
                  hover_dest hcompat_l
                  (EnvWrite.base hlook_new hwrite_new rfl)
                  rfl rfl,
                ?_,
                by
                  have h1 : Ω₁.upConstraints = Ω.upConstraints := EvalRv.upConstraints_eq hrv_l
                  simpa [Env.pushAnon, Env.consAnon] using h1,
                by
                  intro a ha
                  have hhidSwap := Env.mem_hidden_swap hlook_dest hread_dest.toRead hwrite_new
                  have ha₁ : a ∈ (Env.consAnon v_rv Ω₁).hidden :=
                    (hhidSwap a).mp (by simpa [Env.hidden_pushAnon, Env.hidden_consAnon] using ha)
                  exact Call.EvalRv.hidden_mem hinv.core.wellFormedAndLive.toWellFormed
                    hinv.closedCycles hrv_l a ha₁,
                by
                  have hA₁ : ∀ q ∈ (Env.consAnon v_rv Ω₁).anchors, q ∈ Ω.anchors :=
                    Env.anchors_sub_of_folds_m262B
                      (by simpa only [Env.consAnonList] using hinv₁.hiddenWf.1)
                      (Call.EvalRv.folds_mem hinv.core.wellFormedAndLive.toWellFormed
                        hinv.closedCycles hrv_l)
                      (Call.EvalRv.hidden_mem hinv.core.wellFormedAndLive.toWellFormed
                        hinv.closedCycles hrv_l)
                  intro q hq
                  apply hA₁ q
                  have hperm := Env.folds_swap_perm hlook_dest hread_dest.toRead hwrite_new
                  simp only [Env.anchors, Env.folds_consAnon]
                  exact (hperm.flatMap_right _).mem_iff.mp (by
                    simpa only [Env.anchors, Env.folds, Env.bindings_pushAnon,
                      List.flatMap_cons] using hq),
                hfinal_bc, hPOut⟩
              ·
                  have hhidSwap := Env.mem_hidden_swap hlook_dest hread_dest.toRead hwrite_new
                  have hW : Env.hctx Γ ((Ω₁.update i_l out_new).pushAnon v_dest) =
                      Env.hctx Γ (Env.consAnon v_rv Ω₁) :=
                    id (Env.hctx_eq_of_folds_mem fun f => by
                      have hp := (Env.folds_swap_perm hlook_dest hread_dest.toRead
                        hwrite_new).mem_iff (a := f)
                      rw [Env.folds_consAnon]
                      simpa only [Env.folds, Env.bindings_pushAnon, List.flatMap_cons] using hp)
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
                  have hp2T := hpin2 hinv₁ hQ₁ hlook_dest hread_dest.toRead hwrite_new
                  have hkT : Env.SimKitB D Δ Γ
                      (Env.consAnonList [] ((Ω₁.update i_l out_new).pushAnon v_dest)) :=
                    Env.SimKitB.swapPlace (Ω := Ω₁) (π := ⟨i_l, BC.PathElems.toLLBCA Pi⟩)
                      hinv₁.kitB
                      (.base hlook_dest hread_dest.toRead) (EnvWrite.base hlook_new hwrite_new rfl)
                      hvisDest
                      (Env.mem_hidden_swap hlook_dest hread_dest.toRead hwrite_new)
                      (fun p => by
                        have h := Env.folds_swap_perm hlook_dest hread_dest.toRead hwrite_new
                        simp only [Env.anchors, Env.folds_consAnon]
                        exact (h.flatMap_right _).mem_iff)
                  have hdoT : Env.OuterProtForms D Δ Γ
                      (Env.consAnonList [] ((Ω₁.update i_l out_new).pushAnon v_dest)) :=
                    Env.OuterProtForms.of_outFrames (Ω := Env.consAnonList [v_rv] Ω₁)
                      hinv₁.outerProtForms
                      (by
                        change ((Ω₁.update i_l out_new).pushAnon v_dest).curFrame.bindings.length =
                          (Env.consAnon v_rv Ω₁).curFrame.bindings.length
                        simp [Env.curFrame_bindings_length_update])
                      (by
                        change ((Ω₁.update i_l out_new).pushAnon v_dest).outFrames.bindings =
                          (Env.consAnonList [v_rv] Ω₁).outFrames.bindings
                        rw [Env.outFrames_consAnonList]
                        have h1 : ((Ω₁.update i_l out_new).pushAnon v_dest).outFrames =
                            (Ω₁.update i_l out_new).outFrames :=
                          Env.outFrames_consAnonList [v_dest] _
                        rw [h1]
                        exact Env.outFrames_write_place
                          (.base hfind hlook_dest hpe) hclosed₁.tail_consAnon
                          (EnvWrite.base hlook_new hwrite_new rfl))
                      (fun a => by
                        change a ∈ ((Ω₁.update i_l out_new).pushAnon v_dest).hidden ↔
                          a ∈ (Env.consAnon v_rv Ω₁).hidden
                        rw [← hhidSwap a, Env.hidden_pushAnon, Env.hidden_consAnon])
                      (fun p => by
                        have h := Env.folds_swap_perm hlook_dest hread_dest.toRead hwrite_new
                        simp only [Env.anchors, Env.folds_consAnon, Env.consAnonList]
                        exact (h.flatMap_right _).mem_iff)
                  have hoFE :
                      (Env.consAnonList [] ((Ω₁.update i_l out_new).pushAnon v_dest)).outFrames =
                        (Env.consAnonList [v_rv] Ω₁).outFrames := by
                    change ((Ω₁.update i_l out_new).pushAnon v_dest).outFrames = _
                    rw [Env.outFrames_consAnonList]
                    have h1 : ((Ω₁.update i_l out_new).pushAnon v_dest).outFrames =
                        (Ω₁.update i_l out_new).outFrames :=
                      Env.outFrames_consAnonList [v_dest] _
                    rw [h1]
                    exact Env.outFrames_write_place_env
                      (.base hfind hlook_dest hpe) hclosed₁.tail_consAnon
                      (EnvWrite.base hlook_new hwrite_new rfl)
                  have hksT : Env.SimKitKS D Δ Γ [] ((Ω₁.update i_l out_new).pushAnon v_dest) :=
                    Env.SimKitKS.of_outFramesB hinv₁ (congrArg Env.bindings hoFE)
                      (fun a => by
                        change a ∈ ((Ω₁.update i_l out_new).pushAnon v_dest).hidden ↔
                          a ∈ (Env.consAnon v_rv Ω₁).hidden
                        rw [← hhidSwap a, Env.hidden_pushAnon, Env.hidden_consAnon])
                      (fun p => by
                        have h := Env.folds_swap_perm hlook_dest hread_dest.toRead hwrite_new
                        simp only [Env.anchors, Env.folds_consAnon, Env.consAnonList]
                        exact (h.flatMap_right _).mem_iff)
                  /- The stored landing clauses (round m98I, LL-HS/EC): the store writes in the
                     current frame and swaps the held value for the old one; the frames below
                     are untouched, hidden lifetimes and anchor pairs kept. -/
                  obtain ⟨hloT, hploT⟩ := hinv₁.outerShift_m98I (held' := [])
                    (Ω' := (Ω₁.update i_l out_new).pushAnon v_dest)
                    (Env.shift_of_outFrames_m98I (congrArg Env.bindings hoFE))
                    (fun a => by
                      change a ∈ ((Ω₁.update i_l out_new).pushAnon v_dest).hidden ↔
                        a ∈ (Env.consAnon v_rv Ω₁).hidden
                      rw [← hhidSwap a, Env.hidden_pushAnon, Env.hidden_consAnon])
                    (fun q hq => by
                      have h := Env.folds_swap_perm hlook_dest hread_dest.toRead hwrite_new
                      simp only [Env.anchors, Env.folds_consAnon, Env.consAnonList] at hq ⊢
                      exact (h.flatMap_right _).mem_iff.mpr hq)
                  /- F‴ₕ (round m208A): the held value is written at the visible destination
                     and the old value pushed (`Env.fksCorr_writeHead_m208A`). -/
                  have hfvaT : Env.FksViewHidUnprot_m112D D Δ Γ
                      (Env.consAnonList [] ((Ω₁.update i_l out_new).pushAnon v_dest)) := by
                    have hHs : ∀ a, a ∈ (Env.consAnon v_dest (Ω₁.update i_l out_new)).hidden ↔
                        a ∈ (Env.consAnon v_rv Ω₁).hidden := hhidSwap
                    have hAs : ∀ p, p ∈ (Env.consAnon v_dest (Ω₁.update i_l out_new)).anchors ↔
                        p ∈ (Env.consAnon v_rv Ω₁).anchors := fun p => by
                      have h := Env.folds_swap_perm hlook_dest hread_dest.toRead hwrite_new
                      simp only [Env.anchors, Env.folds_consAnon]
                      exact (h.flatMap_right _).mem_iff
                    obtain ⟨xd, rd, hgetd, hvd⟩ := id hvisDest
                    obtain rfl : rd = _ := Option.some.inj
                      ((by simp [Env.lookup, hgetd] : Ω₁.lookup i_l = some rd).symm.trans hlook_dest)
                    have hc : Env.FksCorr_m208A (Env.consAnon v_dest (Ω₁.update i_l out_new))
                        (Env.consAnon v_rv Ω₁) :=
                      Env.fksCorr_writeHead_m208A (Ω := Ω₁) (E := Env.consAnon v_rv Ω₁) (o := 1)
                        (fun j => by simp [Env.bindings_consAnon]) hgetd hwrite_new hvd
                        (Env.chain_congr_perm hHs hAs)
                        (.inl ⟨i_l + 1, _, _, _, by simpa [Env.bindings_consAnon] using hgetd,
                          hread_dest.toRead, hvd⟩)
                        (.inl ⟨0, .anon, v_rv, [], by simp [Env.bindings_consAnon], .base rfl rfl,
                          Value.visibleAlong_nil _⟩)
                    exact hinv₁.fksViewHidUnprot.of_corr_m208A hinv₁.hiddenPinned hinv₁.hiddenWf hHs hAs hc
                  /- `outer_unexposed` (round m248B, R2 of `reports/bc3-wI-m238.md`): the store
                     writes in the current frame; frames below and anchor pairs kept. -/
                  have houT : Env.MembersUnexposed_m210C D Γ
                      (Env.consAnonList [] ((Ω₁.update i_l out_new).pushAnon v_dest)) :=
                    hinv₁.outerUnexposed.of_outFrames_anchors_m244B hoFE subset_rfl subset_rfl
                      (fun p => by
                        have h := Env.folds_swap_perm hlook_dest hread_dest.toRead hwrite_new
                        simp only [Env.anchors, Env.folds_consAnon, Env.consAnonList]
                        exact (h.flatMap_right _).mem_iff)
                  refine Env.SimInvariant.PreFlip.toSimOO_m98I (hk := hkT) (hdo := hdoT)
                    (hks := hksT) (hlo := hloT) (hplo := hploT) (hfva := hfvaT) (hou := houT)
                    /- round m354A: `outer_nf_syn` (outer frames, hidden lifetimes and anchor pairs kept) -/
                    (hnf := hinv₁.outerNFSyn_outFramesB_m354A (congrArg Env.bindings hoFE) (fun a => by
                        change a ∈ ((Ω₁.update i_l out_new).pushAnon v_dest).hidden ↔
                          a ∈ (Env.consAnon v_rv Ω₁).hidden
                        rw [← hhidSwap a, Env.hidden_pushAnon, Env.hidden_consAnon]) (fun p => by
                        have h := Env.folds_swap_perm hlook_dest hread_dest.toRead hwrite_new
                        simp only [Env.anchors, Env.folds_consAnon, Env.consAnonList]
                        exact (h.flatMap_right _).mem_iff))
                    /- round m418B: `rb_hidden_eq` (the held value is written at the destination, the
                       old value pushed) -/
                    (hrb := by
                      rw [Env.consAnonList_nil]
                      have hE : Env.RbHiddenEq (Env.consAnon v_rv Ω₁) := hinv₁.rbHiddenEq
                      have hroot := hE.lookup hlookHeld
                      refine Env.RbHiddenEq.of_values (Env.consAnon v_rv Ω₁).hidden (fun p hp => ?_)
                        fun a ha => (hhidSwap a).mp ha
                      rw [Env.bindings_pushAnon] at hp
                      rcases List.mem_cons.mp hp with rfl | hp
                      · exact hroot.read hread_dest.toRead
                      · rcases Env.mem_bindings_update_m418B hp with h' | h'
                        · exact hE.value (p := p) (by rw [Env.bindings_consAnon]; exact List.mem_cons_of_mem _ h')
                        · exact h' ▸ hroot.write (hE.value (p := (.anon, v_rv)) (by
                            rw [Env.bindings_consAnon]
                            exact List.mem_cons_self ..)) hwrite_new)
                    (hmb := hinv₁.outerMbSyn_outFramesB_m367B (congrArg Env.bindings hoFE) (fun a => by
                        change a ∈ ((Ω₁.update i_l out_new).pushAnon v_dest).hidden ↔
                          a ∈ (Env.consAnon v_rv Ω₁).hidden
                        rw [← hhidSwap a, Env.hidden_pushAnon, Env.hidden_consAnon]) (fun p => by
                        have h := Env.folds_swap_perm hlook_dest hread_dest.toRead hwrite_new
                        simp only [Env.anchors, Env.folds_consAnon, Env.consAnonList]
                        exact (h.flatMap_right _).mem_iff))
                    (hpin2V := by
                      simpa only [Env.consAnonList_nil, Env.pushAnon, Env.consAnon] using
                        hinv₁.curHiddenPinned2V.assign hinv₁.heldHiddenPinned2V hlook_dest
                          hread_dest.toRead hwrite_new)
                    (hvf := by
                    have hvf₀ : Env.VarPayloadsFrozen Γ Ω₁ := hvf₁.of_consAnon
                    have hvw := hvf₀.write (EnvWrite.base hlook_new hwrite_new rfl)
                      (BC.PathElems.var_not_mem_toLLBCA _) hvf₁.top
                    refine Env.VarPayloadsFrozen.of_payloads fun p hp w hw => ?_
                    simp only [Env.consAnonList, Env.bindings_pushAnon, List.mem_cons] at hp
                    rcases hp with rfl | hp
                    · exact hvf₀.read (.base hlook_dest hread_dest.toRead) w hw
                    · exact hvw.payload hp hw) ?_
                  exact ⟨⟨
                    Env.WellFormedAndLive.pushAnon_of_consAnon
                      hwfRestored,
                    fun hm hb => by
                      rw [Env.consAnonList_nil, hW]
                      exact (Env.AnonDroppable.pushAnon
                        (hanon₁.write_place
                          (.base hfind hlook_dest hpe)
                          hclosed₁.tail_consAnon
                          (EnvWrite.base hlook_new
                            hwrite_new rfl))
                        hforget_dest) hm hb,
                    (hfrozen₁.of_outFrames (fun q hq => by
                        change q ∈ (Ω₁.update i_l out_new).outFrames.bindings at hq
                        rw [Env.outFrames_write_place (.base hfind hlook_dest hpe)
                          hclosed₁.tail_consAnon (EnvWrite.base hlook_new hwrite_new rfl)] at hq
                        exact hq)).toOuterFrozen (Env.hctx_frozen_le_of_eq
                          (Env.hctx_eq_of_folds_mem fun f => by
                            have hp := Env.folds_swap_perm hlook_dest hread_dest.toRead hwrite_new
                            have e₁ : (Env.consAnonList [] ((Ω₁.update i_l out_new).pushAnon
                                v_dest)).folds =
                                v_dest.folds ++ (Ω₁.update i_l out_new).folds := by
                              simp [Env.folds]
                            have e₂ : (Env.consAnonList [v_rv] Ω₁).folds = v_rv.folds ++ Ω₁.folds :=
                              Env.folds_consAnon v_rv Ω₁
                            rw [e₁, e₂]
                            exact hp.mem_iff))
                      , (hanch₁.of_outFrames (fun q hq => by
                        change q ∈ (Ω₁.update i_l out_new).outFrames.bindings at hq
                        rw [Env.outFrames_write_place (.base hfind hlook_dest hpe)
                          hclosed₁.tail_consAnon (EnvWrite.base hlook_new hwrite_new rfl)] at hq
                        exact hq)).toStored (Env.hctx_frozen_le_of_eq
                          (Env.hctx_eq_of_folds_mem fun f => by
                            have hp := Env.folds_swap_perm hlook_dest hread_dest.toRead hwrite_new
                            have e₁ : (Env.consAnonList [] ((Ω₁.update i_l out_new).pushAnon
                                v_dest)).folds =
                                v_dest.folds ++ (Ω₁.update i_l out_new).folds := by
                              simp [Env.folds]
                            have e₂ : (Env.consAnonList [v_rv] Ω₁).folds = v_rv.folds ++ Ω₁.folds :=
                              Env.folds_consAnon v_rv Ω₁
                            rw [e₁, e₂]
                            exact hp.mem_iff))
                      ⟩,
                    hclosedOut,
                    Env.BorrowDepAcyclic.assign_restore hrv_l
                      hinv₁ (.base hfind hlook_dest hpe)
                      (EnvWrite.base hlook_new hwrite_new rfl),
                    Env.HiddenWf.assign hinv₁.hiddenWf hlook_dest hread_dest.toRead
                      hwrite_new (BC.PathElems.bot_not_mem_toLLBCA Pi)
                      (hinv₁.hiddenWf.held_toBC_of_valid fun a ha => by
                        have hτ := Call.evalRv_value_allValid hD hrv
                          (Call.Env.SimInvariant.image_allValid hinv ν)
                        rw [← hto_rv, Value.toBCWithSymbolicIds, allValidLifetimes_substSymbolicIds] at hτ
                        have hl := BC.Ty.lifetimes_allLive hτ a ha
                        simp only [BC.LftCtx.lifetimes, Finset.mem_union]
                        exact Or.inl hl),
                    (Env.selfrefFields_assign hlook_dest hread_dest hwrite_new hvisDest hcurDest
                      hheld₁
                      ⟨hinv₁.hiddenPinned, hinv₁.pinnedLinks, hinv₁.frozenKillSteps⟩).1,
                    (Env.selfrefFields_assign hlook_dest hread_dest hwrite_new hvisDest hcurDest
                      hheld₁
                      ⟨hinv₁.hiddenPinned, hinv₁.pinnedLinks, hinv₁.frozenKillSteps⟩).2.1,
                    (Env.selfrefFields_assign hlook_dest hread_dest hwrite_new hvisDest hcurDest
                      hheld₁
                      ⟨hinv₁.hiddenPinned, hinv₁.pinnedLinks, hinv₁.frozenKillSteps⟩).2.2,
                    hinv₁.outerRevealedCovered.of_outFrames_hctx (fun q hq => by
                        change q ∈ (Ω₁.update i_l out_new).outFrames.bindings at hq
                        rw [Env.outFrames_write_place (.base hfind hlook_dest hpe)
                          hclosed₁.tail_consAnon (EnvWrite.base hlook_new hwrite_new rfl)] at hq
                        exact hq)
                      (fun a => by
                        change a ∈ ((Ω₁.update i_l out_new).pushAnon v_dest).hidden ↔
                          a ∈ (Env.consAnon v_rv Ω₁).hidden
                        rw [← hhidSwap a, Env.hidden_pushAnon, Env.hidden_consAnon]) hW,
                    Env.AnchorsContained.assign hinv₁.anchorsContained hinv₁.hiddenWf hlook_dest
                      hread_dest.toRead hwrite_new,
                      hp2T,
                      hinv₁.anchorsAcyclic.of_folds_subset fun f hf => by
                        have h := Env.folds_swap_perm hlook_dest hread_dest.toRead hwrite_new
                        have e1 : ((Ω₁.update i_l out_new).pushAnon v_dest).folds =
                            v_dest.folds ++ (Ω₁.update i_l out_new).folds := by
                          simp [Env.folds, Env.bindings_pushAnon]
                        have e2 : (Env.consAnonList [v_rv] Ω₁).folds = v_rv.folds ++ Ω₁.folds := by
                          simp [Env.folds, Env.consAnonList, Env.bindings_consAnon]
                        rw [Env.consAnonList_nil, e1] at hf
                        rw [e2]
                        exact h.subset hf,
                      Env.FrozenKillSteps2W.ofReal (Env.FrozenKillStepsHeld2.assign hlook_dest
                        hread_dest hwrite_new hvisDest hcurDest hinv₁.hiddenPinned hinv₁.fks2),
                      by
                        have hup₁ := hinv₁.upWf
                        have hU₁ : Ω₁.upConstraints = Ω.upConstraints := by
                          have h1 := EvalRv.upConstraints_eq hrv_l
                          exact h1
                        have hU_out : (Env.consAnonList [] ((Ω₁.update i_l out_new).pushAnon v_dest)).upConstraints =
                            Ω₁.upConstraints := by simp
                        have hAs : ∀ p, p ∈ ((Ω₁.update i_l out_new).pushAnon v_dest).anchors ↔
                            p ∈ (Env.consAnon v_rv Ω₁).anchors := fun p => by
                          have h := Env.folds_swap_perm hlook_dest hread_dest.toRead hwrite_new
                          simp only [Env.anchors, Env.folds_consAnon]
                          exact (h.flatMap_right _).mem_iff
                        refine ⟨fun c hc => ?_, fun c hc γ hle x v hb => ?_, fun γ hγ c hc hr => ?_⟩
                        · have hc₁ : c ∈ (Env.consAnonList [v_rv] Ω₁).upConstraints := by
                            simpa only [hU_out, Env.upConstraints_consAnonList] using hc
                          exact ⟨List.mem_toFinset.mpr ((hhidSwap c.shorter).mpr
                              (List.mem_toFinset.mp (hup₁.1 c hc₁).1)), (hup₁.1 c hc₁).2⟩
                        · have hc₁ : c ∈ (Env.consAnonList [v_rv] Ω₁).upConstraints := by
                            simpa only [hU_out, Env.upConstraints_consAnonList] using hc
                          have hcΩ : c ∈ Ω.upConstraints := by
                            simpa only [Env.upConstraints_consAnonList, hU₁] using hc₁
                          rw [Env.consAnonList_nil] at hb
                          rw [Env.bindings_eq_curFrame_append, List.mem_append] at hb
                          rcases hb with hcur | hout
                          · have hmem₂ : (x, v.toBC.substSymbolicIds ν) ∈ Ω_r₂.bindings := by
                              rw [← hfinal_bc]
                              simp only [Env.toBCWithSymbolicIds, BC.Env.substSymbolicIds, Env.toBC,
                                bindingsToBC, List.mem_map, List.mem_filterMap]
                              exact ⟨(x, v.toBC), ⟨(BC.Binder.named x, v), hcur, rfl⟩, rfl⟩
                            have hnot := hup_out c hcΩ γ hle x (v.toBC.substSymbolicIds ν) hmem₂
                            rwa [BC.Ty.lifetimes_substSymbolicIds] at hnot
                          · rw [← Env.outFrames_bindings] at hout
                            have ho' : ((Ω₁.update i_l out_new).pushAnon v_dest).outFrames.bindings =
                                (Env.consAnonList [v_rv] Ω₁).outFrames.bindings :=
                              congrArg Env.bindings hoFE
                            rw [ho'] at hout
                            exact hup₁.2.1 c hc₁ γ hle x v (Env.mem_bindings_of_mem_outFrames hout)
                        · have hc₁ : c ∈ (Env.consAnonList [v_rv] Ω₁).upConstraints := by
                            simpa only [hU_out, Env.upConstraints_consAnonList] using hc
                          exact hup₁.2.2 γ hγ c hc₁ (Env.reach_mono_of_anchors (Finset.Subset.refl _)
                            (fun p hp => (hAs p).mp hp) hr)⟩

theorem assign_sim_realization_core_of_namespace
    {Δ : TyVarCtx} {Γ : LftCtx} {n : Nat} {Ω : Env}
    {s : BC.Statement} {p₀ : BC.Place} {rv₀ : BC.Rvalue}
    {P : Env → Prop} {ν : SymbolicId → SymbolicId} {Q : Value → Env → Prop}
    (hinj : Function.Injective ν)
    (hchoose : ∀ {τ Ω_r'},
      BC.EvalRv D Δ.toBC Γ (Ω.toBCWithSymbolicIds ν) (rvalueWithSymbolicIds ν rv₀) τ Ω_r' →
      RvalueFnArgsSymbolFree rv₀ →
      Env.SimInvariant D Δ Γ [] Ω → P Ω →
      (∃ Ω' v, EvalRv D Δ Γ Ω rv₀ v Ω' ∧ Env.SimInvariant D Δ Γ [v] Ω' ∧
        Env.HeldPinned Γ [v] Ω' ∧ Q v Ω' ∧
        Ω'.toBCWithSymbolicIds ν = Ω_r' ∧ v.toBCWithSymbolicIds ν = τ ∧
        P (Env.consAnon v Ω')) ∨ EvalRvAbort D Δ Γ Ω rv₀)
    (hpin2 : ∀ {Ω₁ : Env} {v_rv : Value} {i : Nat} {root out v_dest : Value} {Pi : PathElems},
      Env.SimInvariant D Δ Γ [v_rv] Ω₁ → Q v_rv Ω₁ → Ω₁.lookup i = some root →
      Read root Pi v_dest → Write root Pi v_rv out →
      Env.HiddenPinned2W Γ (Env.consAnonList [] ((Ω₁.update i out).pushAnon v_dest)))
    (hfinish : ∀ {Ω Ω' p v old π},
      Env.SimInvariant D Δ Γ [v] Ω → P (Env.consAnon v Ω) →
      Place Γ Ω p .mut old π → EnvWrite Ω π v Ω' → P (Ω'.pushAnon old))
    (hs : s = .assign p₀ rv₀) (hsym : RvalueFnArgsSymbolFree rv₀) (hD : D.WellFormed) :
    Env.SimInvariant D Δ Γ [] Ω →
    ∀ Out, BC.EvalStmt D Δ.toBC Γ (Ω.toBCWithSymbolicIds ν)
      (statementWithSymbolicIds ν s) Out →
      (∀ r Γ' Ω_r', BC.Outcome.state r Γ' Ω_r' ∈ Out →
        ∀ c ∈ Ω.upConstraints, ∀ γ, BC.LftLe Γ (some c.longer) (some γ) →
        ∀ x τ', (x, τ') ∈ Ω_r'.bindings → γ ∉ τ'.lifetimes) →
      P Ω →
      (∃ Ω', EvalStmt D Δ Γ Ω n s (.state .unit Γ Ω') ∧
        Env.SimInvariant D Δ Γ [] Ω' ∧
        Ω'.upConstraints = Ω.upConstraints ∧
        (∀ a ∈ Ω'.hidden, a ∈ Ω.hidden) ∧
        (∀ p ∈ Ω'.anchors, p ∈ Ω.anchors) ∧
        BC.Outcome.state .unit Γ (Ω'.toBCWithSymbolicIds ν) ∈ Out ∧ P Ω') ∨
        EvalStmt D Δ Γ Ω n s .abort := by
  intro hinv Out hbc hup_out hP
  have hs_bc : statementWithSymbolicIds ν s = .assign p₀ (rvalueWithSymbolicIds ν rv₀) := by
    simp only [hs, statementWithSymbolicIds]
  cases hbc with
  | switchSymbolic hs' | abort hs' | nop hs' | «return» hs' | «break» hs' | «continue» hs'
  | free hs' | switch hs' | matchCons hs' | matchAdt hs' | matchVariants hs' | loop hs'
  | call hs' | callPtr hs' => exact absurd (hs_bc.symm.trans hs') (by simp)
  | @assign _ _ _ _ p rv τ_rv Ω_r₁ τ_dest π_dest Ω_r₂
      hs' hrv hacc hdrop hcompat hwr hOut =>
      have he := hs_bc.symm.trans hs'
      injection he with hp hrv_eq
      subst p rv hOut
      rcases assign_sim_realization_step_of_namespace hinj (hchoose hrv hsym hinv hP)
          hpin2 hfinish hs hD hinv hrv hacc hdrop hcompat hwr
          (hup_out .unit Γ Ω_r₂ (Set.mem_singleton _)) with
        ⟨Ω', he', hi', hup', hhid', hanc', hbc', hP'⟩ | habort
      · exact Or.inl ⟨Ω', he', hi', hup', hhid', hanc', by rw [hbc']; exact Set.mem_singleton _, hP'⟩
      · exact Or.inr habort

/-- `assign_sim_realization_core_of_namespace` with clause 2 (P33) of the assigned value: the
    target's L7.2 is real (`Env.HiddenPinned2.assign`). -/
theorem assign_sim_realization2_of_namespace
    {Δ : TyVarCtx} {Γ : LftCtx} {n : Nat} {Ω : Env}
    {s : BC.Statement} {p₀ : BC.Place} {rv₀ : BC.Rvalue}
    {P : Env → Prop} {ν : SymbolicId → SymbolicId}
    (hinj : Function.Injective ν)
    (hchoose : ∀ {τ Ω_r'},
      BC.EvalRv D Δ.toBC Γ (Ω.toBCWithSymbolicIds ν) (rvalueWithSymbolicIds ν rv₀) τ Ω_r' →
      RvalueFnArgsSymbolFree rv₀ →
      Env.SimInvariant D Δ Γ [] Ω → P Ω →
      (∃ Ω' v, EvalRv D Δ Γ Ω rv₀ v Ω' ∧ Env.SimInvariant D Δ Γ [v] Ω' ∧
        Env.HeldPinned Γ [v] Ω' ∧ Env.HeldPinned2 Γ [v] Ω' ∧
        Ω'.toBCWithSymbolicIds ν = Ω_r' ∧ v.toBCWithSymbolicIds ν = τ ∧
        P (Env.consAnon v Ω')) ∨ EvalRvAbort D Δ Γ Ω rv₀)
    (hfinish : ∀ {Ω Ω' p v old π},
      Env.SimInvariant D Δ Γ [v] Ω → P (Env.consAnon v Ω) →
      Place Γ Ω p .mut old π → EnvWrite Ω π v Ω' → P (Ω'.pushAnon old))
    (hs : s = .assign p₀ rv₀) (hsym : RvalueFnArgsSymbolFree rv₀) (hD : D.WellFormed) :
    Env.SimInvariant D Δ Γ [] Ω →
    ∀ Out, BC.EvalStmt D Δ.toBC Γ (Ω.toBCWithSymbolicIds ν)
      (statementWithSymbolicIds ν s) Out →
      (∀ r Γ' Ω_r', BC.Outcome.state r Γ' Ω_r' ∈ Out →
        ∀ c ∈ Ω.upConstraints, ∀ γ, BC.LftLe Γ (some c.longer) (some γ) →
        ∀ x τ', (x, τ') ∈ Ω_r'.bindings → γ ∉ τ'.lifetimes) →
      P Ω →
      (∃ Ω', EvalStmt D Δ Γ Ω n s (.state .unit Γ Ω') ∧
        Env.SimInvariant D Δ Γ [] Ω' ∧
        Ω'.upConstraints = Ω.upConstraints ∧
        (∀ a ∈ Ω'.hidden, a ∈ Ω.hidden) ∧
        (∀ p ∈ Ω'.anchors, p ∈ Ω.anchors) ∧
        BC.Outcome.state .unit Γ (Ω'.toBCWithSymbolicIds ν) ∈ Out ∧ P Ω') ∨
        EvalStmt D Δ Γ Ω n s .abort :=
  assign_sim_realization_core_of_namespace (Q := fun v Ω' => Env.HeldPinned2 Γ [v] Ω') hinj
    hchoose
    (fun hinv₁ hQ hl hr hw => Env.HiddenPinned2W.ofReal
      (Env.HiddenPinned2.assign hinv₁.hiddenPinned2.real hQ hl hr hw)) hfinish hs hsym hD

/-- Single-step **`Eval-Assign` simulation** under decoupled `(Γ_bc, Γ_l)`, given both the
    BC rvalue step in `Γ_bc` and its forward transfer in `Γ_l`. -/
theorem assign_sim_step_decoupled {Δ : TyVarCtx} {Γ_bc Γ_l : LftCtx} {n : Nat} {Ω : Env}
    {s : BC.Statement} {p₀ : BC.Place} {rv₀ : BC.Rvalue}
    {τ_rv : BC.Ty} {Ω_r₁ : BC.Env} {τ_dest : BC.Ty} {π_dest : BC.Path} {Ω_r₂ : BC.Env}
    (η : Equiv.Perm SymbolicId)
    (hs : s = .assign p₀ rv₀) (hsym : RvalueFnArgsSymbolFree rv₀) (hD : D.WellFormed)
    (hcons : BC.LftCtx.ConservativeExt Γ_bc Γ_l) (hfrz : Γ_l.frozen = Γ_bc.frozen)
    (hiso : Env.UpIsolated Γ_bc Γ_l Ω)
    (hvalidη : BC.Env.ValidLifetimes Γ_bc (Ω.toBCWithSymbolicIds η))
    (hinv : Env.SimInvariant D Δ Γ_l [] Ω)
    (hrv_bc : BC.EvalRv D Δ.toBC Γ_bc (Ω.toBCWithSymbolicIds η) rv₀ τ_rv Ω_r₁)
    (hrv_l : BC.EvalRv D Δ.toBC Γ_l (Ω.toBCWithSymbolicIds η) rv₀ τ_rv Ω_r₁)
    (hacc_bc : BC.Env.PlaceProj Γ_bc Ω_r₁ p₀ .mut τ_dest π_dest)
    (hdrop_bc : BC.Forgettable D Δ.toBC Γ_bc ∅ false τ_dest)
    (hcompat_bc : BC.Compat D τ_rv τ_dest)
    (hwr_bc : BC.Env.Write Ω_r₁ π_dest τ_rv Ω_r₂) :
    ∃ out : Outcome, EvalStmt D Δ Γ_l Ω n s out ∧
      Outcome.Sim D Δ {BC.Outcome.state .unit Γ_bc Ω_r₂} out := by
  have hvalid₁ : BC.Env.ValidLifetimes Γ_bc Ω_r₁ := BC.EvalRv.validLifetimes hrv_bc hvalidη
  have hτ_rv_valid : τ_rv.ValidLifetimes Γ_bc := Call.evalRv_value_allValid hD hrv_bc hvalidη
  have hvalid₂ : BC.Env.ValidLifetimes Γ_bc Ω_r₂ := hwr_bc.allValid hvalid₁ hτ_rv_valid
  have hΩ₁_av : ∀ z ∈ Γ_l.live \ Γ_bc.live, z ∉ Ω_r₁.lifetimes := by
    intro z hz hm
    obtain ⟨⟨x, τ⟩, hmem, hzτ⟩ := BC.Env.mem_lifetimes_iff.mp hm
    exact (Finset.mem_sdiff.mp hz).2
      (BC.Ty.allValidLifetimes_iff_lifetimes.mp (hvalid₁ x τ hmem) z hzτ)
  obtain ⟨hacc_l, hdest_sub⟩ := hcons.placeProj_env_forward hacc_bc hΩ₁_av (fun _ hc => by cases hc)
  rcases rvalue_sim_pinned_of_permutation η hrv_l hinv hsym (hiso.hup_r' hvalid₁) with
    ⟨Ω₁, v_rv, hrv_ev, hinv₁, hheld₁, hheld2₁, hΩ₁_eq, hto_rv⟩ | habort
  · have hdest_wf : τ_dest.WellFormedL D Δ.toBC :=
      assign_target_wellFormed_of_namespace hinv₁ (hΩ₁_eq.symm ▸ hacc_l)
    have hdest_cl : τ_dest.Closed := by
      have hvalue := hinv₁.core.wellFormedAndLive.bindingsWf (.anon, v_rv)
        (by simp [Env.consAnonList, Env.consAnon])
      have hrv_cl : τ_rv.Closed := by
        rw [← hto_rv]
        exact BC.Ty.ClosedIn.substSymbolicIds η (hvalue.weak hD).toBC_closed
      exact (hcompat_bc.closed_iff hD).mp hrv_cl
    have hdrop_l : BC.Forgettable D Δ.toBC Γ_l ∅ false τ_dest :=
      hcons.forgettable_forward hD hdest_wf hdest_cl hdrop_bc
        (fun z hz hm => hΩ₁_av z hz (hdest_sub hm))
        (fun _ _ hm => by simp [BC.LftSet.lifetimes] at hm)
    rcases assign_sim_realization_step_of_namespace (Q := fun v Ω' => Env.HeldPinned2 Γ_l [v] Ω')
        (P := fun _ => True) η.injective
        (Or.inl ⟨Ω₁, v_rv, hrv_ev, hinv₁, hheld₁, hheld2₁, hΩ₁_eq, hto_rv, trivial⟩)
        (fun hinv₁ hQ hl hr hw => Env.HiddenPinned2W.ofReal
          (Env.HiddenPinned2.assign hinv₁.hiddenPinned2.real hQ hl hr hw))
        (fun _ _ _ _ => trivial) hs hD hinv
        (by rwa [rvalueWithSymbolicIds_eq_self]) hacc_l hdrop_l hcompat_bc hwr_bc
        (hiso.hup_r' hvalid₂) with
      ⟨Ω', he', hi', hup', hhid', hanc', hbc_eq, -⟩ | habort
    · exact ⟨.state .unit Γ_l Ω', he', hi', Γ_bc, η, hcons, hfrz,
        hiso.of_anchors_hidden hup' hhid' hanc', hbc_eq.symm ▸ hvalid₂, η.injective,
        by rw [hbc_eq]; exact Set.mem_singleton _⟩
    · exact ⟨.abort, habort, trivial⟩
  · exact ⟨.abort, .assignAbort hs habort rfl, trivial⟩

/-- **`Eval-Assign` simulates** under decoupled `(Γ_bc, Γ_l)`, given a BC rvalue transfer
    `hfwd` (discharged by `ConservativeExt.evalRv_forward_nonFnPtr` for non-`fnPtr` rvalues,
    and by identity when `Γ_l = Γ_bc`). -/
theorem assign_sim_of_evalRv_forward {Δ : TyVarCtx} {Γ_bc Γ_l : LftCtx} {n : Nat} {Ω : Env}
    {s : BC.Statement} {p₀ : BC.Place} {rv₀ : BC.Rvalue}
    (hs : s = .assign p₀ rv₀) (hsym : RvalueFnArgsSymbolFree rv₀) (hD : D.WellFormed)
    (hfwd : ∀ {Ω_bc τ Ω_bc'},
      BC.EvalRv D Δ.toBC Γ_bc Ω_bc rv₀ τ Ω_bc' →
      (∀ z ∈ Γ_l.live \ Γ_bc.live, z ∉ Ω_bc.lifetimes) →
      BC.EvalRv D Δ.toBC Γ_l Ω_bc rv₀ τ Ω_bc') :
    StmtSim D Δ Γ_bc Γ_l n Ω s := by
  intro ν hinj hcons hfrz hiso hvalid_bc hinv Out hbc
  obtain ⟨η, hη⟩ := exists_namespace_permutation hinj Ω.symbolicIds
  have hinput : Ω.toBCWithSymbolicIds η = Ω.toBCWithSymbolicIds ν :=
    Ω.toBCWithSymbolicIds_congr_of_symbolicIds hη
  have hvalidη : BC.Env.ValidLifetimes Γ_bc (Ω.toBCWithSymbolicIds η) := hinput.symm ▸ hvalid_bc
  have hΩ_av : ∀ z ∈ Γ_l.live \ Γ_bc.live, z ∉ (Ω.toBCWithSymbolicIds η).lifetimes := by
    intro z hz hm
    obtain ⟨⟨x, τ⟩, hmem, hzτ⟩ := BC.Env.mem_lifetimes_iff.mp hm
    exact (Finset.mem_sdiff.mp hz).2
      (BC.Ty.allValidLifetimes_iff_lifetimes.mp (hvalidη x τ hmem) z hzτ)
  have hs_bc : statementWithSymbolicIds ν s = .assign p₀ (rvalueWithSymbolicIds ν rv₀) := by
    simp only [hs, statementWithSymbolicIds]
  cases hbc with
  | assign hseq hrv_bc hacc_bc hdrop_bc hcompat_bc hwr_bc hOut =>
      have hpr := hs_bc.symm.trans hseq
      injection hpr with hp0 hrv0
      subst hp0
      rw [rvalueWithSymbolicIds_eq_self] at hrv0
      subst hrv0 hOut
      rw [← hinput] at hrv_bc
      exact assign_sim_step_decoupled η hs hsym hD hcons hfrz hiso hvalidη hinv
        hrv_bc (hfwd hrv_bc hΩ_av) hacc_bc hdrop_bc hcompat_bc hwr_bc
  | abort hs' | nop hs' | «return» hs' | «break» hs' | «continue» hs' | free hs'
  | switch hs' | switchSymbolic hs' | matchCons hs' | matchAdt hs' | matchVariants hs'
  | loop hs' | call hs' | callPtr hs' => exact absurd (hs_bc.symm.trans hs') (by simp)

/-- **`Eval-Assign` simulates** for every non-`fnPtr` rvalue under decoupled `(Γ_bc, Γ_l)`. -/
theorem assign_sim_nonFnPtr {Δ : TyVarCtx} {Γ_bc Γ_l : LftCtx} {n : Nat} {Ω : Env}
    {s : BC.Statement} {p₀ : BC.Place} {rv₀ : BC.Rvalue}
    (hs : s = .assign p₀ rv₀) (hsym : RvalueFnArgsSymbolFree rv₀) (hD : D.WellFormed)
    (hnon : ∀ f k αs τs, rv₀ ≠ .fnPtr f k αs τs) :
    StmtSim D Δ Γ_bc Γ_l n Ω s := by
  intro ν hinj hcons hfrz hiso hvalid_bc hinv Out hbc
  exact assign_sim_of_evalRv_forward hs hsym hD
    (fun hrv hΩ => hcons.evalRv_forward_nonFnPtr hrv hnon hΩ)
    ν hinj hcons hfrz hiso hvalid_bc hinv Out hbc

/-- **`Eval-Assign` simulates** for any rvalue when `Γ_bc = Γ_l`. -/
theorem assign_sim_same_ctx {Δ : TyVarCtx} {Γ : LftCtx} {n : Nat} {Ω : Env}
    {s : BC.Statement} {p₀ : BC.Place} {rv₀ : BC.Rvalue}
    (hs : s = .assign p₀ rv₀) (hsym : RvalueFnArgsSymbolFree rv₀) (hD : D.WellFormed) :
    StmtSim D Δ Γ Γ n Ω s :=
  assign_sim_of_evalRv_forward hs hsym hD (fun hrv _ => hrv)

end BorrowCheck.LLBCA

end
