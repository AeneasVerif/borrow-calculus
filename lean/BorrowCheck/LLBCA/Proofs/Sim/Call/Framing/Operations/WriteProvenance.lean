module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.OpaquePayloads
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Transform.TransformGiveBack
public import BorrowCheck.LLBCA.Proofs.Sim.Operand.Operand
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.UnderVar

@[expose] public section

namespace BorrowCheck.LLBCA.Call

theorem binding_var_frozen_iff {Γ : LftCtx} {Ω : Env} :
    (∀ b ∈ Ω.bindings, ∀ {P name w}, Read b.2 P (.var name w) → w.FrozenValue Γ) ↔
      (∀ {π name w}, EnvRead Ω π (.var name w) → w.FrozenValue Γ) := by
  constructor
  · intro h π name w hr
    cases hr with
    | base hl hr =>
        obtain ⟨b, hb⟩ := Env.mem_bindings_of_lookup hl
        exact h _ hb hr
  · intro h b hb P name w hr
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hb
    have hl : Ω.lookup i = some (Ω.bindings[i].2) := by
      simp [Env.lookup, hi]
    exact h (EnvRead.base (π := ⟨i, P⟩) hl hr)

private theorem nonempty_write_var {source new w : Value}
    {P : PathElems} {name : String}
    (hn : P ≠ []) (h : Write source P new (.var name w)) :
    ∃ old, source = .var name old := by
  cases h with
  | ifThenElse hs hp ht hw => cases ht
  | resLoan hs hp ht hw | cyclicResLoan hs hp ht hw
  | activatedResLoan hs hp ht hw | activatedResBorrow hs hp ht hw => cases ht
  | base hp ht => exact (hn hp).elim
  | var hs hp ht hw =>
      cases ht
      exact ⟨_, hs⟩
  | derefBox hs hp ht hw => cases ht
  | derefMutBorrow hs hp ht hw => cases ht
  | cyclicMutBorrow hs hp ht hw => cases ht
  | virtualMutLoan hs hp ht hw => cases ht
  | fakeMutLoan hs hp ht hw => cases ht
  | bot hs hp ht hw => cases ht
  | shrLoan hs hp ht hw => cases ht
  | fieldTuple hs hg hp ht hw => cases ht
  | fieldAdt hs hg hp ht hw => cases ht

/-- A write preserves original opaque provenance if it preserves frozenness
when performed inside an opaque payload and introduces no unfrozen payload.
Strict ancestors, descendants and disjoint reads are handled separately. -/
theorem write_var_frozen_at {Γ : LftCtx} {Ω Ω' : Env}
    {π : Path} {old new : Value}
    (hvars : ∀ b ∈ Ω.bindings, ∀ {P name w},
      Read b.2 P (.var name w) → w.FrozenValue Γ)
    (hr : EnvRead Ω π old) (hw : EnvWrite Ω π new Ω')
    (hnew : ∀ {P name w}, Read new P (.var name w) → w.FrozenValue Γ)
    (hf : PathElem.var ∈ π.projs → Value.FrozenStep Γ old new) :
    ∀ b ∈ Ω'.bindings, ∀ {P name w}, Read b.2 P (.var name w) → w.FrozenValue Γ := by
  apply binding_var_frozen_iff.mpr
  have hsource : ∀ {π name w}, EnvRead Ω π (.var name w) → w.FrozenValue Γ :=
    binding_var_frozen_iff.mp hvars
  intro ρ name w hv
  rcases hw.read_cases hv with ⟨hd, hs⟩ | ⟨S, he, hs⟩ |
    ⟨S, he, hn, root, hs, hwrite⟩
  · exact hsource hs
  · exact hnew hs
  · obtain ⟨payload, heq⟩ := nonempty_write_var hn hwrite
    subst root
    have hread := hr
    rw [he] at hread
    obtain ⟨root, hroot, hinner⟩ := hread.split
    have heq := hroot.det hs
    subst root
    have hpayload : payload.FrozenValue Γ := hsource hs
    have hvar : PathElem.var ∈ π.projs := by
      rw [he]
      cases hinner with
      | ifThenElse hs => cases hs
      | base hp hv => exact (hn hp).elim
      | var hs hp hi =>
          rw [hp]
          exact List.mem_append_right _ (List.mem_cons_self ..)
      | derefBox hs | derefMutBorrow hs
      | cyclicMutBorrow hs | virtualMutLoan hs | fakeMutLoan hs | shrLoan hs
      | resLoan hs | cyclicResLoan hs | activatedResLoan hs | activatedResBorrow hs
      | bot hs | fieldTuple hs | fieldAdt hs => cases hs
    cases hinner with
    | var hs' hp hi =>
        cases hs'
        subst hp
        cases hwrite with
        | var hs'' hp' hout hwi =>
            cases hs''
            cases hp'
            cases hout
            obtain ⟨hloc, hlists⟩ := hf hvar (hpayload.frozen.read hi)
            exact hpayload.write_of_frozenIn hi hwi hloc hlists
        | _ => simp_all
    | _ => simp_all

/-- Whole-value Frozen transport implies the path-conditional write premise. -/
theorem write_var_frozen {Γ : LftCtx} {Ω Ω' : Env}
    {π : Path} {old new : Value}
    (hvars : ∀ b ∈ Ω.bindings, ∀ {P name w},
      Read b.2 P (.var name w) → w.FrozenValue Γ)
    (hr : EnvRead Ω π old) (hw : EnvWrite Ω π new Ω')
    (hnew : ∀ {P name w}, Read new P (.var name w) → w.FrozenValue Γ)
    (hf : Value.FrozenStep Γ old new) :
    ∀ b ∈ Ω'.bindings, ∀ {P name w}, Read b.2 P (.var name w) → w.FrozenValue Γ :=
  write_var_frozen_at hvars hr hw hnew (fun _ => hf)

theorem consAnon_var_frozen {Γ : LftCtx} {Ω : Env} {v : Value}
    (hv : ∀ {P name w}, Read v P (.var name w) → w.FrozenValue Γ)
    (hΩ : ∀ b ∈ Ω.bindings, ∀ {P name w},
      Read b.2 P (.var name w) → w.FrozenValue Γ) :
    ∀ b ∈ (Env.consAnon v Ω).bindings, ∀ {P name w},
      Read b.2 P (.var name w) → w.FrozenValue Γ := by
  intro b hb P name w hr
  rcases List.mem_cons.mp hb with he | hb
  · subst b
    exact hv hr
  · exact hΩ b hb hr

/-- Actual moves preserve original payload provenance in both the residual
environment and the selected value, which remains held at the endpoint. -/
theorem move_operand_var_frozen {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ₀ Γ : LftCtx} {Ω Ω' : Env} {p : BC.Place} {v : Value}
    (hvars : ∀ b ∈ Ω.bindings, ∀ {P name w},
      Read b.2 P (.var name w) → w.FrozenValue Γ₀)
    (h : EvalOp D Δ Γ Ω (.move p) v Ω') :
    ∀ b ∈ (Env.consAnon v Ω').bindings, ∀ {P name w},
      Read b.2 P (.var name w) → w.FrozenValue Γ₀ := by
  cases h with
  | move hop hp hm hcompat hw =>
      rename_i p' π τ_bot
      have hr := place_envRead hp
      have hnew : ∀ {P name w}, Read (Value.bot none τ_bot) P (.var name w) →
          w.FrozenValue Γ₀ := by
        intro P name w hr
        have hm := read_var_mem_payloads hr
        simp only [varPayloads, List.not_mem_nil] at hm
      have hΩ := write_var_frozen hvars hr hw hnew (fun _ =>
        ⟨fun _ => trivial, Value.hiddenLists_botNone_subset _ _⟩)
      apply consAnon_var_frozen
      · intro P name w hv
        exact binding_var_frozen_iff.mp hvars (hr.append hv)
      · exact hΩ
  | copy hop hp hc he => cases hop
  | lit hop hv he => cases hop
  | literalValue hop hv he => cases hop
  | tuple hop hv hl hs ht hlen hsteps => cases hop
  | cons hop => cases hop

end BorrowCheck.LLBCA.Call

end
