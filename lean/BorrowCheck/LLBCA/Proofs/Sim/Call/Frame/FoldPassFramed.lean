module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.OuterWrap
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Framing.Operations.NonOpaqueWrite

/-!
# The caller-frame facts of the fold's pin pass

A step of the fold's pin pass (`Reorg/FoldPins.lean`, `Reorg/FoldPass.lean`) rewrites one named
binding, of any frame, at a position BC does not see. `Call.Env.FoldPassFramed` collects what the
frame argument of a call needs from such a step: the variable payloads stay frozen, the outer
frames are transported (`FrameTransport`), and the obligations below the caller are carried
(`Env.KillCarry`). Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

/-- A visible path enters no variable payload. -/
theorem Value.VisibleAlong.var_not_mem :
    ∀ (P : PathElems) {v : Value}, v.VisibleAlong P → PathElem.var ∉ P
  | [], _, _ => List.not_mem_nil
  | e :: P, v, h => by
      obtain ⟨c, hc, hP⟩ := Value.visibleAlong_cons.mp h
      intro hm
      rcases List.mem_cons.mp hm with he | hm
      · subst he
        cases v with
        | _ => simp [Value.visibleChildAt] at hc
      · exact Value.VisibleAlong.var_not_mem P hP hm

/-- A variable read below a pinned mutable borrow is one below the mutable borrow it pins. -/
theorem Read.pinned_var {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
    {τ_p_0 τ_p τ_c : BC.Ty} {w : Value} {Q : PathElems} {name : String} {u : Value}
    (h : Read (.pinnedMutBorrow ℓ α₀ α τ_p_0 τ_p τ_c w) Q (.var name u)) :
    ∃ Q', Read (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) Q' (.var name u) := by
  cases Q with
  | nil => cases Read.det h (.base rfl rfl)
  | cons e Q =>
      obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp h
      refine ⟨e :: Q, Read.cons_iff.mpr ⟨c, ?_, hrc⟩⟩
      cases e with
      | deref => simpa [Value.childAt] using hc
      | _ => simp [Value.childAt] at hc

/-- A variable read below a `⊥` is one in the value it holds. -/
theorem Read.bot_var {u : Value} {τ : BC.Ty} {Q : PathElems} {name : String} {w : Value}
    (h : Read (.bot (some u) τ) Q (.var name w)) : ∃ Q', Read u Q' (.var name w) := by
  cases Q with
  | nil => cases Read.det h (.base rfl rfl)
  | cons e Q =>
      obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp h
      cases e with
      | bot =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          exact ⟨Q, hrc⟩
      | _ => simp [Value.childAt] at hc

/-- A variable read below a mutable borrow does not depend on its current lifetime. -/
theorem Read.mutBorrow_var {ℓ : LoanId} {α₀ : Lifetime} {α α' : Option Lifetime}
    {τ_p_0 τ_p : BC.Ty} {w : Value} {Q : PathElems} {name : String} {u : Value}
    (h : Read (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) Q (.var name u)) :
    ∃ Q', Read (.mutBorrow ℓ α₀ α' τ_p_0 τ_p w) Q' (.var name u) := by
  cases Q with
  | nil => cases Read.det h (.base rfl rfl)
  | cons e Q =>
      obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp h
      refine ⟨e :: Q, Read.cons_iff.mpr ⟨c, ?_, hrc⟩⟩
      cases e with
      | deref => simpa [Value.childAt] using hc
      | _ => simp [Value.childAt] at hc

end BorrowCheck.LLBCA

namespace BorrowCheck.LLBCA.Call

/-- Proof-only: **the caller-frame facts of a step of the fold's pin pass**: the variable payloads
    frozen in any context stay frozen in it, and the outer frames are transported. -/
def Env.FoldPassFramed (Ω Ω' : Env) : Prop :=
  (∀ Γv : BC.LftCtx, (∀ b ∈ Ω.bindings, ∀ {P name w}, Read b.2 P (.var name w) → w.Frozen Γv) →
    ∀ b ∈ Ω'.bindings, ∀ {P name w}, Read b.2 P (.var name w) → w.Frozen Γv) ∧
  FrameTransport Ω.outFrames Ω'.outFrames ∧
  Ω'.upConstraints = Ω.upConstraints

theorem Env.FoldPassFramed.upConstraints_eq {Ω Ω' : Env} (h : Env.FoldPassFramed Ω Ω') :
    Ω'.upConstraints = Ω.upConstraints :=
  h.2.2

theorem Env.FoldPassFramed.refl (Ω : Env) : Env.FoldPassFramed Ω Ω :=
  ⟨fun _ h => h, FrameTransport.refl _, rfl⟩

theorem Env.FoldPassFramed.trans {Ω Ω₁ Ω₂ : Env} (h₁ : Env.FoldPassFramed Ω Ω₁)
    (h₂ : Env.FoldPassFramed Ω₁ Ω₂) : Env.FoldPassFramed Ω Ω₂ :=
  ⟨fun Γv h => h₂.1 Γv (h₁.1 Γv h), h₁.2.1.trans h₂.2.1, h₂.2.2.trans h₁.2.2⟩

/-- A write at a path without `var` whose new value reads only variables the old one reads keeps
    the variable payloads frozen. -/
theorem EnvWrite.varFrozen_of_reads {Γv : BC.LftCtx} {Ω Ω' : Env} {π : Path} {old new : Value}
    (hr : EnvRead Ω π old) (hw : EnvWrite Ω π new Ω') (hvar : PathElem.var ∉ π.projs)
    (hnew : ∀ Q name w, Read new Q (.var name w) → ∃ Q', Read old Q' (.var name w))
    (hv : ∀ b ∈ Ω.bindings, ∀ {P name w}, Read b.2 P (.var name w) → w.Frozen Γv) :
    ∀ b ∈ Ω'.bindings, ∀ {P name w}, Read b.2 P (.var name w) → w.Frozen Γv :=
  write_var_frozen_no_var hv hw hvar fun {Q name w} h => by
    obtain ⟨Q', hQ'⟩ := hnew Q name w h
    exact binding_var_frozen_iff.mp hv (hr.append hQ')

/-- **A step of the pass**: a write in a named binding, in the current frame or at a position BC
    does not see, along a path without `var`, whose new value reads only variables the old one reads. In
    the current frame the outer frames are kept; in an outer frame the written binding keeps its
    BC view and its initial lifetimes (`Write.outer_eq_of_not_visibleAlong`). -/
theorem Env.FoldPassFramed.of_write {Ω : Env} {i : Nat} {x : String} {root out old new : Value}
    {P : PathElems} (hget : Ω.bindings[i]? = some (.named x, root)) (hrr : Read root P old)
    (hwr : Write root P new out)
    (hnv : Ω.curFrame.bindings.length ≤ i → ¬ root.VisibleAlong P) (hvar : PathElem.var ∉ P)
    (hnew : ∀ Q name w, Read new Q (.var name w) → ∃ Q', Read old Q' (.var name w)) :
    Env.FoldPassFramed Ω (Ω.update i out) := by
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hr : EnvRead Ω ⟨i, P⟩ old := .base hl hrr
  have hw : EnvWrite Ω ⟨i, P⟩ new (Ω.update i out) := .base hl hwr rfl
  refine ⟨fun Γv hv => EnvWrite.varFrozen_of_reads hr hw hvar hnew hv, ?_,
    Env.upConstraints_update Ω i out⟩
  by_cases hcur : i < Ω.curFrame.bindings.length
  · rw [Env.outFrames_update_of_lt Ω i out hcur]
    exact FrameTransport.refl _
  · have hle : Ω.curFrame.bindings.length ≤ i := by omega
    obtain ⟨hto, hin⟩ := Write.outer_eq_of_not_visibleAlong hwr (hnv hle)
    rw [Env.outFrames_update_of_ge Ω i out hle]
    refine FrameTransport.of_update ?_ hto hin
    rw [← Env.outFrames_getElem?_of_ge hle] at hget
    simp [Env.lookup, hget]

end BorrowCheck.LLBCA.Call

end
