module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Return.Output
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Framing.Operations.BorrowFraming

@[expose] public section

namespace BorrowCheck.LLBCA.Call

/-- Widen and move the actual selected output, retaining its caller tail and
original payload provenance in the full held endpoint. The intermediate
environment `Ω_w`, holding the widened output just before its move, is exposed
with its invariant so the return check on the callee frame can be discharged. -/
theorem widen_move_named_root_framed
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx} {Γ : LftCtx}
    {Ω : Env} {x : String} {τ τ' : BC.Value}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hvars : ∀ b ∈ Ω.bindings, ∀ {P name w}, Read b.2 P (.var name w) →
      w.Frozen (payloadBase Γ₀ Γ.hidden))
    (hlookup : Ω.toBC.lookupVar x = some τ)
    (hsub : BC.Subtype D Δ.toBC Γ ∅ τ τ')
    (hvalid : τ'.AllValidLifetimes Γ) (hnh : ∀ y ∈ τ'.lifetimes, y ∉ Γ.hidden)
    (hmv : τ'.isMoveable D Δ.toBC) :
    ∃ (i j : Nat) (old out : Value) (Ω_w Ω_r : Env),
      Ω.toBC.bindings[j]? = some (x, τ) ∧
      Place Γ Ω ⟨x, []⟩ .mut old ⟨i, []⟩ ∧
      Subtype D Δ (.ext Γ) ∅ Ω.loanSet old out ∧ out.toBC = τ' ∧
      EnvWrite Ω ⟨i, []⟩ out Ω_w ∧
      EvalOp D Δ Γ Ω_w (.move ⟨x, []⟩) out.unghost Ω_r ∧
      Env.SimInvariant D Δ Γ [out.unghost] Ω_r ∧
      Ω_r.toBC = Ω.toBC.update j (.bot τ') ∧ Ω_r.outFrames = Ω.outFrames ∧
      (∀ b ∈ (Env.consAnonList [out.unghost] Ω_r).bindings, ∀ {P name w},
        Read b.2 P (.var name w) → w.Frozen (payloadBase Γ₀ Γ.hidden)) ∧
      Env.SimInvariant D Δ Γ [] Ω_w ∧ Ω_w.lookup i = some out ∧
      Ω_r = Ω_w.update i (.bot none τ') := by
  obtain ⟨i, j, old, out, Ω_w, hgetBC, hfind, hlook, hfindBC, hplace,
    hto, hs, ht, hwrite, himage, hinv_w⟩ :=
    widen_named_root_resolved hinv hlookup hsub hvalid hnh
  have he : Ω_w = Ω.update i out :=
    EnvWrite.det hwrite (.base hlook (.base rfl rfl) rfl)
  subst Ω_w
  have hf := (findVarPos_update Ω i out x).trans hfind
  have hl := Env.lookup_update_self (t' := out) hlook
  have hlookup' : (Ω.update i out).toBC.lookupVar x = some τ' := by
    rw [lookupVar_toBC, Env.lookupVar, hf, Option.bind_some, hl, Option.map_some, ht]
  obtain ⟨k, hfBC, hgBC⟩ := bc_lookupVar_resolve hlookup'
  have hlBC : (Ω.update i out).toBC.lookup k = some τ' := by
    simp [BC.Env.lookup, hgBC]
  obtain ⟨hm, hi, himage'⟩ := move_named_root hinv_w hf hl hfBC hlBC ht hmv
  rw [Env.update_override] at hm hi
  have hlookBC : Ω.toBC.lookup j = some τ := by simp [BC.Env.lookup, hgetBC]
  have hacc : BC.EnvAccess Γ Ω.toBC ⟨x, []⟩ .mut τ ⟨j, []⟩ :=
    .base hfindBC hlookBC (.base rfl rfl rfl) rfl
  have hfinal : EnvWrite Ω ⟨i, []⟩ (.bot none τ') (Ω.update i (.bot none τ')) :=
    .base hlook (.base rfl rfl) rfl
  have hfinalBC : BC.EnvWrite Ω.toBC ⟨j, []⟩ (.bot τ') (Ω.toBC.update j (.bot τ')) :=
    .base hlookBC (.base rfl rfl) rfl
  have hw : Env.WellFormedAndLive D Δ Γ Ω := hinv.core.wellFormedAndLive
  have hfinalImage := envWrite_toBC hplace hacc hfinal hfinalBC (by simp only [Value.toBC])
    hinv.closedCycles (.nil_of_lookup hlook) (fun _ _ => .nil rfl) (fun _ _ => .nil rfl rfl)
  have hout := write_outFrames_current (mutable_place_current hw.toWellFormed hinv.closedCycles hplace)
    hfinal
  have hvout : ∀ {P name w}, Read out P (.var name w) →
      w.Frozen (payloadBase Γ₀ Γ.hidden) :=
    read_payloads_var_frozen hvars (place_envRead hplace) (subtype_varPayloads hs)
  have hvbase := write_var_frozen_no_var hvars hfinal (by simp)
    (empty_payloads_var_frozen (by simp [varPayloads]))
  exact ⟨i, j, old, out, Ω.update i out, Ω.update i (.bot none τ'),
    hgetBC, hplace, hs, ht, hwrite, hm, hi.unghost_head, hfinalImage, hout,
    consAnon_var_frozen (fun hr => by
      obtain ⟨P', hr'⟩ := Read.of_unghost hr
      exact hvout hr') hvbase, hinv_w, hl, (Env.update_override).symm⟩

end BorrowCheck.LLBCA.Call
