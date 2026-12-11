module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldPass
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.LandingFwd224
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.MembersUnexposedWriteKit248
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.TrackedUncrossableCore

/-!
# `outer_unexposed` across the fold pass's RAISE (round m252B)

The fold pass's outer RAISE (`Env.RaiseStepOuter_m174C`, `Reorg/FoldPassRaise.lean`) rewrites the
header of a folded value `K₁` inside a field of an anchor of a binding of any frame. An exposed
mutable borrow after the raise is the same borrow before (the raise keeps the children, writes no
borrow), on a folded spine before (`Value.FoldedSpineAlong.write_back_same`), not in activated
content before (`Value.InArlArbContent.write_adtRaise_m177B`), and not deep below `⊥` before:
clause 4 of the certificate (`Value.RaiseLocal_m224B`, "keeps buried") carries deep `⊥` forward
(`Value.BelowBotD.write_raise_m224B`). The anchor pairs are kept, so the member lifetimes are.
Clause 5 of `Env.RaiseCert_m174C` is NOT read (a parallel round removes it); the certificate is
read only through `Env.RaiseCert_m174C.local_m252B`, whose one-line proof selects clause 4.

Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx} {Δ : TyVarCtx}

/-- **Clause 4 of the RAISE certificate at the step's data** (round m252B): the only reader of the
    certificate's tuple in this file. -/
theorem Env.RaiseCert_m174C.local_m252B {Γ : BC.LftCtx} {i : Nat} {Ω Ω' : Env}
    (hc : Env.RaiseCert_m174C D Δ Γ i Ω Ω') {x : String} {root out : Value} {Q : PathElems}
    {T : String} {n : Nat} {αs : List (Option Lifetime)} {θ₀ : BC.Ty} {τs : List BC.Ty}
    {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool} {k : Nat}
    (hk : k < vs.length) {P : PathElems} {T₁ : String} {n₁ : Nat}
    {αs₁ αs'₁ : List (Option Lifetime)} {θ₁ : BC.Ty} {τs₁ τs'₁ : List BC.Ty} {vs₁ : List Value}
    {ηs₁ : List Lifetime} {φ₁ : Bool} {f' : Value}
    (hget : Ω.bindings[i]? = some (.named x, root))
    (hrK : Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ))
    (hwK : Write root Q (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ) out)
    (hΩ : Ω' = Ω.update i out)
    (hrc : Read vs[k] P (.adt T₁ n₁ false (some (αs₁, θ₁)) τs₁ vs₁ ηs₁ none φ₁))
    (hwP : Write vs[k] P (.adt T₁ n₁ false (some (αs'₁, θ₁)) τs'₁ vs₁ ηs₁ none φ₁) f') :
    Value.RaiseLocal_m224B D T₁ n₁ αs₁ αs'₁ τs₁ τs'₁ vs₁ ηs₁ :=
  (hc x root out Q T n αs θ₀ τs vs ηs ζ φ k hk P T₁ n₁ αs₁ αs'₁ θ₁ τs₁ τs'₁ vs₁ ηs₁ φ₁ f' hget
    hrK hwK hΩ hrc hwP).2.2.2

/-- **`outer_unexposed` across a header raise at a binding of any frame, under clause 4** (round
    m252B). -/
theorem Env.MembersUnexposed_m210C.raise_m252B {Γ : BC.LftCtx} {Ω : Env} {i : Nat}
    {b : BC.Binder} {root out : Value} {W : PathElems} {T₁ : String} {n₁ : Nat}
    {αs₁ αs'₁ : List (Option Lifetime)} {θ₁ : BC.Ty} {τs₁ τs'₁ : List BC.Ty} {vs₁ : List Value}
    {ηs₁ : List Lifetime} {φ₁ : Bool}
    (h : Env.MembersUnexposed_m210C D Γ Ω) (hget : Ω.bindings[i]? = some (b, root))
    (hrd : Read root W (.adt T₁ n₁ false (some (αs₁, θ₁)) τs₁ vs₁ ηs₁ none φ₁))
    (hwr : Write root W (.adt T₁ n₁ false (some (αs'₁, θ₁)) τs'₁ vs₁ ηs₁ none φ₁) out)
    (hloc : Value.RaiseLocal_m224B D T₁ n₁ αs₁ αs'₁ τs₁ τs'₁ vs₁ ηs₁)
    (hA : ∀ p, p ∈ (Ω.update i out).anchors ↔ p ∈ Ω.anchors) :
    Env.MembersUnexposed_m210C D Γ (Ω.update i out) := by
  have hS : ∀ Y, (Value.adt T₁ n₁ false (some (αs'₁, θ₁)) τs'₁ vs₁ ηs₁ none φ₁).FoldedSpineAlong Y →
      (Value.adt T₁ n₁ false (some (αs₁, θ₁)) τs₁ vs₁ ηs₁ none φ₁).FoldedSpineAlong Y := by
    intro Y hY
    cases Y with
    | nil => simp [Value.FoldedSpineAlong]
    | cons e Y =>
        cases e with
        | field j => simpa [Value.FoldedSpineAlong] using hY
        | var | deref | loan | cycle | bot | ifThenElse => simp [Value.FoldedSpineAlong] at hY
  refine h.update_m248B hget (fun _ _ S ℓ α₀ α τ_p_0 τ_p w hrr hx => ?_)
    (Env.memLfts_m210C_subset_m244B subset_rfl subset_rfl hA)
  obtain ⟨α₁, w₀, hr₀, hα⟩ := Write.mutBorrow_read_back_same hrd hwr
    (fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
    (fun _ _ _ _ _ _ he => by cases he) hrr
  refine ⟨S, α₁, τ_p_0, τ_p, w₀, hr₀, ?_,
    ⟨Value.FoldedSpineAlong.write_back_same hrd hwr hS hx.1,
      fun hb => hx.2.1 (hb.write_raise_m224B hwr hrd hloc),
      fun ha => hx.2.2 (ha.write_adtRaise_m177B hwr hrd)⟩⟩
  rcases hα with rfl | hSW
  · exact .inr rfl
  · subst hSW
    cases Read.det hwr.readback hrr

/-- **`outer_unexposed` across the fold pass's outer RAISE** (round m252B; the field
    `outerUnexposed` at `Env.RaiseStepOuter_m174C.simInvariant`, m238I's R3): the raise of the
    folded value read at the field path `P` of field `k` of the anchor at `Q`, under clause 4
    (`Env.RaiseCert_m174C.local_m252B`), anchor pairs kept (`ha`). -/
theorem Env.RaiseCert_m174C.outerUnexposed_m252B {Γ : BC.LftCtx} {i : Nat} {Ω : Env}
    {x : String} {root out : Value} {Q : PathElems} {T : String} {n : Nat}
    {αs : List (Option Lifetime)} {θ₀ : BC.Ty} {τs : List BC.Ty} {vs : List Value}
    {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool} {k : Nat} {hk : k < vs.length}
    {P : PathElems} {T₁ : String} {n₁ : Nat} {αs₁ αs'₁ : List (Option Lifetime)} {θ₁ : BC.Ty}
    {τs₁ τs'₁ : List BC.Ty} {vs₁ : List Value} {ηs₁ : List Lifetime} {φ₁ : Bool} {f' : Value}
    (hc : Env.RaiseCert_m174C D Δ Γ i Ω (Ω.update i out))
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hget : Ω.bindings[i]? = some (.named x, root))
    (hrK : Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ))
    (hwK : Write root Q (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ) out)
    (hrc : Read vs[k] P (.adt T₁ n₁ false (some (αs₁, θ₁)) τs₁ vs₁ ηs₁ none φ₁))
    (hwP : Write vs[k] P (.adt T₁ n₁ false (some (αs'₁, θ₁)) τs'₁ vs₁ ηs₁ none φ₁) f')
    (ha : (Ω.update i out).anchors = Ω.anchors) :
    Env.MembersUnexposed_m210C D Γ (Env.consAnonList [] (Ω.update i out)) := by
  have hou : Env.MembersUnexposed_m210C D Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.outerUnexposed
  have hrd : Read root (Q ++ .field k :: P)
      (.adt T₁ n₁ false (some (αs₁, θ₁)) τs₁ vs₁ ηs₁ none φ₁) :=
    hrK.append (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl hrc)
  have hwr : Write root (Q ++ .field k :: P)
      (.adt T₁ n₁ false (some (αs'₁, θ₁)) τs'₁ vs₁ ηs₁ none φ₁) out :=
    Write.append hrK (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl rfl hwP) hwK
  simpa only [Env.consAnonList_nil] using
    hou.raise_m252B hget hrd hwr (hc.local_m252B hk hget hrK hwK rfl hrc hwP)
      fun p => by rw [ha]

end BorrowCheck.LLBCA

end
