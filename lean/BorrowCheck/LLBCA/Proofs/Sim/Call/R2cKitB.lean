module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.SimKitHTransports

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

/-! # Call-side kit transports (R2c, w1)

`reports/bc3-hcs-design-v17.md` R27.26 §4, route (K). The transports of the conjuncts
`Env.SimKitB` (`Sim/Environment/SimKitHTransports.lean`) that only the Call producers
use: the frame marker popped (`Env.SimKitB.of_values_eq`) and call entry (`Env.SimKitB.callEntry`),
plus the `Env.SimKitH` transport `Env.SimKitH.popPlain` (popping a held value without mutable
borrow nor hidden lifetime). Proof-only. -/

/-- **A change of the frame structure keeping the values of the bindings** (Pop: the frame marker
    is removed). The hidden lifetimes and anchor pairs are those of the source. -/
theorem Env.SimKitB.of_values_eq {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω Ω' : Env}
    (hk : Env.SimKitB D Δ Γ Ω) (hv : Ω'.bindings.map Prod.snd = Ω.bindings.map Prod.snd)
    (hH : ∀ a, a ∈ Ω'.hidden ↔ a ∈ Ω.hidden) (hA : ∀ p, p ∈ Ω'.anchors ↔ p ∈ Ω.anchors)
    (hU : Ω'.upConstraints = Ω.upConstraints := by rfl) :
    Env.SimKitB D Δ Γ Ω' := by
  have hK : Env.hctx Γ Ω' = Env.hctx Γ Ω := Env.hctx_congr hH hA hU
  have hidx : ∀ {i : Nat} {b : Binder} {w : Value}, Ω'.bindings[i]? = some (b, w) →
      ∃ b₀, Ω.bindings[i]? = some (b₀, w) := by
    intro i b w hb
    have h := congrArg (fun l => l[i]?) hv
    simp only [List.getElem?_map, hb, Option.map_some] at h
    obtain ⟨⟨b₀, w₀⟩, h₀, he⟩ := Option.map_eq_some_iff.mp h.symm
    simp only at he
    subst he
    exact ⟨b₀, h₀⟩
  have hmem : ∀ {b : Binder} {w : Value}, (b, w) ∈ Ω'.bindings → ∃ b₀, (b₀, w) ∈ Ω.bindings := by
    intro b w hm
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hm
    obtain ⟨b₀, h₀⟩ := hidx hi
    exact ⟨b₀, List.mem_of_getElem? h₀⟩
  have hpfe := Env.phiFoldExists_iff_in.mp hk.phiFoldExists
  have hpmb := Env.pmbAnchorsHidden_iff_in.mp hk.pmbAnchorsHidden
  refine Env.SimKitB.of_parts ?_ ?_
  · intro b w hm
    obtain ⟨b₀, h₀⟩ := hmem hm
    exact hpfe b₀ w h₀
  · rw [hK]
    intro b w hm
    obtain ⟨b₀, h₀⟩ := hmem hm
    exact hpmb b₀ w h₀

/-- **Call entry** (Eval-Call, the callee frame pushed, `Γ' = Γ.freeze`): every binding of the
    target is a binding of the source or a bottom (`hvals`), and the live lifetimes of `Γ'^Ω'` are
    live in `Γ^Ω` (`hlive`). -/
theorem Env.SimKitB.callEntry {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx} {Ω Ω' : Env}
    (hk : Env.SimKitB D Δ Γ Ω)
    (hlive : (Env.hctx Γ' Ω').live ⊆ (Env.hctx Γ Ω).live)
    (hvals : ∀ (b : Binder) (w : Value), (b, w) ∈ Ω'.bindings →
      (∃ b₀, (b₀, w) ∈ Ω.bindings) ∨ ∃ τ, w = .bot none τ) : Env.SimKitB D Δ Γ' Ω' := by
  have hpfe := Env.phiFoldExists_iff_in.mp hk.phiFoldExists
  have hpmb := Env.pmbAnchorsHidden_iff_in.mp hk.pmbAnchorsHidden
  have hbotLeaf : ∀ τ e, (Value.bot none τ).childAt e = none := fun τ e => by cases e with | deref | loan | cycle | bot | var | field | ifThenElse => rfl
  refine Env.SimKitB.of_parts ?_ ?_
  · intro b w hm
    rcases hvals b w hm with ⟨b₀, h₀⟩ | ⟨τ, rfl⟩
    · exact hpfe b₀ w h₀
    · exact .of_leaf (hbotLeaf τ) fun _ _ _ _ _ _ _ _ h => by cases h
  · intro b w hm
    rcases hvals b w hm with ⟨b₀, h₀⟩ | ⟨τ, rfl⟩
    · exact (hpmb b₀ w h₀).mono hlive
    · exact Value.PmbAnchorsHidden.of_leafNode (hbotLeaf τ) fun _ _ _ _ _ _ _ h => by cases h

/-- **Popping a held value without mutable borrow nor hidden lifetime keeps the kit** (route (K),
    the inverse of `Env.SimKitH.pushPlain`): `Ω_H` is `Ω_(u :: H)` with `u` popped. Every subject of
    the target is a source subject one position further, with the same exemptions, classes and
    context (`u` hides nothing and anchors nothing). -/
theorem Env.SimKitH.popPlain {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {held : List Value}
    {Ω : Env} {u : Value} (hk : Env.SimKitH D Δ Γ (u :: held) Ω) (hu : u.hidden = []) :
    Env.SimKitH D Δ Γ held Ω := by
  have hT : Env.consAnonList (u :: held) Ω = Env.consAnon u (Env.consAnonList held Ω) := rfl
  have hK : Env.hctx Γ (Env.consAnon u (Env.consAnonList held Ω)) =
      Env.hctx Γ (Env.consAnonList held Ω) := Env.hctx_consAnon_of_hidden_nil hu
  have hHe : (Env.consAnon u (Env.consAnonList held Ω)).hidden = (Env.consAnonList held Ω).hidden := by
    rw [Env.hidden_consAnon, hu, List.nil_append]
  have hAe : (Env.consAnon u (Env.consAnonList held Ω)).anchors =
      (Env.consAnonList held Ω).anchors := by
    rw [Env.anchors_consAnon, Value.anchorList_eq_nil_of_hidden hu, List.nil_append]
  have hC : ∀ α₀, Env.chain (Env.consAnon u (Env.consAnonList held Ω)) α₀ =
      Env.chain (Env.consAnonList held Ω) α₀ := Env.chain_congr hHe hAe
  have hF : Env.frz Γ (Env.consAnon u (Env.consAnonList held Ω)) =
      Env.frz Γ (Env.consAnonList held Ω) := by
    unfold Env.frz
    exact Env.prot_congr (Γ := ⟨Γ.frozen, Γ.frozen, ∅, fun _ h => h, fun c h => by simp at h⟩)
      (Γ' := ⟨Γ.frozen, Γ.frozen, ∅, fun _ h => h, fun c h => by simp at h⟩) rfl hHe hAe
  -- a subject of the target is a source subject at the next index
  have hlift : ∀ {k : Nat} {P : PathElems} {ℓ : LoanId} {α₀ : Lifetime} {τ_p_0 τ_p : BC.Ty}
      {w : Value}, EnvRead (Env.consAnonList held Ω) ⟨k, P⟩ (.mutBorrow ℓ α₀ none τ_p_0 τ_p w) →
      EnvRead (Env.consAnonList (u :: held) Ω) ⟨k + 1, P⟩ (.mutBorrow ℓ α₀ none τ_p_0 τ_p w) :=
    fun hr => hT ▸ consAnon_envRead_succ.mpr hr
  have hex : ∀ {k : Nat} {P : PathElems} {α₀ : Lifetime},
      ¬ (Env.consAnonList held Ω).InsideFoldedHidingChain ⟨k, P⟩ α₀ →
      ¬ (Env.consAnonList (u :: held) Ω).InsideFoldedHidingChain ⟨k + 1, P⟩ α₀ :=
    fun hx hi => hx ((Env.insideFoldedHidingChain_consAnon_succ (hC _)).mp (hT ▸ hi))
  have hout : ∀ {k : Nat} {P : PathElems},
      (Env.consAnonList (u :: held) Ω).OutsideCurFrame ⟨k + 1, P⟩ ↔
        (Env.consAnonList held Ω).OutsideCurFrame ⟨k, P⟩ := by
    intro k P
    rw [hT]
    exact Env.outsideCurFrame_consAnon_succ
  refine ⟨?_, ?_, ?_⟩
  · rw [Env.pmbAnchorsHidden_iff_in, ← hK]
    exact (Env.pmbAnchorsHidden_iff_in.mp
      (show Env.PmbAnchorsHidden Γ (Env.consAnon u (Env.consAnonList held Ω)) from
        hk.pmbAnchorsHidden)).of_consAnon
  · rw [Env.phiFoldExists_iff_in]
    exact (Env.phiFoldExists_iff_in.mp
      (show Env.PhiFoldExists (Env.consAnon u (Env.consAnonList held Ω)) from
        hk.phiFoldExists)).of_consAnon
  · rintro ⟨k, P⟩ ℓ α₀ τ_p_0 τ_p w hr hx ho hvis hh hp hnf
    have hP : Env.prot Γ (Env.consAnon u (Env.consAnonList held Ω)) =
        Env.prot Γ (Env.consAnonList held Ω) := Env.prot_congr rfl hHe hAe
    have h := hk.outerProtForms ⟨k + 1, P⟩ ℓ α₀ τ_p_0 τ_p w (hlift hr) (hex hx) (hout.mpr ho)
      (fun hv => hvis (by
        rw [hT] at hv
        simpa [Env.VisiblePath, Env.bindings_consAnon] using hv))
      (by rw [hT, hHe]; exact hh) (by rw [hT, hP]; exact hp) (by rw [hT, hF]; exact hnf)
    rwa [hT, hK] at h

end BorrowCheck.LLBCA

end
