module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.MbSynCaller443
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Entry.OuterMbSynEntry367B
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.SynDepthDefs372
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.G19LiveEntry401

/-!
# The caller's own frame at depth `1` of a call body: entry and read-off (round m443A)

`reports/bc3-wA-m443.md`. The body's per-depth syntactic carry (`Env.SynCarry_m372B`, from depth
`1` on) is entered at depth `1` (the caller's frame) for a set `G` of the caller's live lifetimes
whose rest is no initial lifetime and starts no anchor pair (`Env.mbSynK_entry_m443A`, the
`G`-twin of `Env.OuterMbSyn_m353I.entry_m367B`: L7.2 at the caller's state), and read off at a
named binding of the caller's frame (`Env.MbSynK_m372B.mbSynV_m443A`). Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

/-- **`outer_mb_syn` at depth `1` and the set `G`, at a named binding of the frames below the
    current one.** -/
theorem Env.MbSynK_m372B.mbSynV_m443A {G : Finset Lifetime} {Ω : Env}
    (h : Env.MbSynK_m372B G 1 Ω) {x : String} {r : Value}
    (hm : (BC.Binder.named x, r) ∈ Ω.outFrames.bindings) :
    r.MbSynV_m443A (fun a => a ∉ G ∧ a ∉ Ω.reach G) Ω := by
  obtain ⟨i, hi, hget⟩ := Call.Env.exists_pos_of_mem_outFrames hm
  intro P ℓ α₀ α τ_p_0 τ_p w hr
  exact h i x r P ℓ α₀ α τ_p_0 τ_p w (by simpa [Call.Env.outOffset] using hi) hget hr

/-- **The entry of the caller's frame at depth `1`, for the set `G`** (the `G`-twin of
    `Env.OuterMbSyn_m353I.entry_m367B`): the target's outer bindings are bindings of the caller's
    state `E` (`hs`); the anchor pairs and the hidden lifetimes are kept (`hA`, `hH`); `G`
    contains `Γ.frozen` (`hfrG`); the rest `Γ.live \ G` of the caller's live lifetimes is neither
    an initial lifetime (`hav`) nor a view (`havV`) of a mutable borrow of `E` and starts no
    anchor pair of `E` (`hanc`). L7.2 at `E`, `CurHiddenPinned2V`, `OuterMbSyn`, validity of the
    initial lifetimes and views, and "no constructed value hides a lifetime" give the clause. -/
theorem Env.mbSynK_entry_m443A {Γ : BC.LftCtx} {G : Finset Lifetime} {E Ω₁ : Env}
    (hp2 : Env.HiddenPinned2 Γ E) (hp2V : Env.CurHiddenPinned2V Γ E)
    (homb : Env.OuterMbSyn_m353I Γ E)
    (hval : ∀ (k : Nat) (x : String) root P ℓ α₀ α τ_p_0 τ_p w,
      E.bindings[k]? = some (BC.Binder.named x, root) →
      Read root P (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
      (α₀ ∈ Γ.live ∨ α₀ ∈ E.hidden) ∧ ∀ a, α = some a → a ∈ Γ.live ∨ a ∈ E.hidden)
    (hcons : ∀ (k : Nat) (x : String) root P T n αs τs vs ηs ζ φ,
      E.bindings[k]? = some (BC.Binder.named x, root) →
      Read root P (.adt T n true αs τs vs ηs ζ φ) → ηs = [])
    (hfrG : Γ.frozen ⊆ G)
    (hav : ∀ a ∈ Γ.live \ G, E.AvoidsInitB_m443A a)
    (havV : ∀ a ∈ Γ.live \ G, E.AvoidsViewB a)
    (hanc : ∀ p ∈ E.anchors, p.1 ∉ Γ.live \ G)
    (hA : ∀ p ∈ E.anchors, p ∈ Ω₁.anchors) (hH : ∀ x ∈ E.hidden, x ∈ Ω₁.hidden)
    (hs : ∀ j, Ω₁.curFrame.bindings.length ≤ j → ∃ k : Nat, Ω₁.bindings[j]? = E.bindings[k]?) :
    Env.MbSynK_m372B G 1 Ω₁ := by
  intro j x root P ℓ α₀ α τ_p_0 τ_p w hj hb hr
  have hj' : Ω₁.curFrame.bindings.length ≤ j := by simpa [Call.Env.outOffset] using hj
  obtain ⟨k, hk⟩ := hs j hj'
  rw [hk] at hb
  have hch : ∀ a, Env.chain E a ⊆ Env.chain Ω₁ a := Env.chain_sub_m354A hH hA
  constructor
  · rintro ⟨hαG, hαR⟩
    by_cases hfold : ∃ P₁ e P₂ w', P = P₁ ++ e :: P₂ ∧ Read root P₁ w' ∧
        ∃ η ∈ w'.ownHidden, (η = α₀ ∨ η ∈ E.chain α₀)
    · obtain ⟨P₁, e, P₂, w', hP, hr₁, η, hη, hηc⟩ := hfold
      obtain ⟨T, n, cons, αs, τs, vs, ηs, ζ, φ, rfl, hηs⟩ := Value.ownHidden_mem hη
      cases cons with
      | true =>
          have := hcons k x root P₁ T n αs τs vs ηs ζ φ hb hr₁
          subst this
          simp at hηs
      | false =>
          refine .inr ⟨P₁, e, P₂, T, n, αs, τs, vs, ηs, ζ, φ, hP, hr₁, ?_⟩
          rcases hηc with rfl | hc
          · exact .inl hηs
          · exact .inr ⟨η, hηs, hch α₀ hc⟩
    · by_cases hsp : root.FoldedSpineAlong P
      · exfalso
        rcases (hval k x root P ℓ α₀ α τ_p_0 τ_p w hb hr).1 with hl | hh
        · exact hav α₀ (Finset.mem_sdiff.mpr ⟨hl, hαG⟩) _ (List.mem_of_getElem? hb) P _ hr ℓ α
            τ_p_0 τ_p w rfl
        · have hpin : E.PinnablePath α₀ ⟨k, P⟩ :=
            ⟨x, root, hb, Value.pinnableAlong_of_spine_m367B hsp fun P₁ e P₂ w' hP hr₁ hex =>
              hfold ⟨P₁, e, P₂, w', hP, hr₁, hex⟩⟩
          have hprot : α₀ ∈ Env.prot Γ E :=
            hp2 ⟨k, P⟩ ℓ α₀ α τ_p_0 τ_p w (.base (by simp [Env.lookup, hb]) hr) hpin hh
          have hG : α₀ ∈ E.reach (Γ.live \ (Γ.live \ G)) :=
            Env.reach_sdiff_of_noStart_m401 hanc hprot
          exact hαR (Env.reach_mono_of_anchors (fun a ha => by
            obtain ⟨-, hn⟩ := Finset.mem_sdiff.mp ha
            by_contra hnG
            exact hn (Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp ha).1, hnG⟩)) hA hG)
      · exact .inl hsp
  · rintro a rfl ⟨haG, haR⟩
    by_cases hcur : k < E.curFrame.bindings.length
    · by_cases hfold : ∃ P₁ e P₂ w', P = P₁ ++ e :: P₂ ∧ Read root P₁ w' ∧
          ∃ η ∈ w'.ownHidden, (η = a ∨ η ∈ E.chain a)
      · obtain ⟨P₁, e, P₂, w', hP, hr₁, η, hη, hηc⟩ := hfold
        obtain ⟨T, n, cons, αs, τs, vs, ηs, ζ, φ, rfl, hηs⟩ := Value.ownHidden_mem hη
        cases cons with
        | true =>
            have := hcons k x root P₁ T n αs τs vs ηs ζ φ hb hr₁
            subst this
            simp at hηs
        | false =>
            refine .inr ⟨P₁, e, P₂, T, n, αs, τs, vs, ηs, ζ, φ, hP, hr₁, ?_⟩
            rcases hηc with rfl | hc
            · exact .inl hηs
            · exact .inr ⟨η, hηs, hch a hc⟩
      · by_cases hsp : root.FoldedSpineAlong P
        · exfalso
          rcases (hval k x root P ℓ α₀ (some a) τ_p_0 τ_p w hb hr).2 a rfl with hl | hh
          · exact havV a (Finset.mem_sdiff.mpr ⟨hl, haG⟩) _ (List.mem_of_getElem? hb) P _ hr ℓ α₀
              τ_p_0 τ_p w rfl
          · have hpin : E.PinnablePath a ⟨k, P⟩ :=
              ⟨x, root, hb, Value.pinnableAlong_of_spine_m367B hsp fun P₁ e P₂ w' hP hr₁ hex =>
                hfold ⟨P₁, e, P₂, w', hP, hr₁, hex⟩⟩
            have hprot : a ∈ Env.prot Γ E :=
              hp2V ⟨k, P⟩ ℓ α₀ a τ_p_0 τ_p w (.base (by simp [Env.lookup, hb]) hr)
                (Nat.not_le.mpr hcur) hpin hh
            have hG : a ∈ E.reach (Γ.live \ (Γ.live \ G)) :=
              Env.reach_sdiff_of_noStart_m401 hanc hprot
            exact haR (Env.reach_mono_of_anchors (fun b hb' => by
              obtain ⟨-, hn⟩ := Finset.mem_sdiff.mp hb'
              by_contra hnG
              exact hn (Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hb').1, hnG⟩)) hA hG)
        · exact .inl hsp
    · exact Value.synMb_of_chain_m367B
        ((homb k x root P ℓ α₀ (some a) τ_p_0 τ_p w (Nat.le_of_not_lt hcur) hb hr).2 a rfl
          (fun hm => haG (hfrG hm))
          (fun hm => haR (Env.reach_mono_of_anchors hfrG hA hm))) hch

end BorrowCheck.LLBCA

end
