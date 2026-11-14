module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.Unfold
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.KillStepTransports

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

/-! # The P3D fields at the plain unfold (proof layer)

`tracked_uncrossable` and `loans_landed` across the plain unfold `unfold_plain_sim_fit`, along the
route of `reports/bc3-inv-rvar.md` §3 ("Route at Unfold", R-VAR not used): the unfolded fold `K`
(anchor `none`, hiding `γ⃗`) lies in the current frame and the outer frames are unchanged.

* `tracked_uncrossable`: `Env.TrackedUncrossableD.of_outFrames`; the tracked set grows by `γ⃗`, so
  the outer mutable borrows must not use a revealed lifetime: the named residue hypothesis
  `Env.UnfoldNoOuterRevealed` (claim U1 of the report).
* `loans_landed`: the bindings other than the unfolded one keep their landing
  (`Env.LoansLanded.of_unfold`; a hiding chain only loses lifetimes of `γ⃗`, and those are hidden by
  `K` alone); the unfolded binding's own hidden loans are the named residue hypothesis
  `Env.UnfoldBindingLanded` (the own-view lemma OV with its residues U2, U3, R-RES of the report,
  and the write-locality of the landing walk). -/

/-- Residue hypothesis U1 of `reports/bc3-inv-rvar.md` §3: no mutable borrow outside the current
    frame (at any depth) has its initial lifetime or its view among the lifetimes `γ⃗` revealed by
    an unfold of a current-frame fold. TRUE-argued (the report's claim U1: a lifetime hidden by a
    current-frame fold occurs only below it); not derivable from the stored invariant. -/
def Env.UnfoldNoOuterRevealed (Ω : Env) (γs : List Lifetime) : Prop :=
  ∀ (k : Nat) (π : Path) (x : String) (root : Value) (ℓ : LoanId) (α₀ : Lifetime)
    (α : Option Lifetime) (τ_p_0 τ_p : BC.Value) (w : Value),
    (Env.outFrames^[k] Ω).OutsideCurFrame π →
    (Env.outFrames^[k] Ω).bindings[π.pos]? = some (.named x, root) →
    Read root π.projs (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) → α₀ ∉ γs ∧ ∀ a, α = some a → a ∉ γs

/-- **`tracked_uncrossable` across the plain unfold**, in `Γ ∪ {γ⃗, ∅}`: the outer frames and the
    current frame's length are kept, and no outer borrow uses a revealed lifetime (residue U1). -/
theorem Env.TrackedUncrossableD.of_unfold {D : BC.DeclCtx} {Γ : LftCtx} {γs : List Lifetime}
    {Ω Ω' : Env}
    (h : Env.TrackedUncrossableD D (fun _ => Γ.live) (fun _ => Γ.frozen) Ω)
    (hcur : Ω'.curFrame.bindings.length = Ω.curFrame.bindings.length)
    (hoF : Ω'.outFrames = Ω.outFrames) (hU1 : Env.UnfoldNoOuterRevealed Ω' γs) :
    Env.TrackedUncrossableD D (fun _ => (Γ.extend γs []).live)
      (fun _ => (Γ.extend γs []).frozen) Ω' := by
  have h' := h.of_outFrames hcur hoF
  intro k π x root ℓ α₀ α τ_p_0 τ_p w ho hb hr ht
  obtain ⟨hα₀, hα⟩ := hU1 k π x root ℓ α₀ α τ_p_0 τ_p w ho hb hr
  have hfz : (Γ.extend γs []).frozen = Γ.frozen := BC.LftCtx.extend_nil_frozen _ _
  refine h' k π x root ℓ α₀ α τ_p_0 τ_p w ho hb hr ?_
  rcases ht with ⟨hl, hf⟩ | ⟨a, rfl, hl, hf⟩
  · refine .inl ⟨((BC.LftCtx.extend_nil_live Γ γs α₀).mp hl).resolve_right hα₀, ?_⟩
    rwa [hfz] at hf
  · refine .inr ⟨a, rfl, ((BC.LftCtx.extend_nil_live Γ γs a).mp hl).resolve_right (hα a rfl), ?_⟩
    rwa [hfz] at hf

/-- Residue hypothesis of `loans_landed` at the plain unfold (`reports/bc3-inv-rvar.md` §3, own-view
    lemma OV with its residues U2, U3, R-RES, and the write-locality of the landing walk): every
    hard loan of hidden lifetime of the unfolded binding `i` of the target is landed. -/
def Env.UnfoldBindingLanded (D : BC.DeclCtx) (Ω' : Env) (i : Nat) : Prop :=
  ∀ (x : String) (root : Value) (P : PathElems) (α₀ : Lifetime),
    Ω'.bindings[i]? = some (.named x, root) → root.LandSubjectAt P α₀ → α₀ ∈ Ω'.hidden →
    root.LandedAt D Ω' P α₀

/-- **`loans_landed` across the plain unfold** of a current-frame binding `i` into `Γ ∪ {γ⃗, ∅}`:
    every other binding is unchanged and keeps its landing (a hiding-chain witness survives: the
    lifetimes it uses are hidden by folds of that binding, which `γ⃗`, hidden only by `K`, are not);
    the unfolded binding is the residue `Env.UnfoldBindingLanded`. -/
theorem Env.LoansLanded.of_unfold {D : BC.DeclCtx} {Γ : LftCtx} {γs : List Lifetime} {Ω : Env}
    {i : Nat} {b : BC.Binder} {root root' : Value} (h : Env.LoansLanded D Γ Ω)
    (hget : Ω.bindings[i]? = some (b, root)) (hi : i < Ω.curFrame.bindings.length)
    (hnd : Ω.hidden.Nodup) (hfU : (γs, none) ∈ Ω.folds)
    (hA : ∀ p, p ∈ (Ω.update i root').anchors ↔ p ∈ Ω.anchors)
    (hmemH : ∀ a, a ∈ Ω.hidden ↔ a ∈ (Ω.update i root').hidden ∨ a ∈ γs)
    (hres : Env.UnfoldBindingLanded D (Ω.update i root') i) :
    Env.LoansLanded D (Γ.extend γs []) (Ω.update i root') := by
  have hbind := Env.bindings_update Ω i root' hget
  have hcur := Env.curFrame_bindings_length_update Ω i root'
  have hfz : (Γ.extend γs []).frozen = Γ.frozen := BC.LftCtx.extend_nil_frozen _ _
  intro j x r P α₀ hb hl hc
  by_cases hji : j = i
  · subst hji
    refine hres x r P α₀ hb hl ?_
    rcases hc with hc | ⟨hj, -⟩
    · exact hc
    · omega
  · have hb₀ : Ω.bindings[j]? = some (.named x, r) := by
      rwa [hbind, List.getElem?_set_ne (Ne.symm hji)] at hb
    have hc₀ : α₀ ∈ Ω.hidden ∨ (Ω.curFrame.bindings.length ≤ j ∧ α₀ ∉ Γ.frozen) := by
      rcases hc with hc | ⟨hj, hf⟩
      · exact .inl ((hmemH α₀).mpr (.inl hc))
      · exact .inr ⟨hcur ▸ hj, hfz ▸ hf⟩
    have hl' : (Ω.update i root').lookup j = some r := by simp [Env.lookup, hb]
    rcases h j x r P α₀ hb₀ hl hc₀ with
      hL | hL | hL | ⟨Q, e, S, T, n, αs, τs, υs, ηs, ζ, φ, hP, hrQ, hη⟩
    · exact .inl hL
    · exact .inr (.inl hL)
    · exact .inr (.inr (.inl hL))
    · refine .inr (.inr (.inr ⟨Q, e, S, T, n, αs, τs, υs, ηs, ζ, φ, hP, hrQ, ?_⟩))
      rcases hη with hη | ⟨η, hm, hch⟩
      · exact .inl hη
      · refine .inr ⟨η, hm, ?_⟩
        have hηH : η ∈ (Ω.update i root').hidden :=
          EnvRead.hidden_subset (π := ⟨j, Q⟩) (.base hl' hrQ) η (by simp [Value.hidden, hm])
        exact Env.chain_of_hidden (fun p hp => (hA p).mpr hp)
          (fun y z hyz hz => ((hmemH z).mp hz).resolve_right fun hγ =>
            Env.not_anchor_target_of_fold_none hnd hfU hγ y hyz) hch hηH

/-- Residue hypothesis of `promise_landed` at the plain unfold (K11″ K-KIT, the twin of
    `Env.UnfoldBindingLanded`: the own-view lemma OV of `reports/bc3-inv-rvar.md` §3 with its
    residues, for the exposed mutable borrows of the unfolded binding `i`): every promise subject of
    the unfolded binding of the target is promise-landed. TRUE-argued as `Env.UnfoldBindingLanded`
    (the unfold only reveals the content of `K`, whose borrows were not exposed before). -/
def Env.UnfoldBindingPromiseLanded (D : BC.DeclCtx) (Γ : LftCtx) (Ω' : Env) (i : Nat) : Prop :=
  ∀ (x : String) (root : Value) (S : PathElems) (ℓ : LoanId) (α₀ : Lifetime)
    (α : Option Lifetime) (τ_p_0 τ_p : BC.Value) (w : Value) (X : PathElems) (a : Lifetime),
    Ω'.bindings[i]? = some (.named x, root) → Read root S (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
    Env.PromiseSubject Γ Ω' i α₀ α → root.ExposedMB D S → w.LandSubjectAt X a →
    (a ∈ Ω'.hidden ∨ (Ω'.curFrame.bindings.length ≤ i ∧ a ∉ Γ.frozen)) →
    Value.PromiseLanded D Ω' root S w τ_p X a

/-- **`promise_landed` across the plain unfold** of a current-frame binding `i` into
    `Γ ∪ {γ⃗, ∅}`: every other binding is unchanged and keeps its promises (a revealed lifetime was
    hidden by `K`; a hiding-chain witness survives as in `Env.LoansLanded.of_unfold`); the unfolded
    binding is the residue `Env.UnfoldBindingPromiseLanded`. -/
theorem Env.PromiseLandedInv.of_unfold {D : BC.DeclCtx} {Γ : LftCtx} {γs : List Lifetime}
    {Ω : Env} {i : Nat} {b : BC.Binder} {root root' : Value} (h : Env.PromiseLandedInv D Γ Ω)
    (hget : Ω.bindings[i]? = some (b, root))
    (hnd : Ω.hidden.Nodup) (hfU : (γs, none) ∈ Ω.folds)
    (hA : ∀ p, p ∈ (Ω.update i root').anchors ↔ p ∈ Ω.anchors)
    (hmemH : ∀ a, a ∈ Ω.hidden ↔ a ∈ (Ω.update i root').hidden ∨ a ∈ γs)
    (hres : Env.UnfoldBindingPromiseLanded D (Γ.extend γs []) (Ω.update i root') i) :
    Env.PromiseLandedInv D (Γ.extend γs []) (Ω.update i root') := by
  have hbind := Env.bindings_update Ω i root' hget
  have hcur := Env.curFrame_bindings_length_update Ω i root'
  have hfz : (Γ.extend γs []).frozen = Γ.frozen := BC.LftCtx.extend_nil_frozen _ _
  have hH : ∀ a, a ∈ (Ω.update i root').hidden → a ∈ Ω.hidden :=
    fun a ha => (hmemH a).mpr (.inl ha)
  have hlive : ∀ a, a ∈ (Γ.extend γs []).live → a ∈ Γ.live ∨ a ∈ Ω.hidden := fun a ha =>
    ((BC.LftCtx.extend_nil_live Γ γs a).mp ha).imp id fun hγ => (hmemH a).mpr (.inr hγ)
  intro j x r S ℓ α₀ α τ_p_0 τ_p w X a hb hr hsub hexp hl hc
  by_cases hji : j = i
  · subst hji
    exact hres x r S ℓ α₀ α τ_p_0 τ_p w X a hb hr hsub hexp hl hc
  have hb₀ : Ω.bindings[j]? = some (.named x, r) := by
    rwa [hbind, List.getElem?_set_ne (Ne.symm hji)] at hb
  have hsub₀ : Env.PromiseSubject Γ Ω j α₀ α := by
    rcases hsub with (hh | ⟨c, hc, hch⟩) | ⟨hj, (⟨hl0, hf⟩ | ⟨c, hc, hlc, hf⟩)⟩
    · exact .inl (.inl (hH _ hh))
    · exact .inl (.inr ⟨c, hc, hH _ hch⟩)
    · rcases hlive _ hl0 with hl0 | hh
      · exact .inr ⟨hcur ▸ hj, .inl ⟨hl0, hfz ▸ hf⟩⟩
      · exact .inl (.inl hh)
    · rcases hlive _ hlc with hlc | hh
      · exact .inr ⟨hcur ▸ hj, .inr ⟨c, hc, hlc, hfz ▸ hf⟩⟩
      · exact .inl (.inr ⟨c, hc, hh⟩)
  have hc₀ : a ∈ Ω.hidden ∨ (Ω.curFrame.bindings.length ≤ j ∧ a ∉ Γ.frozen) := by
    rcases hc with hc | ⟨hj, hf⟩
    · exact .inl (hH _ hc)
    · exact .inr ⟨hcur ▸ hj, hfz ▸ hf⟩
  have hl' : (Ω.update i root').lookup j = some r := by simp [Env.lookup, hb]
  rcases h j x r S ℓ α₀ α τ_p_0 τ_p w X a hb₀ hr hsub₀ hexp hl hc₀ with
    hL | hL | hL | hL | ⟨Q, e, S', T, n, αs, τs, υs, ηs, ζ, φ, hP, hrQ, hη⟩
  · exact .inl hL
  · exact .inr (.inl hL)
  · exact .inr (.inr (.inl hL))
  · exact .inr (.inr (.inr (.inl hL)))
  · refine .inr (.inr (.inr (.inr ⟨Q, e, S', T, n, αs, τs, υs, ηs, ζ, φ, hP, hrQ, ?_⟩)))
    rcases hη with hη | ⟨η, hm, hch⟩
    · exact .inl hη
    · refine .inr ⟨η, hm, ?_⟩
      have hηH : η ∈ (Ω.update i root').hidden :=
        EnvRead.hidden_subset (π := ⟨j, Q⟩) (.base hl' hrQ) η (by simp [Value.hidden, hm])
      exact Env.chain_of_hidden (fun p hp => (hA p).mpr hp)
        (fun y z hyz hz => ((hmemH z).mp hz).resolve_right fun hγ =>
          Env.not_anchor_target_of_fold_none hnd hfU hγ y hyz) hch hηH

end BorrowCheck.LLBCA

end
