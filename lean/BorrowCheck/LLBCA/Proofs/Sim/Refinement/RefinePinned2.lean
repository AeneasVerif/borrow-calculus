module

public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.RefinementPinned
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.Stage7Fields

/-!
# `hidden_pinned` conjunct 2 (L7.2) across the view refinements

The initial, current and cyclic view refinements rewrite one binding without value subtyping:
they keep the hidden lifetimes, the anchor pairs, the binder, and the shape the pinnability of a
path reads (`Value.PinBlocks`). So every mutable borrow at a pinnable path of the new value has
the same initial lifetime as a mutable borrow at a pinnable path of the old one
(`bc3-assess-l72-refine.md`).

Stated against the real body (`Env.HiddenPinned2.update_of_back`) and the stage-7 alias
(`Env.HiddenPinned2W.update_of_back`); the alias lemma holds under both bodies. Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

/-- A reserved loan blocks pinning exactly when it is reserved (local copy of `Stage7Env`'s lemma,
    which is not public here). -/
theorem Value.pinBlocks_resLoan_iff {H : Lifetime → Prop} {res : Bool} {ℓ : LoanId}
    {α₀ β₀ : Lifetime} {α β : Option Lifetime} {p f : BC.Ty} {c : Value} {vis : Bool}
    {ts : List BC.Ty} :
    (Value.resLoan res ℓ α₀ α p c vis β₀ β f ts).PinBlocks H ↔ res = false := by
  cases res <;> simp [Value.PinBlocks, Value.ownHidden, Value.foldInfo]

/-- A write strictly below a value keeps whether the value blocks pinning. -/
theorem Write.pinBlocks_cons {x nv x' : Value} {e : PathElem} {S : PathElems}
    (h : Write x (e :: S) nv x') (H : Lifetime → Prop) (hb : x.PinBlocks H) :
    x'.PinBlocks H := by
  cases h <;> subst_vars <;>
    first
    | (rw [Value.pinBlocks_resLoan_iff] at hb ⊢; exact hb)
    | simp_all [Value.PinBlocks, Value.ownHidden, Value.foldInfo]

/-- **Back-map for a leaf write** keeping the leaf's pin-blocking: a mutable borrow at a
    pinnable path of the written value is a mutable borrow with the same header at the same,
    pinnable, path of the source. -/
theorem Write.pinnableMB_back {v v' n n' : Value} {Pi : PathElems}
    (hw : Write v Pi n' v') (hr : Read v Pi n) (hleaf : ∀ e, n'.childAt e = none)
    (hnmb : ∀ ℓ α₀ α τ_p_0 τ_p c, n' ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p c)
    (hpb : ∀ H, n.PinBlocks H → n'.PinBlocks H)
    {H : Lifetime → Prop} {P : PathElems} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
    {τ_p_0 τ_p : BC.Ty} {c' : Value}
    (hr' : Read v' P (.mutBorrow ℓ α₀ α τ_p_0 τ_p c')) (hpin : v'.PinnableAlong H P) :
    ∃ c, Read v P (.mutBorrow ℓ α₀ α τ_p_0 τ_p c) ∧ v.PinnableAlong H P := by
  have hnr : Read v' Pi n' := hw.readback
  have hbelow : ∀ e S y, ¬ Read v' (Pi ++ e :: S) y := by
    intro e S y hy
    obtain ⟨m, hm, hms⟩ := hy.split
    obtain rfl := Read.det hm hnr
    obtain ⟨c, hc, -⟩ := Read.cons_iff.mp hms
    rw [hleaf] at hc
    cases hc
  have hc : ∃ c, Read v P (.mutBorrow ℓ α₀ α τ_p_0 τ_p c) := by
    rcases Write.read_cases hw hr' with ⟨-, h0⟩ | ⟨S, rfl, hS⟩ | ⟨S, -, hne, old, hold, hwo⟩
    · exact ⟨c', h0⟩
    · cases S with
      | nil => exact absurd (Read.det hS (.base rfl rfl)).symm (hnmb _ _ _ _ _ _)
      | cons e S => exact absurd hr' (hbelow e S _)
    · cases S with
      | nil => exact absurd rfl hne
      | cons e S =>
          obtain ⟨c, rfl, -, -⟩ := Write.cons_inv_mutBorrow hwo
          exact ⟨c, hold⟩
  obtain ⟨c, hc⟩ := hc
  refine ⟨c, hc, fun P₁ e P₂ w hP hrw hb => ?_⟩
  by_cases h1 : Pi <+: P₁
  · obtain ⟨T, rfl⟩ := h1
    cases T with
    | nil =>
        rw [List.append_nil] at hrw
        obtain rfl := Read.det hrw hr
        exact hpin Pi e P₂ n' (by simpa using hP) hnr (hpb H hb)
    | cons e' T =>
        subst hP
        exact absurd hr' (by simpa [List.append_assoc] using hbelow e' (T ++ e :: P₂) _)
  · by_cases h2 : P₁ <+: Pi
    · obtain ⟨T, hT⟩ := h2
      cases T with
      | nil => exact absurd ⟨[], by simp [← hT]⟩ h1
      | cons e' T =>
          subst hT
          obtain ⟨v₁, v₁', hv₁, hw₁, hw₀⟩ := Write.split hw
          obtain rfl := Read.det hv₁ hrw
          exact hpin P₁ e P₂ v₁' hP hw₀.readback (Write.pinBlocks_cons hw₁ H hb)
    · exact hpin P₁ e P₂ w hP ((Write.read_disjoint_value hw ⟨h1, h2⟩).mpr hrw) hb

/-- A cyclic representation keeps whether a value blocks pinning. -/
theorem CyclicRepr.pinBlocks {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {r s : Value}
    (h : CyclicRepr D Δ Γ r s) (H : Lifetime → Prop) (hb : r.PinBlocks H) : s.PinBlocks H := by
  unfold CyclicRepr at h
  split at h <;>
    first
    | (obtain ⟨⟨rfl, -⟩, -⟩ := h; rw [Value.pinBlocks_resLoan_iff] at hb ⊢; exact hb)
    | simp_all [Value.PinBlocks, Value.ownHidden, Value.foldInfo]

/-- A cyclic representation of a mutable borrow represents a mutable borrow with the same
    header. -/
theorem CyclicRepr.mutBorrow_back {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {r c' : Value}
    {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty}
    (h : CyclicRepr D Δ Γ r (.mutBorrow ℓ α₀ α τ_p_0 τ_p c')) :
    ∃ c, r = .mutBorrow ℓ α₀ α τ_p_0 τ_p c := by
  cases r <;> simp only [CyclicRepr] at h
  obtain ⟨rfl, rfl, rfl, rfl, rfl, -⟩ := h
  exact ⟨_, rfl⟩

/-- **Back-map for a cyclic representation**: a mutable borrow at a pinnable path of the
    representation is one with the same header at the same, pinnable, path of the source. -/
theorem CyclicRepr.pinnableMB_back {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {v v' : Value} (hrel : CyclicRepr D Δ Γ v v')
    {H : Lifetime → Prop} {P : PathElems} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
    {τ_p_0 τ_p : BC.Ty} {c' : Value}
    (hr' : Read v' P (.mutBorrow ℓ α₀ α τ_p_0 τ_p c')) (hpin : v'.PinnableAlong H P) :
    ∃ c, Read v P (.mutBorrow ℓ α₀ α τ_p_0 τ_p c) ∧ v.PinnableAlong H P := by
  obtain ⟨r, hr, hrr⟩ := hrel.read_back hr'
  obtain ⟨c, rfl⟩ := hrr.mutBorrow_back
  refine ⟨c, hr, fun P₁ e P₂ w hP hrw hb => ?_⟩
  obtain ⟨s, hs, hws⟩ := hrel.read hrw
  exact hpin P₁ e P₂ s hP hs (hws.pinBlocks H hb)

/-- **L7.2 across a one-binding update with a pinnable back-map**, keeping the hidden lifetimes
    and the anchor pairs (hence `prot` and every `chain`). -/
theorem Env.HiddenPinned2.update_of_back {Γ : BC.LftCtx} {Ω : Env} {i : Nat} {v v' : Value}
    (h : Env.HiddenPinned2 Γ Ω) (hlook : Ω.lookup i = some v)
    (hhid : (Ω.update i v').hidden = Ω.hidden)
    (hanc : ∀ p, p ∈ (Ω.update i v').anchors ↔ p ∈ Ω.anchors)
    (hback : ∀ (H : Lifetime → Prop) (P : PathElems) (ℓ : LoanId) (α₀ : Lifetime)
      (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty) (c' : Value),
      Read v' P (.mutBorrow ℓ α₀ α τ_p_0 τ_p c') → v'.PinnableAlong H P →
      ∃ c, Read v P (.mutBorrow ℓ α₀ α τ_p_0 τ_p c) ∧ v.PinnableAlong H P) :
    Env.HiddenPinned2 Γ (Ω.update i v') := by
  obtain ⟨⟨b, v₀⟩, hget, hv₀⟩ := Option.map_eq_some_iff.mp hlook
  simp only at hv₀
  subst hv₀
  have hch : ∀ α₀, (Ω.update i v').chain α₀ = Ω.chain α₀ :=
    Env.chain_congr_perm (fun x => by rw [hhid]) hanc
  have hprot : Env.prot Γ (Ω.update i v') = Env.prot Γ Ω := Env.prot_congr_perm rfl hanc
  intro π ℓ α₀ α τ_p_0 τ_p w hr hpin hα
  rw [hprot]
  rw [hhid] at hα
  obtain ⟨x, root, hget', hpa⟩ := hpin
  have hpa' : root.PinnableAlong (fun η => η = α₀ ∨ η ∈ Ω.chain α₀) π.projs := by
    rw [← hch]
    exact hpa
  have hrd : Read root π.projs (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) := by
    cases hr with
    | base hl hrd =>
        have hl' : (Ω.update i v').lookup π.pos = some root := by simp [Env.lookup, hget']
        obtain rfl := Option.some.inj (hl.symm.trans hl')
        exact hrd
  rw [Env.bindings_update Ω i v' hget, List.getElem?_set] at hget'
  by_cases hpos : i = π.pos
  · subst hpos
    obtain ⟨hlt, -⟩ := List.getElem?_eq_some_iff.mp hget
    simp only [if_pos hlt, ite_true, Option.some.injEq, Prod.mk.injEq] at hget'
    obtain ⟨rfl, rfl⟩ := hget'
    obtain ⟨c, hrc, hpc⟩ := hback _ _ _ _ _ _ _ _ hrd hpa'
    exact h π ℓ α₀ α τ_p_0 τ_p c (.base hlook hrc) ⟨x, v₀, hget, hpc⟩ hα
  · rw [if_neg hpos] at hget'
    exact h π ℓ α₀ α τ_p_0 τ_p w (.base (by simp [Env.lookup, hget']) hrd)
      ⟨x, root, hget', hpa'⟩ hα

/-- `Env.HiddenPinned2.update_of_back` at the alias. -/
theorem Env.HiddenPinned2W.update_of_back {Γ : BC.LftCtx} {Ω : Env} {i : Nat} {v v' : Value}
    (h : Env.HiddenPinned2W Γ Ω) (hlook : Ω.lookup i = some v)
    (hhid : (Ω.update i v').hidden = Ω.hidden)
    (hanc : ∀ p, p ∈ (Ω.update i v').anchors ↔ p ∈ Ω.anchors)
    (hback : ∀ (H : Lifetime → Prop) (P : PathElems) (ℓ : LoanId) (α₀ : Lifetime)
      (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty) (c' : Value),
      Read v' P (.mutBorrow ℓ α₀ α τ_p_0 τ_p c') → v'.PinnableAlong H P →
      ∃ c, Read v P (.mutBorrow ℓ α₀ α τ_p_0 τ_p c) ∧ v.PinnableAlong H P) :
    Env.HiddenPinned2W Γ (Ω.update i v') :=
  .ofReal (Env.HiddenPinned2.update_of_back h.real hlook hhid hanc hback)

/-- `CurHiddenPinned2V` across a one-binding update with a pinnable back-map. -/
theorem Env.CurHiddenPinned2V.update_of_back {Γ : BC.LftCtx} {Ω : Env} {i : Nat} {v v' : Value}
    (h : Env.CurHiddenPinned2V Γ Ω) (hlook : Ω.lookup i = some v)
    (hhid : (Ω.update i v').hidden = Ω.hidden)
    (hanc : ∀ p, p ∈ (Ω.update i v').anchors ↔ p ∈ Ω.anchors)
    (hback : ∀ (H : Lifetime → Prop) (P : PathElems) (ℓ : LoanId) (α₀ : Lifetime)
      (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty) (c' : Value),
      Read v' P (.mutBorrow ℓ α₀ α τ_p_0 τ_p c') → v'.PinnableAlong H P →
      ∃ c, Read v P (.mutBorrow ℓ α₀ α τ_p_0 τ_p c) ∧ v.PinnableAlong H P) :
    Env.CurHiddenPinned2V Γ (Ω.update i v') := by
  obtain ⟨⟨b, v₀⟩, hget, hv₀⟩ := Option.map_eq_some_iff.mp hlook
  simp only at hv₀
  subst hv₀
  have hch : ∀ a, (Ω.update i v').chain a = Ω.chain a :=
    Env.chain_congr_perm (fun x => by rw [hhid]) hanc
  have hprot : Env.prot Γ (Ω.update i v') = Env.prot Γ Ω := Env.prot_congr_perm rfl hanc
  intro π ℓ α₀ a τ_p_0 τ_p w hr hcur hpin ha
  rw [hprot]
  rw [hhid] at ha
  have hcur₀ : ¬ Ω.OutsideCurFrame π := by
    intro hout
    apply hcur
    unfold Env.OutsideCurFrame at hout ⊢
    rwa [Env.curFrame_bindings_length_update]
  obtain ⟨x, root, hget', hpa⟩ := hpin
  have hpa' : root.PinnableAlong (fun η => η = a ∨ η ∈ Ω.chain a) π.projs := by
    rw [← hch]
    exact hpa
  have hrd : Read root π.projs (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) := by
    cases hr with
    | base hl hrd =>
        have hl' : (Ω.update i v').lookup π.pos = some root := by simp [Env.lookup, hget']
        obtain rfl := Option.some.inj (hl.symm.trans hl')
        exact hrd
  rw [Env.bindings_update Ω i v' hget, List.getElem?_set] at hget'
  by_cases hpos : i = π.pos
  · subst hpos
    obtain ⟨hlt, -⟩ := List.getElem?_eq_some_iff.mp hget
    simp only [if_pos hlt, ite_true, Option.some.injEq, Prod.mk.injEq] at hget'
    obtain ⟨rfl, rfl⟩ := hget'
    obtain ⟨c, hrc, hpc⟩ := hback _ _ _ _ _ _ _ _ hrd hpa'
    exact h π ℓ α₀ a τ_p_0 τ_p c (.base hlook hrc) hcur₀ ⟨x, v₀, hget, hpc⟩ ha
  · rw [if_neg hpos] at hget'
    exact h π ℓ α₀ a τ_p_0 τ_p w (.base (by simp [Env.lookup, hget']) hrd) hcur₀
      ⟨x, root, hget', hpa'⟩ ha

end BorrowCheck.LLBCA

end
