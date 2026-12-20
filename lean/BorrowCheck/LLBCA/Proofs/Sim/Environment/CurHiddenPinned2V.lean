module

public import BorrowCheck.LLBCA.HiddenCtx
public import BorrowCheck.LLBCA.Reorganization
public import BorrowCheck.LLBCA.Proofs.Anchors
public import BorrowCheck.LLBCA.Proofs.ProtW
public import BorrowCheck.LLBCA.Proofs.FrzMono
public import BorrowCheck.LLBCA.Proofs.Env
public import BorrowCheck.LLBCA.Proofs.Path
public import BorrowCheck.LLBCA.Proofs.EraseCyclicSets

/-!
# Current-frame and held pinnability at the view (`Env.CurHiddenPinned2V`, `Env.HeldHiddenPinned2V`)

Proof-only. Third conjunct of `hidden_pinned` (`doc/Proofs/llbca.typ` § Self-referential values,
*Pinned dependents*) and its held-value twin (`doc/Proofs/llbca.typ` § Simulation of BC):
in the current frame (and in held values), any live mutable borrow at a position pinnable for its
hidden current view lifetime `a` has `a ∈ Env.prot Γ Ω`.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

/-- Current-frame pinnability at the view (3rd conjunct of `hidden_pinned` in
    `doc/Proofs/llbca.typ:5566`). Strictly current-frame only (outer-frame version is false due to
    outer ARB + Forget-MB + End). -/
def Env.CurHiddenPinned2V (Γ : BC.LftCtx) (Ω : Env) : Prop :=
  ∀ (π : Path) (ℓ : LoanId) (α₀ a : Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
    EnvRead Ω π (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) →
    ¬ Ω.OutsideCurFrame π → Ω.PinnablePath a π → a ∈ Ω.hidden →
    a ∈ Env.prot Γ Ω

/-- Held-value twin of `Env.CurHiddenPinned2V` (`doc/Proofs/llbca.typ:7202`). -/
def Env.HeldHiddenPinned2V (Γ : BC.LftCtx) (held : List Value) (Ω : Env) : Prop :=
  ∀ v ∈ held, ∀ (P : PathElems) (ℓ : LoanId) (α₀ a : Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
    Read v P (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) →
    v.PinnableAlong (fun η => η = a ∨ η ∈ (Env.consAnonList held Ω).chain a) P →
    a ∈ (Env.consAnonList held Ω).hidden → a ∈ Env.prot Γ (Env.consAnonList held Ω)

/-! ### Local anchor/chain helpers (above `ProtWP2`) -/

private theorem hidden_consAnon_eq (v : Value) (Ω : Env) :
    (Env.consAnon v Ω).hidden = v.hidden ++ Ω.hidden := by
  simp [Env.hidden, Env.bindings_consAnon]

private theorem anchors_consAnon_eq (v : Value) (Ω : Env) :
    (Env.consAnon v Ω).anchors = v.folds.flatMap foldAnchors ++ Ω.anchors := by
  simp [Env.anchors, Env.folds, Env.bindings_consAnon]

private theorem anchorList_eq_nil_of_hidden_eq_nil {v : Value} (hv : v.hidden = []) :
    v.folds.flatMap foldAnchors = [] := by
  cases h : v.folds.flatMap foldAnchors with
  | nil => rfl
  | cons p ps =>
      have hp : p ∈ v.folds.flatMap foldAnchors := h ▸ List.mem_cons_self
      obtain ⟨f, hf, hpf⟩ := List.mem_flatMap.mp hp
      have hη : p.2 ∈ v.hidden := by
        rw [Value.hidden_eq_folds]
        exact List.mem_flatMap.mpr ⟨f, hf, (mem_foldAnchors.mp hpf).2⟩
      rw [hv] at hη
      cases hη

private theorem prot_subset_of_anchors {Γ : BC.LftCtx} {Ω Ω' : Env}
    (ha : ∀ p, p ∈ Ω.anchors → p ∈ Ω'.anchors) : Env.prot Γ Ω ⊆ Env.prot Γ Ω' :=
  Env.reach_mono_of_anchors (Finset.Subset.refl _) ha

private theorem chain_subset_of_anchors {Ω Ω' : Env}
    (hh : ∀ x, x ∈ Ω.hidden → x ∈ Ω'.hidden) (ha : ∀ p, p ∈ Ω.anchors → p ∈ Ω'.anchors)
    {a : Lifetime} : Env.chain Ω a ⊆ Env.chain Ω' a := by
  intro ζ hζ
  rw [Env.mem_chain] at hζ ⊢
  induction hζ with
  | single huv => exact .single ⟨ha _ huv.1, hh _ huv.2⟩
  | tail _ huv ih => exact ih.tail ⟨ha _ huv.1, hh _ huv.2⟩

private theorem chain_eq_of_perm {Ω Ω' : Env}
    (hh : ∀ x, x ∈ Ω.hidden ↔ x ∈ Ω'.hidden) (ha : ∀ p, p ∈ Ω.anchors ↔ p ∈ Ω'.anchors)
    (a : Lifetime) : Env.chain Ω a = Env.chain Ω' a :=
  Finset.Subset.antisymm (chain_subset_of_anchors (fun x => (hh x).mp) (fun p => (ha p).mp))
    (chain_subset_of_anchors (fun x => (hh x).mpr) (fun p => (ha p).mpr))

private theorem curFrame_length_consAnonList (B : List Value) (X : Env) :
    (Env.consAnonList B X).curFrame.bindings.length = B.length + X.curFrame.bindings.length := by
  induction B with
  | nil => simp [Env.consAnonList]
  | cons b bs ih =>
      simp only [Env.consAnonList, Env.curFrame_consAnon, Env.bindings_consAnon, List.length_cons]
      omega

/-! ### Basic `Value.PinnableAlong` helpers -/

theorem Value.PinBlocks.mono {H₁ H₂ : Lifetime → Prop} (hsub : ∀ a, H₁ a → H₂ a) :
    ∀ {v : Value}, v.PinBlocks H₁ → v.PinBlocks H₂
  | .lit .., ⟨η, hη, h⟩ | .var .., ⟨η, hη, h⟩ | .tuple .., ⟨η, hη, h⟩
  | .mutLoan .., ⟨η, hη, h⟩ | .mutBorrow .., ⟨η, hη, h⟩ | .cyclicMutLoan .., ⟨η, hη, h⟩
  | .fakeMutLoan .., ⟨η, hη, h⟩ | .shrLoan .., ⟨η, hη, h⟩ | .shrBorrow .., ⟨η, hη, h⟩
  | .resBorrow .., ⟨η, hη, h⟩ | .activatedResBorrow .., ⟨η, hη, h⟩
  | .cyclicResBorrow .., ⟨η, hη, h⟩
  | .resLoan true .., ⟨η, hη, h⟩ | .activatedResLoan .., ⟨η, hη, h⟩
  | .box .., ⟨η, hη, h⟩ | .adt .., ⟨η, hη, h⟩ | .fnPtr .., ⟨η, hη, h⟩
  | .ifThenElse .., ⟨η, hη, h⟩ | .variants .., ⟨η, hη, h⟩ =>
      ⟨η, hη, hsub η h⟩
  | .bot .., _ | .deadMutBorrow .., _ | .deadShrBorrow .., _ | .pinnedMutBorrow .., _
  | .cyclicMutBorrow .., _ | .cyclicResLoan .., _ | .virtualMutLoan .., _
  | .resLoan false .., _ => trivial

theorem Value.PinnableAlong.mono {H₁ H₂ : Lifetime → Prop} (hsub : ∀ a, H₂ a → H₁ a)
    {v : Value} {P : PathElems} (h : v.PinnableAlong H₁ P) : v.PinnableAlong H₂ P :=
  fun P₁ e P₂ w hP hr hb => h P₁ e P₂ w hP hr (hb.mono hsub)

theorem Value.PinnableAlong.suffix_of_read {H : Lifetime → Prop} {v u : Value}
    {P₁ P₂ : PathElems} (hr : Read v P₁ u) (hpin : v.PinnableAlong H (P₁ ++ P₂)) :
    u.PinnableAlong H P₂ := by
  intro Q₁ e Q₂ w hP₂ hrQ
  exact hpin (P₁ ++ Q₁) e Q₂ w (by rw [hP₂, List.append_assoc]) (hr.append hrQ)

/-! ### Basic constructors and transports -/

theorem Env.CurHiddenPinned2V.of_hidden_nil {Γ : BC.LftCtx} {Ω : Env} (h : Ω.hidden = []) :
    Env.CurHiddenPinned2V Γ Ω := by
  intro _ _ _ _ _ _ _ _ _ _ ha
  rw [h] at ha
  cases ha

theorem Env.HeldHiddenPinned2V.nil (Γ : BC.LftCtx) (Ω : Env) :
    Env.HeldHiddenPinned2V Γ [] Ω := by
  intro _ hv
  cases hv

theorem Env.HeldHiddenPinned2V.of_hidden_nil {Γ : BC.LftCtx} {held : List Value} {Ω : Env}
    (h : (Env.consAnonList held Ω).hidden = []) :
    Env.HeldHiddenPinned2V Γ held Ω := by
  intro _ _ _ _ _ _ _ _ _ _ _ ha
  rw [h] at ha
  cases ha

theorem Env.CurHiddenPinned2V.transport {Γ Γ' : BC.LftCtx} {Ω Ω' : Env}
    (h : Env.CurHiddenPinned2V Γ Ω)
    (hmb : ∀ (π : Path) (ℓ : LoanId) (α₀ a : Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
      EnvRead Ω' π (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) →
      ¬ Ω'.OutsideCurFrame π → Ω'.PinnablePath a π → a ∈ Ω'.hidden →
      ∃ (π₀ : Path) (ℓ₀ : LoanId) (α₁ : Lifetime) (τ_p_0₁ τ_p₁ : BC.Ty) (w₁ : Value),
        EnvRead Ω π₀ (.mutBorrow ℓ₀ α₁ (some a) τ_p_0₁ τ_p₁ w₁) ∧
        ¬ Ω.OutsideCurFrame π₀ ∧ Ω.PinnablePath a π₀)
    (hhid : ∀ a ∈ Ω'.hidden, a ∈ Ω.hidden) (hP : Env.prot Γ Ω ⊆ Env.prot Γ' Ω') :
    Env.CurHiddenPinned2V Γ' Ω' := by
  intro π ℓ α₀ a τ_p_0 τ_p w hr hcur hpin ha
  obtain ⟨π₀, ℓ₀, α₁, τ₀₁, τ₁, w₁, hr₀, hcur₀, hpin₀⟩ := hmb π ℓ α₀ a τ_p_0 τ_p w hr hcur hpin ha
  exact hP (h π₀ ℓ₀ α₁ a τ₀₁ τ₁ w₁ hr₀ hcur₀ hpin₀ (hhid a ha))

theorem Env.CurHiddenPinned2V.of_prot_mono {Γ Γ' : BC.LftCtx} {Ω : Env}
    (h : Env.CurHiddenPinned2V Γ Ω) (hP : Env.prot Γ Ω ⊆ Env.prot Γ' Ω) :
    Env.CurHiddenPinned2V Γ' Ω :=
  fun π ℓ α₀ a τ_p_0 τ_p w hr hcur hpin ha => hP (h π ℓ α₀ a τ_p_0 τ_p w hr hcur hpin ha)

theorem Env.HeldHiddenPinned2V.of_prot_mono {Γ Γ' : BC.LftCtx} {held : List Value} {Ω : Env}
    (h : Env.HeldHiddenPinned2V Γ held Ω)
    (hP : Env.prot Γ (Env.consAnonList held Ω) ⊆ Env.prot Γ' (Env.consAnonList held Ω)) :
    Env.HeldHiddenPinned2V Γ' held Ω :=
  fun v hv P ℓ α₀ a τ_p_0 τ_p w hr hpin ha => hP (h v hv P ℓ α₀ a τ_p_0 τ_p w hr hpin ha)

theorem Env.CurHiddenPinned2V.mono_live {Γ Γ' : BC.LftCtx} {Ω : Env}
    (h : Env.CurHiddenPinned2V Γ Ω) (hsub : Γ.live ⊆ Γ'.live) :
    Env.CurHiddenPinned2V Γ' Ω :=
  h.of_prot_mono (Env.prot_mono Ω hsub)

theorem Env.HeldHiddenPinned2V.mono_live {Γ Γ' : BC.LftCtx} {held : List Value} {Ω : Env}
    (h : Env.HeldHiddenPinned2V Γ held Ω) (hsub : Γ.live ⊆ Γ'.live) :
    Env.HeldHiddenPinned2V Γ' held Ω :=
  h.of_prot_mono (Env.prot_mono (Env.consAnonList held Ω) hsub)

theorem Env.CurHiddenPinned2V.consAnon {Γ : BC.LftCtx} {Ω : Env} {v : Value}
    (h : Env.CurHiddenPinned2V Γ Ω) (hv : v.hidden = []) :
    Env.CurHiddenPinned2V Γ (Env.consAnon v Ω) := by
  have hh : (Env.consAnon v Ω).hidden = Ω.hidden := by
    rw [hidden_consAnon_eq, hv, List.nil_append]
  have ha : (Env.consAnon v Ω).anchors = Ω.anchors := by
    rw [anchors_consAnon_eq, anchorList_eq_nil_of_hidden_eq_nil hv, List.nil_append]
  have hchain : ∀ a, (Env.consAnon v Ω).chain a = Ω.chain a := fun a => Env.chain_congr hh ha a
  refine h.transport ?_ (fun a ha' => by rwa [hh] at ha')
    (by rw [Env.prot_congr (Ω := Ω) (Ω' := Env.consAnon v Ω) rfl hh.symm ha.symm])
  rintro ⟨pos, P⟩ ℓ α₀ a τ_p_0 τ_p w ⟨hl, hrd⟩ hcur ⟨x, root, hb, hal⟩ -
  cases pos with
  | zero => simp at hb
  | succ k =>
      simp only [Env.bindings_consAnon, List.getElem?_cons_succ] at hb
      refine ⟨⟨k, P⟩, ℓ, α₀, τ_p_0, τ_p, w, .base ?_ hrd, ?_, x, root, hb, ?_⟩
      · simpa [Env.lookup] using hl
      · intro hout
        apply hcur
        unfold Env.OutsideCurFrame at hout ⊢
        simp only [Env.curFrame_consAnon, Env.bindings_consAnon, List.length_cons] at hout ⊢
        exact Nat.succ_le_succ hout
      · rw [← hchain]; exact hal

theorem Env.CurHiddenPinned2V.of_consAnon {Γ : BC.LftCtx} {Ω : Env} {v : Value}
    (h : Env.CurHiddenPinned2V Γ (Env.consAnon v Ω))
    (hh : ∀ a, a ∈ (Env.consAnon v Ω).hidden → a ∈ Ω.hidden)
    (ha : ∀ p, p ∈ (Env.consAnon v Ω).anchors → p ∈ Ω.anchors) :
    Env.CurHiddenPinned2V Γ Ω := by
  refine h.transport ?_ (fun a ha' => by rw [hidden_consAnon_eq]; exact List.mem_append_right _ ha')
    (prot_subset_of_anchors ha)
  rintro ⟨k, P⟩ ℓ α₀ a τ_p_0 τ_p w ⟨hl, hrd⟩ hcur ⟨x, root, hb, hal⟩ -
  have hb' : (Env.consAnon v Ω).bindings[k + 1]? = some (.named x, root) := by
    simpa [Env.bindings_consAnon] using hb
  refine ⟨⟨k + 1, P⟩, ℓ, α₀, τ_p_0, τ_p, w, .base (by simpa [Env.lookup] using hl) hrd, ?_,
    x, root, hb', ?_⟩
  · intro hout
    apply hcur
    unfold Env.OutsideCurFrame at hout ⊢
    simp only [Env.curFrame_consAnon, Env.bindings_consAnon, List.length_cons] at hout
    change Ω.curFrame.bindings.length ≤ k
    exact Nat.le_of_succ_le_succ hout
  · exact Value.PinnableAlong.mono (fun η hη => by
      rcases hη with rfl | hch
      · exact .inl rfl
      · exact .inr (chain_subset_of_anchors hh ha hch)) hal

theorem Env.CurHiddenPinned2V.consAnonList_swap {Γ : BC.LftCtx} {A B : List Value} {X : Env}
    (h : Env.CurHiddenPinned2V Γ (Env.consAnonList A X))
    (hh : ∀ a, a ∈ (Env.consAnonList B X).hidden ↔ a ∈ (Env.consAnonList A X).hidden)
    (ha : ∀ p, p ∈ (Env.consAnonList B X).anchors ↔ p ∈ (Env.consAnonList A X).anchors) :
    Env.CurHiddenPinned2V Γ (Env.consAnonList B X) := by
  refine h.transport ?_ (fun a h' => (hh a).mp h')
    (prot_subset_of_anchors fun p hp => (ha p).mpr hp)
  rintro ⟨pos, P⟩ ℓ α₀ a τ_p_0 τ_p w ⟨hl, hrd⟩ hcur ⟨x, root, hb, hal⟩ -
  have hcurB : pos < B.length + X.curFrame.bindings.length := by
    unfold Env.OutsideCurFrame at hcur
    have hlen := curFrame_length_consAnonList B X
    change ¬ (Env.consAnonList B X).curFrame.bindings.length ≤ pos at hcur
    omega
  have hb' := hb
  rw [Env.bindings_consAnonList] at hb'
  by_cases hlt : pos < B.length
  · rw [List.getElem?_append_left (by simpa using hlt)] at hb'
    simp at hb'
  · rw [List.getElem?_append_right (by simp; omega)] at hb'
    have hX : X.bindings[pos - B.length]? = some (.named x, root) := by simpa using hb'
    have hbA : (Env.consAnonList A X).bindings[(pos - B.length) + A.length]? =
        some (.named x, root) := by
      rw [Env.bindings_consAnonList, List.getElem?_append_right (by simp)]
      simpa using hX
    have hroot : (Env.consAnonList B X).lookup pos = some root := by
      simp only [Env.lookup, hb, Option.map_some]
    have hv₀ := Option.some.inj (hroot.symm.trans hl)
    subst hv₀
    have hlA : (Env.consAnonList A X).lookup ((pos - B.length) + A.length) = some root := by
      simp only [Env.lookup, hbA, Option.map_some]
    refine ⟨⟨(pos - B.length) + A.length, P⟩, ℓ, α₀, τ_p_0, τ_p, w, .base hlA hrd, ?_,
      x, root, hbA, ?_⟩
    · intro hout
      unfold Env.OutsideCurFrame at hout
      have hlenA := curFrame_length_consAnonList A X
      change (Env.consAnonList A X).curFrame.bindings.length ≤ (pos - B.length) + A.length at hout
      omega
    · rw [chain_eq_of_perm (Ω := Env.consAnonList A X) (Ω' := Env.consAnonList B X)
        (fun b => (hh b).symm) (fun p => (ha p).symm)]
      exact hal

theorem Env.CurHiddenPinned2V.pushFrame {Γ : BC.LftCtx} {Ω : Env} :
    Env.CurHiddenPinned2V Γ Ω.pushFrame := by
  intro π _ _ _ _ _ _ _ hcur _ _
  exfalso
  apply hcur
  unfold Env.OutsideCurFrame
  simp [Env.pushFrame, Env.curFrame]

theorem Env.CurHiddenPinned2V.of_bindings_eq {Γ : BC.LftCtx} {Ω Ω' : Env}
    (h : Env.CurHiddenPinned2V Γ Ω) (hb : Ω'.bindings = Ω.bindings)
    (hcur : Ω'.curFrame.bindings.length = Ω.curFrame.bindings.length) :
    Env.CurHiddenPinned2V Γ Ω' := by
  have hh : Ω'.hidden = Ω.hidden := by simp [Env.hidden, hb]
  have ha : Ω'.anchors = Ω.anchors := by simp [Env.anchors, Env.folds, hb]
  have hchain : ∀ a, Ω'.chain a = Ω.chain a := fun a => Env.chain_congr hh ha a
  refine h.transport ?_ (fun a h' => by rwa [hh] at h')
    (by rw [Env.prot_congr rfl hh.symm ha.symm])
  intro π ℓ α₀ a τ_p_0 τ_p w hr hnot ⟨x, root, hget, hal⟩ _
  refine ⟨π, ℓ, α₀, τ_p_0, τ_p, w, ?_, ?_, x, root, hb ▸ hget, ?_⟩
  · cases hr with
    | base hl hrd => exact .base (by simpa [Env.lookup, hb] using hl) hrd
  · intro hout
    apply hnot
    unfold Env.OutsideCurFrame at hout ⊢
    omega
  · rw [← hchain]; exact hal

theorem Env.HeldHiddenPinned2V.of_consAnonList_eq {Γ : BC.LftCtx} {held : List Value}
    {Ω Ω' : Env} (h : Env.HeldHiddenPinned2V Γ held Ω)
    (hh : ∀ a, a ∈ (Env.consAnonList held Ω').hidden ↔ a ∈ (Env.consAnonList held Ω).hidden)
    (ha : ∀ p, p ∈ (Env.consAnonList held Ω').anchors ↔ p ∈ (Env.consAnonList held Ω).anchors) :
    Env.HeldHiddenPinned2V Γ held Ω' := by
  intro v hv P ℓ α₀ a τ_p_0 τ_p w hr hpin hah
  refine prot_subset_of_anchors (fun p hp => (ha p).mpr hp) ?_
  refine h v hv P ℓ α₀ a τ_p_0 τ_p w hr ?_ ((hh a).mp hah)
  rwa [chain_eq_of_perm hh ha] at hpin

theorem Env.HeldHiddenPinned2V.cons {Γ : BC.LftCtx} {v : Value} {held : List Value}
    {Ω Ω' : Env} (htail : Env.HeldHiddenPinned2V Γ held Ω)
    (hh : ∀ a, a ∈ (Env.consAnonList (v :: held) Ω').hidden ↔
      a ∈ (Env.consAnonList held Ω).hidden)
    (ha : ∀ p, p ∈ (Env.consAnonList (v :: held) Ω').anchors ↔
      p ∈ (Env.consAnonList held Ω).anchors)
    (hv : ∀ (P : PathElems) (ℓ : LoanId) (α₀ a : Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
      Read v P (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) →
      v.PinnableAlong (fun η => η = a ∨ η ∈ (Env.consAnonList (v :: held) Ω').chain a) P →
      a ∈ (Env.consAnonList (v :: held) Ω').hidden →
      a ∈ Env.prot Γ (Env.consAnonList (v :: held) Ω')) :
    Env.HeldHiddenPinned2V Γ (v :: held) Ω' := by
  intro u hu P ℓ α₀ a τ_p_0 τ_p w hr hpin hah
  rcases List.mem_cons.mp hu with rfl | hu'
  · exact hv P ℓ α₀ a τ_p_0 τ_p w hr hpin hah
  · refine prot_subset_of_anchors (fun p hp => (ha p).mpr hp) ?_
    refine htail u hu' P ℓ α₀ a τ_p_0 τ_p w hr ?_ ((hh a).mp hah)
    rwa [chain_eq_of_perm hh ha] at hpin

theorem Env.HeldHiddenPinned2V.cons_of_noMutBorrow {Γ : BC.LftCtx} {v : Value}
    {held : List Value} {Ω Ω' : Env} (htail : Env.HeldHiddenPinned2V Γ held Ω)
    (hh : ∀ a, a ∈ (Env.consAnonList (v :: held) Ω').hidden ↔
      a ∈ (Env.consAnonList held Ω).hidden)
    (ha : ∀ p, p ∈ (Env.consAnonList (v :: held) Ω').anchors ↔
      p ∈ (Env.consAnonList held Ω).anchors)
    (hno : ∀ (P : PathElems) (ℓ : LoanId) (α₀ a : Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
      ¬ Read v P (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w)) :
    Env.HeldHiddenPinned2V Γ (v :: held) Ω' :=
  htail.cons hh ha fun P ℓ α₀ a τ_p_0 τ_p w hr => absurd hr (hno P ℓ α₀ a τ_p_0 τ_p w)

theorem Env.HeldHiddenPinned2V.tail {Γ : BC.LftCtx} {v : Value} {held : List Value}
    {Ω Ω' : Env} (h : Env.HeldHiddenPinned2V Γ (v :: held) Ω)
    (hh : ∀ a, a ∈ (Env.consAnonList held Ω').hidden ↔
      a ∈ (Env.consAnonList (v :: held) Ω).hidden)
    (ha : ∀ p, p ∈ (Env.consAnonList (v :: held) Ω).anchors →
      p ∈ (Env.consAnonList held Ω').anchors) :
    Env.HeldHiddenPinned2V Γ held Ω' := by
  intro u hu P ℓ α₀ a τ_p_0 τ_p w hr hpin hah
  refine prot_subset_of_anchors ha ?_
  refine h u (List.mem_cons_of_mem _ hu) P ℓ α₀ a τ_p_0 τ_p w hr ?_ ((hh a).mp hah)
  refine hpin.mono fun η hη => ?_
  rcases hη with rfl | hch
  · exact .inl rfl
  · exact .inr (chain_subset_of_anchors (fun x hx => (hh x).mpr hx) ha hch)

end BorrowCheck.LLBCA

end
