module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.EndPhaseChains
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.PromiseKit

@[expose] public section

/-! # Landing across the write of a landed value at a place (proof layer)

Round 47 (`reports/bc3-w1-r47.md`): the destination write of `held_loans_landed`'s producers
(`reports/bc3-w2-r47.md` §3.4): a value whose hard loans are landed relative to itself
(`Value.LandedAt` with the value as root) written at a path `Q` of a root keeps them landed
relative to the new root at `Q ++ P` (`Value.LandedAt.writeAt_tuD`), with no condition on `Q`:
off a folded spine at `Q` the whole subtree is off-spine. -/

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx}

/-- A typing anchor of a value read at `Q` is one of the root at `Q ++ Q'`, when `Q` is on a folded
    spine of the root. -/
theorem Value.TypeAnchor.under_tuD {root v x : Value} {Q Q' : PathElems} {τ : BC.Ty}
    (h : v.TypeAnchor D Q' x τ) (hr : Read root Q v) (hQ : root.FoldedSpineAlong Q) :
    root.TypeAnchor D (Q ++ Q') x τ := by
  obtain ⟨Q₀, hsp, hrQ, hcase⟩ := h
  refine ⟨Q ++ Q₀, (Value.FoldedSpineAlong.append_iff_tuD hr).mpr ⟨hQ, hsp⟩, hr.append hrQ, ?_⟩
  rcases hcase with ⟨k, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, T_d, rfl, hr₀, hT, hk⟩ |
      ⟨α, τ_p, β, τ_f, c, rfl, hr₀, hτ⟩ | ⟨α, τ_p, τ_c, β, τ_f, c, rfl, hr₀, hc, hlr, hτ⟩
  · exact .inl ⟨k, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, T_d, by simp, hr.append hr₀, hT, hk⟩
  · exact .inr (.inl ⟨α, τ_p, β, τ_f, c, by simp, hr.append hr₀, hτ⟩)
  · exact .inr (.inr ⟨α, τ_p, τ_c, β, τ_f, c, by simp, hr.append hr₀, hc, hlr, hτ⟩)

/-- **A landed value written at `Q` is landed below `Q` in the new root**, its hiding chains read
    in an environment keeping them (`hC`). -/
theorem Value.LandedAt.writeAt_tuD {E E' : Env} {root root' v : Value} {Q P : PathElems}
    {α₀ : Lifetime} (h : v.LandedAt D E P α₀) (hw : Write root Q v root')
    (hC : Env.ChainSubTuD E E') : root'.LandedAt D E' (Q ++ P) α₀ := by
  have hr : Read root' Q v := hw.readback
  by_cases hQ : root'.FoldedSpineAlong Q
  · rcases h with hns | ⟨Q', x, τ, S₁, S₂, A, rfl, hanc, hst⟩ |
        ⟨Q₀, R, u, rfl, hru, hu⟩ | ⟨Q₀, e, S, T, n, αs, τs, υs, ηs, ζ, φ, rfl, hr₀, hη⟩
    · exact .inl fun hs => hns ((Value.FoldedSpineAlong.append_iff_tuD hr).mp hs).2
    · exact .inr (.inl ⟨Q ++ Q', x, τ, S₁, S₂, A, by simp, hanc.under_tuD hr hQ, hst⟩)
    · exact .inr (.inr (.inl ⟨Q ++ Q₀, R, u, by simp, hr.append hru, hu⟩))
    · refine .inr (.inr (.inr ⟨Q ++ Q₀, e, S, T, n, αs, τs, υs, ηs, ζ, φ, by simp,
        hr.append hr₀, ?_⟩))
      rcases hη with hη | ⟨η, hm, hc⟩
      · exact .inl hη
      · exact .inr ⟨η, hm, hC α₀ hc⟩
  · exact .inl fun hs => hQ (Value.FoldedSpineAlong.of_append_tuD hs)

/-- **The destination write**: at a path below the written slot `Q` the written value's landing
    (`hv`), elsewhere the old root's (`hold`, `Value.LandedAt.write_tuD`). -/
theorem Value.LandedAt.destination_tuD {E E' : Env} {root root' v u : Value} {Q P : PathElems}
    {α₀ : Lifetime} (hw : Write root Q v root') (hru : Read root Q u)
    (hv : ∀ P', P = Q ++ P' → v.LandedAt D E P' α₀) (hold : ¬ Q <+: P → root.LandedAt D E' P α₀)
    (hC : Env.ChainSubTuD E E') (hvH : v.HoldsLiveRes → u.HoldsLiveRes) :
    root'.LandedAt D E' P α₀ := by
  by_cases hQ : Q <+: P
  · obtain ⟨P', rfl⟩ := hQ
    exact (hv P' rfl).writeAt_tuD hw hC
  · exact (hold hQ).write_tuD hw hru hQ hvH

/-- **`loans_landed` across the store of a held value at a current-frame place**, the old value
    held instead (`Eval-Assign`, the destination write of a call's return): below the written slot
    the held value's landing (`held_loans_landed`), elsewhere the old root's. -/
theorem Env.LoansLanded.store_tuD {Γ : BC.LftCtx} {Ω : Env} {i : Nat} {root new v old : Value}
    {Q : PathElems} (h : Env.LoansLanded D Γ (Env.consAnon v Ω))
    (hh : Env.HeldLoansLanded D [v] Ω) (hl : Ω.lookup i = some root) (hr : Read root Q old)
    (hw : Write root Q v new) (hi : i < Ω.curFrame.bindings.length)
    (hvH : v.HoldsLiveRes → old.HoldsLiveRes)
    (hH : ∀ a, a ∈ (Env.consAnon old (Ω.update i new)).hidden ↔ a ∈ (Env.consAnon v Ω).hidden)
    (hA : ∀ p, p ∈ (Env.consAnon old (Ω.update i new)).anchors ↔
      p ∈ (Env.consAnon v Ω).anchors) :
    Env.LoansLanded D Γ (Env.consAnon old (Ω.update i new)) := by
  have hC : Env.ChainSubTuD (Env.consAnon v Ω) (Env.consAnon old (Ω.update i new)) := fun a =>
    (Env.chain_congr_perm hH hA a).symm.subset
  obtain ⟨⟨b, r₀⟩, hget, hr₀⟩ := Option.map_eq_some_iff.mp hl
  simp only at hr₀
  subst hr₀
  have hbind := Env.bindings_update Ω i new hget
  have hlt : i < Ω.bindings.length := (List.getElem?_eq_some_iff.mp hget).1
  have hcur := Env.curFrame_bindings_length_update Ω i new
  intro j x r P α₀ hb hlP hc
  cases j with
  | zero => simp at hb
  | succ j =>
      simp only [Env.bindings_consAnon, List.getElem?_cons_succ] at hb
      have hc₀ : α₀ ∈ (Env.consAnon v Ω).hidden ∨
          ((Env.consAnon v Ω).curFrame.bindings.length ≤ j + 1 ∧ α₀ ∉ Γ.frozen) := by
        rcases hc with hc | ⟨hj, hf⟩
        · exact .inl ((hH α₀).mp hc)
        · refine .inr ⟨?_, hf⟩
          simp only [Env.curFrame_consAnon, Env.bindings_consAnon, List.length_cons] at hj ⊢
          omega
      by_cases hji : j = i
      · subst hji
        rw [hbind, List.getElem?_set_self hlt] at hb
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
        have hh₀ : α₀ ∈ (Env.consAnon v Ω).hidden := hc₀.resolve_right fun ⟨hj, _⟩ => by
          simp only [Env.curFrame_consAnon, Env.bindings_consAnon, List.length_cons] at hj
          omega
        refine Value.LandedAt.destination_tuD hw hr (fun P' hP => ?_) (fun hQ => ?_) hC hvH
        · subst hP
          obtain ⟨n, hrn, hn⟩ := Value.LandSubjectAt.split_tuD hlP
          obtain ⟨w, hrw, hwn⟩ := Read.split hrn
          obtain rfl := Read.det hrw hw.readback
          exact hh 0 w P' α₀ rfl (Value.LandSubjectAt.of_read_tuD hwn hn) hh₀
        · have hl₀ : r₀.LandSubjectAt P α₀ :=
            Value.LandSubjectAt.write_tuD hlP (Write.reverse_tuD hw hr) hQ
          exact (h (j + 1) x r₀ P α₀ (by simpa using hget) hl₀ (.inl hh₀)).of_chain_kst (hC α₀)
      · rw [hbind, List.getElem?_set_ne (Ne.symm hji)] at hb
        exact (h (j + 1) x r P α₀ (by simpa using hb) hlP hc₀).of_chain_kst (hC α₀)

/-- **`loans_landed` across a write at a current-frame place, a value `u` pushed as an anonymous
    binding** (round m7: the borrow-creating rvalue steps): the written value `x` is landed at
    its subjects of a hidden lifetime given the old value's landing in the old root (`hxl`; for
    a fresh loan leaf none is hidden, for a loan wrapping the old value it is the old value's).
    The pushed binding is anonymous (no obligation); in the written binding (current frame: only
    hidden subjects are owed) a subject below the slot is `x`'s, any other is the old root's
    (`Value.LandedAt.destination_tuD`). -/
theorem Env.LoansLanded.writeAt_tuD {Γ : BC.LftCtx} {Ω : Env} {i : Nat}
    {root new x old u : Value} {Q : PathElems} (h : Env.LoansLanded D Γ Ω)
    (hl : Ω.lookup i = some root) (hr : Read root Q old) (hw : Write root Q x new)
    (hi : i < Ω.curFrame.bindings.length) (hxH : x.HoldsLiveRes → old.HoldsLiveRes)
    (hxl : ∀ X a, x.LandSubjectAt X a → a ∈ Ω.hidden →
      (∀ Y, old.LandSubjectAt Y a → root.LandedAt D Ω (Q ++ Y) a) → x.LandedAt D Ω X a)
    (hH : ∀ a, a ∈ (Env.consAnon u (Ω.update i new)).hidden ↔ a ∈ Ω.hidden)
    (hA : ∀ p, p ∈ (Env.consAnon u (Ω.update i new)).anchors ↔ p ∈ Ω.anchors) :
    Env.LoansLanded D Γ (Env.consAnon u (Ω.update i new)) := by
  have hC : Env.ChainSubTuD Ω (Env.consAnon u (Ω.update i new)) := fun a =>
    (Env.chain_congr_perm hH hA a).symm.subset
  obtain ⟨⟨b, r₀⟩, hget, hr₀⟩ := Option.map_eq_some_iff.mp hl
  simp only at hr₀
  subst hr₀
  have hbind := Env.bindings_update Ω i new hget
  have hlt : i < Ω.bindings.length := (List.getElem?_eq_some_iff.mp hget).1
  have hcur := Env.curFrame_bindings_length_update Ω i new
  intro j x' r P α₀ hb hlP hc
  cases j with
  | zero => simp at hb
  | succ j =>
      simp only [Env.bindings_consAnon, List.getElem?_cons_succ] at hb
      have hc₀ : α₀ ∈ Ω.hidden ∨ (Ω.curFrame.bindings.length ≤ j ∧ α₀ ∉ Γ.frozen) := by
        rcases hc with hc | ⟨hj, hf⟩
        · exact .inl ((hH α₀).mp hc)
        · refine .inr ⟨?_, hf⟩
          simp only [Env.curFrame_consAnon, Env.bindings_consAnon, List.length_cons] at hj
          omega
      by_cases hji : j = i
      · subst hji
        rw [hbind, List.getElem?_set_self hlt] at hb
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
        have hh₀ : α₀ ∈ Ω.hidden := hc₀.resolve_right fun ⟨hj, _⟩ => by omega
        refine Value.LandedAt.destination_tuD hw hr (fun P' hP => ?_) (fun hQ => ?_) hC hxH
        · subst hP
          obtain ⟨n, hrn, hn⟩ := Value.LandSubjectAt.split_tuD hlP
          obtain ⟨w, hrw, hwn⟩ := Read.split hrn
          obtain rfl := Read.det hrw hw.readback
          exact hxl P' α₀ (Value.LandSubjectAt.of_read_tuD hwn hn) hh₀ fun Y hY =>
            h j x' r₀ (Q ++ Y) α₀ hget (Value.LandSubjectAt.append hr hY) (.inl hh₀)
        · have hl₀ : r₀.LandSubjectAt P α₀ :=
            Value.LandSubjectAt.write_tuD hlP (Write.reverse_tuD hw hr) hQ
          exact (h j x' r₀ P α₀ hget hl₀ (.inl hh₀)).of_chain_kst (hC α₀)
      · rw [hbind, List.getElem?_set_ne (Ne.symm hji)] at hb
        exact (h j x' r P α₀ hb hlP hc₀).of_chain_kst (hC α₀)

/-- `Env.LoansLanded.writeAt_tuD` for a written value with no landing subject of a hidden
    lifetime. -/
theorem Env.LoansLanded.writeLeaf_tuD {Γ : BC.LftCtx} {Ω : Env} {i : Nat}
    {root new x old u : Value} {Q : PathElems} (h : Env.LoansLanded D Γ Ω)
    (hl : Ω.lookup i = some root) (hr : Read root Q old) (hw : Write root Q x new)
    (hi : i < Ω.curFrame.bindings.length) (hxH : x.HoldsLiveRes → old.HoldsLiveRes)
    (hxl : ∀ X a, x.LandSubjectAt X a → a ∉ Ω.hidden)
    (hH : ∀ a, a ∈ (Env.consAnon u (Ω.update i new)).hidden ↔ a ∈ Ω.hidden)
    (hA : ∀ p, p ∈ (Env.consAnon u (Ω.update i new)).anchors ↔ p ∈ Ω.anchors) :
    Env.LoansLanded D Γ (Env.consAnon u (Ω.update i new)) :=
  h.writeAt_tuD hl hr hw hi hxH (fun X a hX ha _ => absurd ha (hxl X a hX)) hH hA

/-- `Env.LoansLanded.writeLeaf_tuD` from an environment read and write at the place. -/
theorem Env.LoansLanded.writeLeafEnv_tuD {Γ : BC.LftCtx} {Ω Ω₁ : Env} {π : Path}
    {x old u : Value} (h : Env.LoansLanded D Γ Ω) (hr : EnvRead Ω π old)
    (hw : EnvWrite Ω π x Ω₁) (hi : π.pos < Ω.curFrame.bindings.length)
    (hxH : x.HoldsLiveRes → old.HoldsLiveRes)
    (hxl : ∀ X a, x.LandSubjectAt X a → a ∉ Ω.hidden)
    (hH : ∀ a, a ∈ (Env.consAnon u Ω₁).hidden ↔ a ∈ Ω.hidden)
    (hA : ∀ p, p ∈ (Env.consAnon u Ω₁).anchors ↔ p ∈ Ω.anchors) :
    Env.LoansLanded D Γ (Env.consAnon u Ω₁) := by
  obtain ⟨hl, hwr, rfl⟩ := hw
  obtain ⟨hl', hrd⟩ := hr
  obtain rfl := Option.some.inj (hl'.symm.trans hl)
  exact h.writeLeaf_tuD hl hrd hwr hi hxH hxl hH hA

/-- `Env.LoansLanded.writeAt_tuD` from an environment read and write at the place. -/
theorem Env.LoansLanded.writeAtEnv_tuD {Γ : BC.LftCtx} {Ω Ω₁ : Env} {π : Path}
    {x old u : Value} (h : Env.LoansLanded D Γ Ω) (hr : EnvRead Ω π old)
    (hw : EnvWrite Ω π x Ω₁) (hi : π.pos < Ω.curFrame.bindings.length)
    (hxH : x.HoldsLiveRes → old.HoldsLiveRes)
    (hxl : ∀ root, Ω.lookup π.pos = some root → ∀ X a, x.LandSubjectAt X a → a ∈ Ω.hidden →
      (∀ Y, old.LandSubjectAt Y a → root.LandedAt D Ω (π.projs ++ Y) a) → x.LandedAt D Ω X a)
    (hH : ∀ a, a ∈ (Env.consAnon u Ω₁).hidden ↔ a ∈ Ω.hidden)
    (hA : ∀ p, p ∈ (Env.consAnon u Ω₁).anchors ↔ p ∈ Ω.anchors) :
    Env.LoansLanded D Γ (Env.consAnon u Ω₁) := by
  obtain ⟨hl, hwr, rfl⟩ := hw
  obtain ⟨hl', hrd⟩ := hr
  obtain rfl := Option.some.inj (hl'.symm.trans hl)
  exact h.writeAt_tuD hl hrd hwr hi hxH (hxl _ hl) hH hA

/-- The landing subjects at the head of a live reservation are its two initial lifetimes. -/
theorem Value.resLoanTrue_landSubjectAt_nil_tuD {ℓ : LoanId} {α₀ β₀ : Lifetime}
    {α β : Option Lifetime} {τ_p τ_f : BC.Ty} {v : Value} {vis : Bool} {τs : List BC.Ty}
    {a : Lifetime} (h : (Value.resLoan true ℓ α₀ α τ_p v vis β₀ β τ_f τs).LandSubjectAt [] a) :
    a = α₀ ∨ a = β₀ := by
  rcases h with ((⟨_, _, _, _, _, hr⟩ | ⟨_, _, _, _, hr⟩) | ⟨_, _, _, _, _, _, _, _, _, _, hr, ha⟩) |
      (⟨_, _, _, _, _, _, _, _, _, hr⟩ | ⟨_, _, _, _, _, _, _, hr⟩) <;> cases hr <;> simp_all

/-- A shared loan is no landing subject at its head. -/
theorem Value.shrLoan_not_landSubjectAt_nil_tuD {vis : Bool} {ℓ : LoanId} {α : Option Lifetime}
    {v : Value} {a : Lifetime} : ¬ (Value.shrLoan vis ℓ α v).LandSubjectAt [] a := by
  rintro (((⟨_, _, _, _, _, hr⟩ | ⟨_, _, _, _, hr⟩) | ⟨_, _, _, _, _, _, _, _, _, _, hr, -⟩) |
      (⟨_, _, _, _, _, _, _, _, _, hr⟩ | ⟨_, _, _, _, _, _, _, hr⟩)) <;> cases hr <;> simp_all

/-- An image path step is spine-transparent and no folded / activated head. -/
theorem Value.ImagePathStep.uncons_tuD {f c : Value} {e : PathElem} (hs : f.ImagePathStep e)
    (hc : f.childAt e = some c) :
    (∀ Y, f.FoldedSpineAlong (e :: Y) ↔ c.FoldedSpineAlong Y) ∧ f.UnconsHead := by
  have hU : ∀ g : Value, (∀ T n αs τs vs ηs ζ φ, g ≠ .adt T n false αs τs vs ηs ζ φ) →
      (∀ α τ_p τ_c β τ_f c, g ≠ .activatedResLoan α τ_p τ_c β τ_f c) →
      (∀ α τ_p β τ_f c, g ≠ .activatedResBorrow α τ_p β τ_f c) → g.UnconsHead :=
    fun _ h₁ h₂ h₃ => Value.unconsHead_of h₁ h₂ h₃
  cases f <;> cases e <;> simp only [Value.ImagePathStep] at hs <;>
    simp only [Value.childAt, Option.some.injEq] at hc
  all_goals first
    | (subst hc; exact ⟨fun _ => Iff.rfl, hU _ (by intros; simp) (by intros; simp)
        (by intros; simp)⟩)
    | (rename_i b _ _ _ _ _ _ _ _ _ _; cases b <;> simp only [Value.ImagePathStep] at hs
       subst hc; exact ⟨fun _ => Iff.rfl, hU _ (by intros; simp) (by intros; simp)
        (by intros; simp)⟩)
    | skip
  · refine ⟨fun Y => ?_, hU _ (by intros; simp) (by intros; simp) (by intros; simp)⟩
    simp only [Value.FoldedSpineAlong]
    exact ⟨fun ⟨w, hw, h⟩ => by rw [hc] at hw; cases hw; exact h, fun h => ⟨_, hc, h⟩⟩
  · rename_i b _ _ _ _ _ _ _
    cases b <;> simp only [Value.ImagePathStep] at hs
    refine ⟨fun Y => ?_, hU _ (by intros; simp) (by intros; simp) (by intros; simp)⟩
    simp only [Value.FoldedSpineAlong]
    exact ⟨fun ⟨w, hw, h⟩ => by rw [hc] at hw; cases hw; exact h, fun h => ⟨_, hc, h⟩⟩

/-- **Landedness at the value of a shared-access place** (round m7): along a path realising a BC
    path (image steps and hidden shared loans), a landing at `Pi_l ++ P` in the root is one at
    `P` in the value read at `Pi_l` (the shared-access twin of `Value.LandedAt.ofMutRead`). -/
theorem Value.LandedAt.ofRealizes_tuD {root v : Value} {Pi : BC.PathElems} {Pi_l : PathElems}
    (h : root.RealizesPath Pi Pi_l) (hr : Read root Pi_l v) {Ω : Env} {P : PathElems}
    {α₀ : Lifetime} (hl : root.LandedAt D Ω (Pi_l ++ P) α₀) : v.LandedAt D Ω P α₀ := by
  induction h generalizing v with
  | hidden hv hP _ ih =>
      subst hv hP
      obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt, Option.some.injEq] at hc
      subst hc
      exact ih hrc (hl.uncons rfl (fun _ => Iff.rfl)
        (Value.unconsHead_of (fun _ _ _ _ _ _ _ _ h => by cases h)
          (fun _ _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ h => by cases h)))
  | nil _ hP =>
      subst hP
      cases Read.det hr (.base rfl rfl)
      simpa using hl
  | step _ _ hc hP _ hs ih =>
      subst hP
      obtain ⟨c', hc', hrc⟩ := Read.cons_iff.mp hr
      rw [hc] at hc'
      cases hc'
      obtain ⟨hsp, hU⟩ := hs.uncons_tuD hc
      exact ih hrc (hl.uncons hc hsp hU)

/-- The landing subjects of a fresh mutable loan leaf are its initial lifetime. -/
theorem Value.mutLoan_landSubjectAt_tuD {vis : Bool} {ℓ : LoanId} {α₀ α : Lifetime}
    {τ_f : BC.Ty} {τs : List BC.Ty} {X : PathElems} {a : Lifetime}
    (h : (Value.mutLoan vis ℓ α₀ α τ_f τs).LandSubjectAt X a) : a = α₀ := by
  rcases h with ((⟨_, _, _, _, _, hr⟩ | ⟨_, _, _, _, hr⟩) | ⟨_, _, _, _, _, _, _, _, _, _, hr, -⟩) |
      (⟨_, _, _, _, _, _, _, _, _, hr⟩ | ⟨_, _, _, _, _, _, _, hr⟩) <;> cases hr <;> simp_all

/-! ### `promise_landed` across the destination write (K11″ K-KIT, round 57) -/

/-- A hiding-chain fold of a value read at `Q` is one of the root at `Q ++ P`, its chains read in
    an environment keeping them. -/
theorem Value.InsideFoldedHidingChainAlong.under_pk {E E' : Env} {root v : Value}
    {Q P : PathElems} {a : Lifetime} (h : v.InsideFoldedHidingChainAlong E P a)
    (hr : Read root Q v) (hC : Env.ChainSubTuD E E') :
    root.InsideFoldedHidingChainAlong E' (Q ++ P) a := by
  obtain ⟨Q₀, e, S, T, n, αs, τs, υs, ηs, ζ, φ, rfl, hr₀, hη⟩ := h
  refine ⟨Q ++ Q₀, e, S, T, n, αs, τs, υs, ηs, ζ, φ, by simp, hr.append hr₀, ?_⟩
  rcases hη with hη | ⟨η, hm, hc⟩
  · exact .inl hη
  · exact .inr ⟨η, hm, hC a hc⟩

/-- The content of a mutable borrow read at `S` is read at `S ++ [.deref]`. -/
theorem Read.mutBorrow_content_pk {root w : Value} {S : PathElems} {ℓ : LoanId} {α₀ : Lifetime}
    {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty}
    (hr : Read root S (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) : Read root (S ++ [.deref]) w :=
  hr.append (Read.cons_iff.mpr ⟨w, by simp [Value.childAt], .base rfl rfl⟩)

/-- **A landed subject of a borrow's content is promise-landed** (every disjunct of
    `Value.LandedAt` is one of `Value.PromiseLanded`, the hiding chain read from the root). -/
theorem Value.PromiseLanded.of_landedAt_pk {E E' : Env} {root w : Value} {S X : PathElems}
    {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {a : Lifetime}
    (hr : Read root S (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) (h : w.LandedAt D E X a)
    (hC : Env.ChainSubTuD E E') : Value.PromiseLanded D E' root S w τ_p X a := by
  rcases h with h | h | h | h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr (.inl h)))
  · refine .inr (.inr (.inr (.inr ?_)))
    simpa using h.under_pk hr.mutBorrow_content_pk hC

/-- **`promise_landed`'s conclusion for a borrow of a value read at `Q`** holds in the root. -/
theorem Value.PromiseLanded.under_pk {E E' : Env} {root v w : Value} {Q S X : PathElems}
    {τ_p : BC.Ty} {a : Lifetime} (h : Value.PromiseLanded D E v S w τ_p X a)
    (hr : Read root Q v) (hC : Env.ChainSubTuD E E') :
    Value.PromiseLanded D E' root (Q ++ S) w τ_p X a := by
  rcases h with h | h | h | h | h
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr (.inl h)))
  · refine .inr (.inr (.inr (.inr ?_)))
    simpa using h.under_pk hr hC

/-- An exposed borrow of the root below a value read at `Q` is exposed in the value. -/
theorem Value.ExposedMB.unappend_pk {root v : Value} {Q S : PathElems} (hr : Read root Q v)
    (h : root.ExposedMB D (Q ++ S)) : v.ExposedMB D S := by
  obtain ⟨hQ, hS⟩ := (Value.FoldedSpineAlong.append_iff_tuD hr).mp h.1
  refine ⟨hS, fun ⟨Q', x, τ, S₁, S₂, A, he, hanc, hst⟩ => h.2.1 ?_, fun ⟨Q₀, R, u, he, hru, hu⟩ =>
    h.2.2 ⟨Q ++ Q₀, R, u, by simp [he], hr.append hru, hu⟩⟩
  exact ⟨Q ++ Q', x, τ, S₁, S₂, A, by simp [he], hanc.under_tuD hr hQ, hst⟩

/-- **`promise_landed`'s conclusion across a write strictly inside the borrow's content, off the
    subject** (`hZ`: the write at `Z` of the content is not above the subject `X`; round m292A: the
    subject's node is not a link, `hX`, so the walk and deep below ⊥ are kept with no parked
    obligation, `Value.StructAtD.coversHolder_below_m292A`,
    `Value.BelowBotD.writeHolder_closed_m288I`). -/
theorem Value.PromiseLanded.writeContent_pk {E E' : Env} {root root' w w' x u : Value}
    {S Z X : PathElems} {τ_p : BC.Ty} {a : Lifetime}
    (h : Value.PromiseLanded D E root S w τ_p X a) (hw : Write w Z x w') (hr : Read w Z u)
    (hZ : ¬ Z <+: X) (hX : ∃ s, Read w X s ∧ ¬ s.IsLink_m288I)
    (hroot : root.InsideFoldedHidingChainAlong E (S ++ .deref :: X) a →
      root'.InsideFoldedHidingChainAlong E' (S ++ .deref :: X) a) :
    Value.PromiseLanded D E' root' S w' τ_p X a := by
  obtain ⟨s, hrs, hs⟩ := hX
  rcases h with ⟨S₁, S₂, B, rfl, hst⟩ | hns | hbb | harl | hfc
  · exact .inl ⟨S₁, S₂, B, rfl, hst.coversHolder_below_m292A hw hZ hrs hs⟩
  · exact .inr (.inl fun hs => hns (Value.FoldedSpineAlong.write_tuD hs
      (Write.reverse_tuD hw hr) fun e Y he => hZ ⟨e :: Y, he.symm⟩))
  · by_cases hna : w.InArlArbContent X
    · exact .inr (.inr (.inr (.inl (hna.write_tuD hw hZ))))
    · exact .inr (.inr (.inl (hbb.writeHolder_closed_m288I hw hZ hna hrs hs)))
  · exact .inr (.inr (.inr (.inl (harl.write_tuD hw hZ))))
  · exact .inr (.inr (.inr (.inr (hroot hfc))))

/-- **`promise_landed` across the store of a held value at a current-frame place**, the old value
    pushed as an anonymous binding (the destination write of a call's return; the twin of
    `Env.LoansLanded.store_tuD`). In the written binding (current frame: subjects and landing
    lifetimes hidden):
    * a borrow below the slot is one of the stored value (`held_promise_landed`);
    * a borrow off the slot is the old root's, with the same content (`promise_landed`);
    * a borrow strictly above the slot has the stored value written into its content: a subject
      inside the stored value is landed there (`held_loans_landed`, `Value.LandedAt.writeAt_tuD`),
      any other is the old content's (`promise_landed`, `Value.PromiseLanded.writeContent_pk`). -/
theorem Env.PromiseLandedInv.store_pk {Γ : BC.LftCtx} {Ω : Env} {i : Nat}
    {root new v old : Value} {Q : PathElems} (h : Env.PromiseLandedInv D Γ (Env.consAnon v Ω))
    (hh : Env.HeldPromiseLanded D [v] Ω) (hhl : Env.HeldLoansLanded D [v] Ω)
    (hl : Ω.lookup i = some root) (hr : Read root Q old)
    (hw : Write root Q v new) (hi : i < Ω.curFrame.bindings.length)
    (hH : ∀ a, a ∈ (Env.consAnon old (Ω.update i new)).hidden ↔ a ∈ (Env.consAnon v Ω).hidden)
    (hA : ∀ p, p ∈ (Env.consAnon old (Ω.update i new)).anchors ↔
      p ∈ (Env.consAnon v Ω).anchors) :
    Env.PromiseLandedInv D Γ (Env.consAnon old (Ω.update i new)) := by
  have hC : Env.ChainSubTuD (Env.consAnon v Ω) (Env.consAnon old (Ω.update i new)) := fun a =>
    (Env.chain_congr_perm hH hA a).symm.subset
  obtain ⟨⟨b, r₀⟩, hget, hr₀⟩ := Option.map_eq_some_iff.mp hl
  simp only at hr₀
  subst hr₀
  have hbind := Env.bindings_update Ω i new hget
  have hlt : i < Ω.bindings.length := (List.getElem?_eq_some_iff.mp hget).1
  have hcur := Env.curFrame_bindings_length_update Ω i new
  intro j x r S ℓ α₀ α τ_p_0 τ_p w X a hb hrS hsub hexp hlX ha
  cases j with
  | zero => simp at hb
  | succ j =>
  simp only [Env.bindings_consAnon, List.getElem?_cons_succ] at hb
  by_cases hji : j ≠ i
  · rw [hbind, List.getElem?_set_ne (Ne.symm hji)] at hb
    refine (h (j + 1) x r S ℓ α₀ α τ_p_0 τ_p w X a (by simpa using hb) hrS ?_ hexp hlX
      ?_).of_chain (hC a)
    · rcases hsub with (hh₀ | ⟨c, hc, hch⟩) | ⟨hj, h'⟩
      · exact .inl (.inl ((hH _).mp hh₀))
      · exact .inl (.inr ⟨c, hc, (hH _).mp hch⟩)
      · refine .inr ⟨?_, h'⟩
        simp only [Env.curFrame_consAnon, Env.bindings_consAnon, List.length_cons] at hj ⊢
        omega
    · rcases ha with ha | ⟨hj, hf⟩
      · exact .inl ((hH _).mp ha)
      · refine .inr ⟨?_, hf⟩
        simp only [Env.curFrame_consAnon, Env.bindings_consAnon, List.length_cons] at hj ⊢
        omega
  obtain rfl : j = i := Classical.byContradiction hji
  rw [hbind, List.getElem?_set_self hlt] at hb
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
  have hnotout : ¬ (Env.consAnon old (Ω.update j new)).curFrame.bindings.length ≤ j + 1 := by
    simp only [Env.curFrame_consAnon, Env.bindings_consAnon, List.length_cons, hcur]
    omega
  have hsub' : α₀ ∈ (Env.consAnon v Ω).hidden ∨
      ∃ c, α = some c ∧ c ∈ (Env.consAnon v Ω).hidden := by
    rcases hsub with (hh₀ | ⟨c, hc, hch⟩) | ⟨hj, -⟩
    · exact .inl ((hH _).mp hh₀)
    · exact .inr ⟨c, hc, (hH _).mp hch⟩
    · exact absurd hj hnotout
  have ha' : a ∈ (Env.consAnon v Ω).hidden := by
    rcases ha with ha | ⟨hj, -⟩
    · exact (hH _).mp ha
    · exact absurd hj hnotout
  have hget' : (Env.consAnon v Ω).bindings[j + 1]? = some (.named x, r₀) := by simpa using hget
  by_cases hQS : Q <+: S
  · -- below the slot: the stored value's borrow
    obtain ⟨S', rfl⟩ := hQS
    have hrQ : Read new Q v := hw.readback
    obtain ⟨m, hm, hmS⟩ := Read.split hrS
    obtain rfl := Read.det hm hrQ
    exact (hh 0 m S' ℓ α₀ α τ_p_0 τ_p w X a rfl hmS hsub' (hexp.unappend_pk hrQ) hlX
      ha').under_pk hrQ hC
  by_cases hSQ : S <+: Q
  · -- strictly above the slot: the stored value written into the borrow's content
    obtain ⟨Z, rfl⟩ := hSQ
    obtain ⟨n₁, out, hr₁, hw₁, hw₂⟩ := Write.split hw
    obtain rfl := Read.det hw₂.readback hrS
    cases Z with
    | nil => exact absurd ⟨[], by simp⟩ hQS
    | cons e Z' =>
    obtain ⟨w₀, rfl, hwZ, rfl⟩ := Write.cons_inv_mutBorrow hw₁
    obtain ⟨n₂, hn₂, hrold⟩ := Read.split hr
    obtain rfl := Read.det hn₂ hr₁
    obtain ⟨c, hc, hrold'⟩ := Read.cons_iff.mp hrold
    simp only [Value.childAt, Option.some.injEq] at hc
    subst hc
    by_cases hZX : Z' <+: X
    · obtain ⟨X', rfl⟩ := hZX
      obtain ⟨n, hrn, hn⟩ := Value.LandSubjectAt.split_tuD hlX
      obtain ⟨m, hrm, hmn⟩ := Read.split hrn
      obtain rfl := Read.det hrm hwZ.readback
      have hland := hhl 0 m X' a rfl (Value.LandSubjectAt.of_read_tuD hmn hn) ha'
      exact Value.PromiseLanded.of_landedAt_pk hrS (hland.writeAt_tuD hwZ hC) (fun _ _ h => h)
    · have hSlt : ∀ e Y, S ≠ (S ++ .deref :: Z') ++ e :: Y := fun e Y he => by
        have := congrArg List.length he
        simp at this
      have hQS' : ¬ (S ++ .deref :: Z') <+: S := fun hp => by
        have := hp.length_le
        simp only [List.length_append, List.length_cons] at this
        omega
      have hna₀ : ¬ r₀.InArlArbContent S := fun harl => hexp.2.2 (harl.write_tuD hw hQS')
      have hexp₀ : r₀.ExposedMB D S :=
        ⟨Value.FoldedSpineAlong.write_tuD hexp.1 (Write.reverse_tuD hw hr) hSlt,
          fun hbb => hexp.2.1 (hbb.write_res_tuD hw hQS' hna₀ ⟨_, hr₁, fun h => h.elim⟩), hna₀⟩
      have hl₀ : w₀.LandSubjectAt X a :=
        Value.LandSubjectAt.write_tuD hlX (Write.reverse_tuD hwZ hrold') hZX
      have hp := h (j + 1) x r₀ S ℓ α₀ α τ_p_0 τ_p w₀ X a hget' hr₁ (.inl hsub') hexp₀ hl₀
        (.inl ha')
      refine (hp.writeContent_pk hwZ hrold' hZX hl₀.nonLink_m292A
        fun hfc => hfc.write_tuD hw ?_).of_chain (hC a)
      intro hp'
      exact hZX (List.cons_prefix_cons.mp ((List.prefix_append_right_inj S).mp hp')).2
  · -- off the slot: the old root's borrow, with the same content
    have hoff : ∀ Y, ¬ Q <+: S ++ Y := fun Y hp => by
      rcases List.prefix_or_prefix_of_prefix hp (List.prefix_append S Y) with h' | h'
      · exact hQS h'
      · exact hSQ h'
    obtain ⟨n', hrn', hn'⟩ := Write.read_not_below_tuD (Write.reverse_tuD hw hr) hrS hQS
    rcases hn' with rfl | ⟨Z, he, -, -⟩
    swap
    · exact absurd ⟨Z, he.symm⟩ hSQ
    have hna₀ : ¬ r₀.InArlArbContent S := fun harl => hexp.2.2 (harl.write_tuD hw hQS)
    have hexp₀ : r₀.ExposedMB D S :=
      ⟨Value.FoldedSpineAlong.write_tuD hexp.1 (Write.reverse_tuD hw hr)
          fun e Y he => hQS ⟨e :: Y, he.symm⟩,
        fun hbb => hexp.2.1 (hbb.write_res_tuD hw hQS hna₀ ⟨_, hrn', fun h => h.elim⟩), hna₀⟩
    have hp := h (j + 1) x r₀ S ℓ α₀ α τ_p_0 τ_p w X a hget' hrn' (.inl hsub') hexp₀ hlX
      (.inl ha')
    refine (?_ : Value.PromiseLanded D (Env.consAnon v Ω) new S w τ_p X a).of_chain (hC a)
    rcases hp with hp | hp | hp | hp | hp
    · exact .inl hp
    · exact .inr (.inl hp)
    · exact .inr (.inr (.inl hp))
    · exact .inr (.inr (.inr (.inl hp)))
    · exact .inr (.inr (.inr (.inr (hp.write_tuD hw (hoff _)))))

/-- **`promise_landed` across the write of a leaf at a current-frame place, a value `u` pushed as
    an anonymous binding** (`free`'s `⊥`, the moved-out place of a mutable borrow; round m1). The
    written value `x` reads no mutable borrow, has no hidden landing subject and holds no live
    reservation. In the written binding (current frame: subjects and landing lifetimes hidden):
    * no borrow is below the slot (`x` reads none);
    * a borrow strictly above the slot has `x` written into its content: a subject inside `x` is
      not hidden, any other is the old content's (`Value.PromiseLanded.writeContent_pk`);
    * a borrow off the slot is the old root's, with the same content. -/
theorem Env.PromiseLandedInv.writeLeaf_pk {Γ : BC.LftCtx} {Ω : Env} {i : Nat}
    {root new x old u : Value} {Q : PathElems} (h : Env.PromiseLandedInv D Γ Ω)
    (hl : Ω.lookup i = some root) (hr : Read root Q old)
    (hw : Write root Q x new) (hi : i < Ω.curFrame.bindings.length)
    (hxmb : ∀ S ℓ α₀ α τ_p_0 τ_p w, ¬ Read x S (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    (hxl : ∀ X a, x.LandSubjectAt X a → a ∉ Ω.hidden)
    (hH : ∀ a, a ∈ (Env.consAnon u (Ω.update i new)).hidden ↔ a ∈ Ω.hidden)
    (hA : ∀ p, p ∈ (Env.consAnon u (Ω.update i new)).anchors ↔ p ∈ Ω.anchors) :
    Env.PromiseLandedInv D Γ (Env.consAnon u (Ω.update i new)) := by
  have hC : Env.ChainSubTuD Ω (Env.consAnon u (Ω.update i new)) := fun a =>
    (Env.chain_congr_perm hH hA a).symm.subset
  obtain ⟨⟨b, r₀⟩, hget, hr₀⟩ := Option.map_eq_some_iff.mp hl
  simp only at hr₀
  subst hr₀
  have hbind := Env.bindings_update Ω i new hget
  have hlt : i < Ω.bindings.length := (List.getElem?_eq_some_iff.mp hget).1
  have hcur := Env.curFrame_bindings_length_update Ω i new
  intro j x' r S ℓ α₀ α τ_p_0 τ_p w X a hb hrS hsub hexp hlX ha
  cases j with
  | zero => simp at hb
  | succ j =>
  simp only [Env.bindings_consAnon, List.getElem?_cons_succ] at hb
  by_cases hji : j ≠ i
  · rw [hbind, List.getElem?_set_ne (Ne.symm hji)] at hb
    refine (h j x' r S ℓ α₀ α τ_p_0 τ_p w X a hb hrS ?_ hexp hlX ?_).of_chain (hC a)
    · rcases hsub with (hh₀ | ⟨c, hc, hch⟩) | ⟨hj, h'⟩
      · exact .inl (.inl ((hH _).mp hh₀))
      · exact .inl (.inr ⟨c, hc, (hH _).mp hch⟩)
      · refine .inr ⟨?_, h'⟩
        simp only [Env.curFrame_consAnon, Env.bindings_consAnon, List.length_cons, hcur] at hj
        omega
    · rcases ha with ha | ⟨hj, hf⟩
      · exact .inl ((hH _).mp ha)
      · refine .inr ⟨?_, hf⟩
        simp only [Env.curFrame_consAnon, Env.bindings_consAnon, List.length_cons, hcur] at hj
        omega
  obtain rfl : j = i := Classical.byContradiction hji
  rw [hbind, List.getElem?_set_self hlt] at hb
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
  have hnotout : ¬ (Env.consAnon u (Ω.update j new)).curFrame.bindings.length ≤ j + 1 := by
    simp only [Env.curFrame_consAnon, Env.bindings_consAnon, List.length_cons, hcur]
    omega
  have hsub' : α₀ ∈ Ω.hidden ∨ ∃ c, α = some c ∧ c ∈ Ω.hidden := by
    rcases hsub with (hh₀ | ⟨c, hc, hch⟩) | ⟨hj, -⟩
    · exact .inl ((hH _).mp hh₀)
    · exact .inr ⟨c, hc, (hH _).mp hch⟩
    · exact absurd hj hnotout
  have ha' : a ∈ Ω.hidden := by
    rcases ha with ha | ⟨hj, -⟩
    · exact (hH _).mp ha
    · exact absurd hj hnotout
  by_cases hQS : Q <+: S
  · -- below the slot: `x` reads no mutable borrow
    obtain ⟨S', rfl⟩ := hQS
    obtain ⟨m, hm, hmS⟩ := Read.split hrS
    obtain rfl := Read.det hm hw.readback
    exact absurd hmS (hxmb _ _ _ _ _ _ _)
  by_cases hSQ : S <+: Q
  · -- strictly above the slot: `x` written into the borrow's content
    obtain ⟨Z, rfl⟩ := hSQ
    obtain ⟨n₁, out, hr₁, hw₁, hw₂⟩ := Write.split hw
    obtain rfl := Read.det hw₂.readback hrS
    cases Z with
    | nil => exact absurd ⟨[], by simp⟩ hQS
    | cons e Z' =>
    obtain ⟨w₀, rfl, hwZ, rfl⟩ := Write.cons_inv_mutBorrow hw₁
    obtain ⟨n₂, hn₂, hrold⟩ := Read.split hr
    obtain rfl := Read.det hn₂ hr₁
    obtain ⟨c, hc, hrold'⟩ := Read.cons_iff.mp hrold
    simp only [Value.childAt, Option.some.injEq] at hc
    subst hc
    by_cases hZX : Z' <+: X
    · obtain ⟨X', rfl⟩ := hZX
      obtain ⟨n, hrn, hn⟩ := Value.LandSubjectAt.split_tuD hlX
      obtain ⟨m, hrm, hmn⟩ := Read.split hrn
      obtain rfl := Read.det hrm hwZ.readback
      exact absurd ha' (hxl X' a (Value.LandSubjectAt.of_read_tuD hmn hn))
    · have hSlt : ∀ e Y, S ≠ (S ++ .deref :: Z') ++ e :: Y := fun e Y he => by
        have := congrArg List.length he
        simp at this
      have hQS' : ¬ (S ++ .deref :: Z') <+: S := fun hp => by
        have := hp.length_le
        simp only [List.length_append, List.length_cons] at this
        omega
      have hna₀ : ¬ r₀.InArlArbContent S := fun harl => hexp.2.2 (harl.write_tuD hw hQS')
      have hexp₀ : r₀.ExposedMB D S :=
        ⟨Value.FoldedSpineAlong.write_tuD hexp.1 (Write.reverse_tuD hw hr) hSlt,
          fun hbb => hexp.2.1 (hbb.write_res_tuD hw hQS' hna₀ ⟨_, hr₁, fun h => h.elim⟩), hna₀⟩
      have hl₀ : w₀.LandSubjectAt X a :=
        Value.LandSubjectAt.write_tuD hlX (Write.reverse_tuD hwZ hrold') hZX
      have hp := h j x' r₀ S ℓ α₀ α τ_p_0 τ_p w₀ X a hget hr₁ (.inl hsub') hexp₀ hl₀
        (.inl ha')
      refine (hp.writeContent_pk hwZ hrold' hZX hl₀.nonLink_m292A
        fun hfc => hfc.write_tuD hw ?_).of_chain (hC a)
      intro hp'
      exact hZX (List.cons_prefix_cons.mp ((List.prefix_append_right_inj S).mp hp')).2
  · -- off the slot: the old root's borrow, with the same content
    have hoff : ∀ Y, ¬ Q <+: S ++ Y := fun Y hp => by
      rcases List.prefix_or_prefix_of_prefix hp (List.prefix_append S Y) with h' | h'
      · exact hQS h'
      · exact hSQ h'
    obtain ⟨n', hrn', hn'⟩ := Write.read_not_below_tuD (Write.reverse_tuD hw hr) hrS hQS
    rcases hn' with rfl | ⟨Z, he, -, -⟩
    swap
    · exact absurd ⟨Z, he.symm⟩ hSQ
    have hna₀ : ¬ r₀.InArlArbContent S := fun harl => hexp.2.2 (harl.write_tuD hw hQS)
    have hexp₀ : r₀.ExposedMB D S :=
      ⟨Value.FoldedSpineAlong.write_tuD hexp.1 (Write.reverse_tuD hw hr)
          fun e Y he => hQS ⟨e :: Y, he.symm⟩,
        fun hbb => hexp.2.1 (hbb.write_res_tuD hw hQS hna₀ ⟨_, hrn', fun h => h.elim⟩), hna₀⟩
    have hp := h j x' r₀ S ℓ α₀ α τ_p_0 τ_p w X a hget hrn' (.inl hsub') hexp₀ hlX (.inl ha')
    refine (?_ : Value.PromiseLanded D Ω new S w τ_p X a).of_chain (hC a)
    rcases hp with hp | hp | hp | hp | hp
    · exact .inl hp
    · exact .inr (.inl hp)
    · exact .inr (.inr (.inl hp))
    · exact .inr (.inr (.inr (.inl hp)))
    · exact .inr (.inr (.inr (.inr (hp.write_tuD hw (hoff _)))))

/-- `Env.PromiseLandedInv.writeLeaf_pk` from an environment read and write at the place. -/
theorem Env.PromiseLandedInv.writeLeafEnv_pk {Γ : BC.LftCtx} {Ω Ω₁ : Env} {π : Path}
    {x old u : Value} (h : Env.PromiseLandedInv D Γ Ω) (hr : EnvRead Ω π old)
    (hw : EnvWrite Ω π x Ω₁) (hi : π.pos < Ω.curFrame.bindings.length)
    (hxmb : ∀ S ℓ α₀ α τ_p_0 τ_p w, ¬ Read x S (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    (hxl : ∀ X a, x.LandSubjectAt X a → a ∉ Ω.hidden)
    (hH : ∀ a, a ∈ (Env.consAnon u Ω₁).hidden ↔ a ∈ Ω.hidden)
    (hA : ∀ p, p ∈ (Env.consAnon u Ω₁).anchors ↔ p ∈ Ω.anchors) :
    Env.PromiseLandedInv D Γ (Env.consAnon u Ω₁) := by
  obtain ⟨hl, hwr, rfl⟩ := hw
  obtain ⟨hl', hrd⟩ := hr
  obtain rfl := Option.some.inj (hl'.symm.trans hl)
  exact h.writeLeaf_pk hl hrd hwr hi hxmb hxl hH hA

end BorrowCheck.LLBCA

end
