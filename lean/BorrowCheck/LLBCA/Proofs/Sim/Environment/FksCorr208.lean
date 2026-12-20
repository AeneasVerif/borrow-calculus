module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Framing.KitE2Call
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.PinnedTransport

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

/-! # `fks_view_hid` (F‴ₕ) along a relocation of its subjects (round m208A)

Proof-only. `reports/bc3-wA-m208.md` task 2 (the write / push sites still reading the kit row
`Env.SimKitOpen.fksVA`). F‴ₕ (`Env.FksViewHidUnprot_m112D`) constrains every mutable borrow with
a view lifetime that is not at a visible position, whose initial lifetime is hidden and
unprotected and which is not inside a fold hiding its chain — held values and the current frame
included. A step that moves subtrees between visible positions (the place writes and pushes of
the operand, rvalue, assignment and call-return producers) keeps every such subject with its
content: a target subject is at a visible position (then `hidden_pinned` of the target protects
it), or is a source borrow with the same content and the same chain exemption; if that source
position is visible, `hidden_pinned` of the source protects it, else it is a source subject.

* `Env.FksCorr_m208A`: the correspondence, `Env.FksCorr_m208A.trans`;
* `Env.FksViewHidUnprot_m112D.of_corr_m208A`: the transfer;
* the building blocks, twins of the E2 ones (`Call/Framing/KitE2Call.lean`,
  `Environment/SimKitRelocate.lean`): `Env.fksCorr_writeHead_m208A` (a write at a visible path of
  a named current-frame binding with a value pushed), `Env.fksCorr_envWriteHead_m208A`,
  `Env.fksCorr_wrapHead_m208A` (wrapping the held head). -/

/-- **The correspondence of the subjects of F‴ₕ** from a target `E'` to a source `E`: a mutable
    borrow with a view lifetime of `E'`, not at a visible position, with a hidden initial lifetime,
    not inside a fold hiding its chain, is a borrow of `E` with the same content, not inside a fold
    hiding its chain there. -/
def Env.FksCorr_m208A (E' E : Env) : Prop :=
  ∀ (π' : Path) (ℓ : LoanId) (α₀ a : Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
    EnvRead E' π' (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) → ¬ E'.VisiblePath π' →
    a ≠ α₀ → (α₀ ∈ E'.hidden ∨ a ∈ E'.hidden) →
    ∃ π, EnvRead E π (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) ∧
      ∀ x, E.InsideFoldedHidingChain π x → E'.InsideFoldedHidingChain π' x

/-- **F‴ₕ along a correspondence of its subjects**, keeping the hidden lifetimes and the anchor
    pairs (up to permutation). A corresponding source borrow at a visible position is protected
    (`Env.HiddenPinned.prot_of_visible`), hence no subject of the target either. -/
theorem Env.FksViewHidUnprot_m112D.of_corr_m208A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {E E' : Env} (h : Env.FksViewHidUnprot_m112D D Δ Γ E) (hpin : E.HiddenPinned Γ)
    (hhw : Env.HiddenWf Γ E)
    (hH : ∀ a, a ∈ E'.hidden ↔ a ∈ E.hidden) (hA : ∀ p, p ∈ E'.anchors ↔ p ∈ E.anchors)
    (hc : Env.FksCorr_m208A E' E)
    (hU : E'.upConstraints = E.upConstraints := by rfl) : Env.FksViewHidUnprot_m112D D Δ Γ E' := by
  have hK : Env.hctx Γ E' = Env.hctx Γ E := Env.hctx_congr hH hA hU
  have hP : Env.prot Γ E' = Env.prot Γ E := Env.prot_congr_perm rfl hA
  intro π' ℓ α₀ a τ_p_0 τ_p w hr hnv hne hnp
  rw [hK]
  have hhor : α₀ ∈ E'.hidden ∨ a ∈ E'.hidden :=
    hnp.imp (fun h' => List.mem_toFinset.mp h'.1) (fun h' => List.mem_toFinset.mp h'.1)
  obtain ⟨π, hr₀, hifh⟩ := hc π' ℓ α₀ a τ_p_0 τ_p w hr hnv hne hhor
  have hnpE : (α₀ ∈ E.hidden.toFinset ∧ α₀ ∉ Env.prot Γ E ∧ ¬ E.InsideFoldedHidingChain π α₀) ∨
      (a ∈ E.hidden.toFinset ∧ a ∉ Env.prot Γ E ∧ ¬ E.InsideFoldedHidingChain π a) :=
    hnp.imp
      (fun ⟨hh, hnp', hex⟩ => ⟨List.mem_toFinset.mpr ((hH α₀).mp (List.mem_toFinset.mp hh)),
        hP ▸ hnp', fun hi => hex (hifh α₀ hi)⟩)
      (fun ⟨hh, hnp', hex⟩ => ⟨List.mem_toFinset.mpr ((hH a).mp (List.mem_toFinset.mp hh)),
        hP ▸ hnp', fun hi => hex (hifh a hi)⟩)
  by_cases hv : E.VisiblePath π
  · rcases hnpE with ⟨hhE, hα, -⟩ | ⟨hah, -, -⟩
    · exact absurd (hpin.prot_of_visible hr₀ hv (List.mem_toFinset.mp hhE)) hα
    · obtain ⟨x, v, hb, hva⟩ := hv
      obtain ⟨b', v', hb', hrv⟩ := EnvRead.iff_bindings.mp hr₀
      rw [hb] at hb'
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj hb')
      have hsub := Read.toBC_lifetimes_subset hrv hva
      have hmb : a ∈ (Value.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w).toBC.lifetimes := by
        simp [Value.toBC, BC.Ty.lifetimes]
      have hin : a ∈ E.hidden.toFinset ∩ v.toBC.lifetimes :=
        Finset.mem_inter.mpr ⟨hah, hsub hmb⟩
      rw [hhw.2.2.1 x v (List.mem_of_getElem? hb)] at hin
      exact absurd hin (Finset.notMem_empty a)
  · exact h π ℓ α₀ a τ_p_0 τ_p w hr₀ hv hne hnpE

/-- **A correspondence reflecting visibility**: as `Env.FksCorr_m208A`, and the source position is
    visible only if the target one is (a step that moves no subtree between bindings). -/
def Env.FksCorrV_m208A (E' E : Env) : Prop :=
  ∀ (π' : Path) (ℓ : LoanId) (α₀ a : Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
    EnvRead E' π' (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) → ¬ E'.VisiblePath π' →
    a ≠ α₀ → (α₀ ∈ E'.hidden ∨ a ∈ E'.hidden) →
    ∃ π, EnvRead E π (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) ∧
      (∀ x, E.InsideFoldedHidingChain π x → E'.InsideFoldedHidingChain π' x) ∧ ¬ E.VisiblePath π

/-- A correspondence reflecting visibility is a correspondence. -/
theorem Env.FksCorrV_m208A.toCorr {E' E : Env} (h : Env.FksCorrV_m208A E' E) :
    Env.FksCorr_m208A E' E := fun π' ℓ α₀ a τ_p_0 τ_p w hr hnv hne hh =>
  (h π' ℓ α₀ a τ_p_0 τ_p w hr hnv hne hh).imp fun _ h => ⟨h.1, h.2.1⟩

/-- Correspondences compose, the first one reflecting visibility. -/
theorem Env.FksCorr_m208A.trans {E' E₁ E : Env} (h₂ : Env.FksCorrV_m208A E' E₁)
    (h₁ : Env.FksCorr_m208A E₁ E) (hH : ∀ a, a ∈ E'.hidden → a ∈ E₁.hidden) :
    Env.FksCorr_m208A E' E := by
  intro π' ℓ α₀ a τ_p_0 τ_p w hr hnv hne hh
  obtain ⟨π₁, hr₁, hifh₁, hv₁⟩ := h₂ π' ℓ α₀ a τ_p_0 τ_p w hr hnv hne hh
  obtain ⟨π, hr₀, hifh₀⟩ := h₁ π₁ ℓ α₀ a τ_p_0 τ_p w hr₁ hv₁ hne (hh.imp (hH α₀) (hH a))
  exact ⟨π, hr₀, fun x hx => hifh₁ x (hifh₀ x hx)⟩

/-- **The subjects of a write at a visible path `P` of a named current-frame binding `i` of `Ω`,
    with a value `h'` pushed** (F‴ₕ twin of `Env.e2Corr_writeHead_cE2`): every target subject is a
    borrow of the source `E` (whose bindings are those of `Ω` shifted by `o`, plus the sources of
    `h'` and of the written value `nt`) with the same content and exemption. A borrow strictly
    above the written node is at a visible position; a borrow of `nt` with no source is excluded
    by `hnt` (its initial lifetime is not hidden). -/
theorem Env.fksCorr_writeHead_m208A {Ω E : Env} {o i : Nat} {x : String}
    {root root' nt h' : Value} {P : PathElems}
    (hΩb : ∀ j, E.bindings[j + o]? = Ω.bindings[j]?)
    (hi : Ω.bindings[i]? = some (.named x, root))
    (hw : Write root P nt root') (hv : root.VisibleAlong P)
    (hch : ∀ α₀, Env.chain (Env.consAnon h' (Ω.update i root')) α₀ = Env.chain E α₀)
    (hhead : (∃ (p : Nat) (bh : Binder) (rh : Value) (A : PathElems),
        E.bindings[p]? = some (bh, rh) ∧ Read rh A h' ∧ rh.VisibleAlong A) ∨
      ∀ S ℓ α₀ a τ_p_0 τ_p w, Read h' S (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) →
        α₀ ∉ (Env.consAnon h' (Ω.update i root')).hidden ∧
          a ∉ (Env.consAnon h' (Ω.update i root')).hidden)
    (hnt : (∃ (p : Nat) (bn : Binder) (rn : Value) (A : PathElems),
        E.bindings[p]? = some (bn, rn) ∧ Read rn A nt ∧ rn.VisibleAlong A) ∨
      ∀ S ℓ α₀ a τ_p_0 τ_p w, Read nt S (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) →
        α₀ ∉ (Env.consAnon h' (Ω.update i root')).hidden ∧
          a ∉ (Env.consAnon h' (Ω.update i root')).hidden) :
    Env.FksCorr_m208A (Env.consAnon h' (Ω.update i root')) E := by
  set E' := Env.consAnon h' (Ω.update i root') with hE'
  have fin : ∀ (π' π : Path) (ℓ : LoanId) (α₀ a : Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
      ((∀ x, EnvRead E' π' x ↔ EnvRead E π x) ∧
        (∀ x, E'.InsideFoldedHidingChain π' x ↔ E.InsideFoldedHidingChain π x) ∧
        (E'.EntersPinnedContent π' ↔ E.EntersPinnedContent π)) →
      EnvRead E' π' (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) →
      ∃ π, EnvRead E π (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) ∧
        ∀ x, E.InsideFoldedHidingChain π x → E'.InsideFoldedHidingChain π' x :=
    fun π' π ℓ α₀ a τ_p_0 τ_p w hc hr =>
      ⟨π, (hc.1 _).mp hr, fun x h => (hc.2.1 x).mpr h⟩
  intro π' ℓ α₀ a τ_p_0 τ_p w hr hnv _ hh
  obtain ⟨k, Q⟩ := π'
  obtain ⟨b₁, v₁, hb₁, hrd⟩ := EnvRead.iff_bindings.mp hr
  simp only at hb₁ hrd
  cases k with
  | zero =>
      rw [hE', Env.bindings_consAnon, List.getElem?_cons_zero] at hb₁
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb₁)
      rcases hhead with ⟨p, bh, rh, A, hp, hrA, hvA⟩ | hleaf
      · exact fin _ ⟨p, A ++ Q⟩ ℓ α₀ a τ_p_0 τ_p w
          (Env.corr_cE2 (A := A) (A' := []) (S := Q) hp (by rfl) rfl rfl hrA (.base rfl rfl) hvA
            (Value.visibleAlong_nil _) hch) hr
      · obtain ⟨h1, h2⟩ := hleaf Q ℓ α₀ a τ_p_0 τ_p w hrd
        exact (hh.elim h1 h2).elim
  | succ j =>
      rw [hE', Env.consAnon_update_getElem?_cE2 hi] at hb₁
      by_cases hj : j = i
      · subst hj
        rw [if_pos rfl] at hb₁
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb₁)
        have hbE : E.bindings[j + o]? = some (.named x, root) := (hΩb j).trans hi
        have hbE' : E'.bindings[j + 1]? = some (.named x, root') := by
          rw [hE', Env.consAnon_update_getElem?_cE2 hi, if_pos rfl]
        rcases Write.corr_cE2 hw hv hrd with ⟨-, hrd₀, hifh, -⟩ | ⟨S, rfl, hn, hv', hrP⟩ |
            ⟨S, hPS, -, -⟩
        · refine ⟨⟨j + o, Q⟩, EnvRead.iff_bindings.mpr ⟨_, root, hbE, hrd₀⟩, fun y h => ?_⟩
          rw [Env.insideFoldedHidingChain_iff_value] at h ⊢
          obtain ⟨b₂, v₂, hb₂, hin⟩ := h
          simp only at hb₂
          rw [hbE] at hb₂
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb₂)
          exact ⟨_, root', hbE', by rw [hch y]; exact (hifh y _).mpr hin⟩
        · rcases hnt with ⟨p, bn, rn, A, hp, hrA, hvA⟩ | hleaf
          · exact fin _ ⟨p, A ++ S⟩ ℓ α₀ a τ_p_0 τ_p w
              (Env.corr_cE2 (A := A) (A' := P) (S := S) hp hbE' rfl rfl hrA hrP hvA hv' hch) hr
          · obtain ⟨h1, h2⟩ := hleaf S ℓ α₀ a τ_p_0 τ_p w hn
            exact (hh.elim h1 h2).elim
        · have hv' : root'.VisibleAlong P :=
            (Write.visibleAlong_iff hw P fun e S h => by simpa using congrArg List.length h).mpr hv
          rw [hPS] at hv'
          exact absurd ⟨x, root', hbE', hv'.of_append⟩ hnv
      · rw [if_neg hj] at hb₁
        have hbE : E.bindings[j + o]? = some (b₁, v₁) := (hΩb j).trans hb₁
        have hbE' : E'.bindings[j + 1]? = some (b₁, v₁) := by
          rw [hE', Env.consAnon_update_getElem?_cE2 hi, if_neg hj]
          exact hb₁
        exact fin _ ⟨j + o, Q⟩ ℓ α₀ a τ_p_0 τ_p w
          (Env.corr_same_cE2 (π := ⟨j + o, Q⟩) (π' := ⟨j + 1, Q⟩) hbE hbE' rfl hch) hr

/-- `Env.fksCorr_writeHead_m208A` for an environment write at a visible path. -/
theorem Env.fksCorr_envWriteHead_m208A {Ω E Ω₁ : Env} {o : Nat} {π : Path} {nt h' : Value}
    (hΩb : ∀ j, E.bindings[j + o]? = Ω.bindings[j]?)
    (hw : EnvWrite Ω π nt Ω₁) (hvis : Ω.VisiblePath π)
    (hch : ∀ α₀, Env.chain (Env.consAnon h' Ω₁) α₀ = Env.chain E α₀)
    (hhead : (∃ (p : Nat) (bh : Binder) (rh : Value) (A : PathElems),
        E.bindings[p]? = some (bh, rh) ∧ Read rh A h' ∧ rh.VisibleAlong A) ∨
      ∀ S ℓ α₀ a τ_p_0 τ_p w, Read h' S (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) →
        α₀ ∉ (Env.consAnon h' Ω₁).hidden ∧ a ∉ (Env.consAnon h' Ω₁).hidden)
    (hnt : (∃ (p : Nat) (bn : Binder) (rn : Value) (A : PathElems),
        E.bindings[p]? = some (bn, rn) ∧ Read rn A nt ∧ rn.VisibleAlong A) ∨
      ∀ S ℓ α₀ a τ_p_0 τ_p w, Read nt S (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) →
        α₀ ∉ (Env.consAnon h' Ω₁).hidden ∧ a ∉ (Env.consAnon h' Ω₁).hidden) :
    Env.FksCorr_m208A (Env.consAnon h' Ω₁) E := by
  obtain ⟨x, root, hb, hv⟩ := hvis
  cases hw with
  | @base root₀ root' hlook hwrite hΩ =>
      subst hΩ
      have hroot : root₀ = root := by
        have h₁ : Ω.lookup π.pos = some root := by simp [Env.lookup, hb]
        exact Option.some.inj (hlook.symm.trans h₁)
      subst hroot
      exact Env.fksCorr_writeHead_m208A hΩb hb hwrite hv hch hhead hnt

/-- **Wrapping the held head** `v ↦ u` (`u`'s only child is `v`, visible; F‴ₕ twin of
    `Env.e2Corr_wrapHead_w2`): the subjects of `Env.consAnon u X` are those of `Env.consAnon v X`,
    `u` itself being no subject (`huMB`: a mutable borrow with a view, as created by
    Rv-MutableBorrow, has a live, not hidden, initial lifetime). -/
theorem Env.fksCorr_wrapHead_m208A {X : Env} {u v : Value} {e₀ : PathElem}
    (hwr : Value.WrapOf u v e₀)
    (huMB : ∀ ℓ α₀ a τ_p_0 τ_p w, u = .mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w →
      a ≠ α₀ → α₀ ∉ (Env.consAnon u X).hidden ∧ a ∉ (Env.consAnon u X).hidden)
    (hch : ∀ α₀, Env.chain (Env.consAnon u X) α₀ = Env.chain (Env.consAnon v X) α₀) :
    Env.FksCorrV_m208A (Env.consAnon u X) (Env.consAnon v X) := by
  rintro ⟨k, Q⟩ ℓ α₀ a τ_p_0 τ_p w hr hnv hne hh
  obtain ⟨b₁, v₁, hb₁, hrd⟩ := EnvRead.iff_bindings.mp hr
  simp only at hb₁ hrd
  cases k with
  | zero =>
      rw [Env.bindings_consAnon, List.getElem?_cons_zero] at hb₁
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb₁)
      rcases hwr.read_cases hrd with ⟨-, he⟩ | ⟨S, rfl, -⟩
      · obtain ⟨h1, h2⟩ := huMB ℓ α₀ a τ_p_0 τ_p w he.symm hne
        exact (hh.elim h1 h2).elim
      · obtain ⟨hc₁, hc₂, -⟩ := Env.corr_cE2 (Ω := Env.consAnon v X) (Ω' := Env.consAnon u X)
          (π := ⟨0, S⟩) (π' := ⟨0, e₀ :: S⟩) (b := .anon) (b' := .anon) (A := []) (A' := [e₀])
          (S := S) (by simp) (by simp) rfl rfl (.base rfl rfl) hwr.read_child
          (Value.visibleAlong_nil _) hwr.visible hch
        refine ⟨⟨0, S⟩, (hc₁ _).mp hr, fun x h => (hc₂ x).mpr h, ?_⟩
        rintro ⟨x, r, hbx, -⟩
        simp at hbx
  | succ j =>
      have hb : (Env.consAnon v X).bindings[j + 1]? = some (b₁, v₁) := by simpa using hb₁
      obtain ⟨hc₁, hc₂, -⟩ := Env.corr_same_cE2 (π := ⟨j + 1, Q⟩) (π' := ⟨j + 1, Q⟩) hb hb₁ rfl
        hch
      refine ⟨⟨j + 1, Q⟩, (hc₁ _).mp hr, fun x h => (hc₂ x).mpr h, ?_⟩
      rintro ⟨x, r, hbx, hvx⟩
      exact hnv ⟨x, r, by simpa using hbx, hvx⟩

/-- **The subjects of a write at a visible path `P` of a named binding `i`, without push** (F‴ₕ
    twin of `Env.e2Corr_wrapPlace_w2` and `Env.e2Corr_writeLeaf_w2`): the new node `nt` wraps the
    old value `v` in place (`Value.WrapOf nt v e₀`, `nt` itself no borrow with a view), or holds no
    subject. Every target subject is a source borrow: off the written subtree the same one, below
    the wrapper the one one step up; a borrow strictly above the written node is at a visible
    position. -/
theorem Env.fksCorr_writePlace_m208A {Ω : Env} {i : Nat} {x : String} {root root' nt : Value}
    {P : PathElems} (hi : Ω.bindings[i]? = some (.named x, root)) (hw : Write root P nt root')
    (hv : root.VisibleAlong P)
    (hnt : (∃ (v : Value) (e₀ : PathElem), Value.WrapOf nt v e₀ ∧ Read root P v ∧
        ∀ ℓ α₀ a τ_p_0 τ_p w, nt ≠ .mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) ∨
      ∀ S ℓ α₀ a τ_p_0 τ_p w, Read nt S (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) →
        α₀ ∉ (Ω.update i root').hidden ∧ a ∉ (Ω.update i root').hidden)
    (hch : ∀ α₀, Env.chain (Ω.update i root') α₀ = Env.chain Ω α₀) :
    Env.FksCorr_m208A (Ω.update i root') Ω := by
  intro π' ℓ α₀ a τ_p_0 τ_p w hr hnv _ hh
  obtain ⟨k, Q⟩ := π'
  obtain ⟨b₁, v₁, hb₁, hrd⟩ := EnvRead.iff_bindings.mp hr
  simp only at hb₁ hrd
  have hbs : ∀ j, (Ω.update i root').bindings[j]? =
      if j = i then some (.named x, root') else Ω.bindings[j]? := fun j => by
    rw [Env.bindings_update Ω i root' hi, List.getElem?_set]
    by_cases hj : j = i
    · subst hj
      simp [(List.getElem?_eq_some_iff.mp hi).1]
    · simp [Ne.symm hj, hj]
  rw [hbs] at hb₁
  by_cases hj : k = i
  · subst hj
    rw [if_pos rfl] at hb₁
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb₁)
    have hbE' : (Ω.update k root').bindings[k]? = some (.named x, root') := by
      rw [hbs, if_pos rfl]
    rcases Write.corr_cE2 hw hv hrd with ⟨-, hrd₀, hifh, -⟩ | ⟨S, rfl, hn, hv', hrP⟩ |
        ⟨S, hPS, -, -⟩
    · refine ⟨⟨k, Q⟩, EnvRead.iff_bindings.mpr ⟨_, root, hi, hrd₀⟩, fun y h => ?_⟩
      rw [Env.insideFoldedHidingChain_iff_value] at h ⊢
      obtain ⟨b₂, v₂, hb₂, hin⟩ := h
      simp only at hb₂
      rw [hi] at hb₂
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb₂)
      exact ⟨_, root', hbE', by rw [hch y]; exact (hifh y _).mpr hin⟩
    · rcases hnt with ⟨v, e₀, hwr, hrv, hntMB⟩ | hleaf
      · rcases hwr.read_cases hn with ⟨-, he⟩ | ⟨S', rfl, -⟩
        · exact absurd he.symm (hntMB ℓ α₀ a τ_p_0 τ_p w)
        · have hrP' : Read root' (P ++ [e₀]) v := hrP.append hwr.read_child
          have hvP' : root'.VisibleAlong (P ++ [e₀]) := hv'.append hrP hwr.visible
          obtain ⟨hc₁, hc₂, -⟩ := Env.corr_cE2 (π := ⟨k, P ++ S'⟩) (π' := ⟨k, P ++ e₀ :: S'⟩)
            (A := P) (A' := P ++ [e₀]) (S := S') hi hbE' rfl (by simp) hrv hrP' hv hvP' hch
          exact ⟨⟨k, P ++ S'⟩, (hc₁ _).mp hr, fun y h => (hc₂ y).mpr h⟩
      · obtain ⟨h1, h2⟩ := hleaf S ℓ α₀ a τ_p_0 τ_p w hn
        exact (hh.elim h1 h2).elim
    · have hv' : root'.VisibleAlong P :=
        (Write.visibleAlong_iff hw P fun e S h => by simpa using congrArg List.length h).mpr hv
      rw [hPS] at hv'
      exact absurd ⟨x, root', hbE', hv'.of_append⟩ hnv
  · rw [if_neg hj] at hb₁
    have hbE' : (Ω.update i root').bindings[k]? = some (b₁, v₁) := by
      rw [hbs, if_neg hj]; exact hb₁
    obtain ⟨hc₁, hc₂, -⟩ := Env.corr_same_cE2 (π := ⟨k, Q⟩) (π' := ⟨k, Q⟩) hb₁ hbE' rfl hch
    exact ⟨⟨k, Q⟩, (hc₁ _).mp hr, fun y h => (hc₂ y).mpr h⟩

/-- `Env.fksCorr_writePlace_m208A` for an environment write at a visible path. -/
theorem Env.fksCorr_envWritePlace_m208A {Ω Ω₁ : Env} {π : Path} {nt : Value}
    (hw : EnvWrite Ω π nt Ω₁) (hvis : Ω.VisiblePath π)
    (hnt : (∃ (v : Value) (e₀ : PathElem), Value.WrapOf nt v e₀ ∧ EnvRead Ω π v ∧
        ∀ ℓ α₀ a τ_p_0 τ_p w, nt ≠ .mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) ∨
      ∀ S ℓ α₀ a τ_p_0 τ_p w, Read nt S (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) →
        α₀ ∉ Ω₁.hidden ∧ a ∉ Ω₁.hidden)
    (hch : ∀ α₀, Env.chain Ω₁ α₀ = Env.chain Ω α₀) :
    Env.FksCorr_m208A Ω₁ Ω := by
  obtain ⟨x, root, hb, hv⟩ := hvis
  have hl : Ω.lookup π.pos = some root := by simp [Env.lookup, hb]
  cases hw with
  | @base root₀ root' hlook hwrite hΩ =>
      subst hΩ
      have hroot : root₀ = root := Option.some.inj (hlook.symm.trans hl)
      subst hroot
      refine Env.fksCorr_writePlace_m208A hb hwrite hv ?_ hch
      rcases hnt with ⟨v, e₀, hwr, hrv, hntMB⟩ | hleaf
      · refine .inl ⟨v, e₀, hwr, ?_, hntMB⟩
        cases hrv with
        | base hl' hr' =>
            rw [hl] at hl'
            cases hl'
            exact hr'
      · exact .inr hleaf

/-- **Pushing a held value with no subject** (F‴ₕ twin of the push half of
    `Env.e2Corr_wrapPlaceHead_w2`): the other positions shift by one, with the same binding and
    projections, hence the same visibility. -/
theorem Env.fksCorrV_push_m208A {X : Env} {h' : Value}
    (hleaf : ∀ S ℓ α₀ a τ_p_0 τ_p w, Read h' S (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) →
      α₀ ∉ (Env.consAnon h' X).hidden ∧ a ∉ (Env.consAnon h' X).hidden)
    (hch : ∀ α₀, Env.chain (Env.consAnon h' X) α₀ = Env.chain X α₀) :
    Env.FksCorrV_m208A (Env.consAnon h' X) X := by
  rintro ⟨k, Q⟩ ℓ α₀ a τ_p_0 τ_p w hr hnv _ hh
  obtain ⟨b₁, v₁, hb₁, hrd⟩ := EnvRead.iff_bindings.mp hr
  simp only at hb₁ hrd
  cases k with
  | zero =>
      rw [Env.bindings_consAnon, List.getElem?_cons_zero] at hb₁
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb₁)
      obtain ⟨h1, h2⟩ := hleaf Q ℓ α₀ a τ_p_0 τ_p w hrd
      exact (hh.elim h1 h2).elim
  | succ j =>
      have hb : X.bindings[j]? = some (b₁, v₁) := by simpa using hb₁
      obtain ⟨hc₁, hc₂, -⟩ := Env.corr_same_cE2 (π := ⟨j, Q⟩) (π' := ⟨j + 1, Q⟩) hb hb₁ rfl hch
      refine ⟨⟨j, Q⟩, (hc₁ _).mp hr, fun y h => (hc₂ y).mpr h, ?_⟩
      rintro ⟨y, r, hby, hvy⟩
      exact hnv ⟨y, r, by simpa using hby, hvy⟩

/-- **The subjects of a stack collapse** (Op-Tuple, Op-Cons; F‴ₕ twin of `Env.e2Corr_stack_w2`):
    `Env.consAnon w X`, whose node `w` is no mutable borrow and whose children are visible and
    among `vals`, has the subjects of `Env.consAnonList vals.reverse X`. -/
theorem Env.fksCorr_stack_m208A {X : Env} {vals : List Value} {w : Value}
    (hw : ∀ e c, w.childAt e = some c → c ∈ vals ∧ w.VisibleAlong [e])
    (hwMB : ∀ ℓ α₀ α τ_p_0 τ_p u, w ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p u)
    (hch : ∀ α₀, Env.chain (Env.consAnon w X) α₀ =
      Env.chain (Env.consAnonList vals.reverse X) α₀) :
    Env.FksCorr_m208A (Env.consAnon w X) (Env.consAnonList vals.reverse X) := by
  rintro ⟨k, Q⟩ ℓ α₀ a τ_p_0 τ_p u hr - - -
  obtain ⟨b₁, v₁, hb₁, hrd⟩ := EnvRead.iff_bindings.mp hr
  simp only at hb₁ hrd
  cases k with
  | zero =>
      rw [Env.bindings_consAnon, List.getElem?_cons_zero] at hb₁
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb₁)
      cases Q with
      | nil => exact absurd (Read.det hrd (.base rfl rfl)).symm (hwMB ℓ α₀ (some a) τ_p_0 τ_p u)
      | cons e S =>
          obtain ⟨c, hc, -⟩ := Read.cons_iff.mp hrd
          obtain ⟨hmem, hvis⟩ := hw e c hc
          obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp (List.mem_reverse.mpr hmem)
          have hjlt : j < vals.reverse.length := (List.getElem?_eq_some_iff.mp hj).1
          have hbS : (Env.consAnonList vals.reverse X).bindings[j]? = some (.anon, c) := by
            rw [Env.bindings_consAnonList, List.getElem?_append_left (by simpa using hjlt),
              List.getElem?_map, hj]
            rfl
          obtain ⟨hc₁, hc₂, -⟩ := Env.corr_cE2 (Ω := Env.consAnonList vals.reverse X)
            (Ω' := Env.consAnon w X) (π := ⟨j, S⟩) (π' := ⟨0, e :: S⟩) (b' := .anon) (A := [])
            (A' := [e]) (S := S) hbS (by simp) rfl rfl (.base rfl rfl)
            (Read.cons_iff.mpr ⟨c, hc, .base rfl rfl⟩) (Value.visibleAlong_nil _) hvis hch
          exact ⟨⟨j, S⟩, (hc₁ _).mp hr, fun y h => (hc₂ y).mpr h⟩
  | succ j =>
      have hb : (Env.consAnonList vals.reverse X).bindings[j + vals.length]? = some (b₁, v₁) := by
        rw [Env.bindings_consAnonList, List.getElem?_append_right (by simp)]
        simpa using hb₁
      obtain ⟨hc₁, hc₂, -⟩ := Env.corr_same_cE2 (π := ⟨j + vals.length, Q⟩) (π' := ⟨j + 1, Q⟩)
        hb hb₁ rfl hch
      exact ⟨⟨j + vals.length, Q⟩, (hc₁ _).mp hr, fun y h => (hc₂ y).mpr h⟩

/-- **F‴ₕ across a stack collapse** (Op-Tuple, Op-Cons): the top held values `vals` (the source's
    held list `held₀` being `vals.reverse ++ held`, `hsrc`) become the children of the held value
    `w`, keeping the hidden lifetimes and the anchor pairs. -/
theorem Env.FksViewHidUnprot_m112D.stack_m208A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {held₀ held vals : List Value} {cur : Env} {w : Value}
    (h : Env.FksViewHidUnprot_m112D D Δ Γ (Env.consAnonList held₀ cur))
    (hpin : (Env.consAnonList held₀ cur).HiddenPinned Γ)
    (hhw : Env.HiddenWf Γ (Env.consAnonList held₀ cur))
    (hsrc : Env.consAnonList held₀ cur = Env.consAnonList vals.reverse (Env.consAnonList held cur))
    (hw : ∀ e c, w.childAt e = some c → c ∈ vals ∧ w.VisibleAlong [e])
    (hwMB : ∀ ℓ α₀ α τ_p_0 τ_p u, w ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p u)
    (hH : ∀ a, a ∈ (Env.consAnonList (w :: held) cur).hidden ↔
      a ∈ (Env.consAnonList held₀ cur).hidden)
    (hA : ∀ p, p ∈ (Env.consAnonList (w :: held) cur).anchors ↔
      p ∈ (Env.consAnonList held₀ cur).anchors) :
    Env.FksViewHidUnprot_m112D D Δ Γ (Env.consAnonList (w :: held) cur) := by
  refine h.of_corr_m208A hpin hhw hH hA ?_ (by simp)
  rw [hsrc] at hH hA ⊢
  exact Env.fksCorr_stack_m208A hw hwMB (Env.chain_congr_perm hH hA)

end BorrowCheck.LLBCA

end
