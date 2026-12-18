module

public import BorrowCheck.BL.Spec.FnBridge
public import BorrowCheck.BL.Spec.FnReading
public import BorrowCheck.BL.Spec.FnServe
public import Mathlib.Data.List.GetD
public import BorrowCheck.BC.Proofs.StrongEnd.EndLayout
public import BorrowCheck.BC.Proofs.StrongEnd.Transport

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false

/-! A server of a pointer type serves its BC supertypes: the server's reading and the caller's are collapsed, each
    name to a canonical name of its atom's class (the classes of atoms with the same deaths in every future), merged,
    and joined through the dead-name / `∅` bridge. -/

namespace BorrowCheck.BL.FromBC

open BorrowCheck.BC

section Canon
open Classical
variable {W : Type*} {A : Type} [Worlds W A] {w : W}

/-- Atoms with the same deaths in every future of `w`. -/
def AtomEq (w : W) (a b : A) : Prop := ∀ u, w ≤ u → Worlds.dead u a = Worlds.dead u b

theorem AtomEq.symm {a b : A} (h : AtomEq w a b) : AtomEq w b a := fun u hu => (h u hu).symm

theorem AtomEq.trans {a b c : A} (h₁ : AtomEq w a b) (h₂ : AtomEq w b c) : AtomEq w a c :=
  fun u hu => (h₁ u hu).trans (h₂ u hu)

theorem AtomEq.of_dead {a b : A} (ha : Worlds.dead w a = true) (hb : Worlds.dead w b = true) : AtomEq w a b :=
  fun _ hu => by rw [Worlds.dead_mono hu ha, Worlds.dead_mono hu hb]

/-- The index of the first atom of `L` in the class of `a`. -/
noncomputable def classIdx (w : W) (L : List A) (a : A) : Nat := L.findIdx fun b => decide (AtomEq w a b)

theorem classIdx_congr {L : List A} {a b : A} (h : AtomEq w a b) : classIdx w L a = classIdx w L b := by
  unfold classIdx
  congr 1
  funext c
  exact decide_eq_decide.2 ⟨fun h' => h.symm.trans h', fun h' => h.trans h'⟩

theorem classIdx_lt {L : List A} {a : A} (ha : ∃ b ∈ L, AtomEq w a b) : classIdx w L a < L.length := by
  unfold classIdx
  exact List.findIdx_lt_length_of_exists (by obtain ⟨b, hb, h⟩ := ha; exact ⟨b, hb, decide_eq_true h⟩)

theorem atomEq_classIdx {L : List A} {a : A} (ha : ∃ b ∈ L, AtomEq w a b) :
    AtomEq w a (L[classIdx w L a]'(classIdx_lt ha)) := by
  have := List.findIdx_getElem (xs := L) (p := fun b => decide (AtomEq w a b)) (w := classIdx_lt ha)
  exact of_decide_eq_true this

/-- The canonical name of a class: the fresh name at its index. -/
noncomputable def canonName (w : W) (L : List A) (fs : List Lifetime) (z₀ : Lifetime) (a : A) : Lifetime :=
  fs.getD (classIdx w L a) z₀

/-- The collapse of one side: a live name to the canonical name of its atom, a canonical name that is not live to
    the spare `z₀`, the others fixed. -/
noncomputable def collapseOf (w : W) (L : List A) (fs : List Lifetime) (z₀ : Lifetime) (live : Finset Lifetime)
    (ρ : Option Lifetime → A) (n : Lifetime) : Lifetime :=
  if n ∈ live then canonName w L fs z₀ (ρ (some n)) else if n ∈ fs then z₀ else n

/-- The naming of the canonical names: the representative atom of the class, a dead atom elsewhere. -/
noncomputable def canonAtom (L : List A) (fs : List Lifetime) (a₀ : A) : Option Lifetime → A
  | some z => if z ∈ fs then L.getD (fs.idxOf z) a₀ else a₀
  | none => a₀

variable {L : List A} {fs : List Lifetime} {z₀ : Lifetime} {a₀ : A}

theorem canonAtom_canon (hlen : fs.length = L.length) (hnd : fs.Nodup) {a : A} (ha : ∃ b ∈ L, AtomEq w a b) :
    AtomEq w (canonAtom L fs a₀ (some (canonName w L fs z₀ a))) a := by
  have hi := classIdx_lt ha
  have hi' : classIdx w L a < fs.length := hlen ▸ hi
  have e : canonName w L fs z₀ a = fs[classIdx w L a] := List.getD_eq_getElem _ _ hi'
  rw [e]
  have e₂ : canonAtom L fs a₀ (some fs[classIdx w L a]) = L[classIdx w L a] := by
    simp only [canonAtom, List.getElem_mem, ↓reduceIte, List.Nodup.idxOf_getElem hnd _ hi']
    exact List.getD_eq_getElem _ _ hi
  rw [e₂]
  exact (atomEq_classIdx ha).symm

theorem canonAtom_dead (hz : z ∉ fs) : canonAtom L fs a₀ (some z) = a₀ := by simp [canonAtom, hz]

theorem canonName_mem (hlen : fs.length = L.length) {a : A} (ha : ∃ b ∈ L, AtomEq w a b) :
    canonName w L fs z₀ a ∈ fs := by
  have hi' : classIdx w L a < fs.length := hlen ▸ classIdx_lt ha
  rw [canonName, List.getD_eq_getElem _ _ hi']
  exact List.getElem_mem _

end Canon

section Collapse
variable {W : Type*} {A : Type} [Worlds W A] {w : W} {L : List A} {fs : List Lifetime} {z₀ : Lifetime} {a₀ : A}
  {Γ : LftCtx} {ρ : Option Lifetime → A}

theorem canonAtom_collapse (hm : Models ρ Γ w) (hlen : fs.length = L.length) (hnd : fs.Nodup) (hz₀ : z₀ ∉ fs)
    (ha₀ : Worlds.dead w a₀ = true) (hL : ∀ n ∈ Γ.live, ρ (some n) ∈ L) :
    ∀ x : Option Lifetime, AtomEq w (canonAtom L fs a₀ (x.map (collapseOf w L fs z₀ Γ.live ρ))) (ρ x)
  | none => AtomEq.of_dead ha₀ (hm.dead (.emptyDead rfl))
  | some n => by
    simp only [Option.map_some, collapseOf]
    by_cases hn : n ∈ Γ.live
    · rw [ite_eq_left hn]; exact canonAtom_canon hlen hnd ⟨_, hL n hn, fun _ _ => rfl⟩
    · rw [ite_eq_right hn]
      have hd : Worlds.dead w (ρ (some n)) = true := hm.dead (.dead rfl hn)
      by_cases hf : n ∈ fs
      · rw [ite_eq_left hf, canonAtom_dead hz₀]; exact AtomEq.of_dead ha₀ hd
      · rw [ite_eq_right hf, canonAtom_dead hf]; exact AtomEq.of_dead ha₀ hd

theorem collapseOf_mem (hlen : fs.length = L.length) (hL : ∀ n ∈ Γ.live, ρ (some n) ∈ L) {y : Lifetime}
    (hy : y ∈ Γ.live) : collapseOf w L fs z₀ Γ.live ρ y ∈ fs := by
  simp only [collapseOf, ite_eq_left hy]
  exact canonName_mem hlen ⟨_, hL y hy, fun _ _ => rfl⟩

theorem models_collapse (hm : Models ρ Γ w) (hlen : fs.length = L.length) (hnd : fs.Nodup) (hz₀ : z₀ ∉ fs)
    (ha₀ : Worlds.dead w a₀ = true) (hL : ∀ n ∈ Γ.live, ρ (some n) ∈ L) :
    Models (canonAtom L fs a₀) (Γ.image (collapseOf w L fs z₀ Γ.live ρ) fs.toFinset) w :=
  Models.image hm (fun x u hu => canonAtom_collapse hm hlen hnd hz₀ ha₀ hL (some x) u hu) ha₀ fun z hz => by
    have hzf : z ∉ fs := fun h => hz (Finset.mem_union_right _ (List.mem_toFinset.2 h))
    rw [canonAtom_dead hzf]; exact ha₀

theorem morph_collapse (hlen : fs.length = L.length) (hz₀ : z₀ ∉ fs) (hL : ∀ n ∈ Γ.live, ρ (some n) ∈ L) :
    LftMorph (Option.map (collapseOf w L fs z₀ Γ.live ρ)) Γ (Γ.image (collapseOf w L fs z₀ Γ.live ρ) fs.toFinset) := by
  have himg : ∀ z, z ∈ Γ.live.image (collapseOf w L fs z₀ Γ.live ρ) ∪ fs.toFinset → z ∈ fs := fun z hz => by
    rcases Finset.mem_union.1 hz with h | h
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 h; exact collapseOf_mem hlen hL hy
    · exact List.mem_toFinset.1 h
  refine LftMorph.image (fun x hx hm => ?_) ⟨Γ.live ∪ fs.toFinset ∪ {z₀}, fun x hx => ⟨?_, fun a ha => ?_⟩⟩
  · have := himg _ hm
    simp only [collapseOf, ite_eq_right hx] at this
    split_ifs at this with hf
    · exact hz₀ this
    · exact hf this
  · simp only [Finset.mem_union, Finset.mem_singleton, List.mem_toFinset, not_or] at hx
    simp [collapseOf, hx.1.1, hx.1.2]
  · simp only [Finset.mem_union, Finset.mem_singleton, List.mem_toFinset, not_or] at hx
    rcases a with _ | y
    · simp at ha
    · simp only [Option.map_some, Option.some.injEq] at ha
      simp only [collapseOf] at ha
      split_ifs at ha with h₁ h₂
      · exact absurd (ha ▸ canonName_mem hlen ⟨_, hL y h₁, fun _ _ => rfl⟩) hx.1.2
      · exact absurd ha.symm hx.2
      · rw [ha]

end Collapse

section Merge
open Classical
variable {W : Type*} {A : Type} [Worlds W A]

theorem fnPtr_closedC {D : DeclCtx} {Δ : TyVarCtx} {n : Nat} {C : List LftVarConstraint} {τs : List Ty} {τ₀ : Ty}
    (hw : (Ty.fnPtr n C τs τ₀).WellFormed D Δ) :
    ∀ βs : List Lifetime, βs.length = n → LftVarConstraint.Closed (LftVarConstraint.open (βs.map some) 0 C) :=
  fun _ hβ => by
    have hl := Ty.ClosedIn.toLCv (A := []) hw.closed
    simp only [Ty.LCv, Tys.LCv_iff] at hl
    exact LftVarConstraint.closed_openBody_of_closedIn hβ hl.1

theorem replaceDead_of_dead {Γ : LftCtx} {γ : Lifetime} {α : Option Lifetime} (h : LftDead Γ α) :
    Γ.replaceDead γ α = some γ := by simp [LftCtx.replaceDead, h]

theorem map_eq_of_forall₂ {α β γ δ : Type*} {R : γ → δ → Prop} {f : α → γ} {g : β → δ} {c₁ : α → Option Lifetime}
    {c₂ : β → Option Lifetime} (hc : ∀ x y, R (f x) (g y) → c₁ x = c₂ y) :
    ∀ {l₁ : List α} {l₂ : List β}, List.Forall₂ R (l₁.map f) (l₂.map g) → l₁.map c₁ = l₂.map c₂
  | [], [], _ => rfl
  | [], _ :: _, h | _ :: _, [], h => by cases h
  | x :: l₁, y :: l₂, h => by
    cases h with
    | cons hr ht => simp only [List.map_cons, List.cons.injEq]; exact ⟨hc x y hr, map_eq_of_forall₂ hc ht⟩

/-- **Two readings merge.** A server of the caller's pointer type `τc` (read through `ρc` in `Γ`) serves the image
    of `τc` under a collapse `c` of the caller's names, in a context `Γm` into which `Γ` maps. -/
theorem serves_reading_merge_core [Adts] {v : W} {g : String} {shs : List Shape} {ρc : Option Lifetime → A}
    {Γ : LftCtx} {τc : Ty} {sk : Ty} {sh : Shape} (hS : servesBC v (.item g shs) [] (.ty sk sh) (τc.slots.map ρc))
    (hrc : τc.ReadsCode sk sh) (hm : Models ρc Γ v)
    (hτ : τc.WellFormed Adts.decls .empty)
    (hfn : ∃ n C τs τ₀, τc = .fnPtr n C τs τ₀) :
    ∃ (Γm : LftCtx) (ρm : Option Lifetime → A) (c : Lifetime → Lifetime) (τv : List Ty),
      Models ρm Γm v ∧
      (∀ a ∈ Γm.live, Worlds.dead v (ρm (some a)) = false) ∧
      LftMorph (Option.map c) Γ Γm ∧
      (∀ a ∈ Γ.live, Worlds.dead v (ρc (some a)) = false → c a ∈ Γm.live) ∧
      ρm none = ρc none ∧
      (∀ a, ∀ u, v ≤ u → Worlds.dead u (ρm (some (c a))) = Worlds.dead u (ρc (some a))) ∧
      τv.map Ty.shape = shs ∧
      Serves Adts.decls .empty v g τv ρm (τc.substLifetimes c) := by
  obtain ⟨g', shs', sk', sh', e₁, e₂, -, hD, τv, τ₁, ρ₁, hshs, hτ₁, hk, ha, σ, Γ₁, hsig, hm₁, hsa₁, hd₁⟩ :=
    servesBC_iff.1 hS
  cases e₁; cases e₂
  set L : List A := Γ₁.live.toList.map (fun n => ρ₁ (some n)) ++ Γ.live.toList.map (fun n => ρc (some n)) with hLdef
  obtain ⟨fs, hlen, hnd, -⟩ := Lifetime.exists_fresh_list ∅ L.length
  obtain ⟨z₀, hz₀⟩ := Lifetime.exists_fresh fs.toFinset
  have hz₀' : z₀ ∉ fs := fun h => hz₀ (List.mem_toFinset.2 h)
  have ha₀ : Worlds.dead v (ρc none) = true := hm.dead (.emptyDead rfl)
  have hL₁ : ∀ n ∈ Γ₁.live, ρ₁ (some n) ∈ L := fun n hn =>
    List.mem_append_left _ (List.mem_map.2 ⟨n, Finset.mem_toList.2 hn, rfl⟩)
  have hL : ∀ n ∈ Γ.live, ρc (some n) ∈ L := fun n hn =>
    List.mem_append_right _ (List.mem_map.2 ⟨n, Finset.mem_toList.2 hn, rfl⟩)
  set σ₁ := collapseOf v L fs z₀ Γ₁.live ρ₁
  set σ₂ := collapseOf v L fs z₀ Γ.live ρc
  set ρm := canonAtom L fs (ρc none)
  have hmod₁ : Models ρm (Γ₁.image σ₁ fs.toFinset) v := models_collapse hm₁ hlen hnd hz₀' ha₀ hL₁
  have hmod₂ : Models ρm (Γ.image σ₂ fs.toFinset) v := models_collapse hm hlen hnd hz₀' ha₀ hL
  set Γm := LftCtx.mergeAt v ρm (Γ₁.image σ₁ fs.toFinset) (Γ.image σ₂ fs.toFinset)
  have hmodm : Models ρm Γm v := models_mergeAt hmod₁ hmod₂
  have hP₁ := canonAtom_collapse (a₀ := ρc none) hm₁ hlen hnd hz₀' ha₀ hL₁
  have hP₂ := canonAtom_collapse (a₀ := ρc none) hm hlen hnd hz₀' ha₀ hL
  -- the server's derivation, its signature collapsed name to name
  obtain ⟨f_d, βs, κs, hf, htv, hκ, rfl, hfr⟩ := hsig.rechoose (Γ₁.live ∪ fs.toFinset ∪ {z₀})
  have hβ : ∀ β ∈ βs, β ∉ Γ₁.live ∪ fs.toFinset ∪ {z₀} := fun β hβ hm' => by
    have : β ∈ βs.toFinset ∩ (Γ₁.live ∪ fs.toFinset ∪ {z₀} ∪ Tys.fullLifetimes τv) :=
      Finset.mem_inter.2 ⟨List.mem_toFinset.2 hβ, Finset.mem_union_left _ hm'⟩
    rw [hfr.2.2] at this; exact Finset.notMem_empty _ this
  have hβτ : ∀ β ∈ βs, ∀ τ ∈ τv, β ∉ τ.fullLifetimes := fun β hβ τ hτ hm' => by
    have : β ∈ βs.toFinset ∩ (Γ₁.live ∪ fs.toFinset ∪ {z₀} ∪ Tys.fullLifetimes τv) :=
      Finset.mem_inter.2 ⟨List.mem_toFinset.2 hβ, Finset.mem_union_right _
        (by unfold Tys.fullLifetimes; exact Tys.mem_foldl_union_iff.2 (.inr ⟨τ, hτ, hm'⟩))⟩
    rw [hfr.2.2] at this; exact Finset.notMem_empty _ this
  have hfix : ∀ β ∈ βs, σ₁ β = β := fun β hb => by
    have h := hβ β hb
    simp only [Finset.mem_union, Finset.mem_singleton, List.mem_toFinset, not_or] at h
    simp [σ₁, collapseOf, h.1.1, h.1.2]
  have hback : ∀ α, σ₁ α ∈ βs → α ∈ βs := fun α h => by
    simp only [σ₁, collapseOf] at h
    split_ifs at h with h₁ h₂
    · exact absurd (Finset.mem_union_left _ (Finset.mem_union_right _
        (List.mem_toFinset.2 (canonName_mem hlen ⟨_, hL₁ α h₁, fun _ _ => rfl⟩)))) (hβ _ h)
    · exact absurd (Finset.mem_union_right _ (Finset.mem_singleton_self _)) (hβ _ h)
    · exact h
  have hd₁' := (hd₁.collapse (morph_collapse hlen hz₀' hL₁)).mono (Ctx.Le.mergeAt_left (Γ₂ := Γ.image σ₂ fs.toFinset) hmod₁)
  rw [Finset.image_empty, FunDecl.sig_collapse hfix hback] at hd₁'
  have hsa' : SigArgs Adts.decls .empty Γm g (τv.map (Ty.substLifetimes σ₁))
      (f_d.sig βs (κs.map (Option.map σ₁)) (τv.map (Ty.substLifetimes σ₁))) := by
    have h := SigArgs.morph (morph_collapse (w := v) hlen hz₀' hL₁)
      (fun x hx => Finset.mem_union_left _ (Finset.mem_image_of_mem _ hx)) hsa₁ ⟨_, _, _, _, rfl⟩
    rw [FunDecl.sig_collapse hfix hback] at h
    exact h.mono (Ctx.Le.mergeAt_left (Γ₂ := Γ.image σ₂ fs.toFinset) hmod₁)
  -- the bridge between the two readings
  obtain ⟨n, C, τs, τ₀, rfl⟩ := hfn
  obtain ⟨γ, hγ⟩ := Lifetime.exists_fresh (Γm.lifetimes ∪ (τ₁.substLifetimes σ₁).fullLifetimes ∪
    ((Ty.fnPtr n C τs τ₀).substLifetimes σ₂).fullLifetimes)
  have hdeadm : ∀ {x : Option Lifetime}, Worlds.dead v (ρm x) = true → LftDead Γm x := fun {x} hx => by
    rcases x with _ | z
    · exact .emptyDead rfl
    · exact .dead rfl fun hz => by
        have := (LftCtx.mem_mergeAt_live.1 hz).2; rw [hx] at this; exact Bool.noConfusion this
  have hpt : ∀ x y, AtomEq v (ρ₁ x) (ρc y) →
      Γm.replaceDead γ (x.map σ₁) = Γm.replaceDead γ (y.map σ₂) := fun x y hxy => by
    by_cases hdx : Worlds.dead v (ρ₁ x) = true
    · have hdy : Worlds.dead v (ρc y) = true := by rw [← hxy v le_rfl]; exact hdx
      rw [replaceDead_of_dead (hdeadm (by rw [hP₁ x v le_rfl]; exact hdx)),
        replaceDead_of_dead (hdeadm (by rw [hP₂ y v le_rfl]; exact hdy))]
    · have hdy : ¬ Worlds.dead v (ρc y) = true := by rw [← hxy v le_rfl]; exact hdx
      rcases x with _ | x
      · exact absurd (hm₁.dead (.emptyDead rfl)) hdx
      rcases y with _ | y
      · exact absurd ha₀ hdy
      have hx : x ∈ Γ₁.live := by_contra fun h => hdx (hm₁.dead (.dead rfl h))
      have hy : y ∈ Γ.live := by_contra fun h => hdy (hm.dead (.dead rfl h))
      simp only [Option.map_some, σ₁, σ₂, collapseOf, ite_eq_left hx, ite_eq_left hy, canonName]
      rw [classIdx_congr hxy]
  have heq : Ty.LayoutEquivalent Adts.decls (Ty.replaceDead Γm γ (τ₁.substLifetimes σ₁))
      (Ty.replaceDead Γm γ ((Ty.fnPtr n C τs τ₀).substLifetimes σ₂)) := by
    simp only [Ty.replaceDead, Ty.substLifetimes_eq_mapOpt, Ty.mapOptLifetimes_comp]
    exact Ty.layoutEquivalent_of_reading hD hτ₁ hτ hk.1 hrc.1 (hk.2.1.trans hrc.2.1.symm) (hk.2.2.trans hrc.2.2.symm)
      (map_eq_of_forall₂ (fun x y h => hpt x y h) ha)
  have hτ₁f := Ty.fnPtr_of_code hk.1 (hk.2.1.trans hrc.2.1.symm)
  set X := τ₁.substLifetimes σ₁ with hXdef
  set Y := (Ty.fnPtr n C τs τ₀).substLifetimes σ₂ with hYdef
  have hwX : X.WellFormed Adts.decls .empty := Ty.WellFormed.substLifetimes σ₁ hτ₁
  have hwY : Y.WellFormed Adts.decls .empty := Ty.WellFormed.substLifetimes σ₂ hτ
  have hγl : γ ∉ Γm.live := fun h => hγ (by simp [LftCtx.lifetimes, h])
  have hwX' := Ty.wellFormed_mapOptLifetimes hD (Γm.replaceDead γ) hwX
  have hwY' := Ty.wellFormed_mapOptLifetimes hD (Γm.replaceDead γ) hwY
  have hAB := (heq.subtypeRecCS hD .fnptr .empty Γm ∅ hwX'.closed hwY'.closed hwX'.toL hwY'.toL).1
  obtain ⟨γ', hγ'⟩ := Lifetime.exists_fresh (Γm.lifetimes ∪ X.fullLifetimes ∪ Y.fullLifetimes ∪
    (Ty.replaceDead Γm γ X).fullLifetimes ∪ (Ty.replaceDead Γm γ Y).fullLifetimes)
  simp only [Finset.mem_union, not_or] at hγ'
  have hYf : ∃ n C τs τ₀, Y = .fnPtr n C τs τ₀ :=
    ⟨_, _, _, _, by simp only [hYdef, Ty.substLifetimes_eq_mapOpt, Ty.mapOptLifetimes]; rfl⟩
  obtain ⟨n₁, C₁, τs₁, τ₁', hX'⟩ : ∃ n C τs τ₀, Ty.replaceDead Γm γ' X = .fnPtr n C τs τ₀ := by
    obtain ⟨_, _, _, _, e⟩ := hτ₁f
    rw [hXdef, e]; simp only [Ty.replaceDead, Ty.substLifetimes_eq_mapOpt, Ty.mapOptLifetimes]
    exact ⟨_, _, _, _, rfl⟩
  obtain ⟨n₂, C₂, τs₂, τ₂', hY'⟩ : ∃ n C τs τ₀, Ty.replaceDead Γm γ' Y = .fnPtr n C τs τ₀ := by
    obtain ⟨_, _, _, _, e⟩ := hYf; rw [e]; simp only [Ty.replaceDead, Ty.mapOptLifetimes]; exact ⟨_, _, _, _, rfl⟩
  have hXA := (SubtypeM.replaceDead_self (D := Adts.decls) (Δ := .empty) (Α := ∅) (m := .fnptr) hγl
    (by simp only [Finset.mem_union, not_or]; exact ⟨⟨hγ'.1.1.1.1, hγ'.1.1.1.2⟩, hγ'.1.2⟩) hX'
    (fnPtr_closedC (by rw [← hX']; exact Ty.wellFormed_mapOptLifetimes hD (Γm.replaceDead γ') hwX))).1
  have hBY := (SubtypeM.replaceDead_self (D := Adts.decls) (Δ := .empty) (Α := ∅) (m := .fnptr) hγl
    (by simp only [Finset.mem_union, not_or]; exact ⟨⟨hγ'.1.1.1.1, hγ'.1.1.2⟩, hγ'.2⟩) hY'
    (fnPtr_closedC (by rw [← hY']; exact Ty.wellFormed_mapOptLifetimes hD (Γm.replaceDead γ') hwY))).2
  have hbr : SubtypeM Adts.decls .empty Γm ∅ .fnptr X Y := hXA.trans (hAB.trans hBY)
  refine ⟨Γm, ρm, σ₂, τv.map (Ty.substLifetimes σ₁), hmodm, fun a ha' => (LftCtx.mem_mergeAt_live.1 ha').2,
    (morph_collapse hlen hz₀' hL).comp_ctxLe (Ctx.Le.mergeAt_right hmod₂), fun a ha' hal => ?_, rfl,
    fun a => hP₂ (some a), by rw [← hshs, List.map_map]; exact List.map_congr_left fun t _ => by simp only [Function.comp_apply]; rw [Ty.substLifetimes_eq_mapOpt, Ty.shape_mapOptLifetimes],
    ⟨_, Γm, ⟨f_d, βs, κs.map (Option.map σ₁), hf, by simpa using htv, hfr.2.1, fun β hb τ hτ hm' => by
        obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hτ
        rw [Ty.fullLifetimes_substLifetimes] at hm'
        obtain ⟨y, hy, e⟩ := Finset.mem_image.1 hm'
        exact hβτ y (hback y (e ▸ hb)) t ht hy, by simpa using hκ, rfl⟩,
      hmodm, hsa', .trans hd₁' hbr⟩⟩
  refine LftCtx.mem_mergeAt_live.2 ⟨.inr (Finset.mem_union_left _ (Finset.mem_image_of_mem σ₂ ha')), ?_⟩
  exact (hP₂ (some a) v le_rfl).trans hal

/-- **Two readings merge** (the call's form): the caller's live names stay live. -/
theorem serves_reading_merge [Adts] {v : W} {g : String} {shs : List Shape} {ρc : Option Lifetime → A} {Γ : LftCtx}
    {τc : Ty} {sk : Ty} {sh : Shape} (hS : servesBC v (.item g shs) [] (.ty sk sh) (τc.slots.map ρc))
    (hrc : τc.ReadsCode sk sh)
    (hm : Models ρc Γ v) (hlive : ∀ a ∈ Γ.live, Worlds.dead v (ρc (some a)) = false)
    (hτ : τc.WellFormed Adts.decls .empty)
    (hfn : ∃ n C τs τ₀, τc = .fnPtr n C τs τ₀) :
    ∃ (Γm : LftCtx) (ρm : Option Lifetime → A) (c : Lifetime → Lifetime) (τv : List Ty),
      Models ρm Γm v ∧
      (∀ a ∈ Γm.live, Worlds.dead v (ρm (some a)) = false) ∧
      LftMorph (Option.map c) Γ Γm ∧
      (∀ a ∈ Γ.live, c a ∈ Γm.live) ∧
      ρm none = ρc none ∧
      (∀ a, ∀ u, v ≤ u → Worlds.dead u (ρm (some (c a))) = Worlds.dead u (ρc (some a))) ∧
      τv.map Ty.shape = shs ∧
      Serves Adts.decls .empty v g τv ρm (τc.substLifetimes c) := by
  obtain ⟨Γm, ρm, c, τv, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₉⟩ := serves_reading_merge_core hS hrc hm hτ hfn
  exact ⟨Γm, ρm, c, τv, h₁, h₂, h₃, fun a ha => h₄ a ha (hlive a ha), h₅, h₆, h₇, h₉⟩

/-- **`Subtype-FnPtr` at the node**: below a BC derivation `τ ≤ τ'` of pointer types in a context modelled by `ρ`,
    every server of the code of `τ` serves the code of `τ'`. -/
theorem servesBC_subtype [Adts] {w : W} {ρ : Option Lifetime → A} {Γ : LftCtx} {τ τ' : Ty}
    (hm : Models ρ Γ w) (hsub : SubtypeM Adts.decls .empty Γ ∅ .fnptr τ τ')
    (hτ : τ.WellFormed Adts.decls .empty) (hτ' : τ'.WellFormed Adts.decls .empty)
    (hfn : ∃ n C τs τ₀, τ = .fnPtr n C τs τ₀) {sk sk' : Ty} {sh sh' : Shape} (hr : τ.ReadsCode sk sh)
    (hr' : τ'.ReadsCode sk' sh') {v : W} (hv : w ≤ v) {g : String} {shs : List Shape}
    (hS : servesBC v (.item g shs) [] (.ty sk sh) (τ.slots.map ρ)) :
    servesBC v (.item g shs) [] (.ty sk' sh') (τ'.slots.map ρ) := by
  obtain ⟨-, -, -, -, -, -, -, hD, -⟩ := servesBC_iff.1 hS
  obtain ⟨Γm, ρm, c, τv, hmm, -, hc, -, h0, hdc, hshs, hser⟩ := serves_reading_merge_core hS hr (hm.future hv) hτ hfn
  have hsub' : SubtypeM Adts.decls .empty Γm ∅ .fnptr (τ.substLifetimes c) (τ'.substLifetimes c) := by
    have := hsub.collapse hc
    rwa [Finset.image_empty] at this
  refine servesBC_iff.2 ⟨g, shs, _, _, rfl, rfl, rfl, hD, τv, τ'.substLifetimes c, ρm, hshs,
    Ty.WellFormed.substLifetimes c hτ',
    by rw [Ty.substLifetimes_eq_mapOpt]; exact hr'.mapOpt _, ?_, Serves.trans hser hmm hsub'⟩
  rw [Ty.substLifetimes_eq_mapOpt, Ty.slots_mapOptLifetimes, List.map_map]
  refine List.forall₂_map_left_iff.2 (List.forall₂_map_right_iff.2 (List.forall₂_same.2 fun x _ u hu => ?_))
  rcases x with _ | a
  · simp [h0]
  · exact hdc a u hu

/-- The ending in the context itself is no collapse. -/
theorem endCollapse_id (Γ : LftCtx) : EndCollapse id Γ Γ := fun o => by
  by_cases h : LftDead Γ o
  · exact .inr ⟨by simp [LftCtx.endLft, h], by simpa using h⟩
  · exact .inl (by simp [LftCtx.endLft, h])

end Merge

end BorrowCheck.BL.FromBC
