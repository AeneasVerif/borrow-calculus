module

public import BorrowCheck.PL.Proofs.Simulation.Proofs.SkelRel
public import BorrowCheck.PL.Proofs.Simulation.Proofs.Write

@[expose] public section

namespace BorrowCheck.PL.Sim

/-! # Helpers for relocating reorganizations

Reorganizations that move a subtree are two disjoint writes. These lemmas
relate the old value at a path to the new one when the writes happen strictly
below that path. -/

variable {D : BC.DeclCtx} {N J : LLBC.Value → LLBC.Value → Prop}

theorem Read.split {v x : LLBC.Value} {P Q : LLBC.PathElems} (h : LLBC.Read v (P ++ Q) x) :
    ∃ m, LLBC.Read v P m ∧ LLBC.Read m Q x := by
  induction P generalizing v with
  | nil => exact ⟨v, .base rfl rfl, h⟩
  | cons e P ih =>
      obtain ⟨i, hi, hc, hr⟩ := read_cons_inv h
      obtain ⟨m, hm, hmx⟩ := ih hr
      exact ⟨m, read_cons hi hc hm, hmx⟩

theorem EnvRead.split {Ω : LLBC.Env} {ρ : LLBC.Path} {R : LLBC.PathElems} {u x : LLBC.Value}
    (hu : LLBC.EnvRead Ω ρ u) (hx : LLBC.EnvRead Ω (ρ ++ R) x) : LLBC.Read u R x := by
  cases hu with
  | base hl hr =>
      cases hx with
      | base hl' hr' =>
          have hl'' : Ω.lookup ρ.pos = _ := hl'
          rw [hl] at hl''
          cases hl''
          obtain ⟨m, hm, hmx⟩ := Read.split hr'
          cases LLBC.Read.deterministic hr hm
          exact hmx

theorem SkelRoot.toSkel {u u' : LLBC.Value} (h : SkelRoot (Skel N J) u u') : Skel N J u u' := by
  cases h with
  | refl hv => exact .refl hv
  | tuple hv hv' hlen hch => exact .tuple hv hv' hlen hch
  | adt hv hv' hlen hch => exact .adt hv hv' hlen hch
  | mutBorrow hv hv' hw => exact .mutBorrow hv hv' hw
  | cyclicMutBorrow hv hv' hw => exact .cyclicMutBorrow hv hv' hw
  | shrLoan hv hv' hw => exact .shrLoan hv hv' hw
  | resLoan hv hv' hw => exact .resLoan hv hv' hw
  | cyclicResLoan hv hv' hw => exact .cyclicResLoan hv hv' hw
  | box hv hv' hw => exact .box hv hv' hw

/-- A rewrite with reads below the root of both sides is a congruence at the
    root, when there are no node steps and jumps never relate values with
    children on both sides. -/
theorem Skel.root_of_reads (hN : ∀ {a b : LLBC.Value}, ¬ N a b)
    (hjr : ∀ {a b : LLBC.Value} {e : LLBC.PathElem} {Q : LLBC.PathElems} {x y : LLBC.Value},
      J a b → LLBC.Read a (e :: Q) x → LLBC.Read b (e :: Q) y → False)
    {u₀ u₁ x y : LLBC.Value} {e : LLBC.PathElem} {Q : LLBC.PathElems}
    (h : Skel N J u₀ u₁) (hr₀ : LLBC.Read u₀ (e :: Q) x) (hr₁ : LLBC.Read u₁ (e :: Q) y) :
    SkelRoot (Skel N J) u₀ u₁ := by
  cases h with
  | refl hv => exact .refl hv
  | jump hJ => exact (hjr hJ hr₀ hr₁).elim
  | node hN' => exact (hN hN').elim
  | tuple hv hv' hlen hch => exact .tuple hv hv' hlen hch
  | adt hv hv' hlen hch => exact .adt hv hv' hlen hch
  | mutBorrow hv hv' hw => exact .mutBorrow hv hv' hw
  | cyclicMutBorrow hv hv' hw => exact .cyclicMutBorrow hv hv' hw
  | shrLoan hv hv' hw => exact .shrLoan hv hv' hw
  | resLoan hv hv' hw => exact .resLoan hv hv' hw
  | cyclicResLoan hv hv' hw => exact .cyclicResLoan hv hv' hw
  | box hv hv' hw => exact .box hv hv' hw

/-- Writing a related value below an existing rewrite: `u₀ ⇝ u₁` and `u₁` is
    written at `P`, where `u₀` and `u₁` agree. The result is a rewrite of `u₀`,
    with a congruence at the root when `P` is non-empty. -/
theorem Skel.after (hN : ∀ {a b : LLBC.Value}, ¬ N a b)
    (hjr : ∀ {a b : LLBC.Value} {e : LLBC.PathElem} {Q : LLBC.PathElems} {x y : LLBC.Value},
      J a b → LLBC.Read a (e :: Q) x → LLBC.Read b (e :: Q) y → False)
    {u₁ w u₂ : LLBC.Value} {P : LLBC.PathElems} (hw : LLBC.Write u₁ P w u₂) :
    ∀ {u₀ x : LLBC.Value}, Skel N J u₀ u₁ → LLBC.Read u₀ P x → LLBC.Read u₁ P x →
      Skel N J x w → Skel N J u₀ u₂ ∧ (P ≠ [] → SkelRoot (Skel N J) u₀ u₂) := by
  induction hw with
  | base hP hv' =>
      intro u₀ x _ hr₀ _ hx
      subst hP hv'
      have := read_nil_inv hr₀
      subst this
      exact ⟨hx, fun h => (h rfl).elim⟩
  | @derefBox u₁ w u₂ c₁ c₂ b P Q hv hP hv' _ ih =>
      intro u₀ x hs hr₀ hr₁ hx
      subst hv hP hv'
      have hroot := hs.root_of_reads hN hjr hr₀ hr₁
      have hr₁' := read_box_inv hr₁
      have hres : SkelRoot (Skel N J) u₀ (.box b c₂) := by
        cases hroot with
        | refl hv =>
            subst hv
            exact .box rfl rfl (ih (.refl rfl) hr₁' hr₁' hx).1
        | box hv hv' hc =>
            subst hv
            cases hv'
            exact .box rfl rfl (ih hc (read_box_inv hr₀) hr₁' hx).1
        | tuple _ hv' | adt _ hv' | mutBorrow _ hv' | cyclicMutBorrow _ hv' | shrLoan _ hv'
        | resLoan _ hv' | cyclicResLoan _ hv' =>
            cases hv'
      exact ⟨hres.toSkel, fun _ => hres⟩
  | @mutBorrow u₁ w u₂ c₁ c₂ ℓ P Q hv hP hv' _ ih =>
      intro u₀ x hs hr₀ hr₁ hx
      subst hv hP hv'
      have hroot := hs.root_of_reads hN hjr hr₀ hr₁
      have hr₁' := read_mutBorrow_inv hr₁
      have hres : SkelRoot (Skel N J) u₀ (.mutBorrow ℓ c₂) := by
        cases hroot with
        | refl hv =>
            subst hv
            exact .mutBorrow rfl rfl (ih (.refl rfl) hr₁' hr₁' hx).1
        | mutBorrow hv hv' hc =>
            subst hv
            cases hv'
            exact .mutBorrow rfl rfl (ih hc (read_mutBorrow_inv hr₀) hr₁' hx).1
        | tuple _ hv' | adt _ hv' | box _ hv' | cyclicMutBorrow _ hv' | shrLoan _ hv'
        | resLoan _ hv' | cyclicResLoan _ hv' =>
            cases hv'
      exact ⟨hres.toSkel, fun _ => hres⟩
  | @shrLoan u₁ w u₂ c₁ c₂ ℓ P Q hv hP hv' _ ih =>
      intro u₀ x hs hr₀ hr₁ hx
      subst hv hP hv'
      have hroot := hs.root_of_reads hN hjr hr₀ hr₁
      have hr₁' := read_shrLoan_inv hr₁
      have hres : SkelRoot (Skel N J) u₀ (.shrLoan ℓ c₂) := by
        cases hroot with
        | refl hv =>
            subst hv
            exact .shrLoan rfl rfl (ih (.refl rfl) hr₁' hr₁' hx).1
        | shrLoan hv hv' hc =>
            subst hv
            cases hv'
            exact .shrLoan rfl rfl (ih hc (read_shrLoan_inv hr₀) hr₁' hx).1
        | tuple _ hv' | adt _ hv' | box _ hv' | cyclicMutBorrow _ hv' | mutBorrow _ hv'
        | resLoan _ hv' | cyclicResLoan _ hv' =>
            cases hv'
      exact ⟨hres.toSkel, fun _ => hres⟩
  | @cyclicMutBorrow u₁ w u₂ c₁ c₂ ℓ τ P Q hv hP hv' _ ih =>
      intro u₀ x hs hr₀ hr₁ hx
      subst hv hP hv'
      have hroot := hs.root_of_reads hN hjr hr₀ hr₁
      have hr₁' := read_cyclicMutBorrow_inv hr₁
      have hres : SkelRoot (Skel N J) u₀ (.cyclicMutBorrow ℓ τ c₂) := by
        cases hroot with
        | refl hv =>
            subst hv
            exact .cyclicMutBorrow rfl rfl (ih (.refl rfl) hr₁' hr₁' hx).1
        | cyclicMutBorrow hv hv' hc =>
            subst hv
            cases hv'
            exact .cyclicMutBorrow rfl rfl (ih hc (read_cyclicMutBorrow_inv hr₀) hr₁' hx).1
        | tuple _ hv' | adt _ hv' | box _ hv' | shrLoan _ hv' | mutBorrow _ hv'
        | resLoan _ hv' | cyclicResLoan _ hv' =>
            cases hv'
      exact ⟨hres.toSkel, fun _ => hres⟩
  | @resLoan u₁ w u₂ c₁ c₂ ℓ τ P Q hv hP hv' _ ih =>
      intro u₀ x hs hr₀ hr₁ hx
      subst hv hP hv'
      have hroot := hs.root_of_reads hN hjr hr₀ hr₁
      have hr₁' := read_resLoan_inv hr₁
      have hres : SkelRoot (Skel N J) u₀ (.resLoan ℓ c₂ τ) := by
        cases hroot with
        | refl hv =>
            subst hv
            exact .resLoan rfl rfl (ih (.refl rfl) hr₁' hr₁' hx).1
        | resLoan hv hv' hc =>
            subst hv
            cases hv'
            exact .resLoan rfl rfl (ih hc (read_resLoan_inv hr₀) hr₁' hx).1
        | tuple _ hv' | adt _ hv' | box _ hv' | shrLoan _ hv' | mutBorrow _ hv'
        | cyclicMutBorrow _ hv' | cyclicResLoan _ hv' =>
            cases hv'
      exact ⟨hres.toSkel, fun _ => hres⟩
  | @cyclicResLoan u₁ w u₂ c₁ c₂ ℓ τ P Q hv hP hv' _ ih =>
      intro u₀ x hs hr₀ hr₁ hx
      subst hv hP hv'
      have hroot := hs.root_of_reads hN hjr hr₀ hr₁
      have hr₁' := read_cyclicResLoan_inv hr₁
      have hres : SkelRoot (Skel N J) u₀ (.cyclicResLoan ℓ τ c₂) := by
        cases hroot with
        | refl hv =>
            subst hv
            exact .cyclicResLoan rfl rfl (ih (.refl rfl) hr₁' hr₁' hx).1
        | cyclicResLoan hv hv' hc =>
            subst hv
            cases hv'
            exact .cyclicResLoan rfl rfl (ih hc (read_cyclicResLoan_inv hr₀) hr₁' hx).1
        | tuple _ hv' | adt _ hv' | box _ hv' | shrLoan _ hv' | mutBorrow _ hv'
        | cyclicMutBorrow _ hv' | resLoan _ hv' =>
            cases hv'
      exact ⟨hres.toSkel, fun _ => hres⟩
  | @fieldTuple u₁ w u₂ c₁ c₂ vs f P Q hv hf hP hv' _ ih =>
      intro u₀ x hs hr₀ hr₁ hx
      subst hv hP hv'
      have hroot := hs.root_of_reads hN hjr hr₀ hr₁
      obtain ⟨c₁', hf₁, hr₁'⟩ := read_tuple_inv hr₁
      rw [hf] at hf₁
      cases hf₁
      have hfl := (List.getElem?_eq_some_iff.mp hf).1
      have hres : SkelRoot (Skel N J) u₀ (.tuple (vs.set f c₂)) := by
        cases hroot with
        | refl hv =>
            subst hv
            refine .tuple rfl rfl (List.length_set ..).symm ?_
            intro i hi
            by_cases hif : f = i
            · subst hif
              rw [List.getElem_set_self, (List.getElem?_eq_some_iff.mp hf).2]
              exact (ih (.refl rfl) hr₁' hr₁' hx).1
            · rw [List.getElem_set_ne hif]
              exact .refl rfl
        | tuple hv hv' hlen hch =>
            subst hv
            cases hv'
            obtain ⟨c₀, hf₀, hr₀'⟩ := read_tuple_inv hr₀
            refine .tuple rfl rfl (hlen.trans (List.length_set ..).symm) ?_
            intro i hi
            by_cases hif : f = i
            · subst hif
              rw [List.getElem_set_self]
              have hc := hch f hi
              rw [(List.getElem?_eq_some_iff.mp hf).2] at hc
              rw [(List.getElem?_eq_some_iff.mp hf₀).2] at hc
              rw [(List.getElem?_eq_some_iff.mp hf₀).2]
              exact (ih hc hr₀' hr₁' hx).1
            · rw [List.getElem_set_ne hif]
              exact hch i hi
        | adt _ hv' | box _ hv' | shrLoan _ hv' | mutBorrow _ hv' | cyclicMutBorrow _ hv'
        | resLoan _ hv' | cyclicResLoan _ hv' =>
            cases hv'
      exact ⟨hres.toSkel, fun _ => hres⟩
  | @fieldAdt u₁ w u₂ c₁ c₂ T c τs vs f P Q hv hf hP hv' _ ih =>
      intro u₀ x hs hr₀ hr₁ hx
      subst hv hP hv'
      have hroot := hs.root_of_reads hN hjr hr₀ hr₁
      obtain ⟨c₁', hf₁, hr₁'⟩ := read_adt_inv hr₁
      rw [hf] at hf₁
      cases hf₁
      have hres : SkelRoot (Skel N J) u₀ (.adt T c τs (vs.set f c₂)) := by
        cases hroot with
        | refl hv =>
            subst hv
            refine .adt rfl rfl (List.length_set ..).symm ?_
            intro i hi
            by_cases hif : f = i
            · subst hif
              rw [List.getElem_set_self, (List.getElem?_eq_some_iff.mp hf).2]
              exact (ih (.refl rfl) hr₁' hr₁' hx).1
            · rw [List.getElem_set_ne hif]
              exact .refl rfl
        | adt hv hv' hlen hch =>
            subst hv
            cases hv'
            obtain ⟨c₀, hf₀, hr₀'⟩ := read_adt_inv hr₀
            refine .adt rfl rfl (hlen.trans (List.length_set ..).symm) ?_
            intro i hi
            by_cases hif : f = i
            · subst hif
              rw [List.getElem_set_self]
              have hc := hch f hi
              rw [(List.getElem?_eq_some_iff.mp hf).2] at hc
              rw [(List.getElem?_eq_some_iff.mp hf₀).2] at hc
              rw [(List.getElem?_eq_some_iff.mp hf₀).2]
              exact (ih hc hr₀' hr₁' hx).1
            · rw [List.getElem_set_ne hif]
              exact hch i hi
        | tuple _ hv' | box _ hv' | shrLoan _ hv' | mutBorrow _ hv' | cyclicMutBorrow _ hv'
        | resLoan _ hv' | cyclicResLoan _ hv' =>
            cases hv'
      exact ⟨hres.toSkel, fun _ => hres⟩

/-! ## No node steps -/

/-- The empty node step, used by relocations (which only jump). -/
def NoNode (_ _ : LLBC.Value) : Prop := False

theorem NoNode.nodeStep (D : BC.DeclCtx) : NodeStep D NoNode where
  childPath h := (h : False).elim
  layout h := (h : False).elim
  localLayout h := (h : False).elim
  loan h := (h : False).elim
  exclusive h := (h : False).elim
  exclusiveLoan h := (h : False).elim
  currentId h := (h : False).elim
  hasField h := (h : False).elim
  transparentLoan h := (h : False).elim
  concrete h := (h : False).elim
  notPinned h := (h : False).elim
  notShrBorrow h := (h : False).elim

/-! ## Root congruences -/

theorem SkelRoot.childRel {R : LLBC.Value → LLBC.Value → Prop} (hR : ∀ v, R v v)
    {u u' : LLBC.Value} (h : SkelRoot R u u') :
    (∃ hlen : (children u).length = (children u').length,
      ∀ i (hi : i < (children u).length), R ((children u)[i]) ((children u')[i]'(hlen ▸ hi))) ∧
      ∀ i, childPath u' i = childPath u i := by
  cases h with
  | refl hv =>
      subst hv
      exact ⟨⟨rfl, fun i _ => hR _⟩, fun _ => rfl⟩
  | tuple hv hv' hlen hch =>
      subst hv hv'
      refine ⟨⟨hlen, hch⟩, fun i => ?_⟩
      simp only [childPath, hlen]
  | adt hv hv' hlen hch =>
      subst hv hv'
      refine ⟨⟨hlen, hch⟩, fun i => ?_⟩
      simp only [childPath, hlen]
  | mutBorrow hv hv' hw | cyclicMutBorrow hv hv' hw | shrLoan hv hv' hw
  | resLoan hv hv' hw | cyclicResLoan hv hv' hw | box hv hv' hw =>
      subst hv hv'
      refine ⟨⟨rfl, fun i hi => ?_⟩, fun i => ?_⟩
      · simp only [children, List.length_singleton, Nat.lt_one_iff] at hi
        subst hi
        exact hw
      · cases i with
        | zero => rfl
        | succ i => rfl

/-- `Linked` is preserved by root congruences on both endpoints. -/
theorem Linked.skelRoot (hns : NodeStep D N) (hjl : ∀ {u u' : LLBC.Value}, J u u' → LayRel D u u')
    {v_l v'_l v_b v'_b : LLBC.Value} (hl : SkelRoot (Skel N J) v_l v'_l)
    (hb : SkelRoot (Skel N J) v_b v'_b) (h : Linked D v_l v_b) : Linked D v'_l v'_b := by
  have hc : ∀ {x x' : LLBC.Value} {τ : BC.Value}, Skel N J x x' → x.Compatible D τ →
      x'.Compatible D τ := fun hx hcx => (hx.layRel hns hjl).compatible hcx
  cases h with
  | mutLoan hvl hvb hcomp =>
      subst hvl hvb
      cases hl with
      | refl hv =>
          subst hv
          cases hb with
          | refl hv => subst hv; exact .mutLoan rfl rfl hcomp
          | mutBorrow hv hv' hw =>
              cases hv
              exact .mutLoan rfl hv' (hc hw hcomp)
          | tuple hv | adt hv | cyclicMutBorrow hv | shrLoan hv | resLoan hv | cyclicResLoan hv
          | box hv => cases hv
      | tuple hv | adt hv | mutBorrow hv | cyclicMutBorrow hv | shrLoan hv | resLoan hv
      | cyclicResLoan hv | box hv => cases hv
  | cyclicMutLoan hvl hvb hcomp =>
      subst hvl hvb
      cases hl with
      | refl hv =>
          subst hv
          cases hb with
          | refl hv => subst hv; exact .cyclicMutLoan rfl rfl hcomp
          | cyclicMutBorrow hv hv' hw =>
              cases hv
              exact .cyclicMutLoan rfl hv' (hc hw hcomp)
          | tuple hv | adt hv | mutBorrow hv | shrLoan hv | resLoan hv | cyclicResLoan hv
          | box hv => cases hv
      | tuple hv | adt hv | mutBorrow hv | cyclicMutBorrow hv | shrLoan hv | resLoan hv
      | cyclicResLoan hv | box hv => cases hv
  | resLoan hvl hvb hτ hcomp =>
      subst hvl hvb
      cases hb with
      | refl hv =>
          subst hv
          cases hl with
          | refl hv => subst hv; exact .resLoan rfl rfl hτ hcomp
          | resLoan hv hv' hw =>
              cases hv
              exact .resLoan hv' rfl hτ (hc hw hcomp)
          | tuple hv | adt hv | mutBorrow hv | cyclicMutBorrow hv | shrLoan hv | cyclicResLoan hv
          | box hv => cases hv
      | tuple hv | adt hv | mutBorrow hv | cyclicMutBorrow hv | shrLoan hv | resLoan hv
      | cyclicResLoan hv | box hv => cases hv
  | cyclicResLoan hvl hvb hτ hcomp =>
      subst hvl hvb
      cases hb with
      | refl hv =>
          subst hv
          cases hl with
          | refl hv => subst hv; exact .cyclicResLoan rfl rfl hτ hcomp
          | cyclicResLoan hv hv' hw =>
              cases hv
              exact .cyclicResLoan hv' rfl hτ (hc hw hcomp)
          | tuple hv | adt hv | mutBorrow hv | cyclicMutBorrow hv | shrLoan hv | resLoan hv
          | box hv => cases hv
      | tuple hv | adt hv | mutBorrow hv | cyclicMutBorrow hv | shrLoan hv | resLoan hv
      | cyclicResLoan hv | box hv => cases hv

/-! ## Miscellaneous -/

theorem pathDerefCount_append (P Q : LLBC.PathElems) :
    pathDerefCount (P ++ Q) = pathDerefCount P + pathDerefCount Q := by
  simp [pathDerefCount]

theorem LayoutWf.read {v w : LLBC.Value} {Q : LLBC.PathElems} (h : LayoutWf D v)
    (hr : LLBC.Read v Q w) : LayoutWf D w := by
  induction Q generalizing v with
  | nil =>
      have := read_nil_inv hr
      subst this
      exact h
  | cons e Q ih =>
      obtain ⟨i, hi, _, hr'⟩ := read_cons_inv hr
      cases h with
      | intro _ hch _ => exact ih (hch _ (List.getElem_mem hi)) hr'

theorem lookup_mem_bindings {Ω : LLBC.Env} {i : Nat} {v : LLBC.Value}
    (h : Ω.lookup i = some v) : ∃ b, (b, v) ∈ Ω.bindings := by
  unfold LLBC.Env.lookup at h
  cases hg : Ω.elems[i]? with
  | none => simp [hg] at h
  | some e =>
      cases e with
      | frame => simp [hg] at h
      | binding b w =>
          simp only [hg, Option.bind_some, Option.some.injEq] at h
          subst h
          refine ⟨b, ?_⟩
          simp only [LLBC.Env.bindings, List.mem_filterMap]
          exact ⟨_, List.mem_of_getElem? hg, rfl⟩

theorem EnvInv.layoutWf_read {Ω : LLBC.Env} (h : EnvInv D Ω) {ρ : LLBC.Path}
    {w : LLBC.Value} (hr : LLBC.EnvRead Ω ρ w) : LayoutWf D w := by
  cases hr with
  | base hl hr' =>
      obtain ⟨b, hb⟩ := lookup_mem_bindings hl
      exact (h.layoutWf b _ hb).read hr'

theorem forall₂_set_right {es es' : List LLBC.EnvElem} (h : List.Forall₂ (ElemSkel N J) es es')
    {i : Nat} {e e' : LLBC.EnvElem} (hi : es[i]? = some e) (he : ElemSkel N J e e') :
    List.Forall₂ (ElemSkel N J) es (es'.set i e') := by
  induction h generalizing i with
  | nil => simp at hi
  | @cons a b as bs hab _ ih =>
      cases i with
      | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
          subst hi
          exact .cons he ‹_›
      | succ i =>
          simp only [List.getElem?_cons_succ] at hi
          exact .cons hab (ih hi)

/-- Writing over an existing rewrite at a path where old and intermediate
    environments agree. -/
theorem EnvWrite.skel_after (hN : ∀ {a b : LLBC.Value}, ¬ N a b)
    (hjr : ∀ {a b : LLBC.Value} {e : LLBC.PathElem} {Q : LLBC.PathElems} {x y : LLBC.Value},
      J a b → LLBC.Read a (e :: Q) x → LLBC.Read b (e :: Q) y → False)
    {Ω Ω₁ Ω' : LLBC.Env} {ρ : LLBC.Path} {x w : LLBC.Value} (hΩ : EnvSkel N J Ω Ω₁)
    (hr : LLBC.EnvRead Ω ρ x) (hr₁ : LLBC.EnvRead Ω₁ ρ x) (hw : LLBC.EnvWrite Ω₁ ρ w Ω')
    (hx : Skel N J x w) : EnvSkel N J Ω Ω' := by
  cases hw with
  | @base r₁ r' hl₁ hwr hΩ' =>
      subst hΩ'
      cases hr with
      | @base r₀ hl₀ hr₀ =>
          cases hr₁ with
          | @base r₁' hl₁' hr₁' =>
              rw [hl₁] at hl₁'
              cases hl₁'
              unfold LLBC.Env.lookup at hl₁
              cases hg : Ω₁.elems[ρ.pos]? with
              | none => simp [hg] at hl₁
              | some e =>
                  cases e with
                  | frame => simp [hg] at hl₁
                  | binding b w₁ =>
                      simp only [hg, Option.bind_some, Option.some.injEq] at hl₁
                      subst hl₁
                      -- the old element at the same position
                      unfold LLBC.Env.lookup at hl₀
                      cases hg₀ : Ω.elems[ρ.pos]? with
                      | none => simp [hg₀] at hl₀
                      | some e₀ =>
                          cases e₀ with
                          | frame => simp [hg₀] at hl₀
                          | binding b₀ w₀ =>
                              simp only [hg₀, Option.bind_some, Option.some.injEq] at hl₀
                              subst hl₀
                              have hel := List.forall₂_iff_get.mp hΩ
                              obtain ⟨hlen, hall⟩ := hel
                              have hi₀ := (List.getElem?_eq_some_iff.mp hg₀).1
                              have hi₁ := (List.getElem?_eq_some_iff.mp hg).1
                              have hpair := hall ρ.pos hi₀ hi₁
                              simp only [List.get_eq_getElem,
                                (List.getElem?_eq_some_iff.mp hg₀).2,
                                (List.getElem?_eq_some_iff.mp hg).2] at hpair
                              cases hpair with
                              | frame h1 => cases h1
                              | binding h1 h2 hs =>
                                  cases h1
                                  cases h2
                                  have hnew := (hs.after hN hjr hwr hr₀ hr₁' hx).1
                                  unfold EnvSkel LLBC.Env.update
                                  simp only [hg]
                                  exact forall₂_set_right hΩ hg₀ (.binding rfl rfl hnew)

theorem Skel.cases_root {x x' : LLBC.Value} (h : Skel N J x x') :
    SkelRoot (Skel N J) x x' ∨ Step N J x x' := by
  cases h with
  | refl hv => exact Or.inl (.refl hv)
  | jump hJ => exact Or.inr (Or.inr hJ)
  | node hN hlen hch => exact Or.inr (Or.inl ⟨hN, hlen, hch⟩)
  | tuple hv hv' hlen hch => exact Or.inl (.tuple hv hv' hlen hch)
  | adt hv hv' hlen hch => exact Or.inl (.adt hv hv' hlen hch)
  | mutBorrow hv hv' hw => exact Or.inl (.mutBorrow hv hv' hw)
  | cyclicMutBorrow hv hv' hw => exact Or.inl (.cyclicMutBorrow hv hv' hw)
  | shrLoan hv hv' hw => exact Or.inl (.shrLoan hv hv' hw)
  | resLoan hv hv' hw => exact Or.inl (.resLoan hv hv' hw)
  | cyclicResLoan hv hv' hw => exact Or.inl (.cyclicResLoan hv hv' hw)
  | box hv hv' hw => exact Or.inl (.box hv hv' hw)

theorem Linked.ids {v_l v_b : LLBC.Value} (h : Linked D v_l v_b) :
    ∃ ℓ, exclusiveLoan v_l = some ℓ ∧ loan v_l = some ℓ ∧ exclusive v_b = some ℓ := by
  cases h with
  | mutLoan hvl hvb =>
      subst hvl hvb
      exact ⟨_, rfl, rfl, rfl⟩
  | cyclicMutLoan hvl hvb =>
      subst hvl hvb
      exact ⟨_, rfl, rfl, rfl⟩
  | resLoan hvl hvb =>
      subst hvl hvb
      exact ⟨_, rfl, rfl, rfl⟩
  | cyclicResLoan hvl hvb =>
      subst hvl hvb
      exact ⟨_, rfl, rfl, rfl⟩

theorem SkelRoot.mutBorrow_fwd {R : LLBC.Value → LLBC.Value → Prop} (hR : ∀ v, R v v)
    {ℓ : LLBC.LoanId} {u w' : LLBC.Value} (h : SkelRoot R (.mutBorrow ℓ u) w') :
    ∃ u', w' = .mutBorrow ℓ u' ∧ R u u' := by
  cases h with
  | refl hv => exact ⟨u, hv, hR u⟩
  | mutBorrow hv hv' hw =>
      cases hv
      exact ⟨_, hv', hw⟩
  | tuple hv | adt hv | cyclicMutBorrow hv | shrLoan hv | resLoan hv | cyclicResLoan hv
  | box hv => cases hv

theorem SkelRoot.cyclicMutBorrow_fwd {R : LLBC.Value → LLBC.Value → Prop} (hR : ∀ v, R v v)
    {ℓ : LLBC.LoanId} {τ : BC.Value} {u w' : LLBC.Value}
    (h : SkelRoot R (.cyclicMutBorrow ℓ τ u) w') :
    ∃ u', w' = .cyclicMutBorrow ℓ τ u' ∧ R u u' := by
  cases h with
  | refl hv => exact ⟨u, hv, hR u⟩
  | cyclicMutBorrow hv hv' hw =>
      cases hv
      exact ⟨_, hv', hw⟩
  | tuple hv | adt hv | mutBorrow hv | shrLoan hv | resLoan hv | cyclicResLoan hv
  | box hv => cases hv

theorem SkelRoot.resLoan_fwd {R : LLBC.Value → LLBC.Value → Prop} (hR : ∀ v, R v v)
    {ℓ : LLBC.LoanId} {τ : BC.Value} {u w' : LLBC.Value} (h : SkelRoot R (.resLoan ℓ u τ) w') :
    ∃ u', w' = .resLoan ℓ u' τ ∧ R u u' := by
  cases h with
  | refl hv => exact ⟨u, hv, hR u⟩
  | resLoan hv hv' hw =>
      cases hv
      exact ⟨_, hv', hw⟩
  | tuple hv | adt hv | mutBorrow hv | shrLoan hv | cyclicMutBorrow hv | cyclicResLoan hv
  | box hv => cases hv

theorem SkelRoot.cyclicResLoan_fwd {R : LLBC.Value → LLBC.Value → Prop} (hR : ∀ v, R v v)
    {ℓ : LLBC.LoanId} {τ : BC.Value} {u w' : LLBC.Value}
    (h : SkelRoot R (.cyclicResLoan ℓ τ u) w') :
    ∃ u', w' = .cyclicResLoan ℓ τ u' ∧ R u u' := by
  cases h with
  | refl hv => exact ⟨u, hv, hR u⟩
  | cyclicResLoan hv hv' hw =>
      cases hv
      exact ⟨_, hv', hw⟩
  | tuple hv | adt hv | mutBorrow hv | shrLoan hv | cyclicMutBorrow hv | resLoan hv
  | box hv => cases hv

theorem SkelRoot.hasField_fwd {R : LLBC.Value → LLBC.Value → Prop} {u u' : LLBC.Value} {i : Nat}
    (h : SkelRoot R u u') (hf : HasField u i) : HasField u' i := by
  cases h with
  | refl hv =>
      subst hv
      exact hf
  | tuple hv hv' hlen =>
      subst hv hv'
      rcases hf with ⟨vs, hv, hi⟩ | ⟨T, c, τs, vs, hv, hi⟩
      · cases hv
        exact Or.inl ⟨_, rfl, hlen ▸ hi⟩
      · cases hv
  | adt hv hv' hlen =>
      subst hv hv'
      rcases hf with ⟨vs, hv, hi⟩ | ⟨T, c, τs, vs, hv, hi⟩
      · cases hv
      · cases hv
        exact Or.inr ⟨_, _, _, _, rfl, hlen ▸ hi⟩
  | mutBorrow hv | cyclicMutBorrow hv | shrLoan hv | resLoan hv | cyclicResLoan hv | box hv =>
      subst hv
      exact absurd hf (not_hasField_of (fun _ h => by cases h) (fun _ _ _ _ h => by cases h))

theorem SkelRoot.transparentLoan_fwd {R : LLBC.Value → LLBC.Value → Prop} {u u' : LLBC.Value}
    (h : SkelRoot R u u') (ht : TransparentLoan u) : TransparentLoan u' := by
  cases h with
  | refl hv =>
      subst hv
      exact ht
  | shrLoan _ hv' => exact Or.inl ⟨_, _, hv'⟩
  | resLoan _ hv' => exact Or.inr (Or.inl ⟨_, _, _, hv'⟩)
  | cyclicResLoan _ hv' => exact Or.inr (Or.inr ⟨_, _, _, hv'⟩)
  | tuple hv | adt hv | mutBorrow hv | cyclicMutBorrow hv | box hv =>
      subst hv
      exact absurd ht (not_transparentLoan_of (fun _ _ h => by cases h)
        (fun _ _ _ h => by cases h) (fun _ _ _ h => by cases h))

theorem SkelRoot.leaf_fwd {R : LLBC.Value → LLBC.Value → Prop} {u u' : LLBC.Value}
    (h : SkelRoot R u u') (hc : children u = []) : u' = u := by
  cases h with
  | refl hv => exact hv
  | tuple hv hv' hlen hch =>
      subst hv hv'
      simp only [children] at hc
      subst hc
      simp only [List.length_nil] at hlen
      rw [List.eq_nil_of_length_eq_zero hlen.symm]
  | adt hv hv' hlen hch =>
      subst hv hv'
      simp only [children] at hc
      subst hc
      simp only [List.length_nil] at hlen
      rw [List.eq_nil_of_length_eq_zero hlen.symm]
  | mutBorrow hv | cyclicMutBorrow hv | shrLoan hv | resLoan hv | cyclicResLoan hv | box hv =>
      subst hv
      simp [children] at hc

end BorrowCheck.PL.Sim

end
