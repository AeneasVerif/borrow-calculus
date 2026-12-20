module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.SynCurDefs537
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.SynEndRun402
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.PinWalk451

@[expose] public section

/-! # The V1 clauses at a set of positions along the End run (round m537A)

Proof-only (`reports/bc3-wA-m537.md`, R-COV P3). Round m402A's End-run carry of the V1 clauses
(`Env.SynRunG_m402A`, `Call/Frame/SynEndRun402.lean`) restated at an arbitrary set `R` of binding
positions with an extension-closed entry cover `EC` (`Env.SynRunR_m537`): the arrivals of every
landing are below a slot that is free or entry-covered (`Env.SlotFreeR_m537`, from the run fact
`Env.RunR_m537`: `outer_nf_syn`'s run form at the dying lifetimes and the soft slots at the
positions `R`). At the CallPtr `End {γ}` the positions are the relevant roots of the caller's frame
(`ReorgEnd.RelPos_m391A`) and `EC` is the destination's entry cover; at the run's exit nothing is
pending (`noLifetimeFor`), so every mutable borrow of the gate at a relevant position is off the
folded spine, chain-landed or entry-covered (`Env.endRunPlainR_m537`), and no pinnable subject lies
outside `EC` (`Env.SynPlainR_m537.pinInvEC_m537`), also after the metadata End and the closing drop
(`ReorgEnd.pinStartEC_m537`).
-/

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx}

section R
variable {R : Nat → Prop} {EC : Path → Prop} {S : Value → PathElems → Lifetime → Prop}
  {g dy : Lifetime → Prop} {E : Env}

/-! ### Plain and run forms -/

/-- Into the run form from the plain form. -/
theorem Env.SynRunR_m537.of_plain (dy : Lifetime → Prop) {Ω : Env}
    (h : Env.SynPlainR_m537 R EC S g E Ω) : Env.SynRunR_m537 R EC S g dy E Ω := by
  intro i b root P a hi hb hs hg
  rcases h i b root P a hi hb hs hg with h1 | h2 | h3
  · exact .inl (.inl h1)
  · exact .inr (.inl h2)
  · exact .inr (.inr h3)

/-- **Out of the run form when nothing is pending** at the positions `R`. -/
theorem Env.SynRunR_m537.to_plain {Ω : Env} (h : Env.SynRunR_m537 R EC S g dy E Ω)
    (hno : ∀ (i : Nat) (b : BC.Binder) (root : Value) (Q : PathElems) (ℓ : LoanId) (β₀ : Lifetime)
      (β : Option Lifetime) (τ0 τ : BC.Ty) (w : Value), R i → Ω.bindings[i]? = some (b, root) →
      Read root Q (.mutBorrow ℓ β₀ β τ0 τ w) → ¬ dy β₀) :
    Env.SynPlainR_m537 R EC S g E Ω := by
  intro i b root P a hi hb hs hg
  rcases h i b root P a hi hb hs hg with (h1 | ⟨Q, R', ℓ, β₀, β, τ0, τ, w, -, hr, hd⟩) | h2 | h3
  · exact .inl h1
  · exact absurd hd (hno i b root Q ℓ β₀ β τ0 τ w hi hb hr)
  · exact .inr (.inl h2)
  · exact .inr (.inr h3)

/-! ### One binding update -/

/-- **Across the update of one binding by a write**: a subject not below the write is an old one;
    one below it is handled by `hx`. -/
theorem Env.SynRunR_m537.update {Ω : Env} (K : Env.SubjKit_m402A S) {i : Nat}
    {b : BC.Binder} {root out u x : Value} {W : PathElems}
    (h : Env.SynRunR_m537 R EC S g dy E Ω) (hget : Ω.bindings[i]? = some (b, root))
    (hm : Read root W u) (hw : Write root W x out)
    (hx : R i → ∀ Y a, S x Y a → g a →
      out.FreeP_m402A dy (W ++ Y) ∨ out.InsideFoldedHidingChainAlong E (W ++ Y) a ∨
        EC ⟨i, W ++ Y⟩) :
    Env.SynRunR_m537 R EC S g dy E (Ω.update i out) := by
  intro j b' r P a hj hb hs hg
  rw [Env.bindings_update Ω i out hget] at hb
  have hlt : i < Ω.bindings.length := (List.getElem?_eq_some_iff.mp hget).1
  by_cases hji : j = i
  · subst hji
    rw [List.getElem?_set_self hlt] at hb
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
    by_cases hWP : W <+: P
    · obtain ⟨Y, rfl⟩ := hWP
      exact hx hj Y a (K.below hw hs) hg
    · rcases h j b root P a hj hget (K.back hm hw hWP hs) hg with h1 | h2 | h3
      · exact .inl (h1.write hm hw hWP)
      · exact .inr (.inl (h2.write_tuD hw hWP))
      · exact .inr (.inr h3)
  · rw [List.getElem?_set_ne (Ne.symm hji)] at hb
    exact h j b' r P a hj hb hs hg

/-- **Across a write at a free or entry-covered slot holding no mutable borrow** (the arrivals). -/
theorem Env.SynRunR_m537.slotWrite {Ω : Env} (K : Env.SubjKit_m402A S)
    (hEC : ∀ (π : Path) (Y : PathElems), EC π → EC (π ++ Y)) {i : Nat}
    {b : BC.Binder} {root out u x : Value} {W : PathElems}
    (h : Env.SynRunR_m537 R EC S g dy E Ω) (hget : Ω.bindings[i]? = some (b, root))
    (hm : Read root W u) (hw : Write root W x out)
    (hu : ∀ ℓ β₀ β τ0 τ w, u ≠ .mutBorrow ℓ β₀ β τ0 τ w)
    (hs : R i → root.FreeP_m402A dy W ∨ EC ⟨i, W⟩) :
    Env.SynRunR_m537 R EC S g dy E (Ω.update i out) :=
  h.update K hget hm hw fun hi Y _ _ _ =>
    (hs hi).elim (fun hf => .inl (hf.arrival hm hw hu Y)) fun he => .inr (.inr (hEC _ Y he))

/-- **Across a gated write** (`Env.SynRunG_m402A.writeGate`). -/
theorem Env.SynRunR_m537.writeGate {Ω : Env} (K : Env.SubjKit_m402A S) {i : Nat}
    {b : BC.Binder} {root out u x : Value} {W : PathElems}
    (h : Env.SynRunR_m537 R EC S g dy E Ω) (hget : Ω.bindings[i]? = some (b, root))
    (hm : Read root W u) (hw : Write root W x out)
    (hbelow : ∀ e Y a, S x (e :: Y) a → x.FreeP_m402A dy (e :: Y))
    (hat : ∀ a, S x [] a → S u [] a)
    (hum : ∀ ℓ β₀ β τ0 τ w, u = .mutBorrow ℓ β₀ β τ0 τ w → dy β₀ →
      ∃ ℓ' β' τ0' τ' w', x = .mutBorrow ℓ' β₀ β' τ0' τ' w') :
    Env.SynRunR_m537 R EC S g dy E (Ω.update i out) := by
  refine h.update K hget hm hw fun hi Y a hl hg => ?_
  cases Y with
  | nil =>
      rw [List.append_nil]
      rcases h i b root W a hi hget (K.ofRead hm (hat a hl)) hg with h1 | h2 | h3
      · exact .inl (h1.write_at hm hw hum)
      · exact .inr (.inl (h2.write_at_m1w3 hw))
      · exact .inr (.inr h3)
  | cons e Y =>
      rcases hbelow e Y a hl with hns | hp
      · exact .inl (.inl fun hs =>
          hns ((Value.FoldedSpineAlong.append_iff_tuD hw.readback).mp hs).2)
      · exact .inl (.inr (hp.of_sub hw.readback))

/-- **Across the write of a leaf that is no subject.** -/
theorem Env.SynRunR_m537.leaf {Ω : Env} (K : Env.SubjKit_m402A S) {i : Nat}
    {b : BC.Binder} {root out u x : Value} {W : PathElems}
    (h : Env.SynRunR_m537 R EC S g dy E Ω) (hget : Ω.bindings[i]? = some (b, root))
    (hm : Read root W u) (hw : Write root W x out)
    (hxS : ∀ e Y, ¬ x.FoldedSpineAlong (e :: Y)) (hxL : ∀ a, ¬ S x [] a) :
    Env.SynRunR_m537 R EC S g dy E (Ω.update i out) := by
  refine h.update K hget hm hw fun _ Y a hl _ => ?_
  cases Y with
  | nil => exact absurd hl (hxL a)
  | cons e T =>
      exact .inl (.inl fun hs =>
        hxS e T ((Value.FoldedSpineAlong.append_iff_tuD hw.readback).mp hs).2)

/-- **Across a same-shape rewrite of one binding** (`Env.SynRunG_m402A.same`). -/
theorem Env.SynRunR_m537.same {Ω : Env} (K : Env.SubjKit_m402A S) {i : Nat}
    {b : BC.Binder} {root out x u : Value} {W : PathElems}
    (h : Env.SynRunR_m537 R EC S g dy E Ω) (hget : Ω.bindings[i]? = some (b, root))
    (hw : Write root W x out) (hr : Read root W u)
    (hH : Value.WalkHeadEqTuD u x) (hH' : Value.WalkHeadEqTuD x u)
    (hat : ∀ a, S x [] a → S u [] a)
    (hum : ∀ ℓ β₀ β τ0 τ w, u = .mutBorrow ℓ β₀ β τ0 τ w → dy β₀ →
      ∃ ℓ' β' τ0' τ' w', x = .mutBorrow ℓ' β₀ β' τ0' τ' w') :
    Env.SynRunR_m537 R EC S g dy E (Ω.update i out) := by
  have hwr := Write.reverse_tuD hw hr
  have hrx := hw.readback
  have hlt : i < Ω.bindings.length := (List.getElem?_eq_some_iff.mp hget).1
  intro j b' r P a hj hb hs hg
  rw [Env.bindings_update Ω i out hget] at hb
  by_cases hji : j = i
  · subst hji
    rw [List.getElem?_set_self hlt] at hb
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
    rcases h j b root P a hj hget (K.sameBack hwr hrx hH'.1 hat hs) hg with h1 | h2 | h3
    · exact .inl (Value.FreeP_m402A.write_same h1 hw hr hH hH' hum)
    · exact .inr (.inl (h2.write_same_tuD hw hr hH))
    · exact .inr (.inr h3)
  · rw [List.getElem?_set_ne (Ne.symm hji)] at hb
    exact h j b' r P a hj hb hs hg

end R

/-! ### The soft slots -/

/-- Proof-only (round m537A): **the soft slots at the positions `R` are free or entry-covered**. -/
def Env.SoftR_m537 (R : Nat → Prop) (EC : Path → Prop) (dy : Lifetime → Prop) (Ω : Env) :
    Prop :=
  ∀ (i : Nat) (b : BC.Binder) (root : Value) (P : PathElems) (n : Value),
    R i → Ω.bindings[i]? = some (b, root) → Read root P n → n.SoftSlotC_m210C →
    root.FreeP_m402A dy P ∨ EC ⟨i, P⟩

/-- Proof-only (round m537A): **the run fact at the positions `R`**: `outer_nf_syn`'s run form at the
    dying lifetimes and the soft-slot companion. -/
def Env.RunR_m537 (R : Nat → Prop) (EC : Path → Prop) (dy : Lifetime → Prop) (E Ω : Env) :
    Prop :=
  Env.SynRunR_m537 R EC Value.SubjA_m402A dy dy E Ω ∧ Env.SoftR_m537 R EC dy Ω

section Soft
variable {R : Nat → Prop} {EC : Path → Prop} {dy : Lifetime → Prop}

/-- **The companion fact across the update of one binding by a write**. -/
theorem Env.SoftR_m537.update {Ω : Env} {i : Nat} {b : BC.Binder}
    {root out u x : Value} {W : PathElems}
    (h : Env.SoftR_m537 R EC dy Ω) (hget : Ω.bindings[i]? = some (b, root))
    (hm : Read root W u) (hw : Write root W x out)
    (hxs : R i → ∀ Y n, Read x Y n → n.SoftSlotC_m210C →
      out.FreeP_m402A dy (W ++ Y) ∨ EC ⟨i, W ++ Y⟩) :
    Env.SoftR_m537 R EC dy (Ω.update i out) := by
  intro j b' r P n hj hb hr hn
  rw [Env.bindings_update Ω i out hget] at hb
  have hlt : i < Ω.bindings.length := (List.getElem?_eq_some_iff.mp hget).1
  by_cases hji : j = i
  · subst hji
    rw [List.getElem?_set_self hlt] at hb
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
    by_cases hWP : W <+: P
    · obtain ⟨Y, rfl⟩ := hWP
      obtain ⟨w, hrw, hwn⟩ := Read.split hr
      obtain rfl := Read.det hrw hw.readback
      exact hxs hj Y n hwn hn
    · obtain ⟨n', hrn', hk⟩ := Write.read_not_below_tuD (Write.reverse_tuD hw hm) hr hWP
      rcases hk with rfl | ⟨Z, -, hZ, hwZ⟩
      · rcases h j b root P n' hj hget hrn' hn with h1 | h2
        · exact .inl (h1.write hm hw hWP)
        · exact .inr h2
      · obtain ⟨y, -, hy, -, -⟩ := Write.split (π₀ := Z) (π₁ := [])
          (by rw [List.append_nil]; exact hwZ)
        exact (hn.leaf_m360A hZ hy).elim
  · rw [List.getElem?_set_ne (Ne.symm hji)] at hb
    exact h j b' r P n hj hb hr hn

/-- **The companion fact across the write of a childless node** (`Env.SoftP_m402A.bare`). -/
theorem Env.SoftR_m537.bare {Ω : Env} {i : Nat} {b : BC.Binder}
    {root out u x : Value} {W : PathElems}
    (h : Env.SoftR_m537 R EC dy Ω) (hget : Ω.bindings[i]? = some (b, root))
    (hm : Read root W u) (hw : Write root W x out) (hc : ∀ e, x.childAt e = none)
    (hat : x.SoftSlotC_m210C → u.SoftSlotC_m210C)
    (hum : ∀ ℓ β₀ β τ0 τ w, u = .mutBorrow ℓ β₀ β τ0 τ w → dy β₀ →
      ∃ ℓ' β' τ0' τ' w', x = .mutBorrow ℓ' β₀ β' τ0' τ' w') :
    Env.SoftR_m537 R EC dy (Ω.update i out) := by
  refine h.update hget hm hw fun hi Y n hr hn => ?_
  obtain rfl := Value.noChild_read_m402A hc hr
  obtain rfl := Read.det hr (.base rfl rfl)
  rw [List.append_nil]
  rcases h i b root W u hi hget hm (hat hn) with h1 | h2
  · exact .inl (h1.write_at hm hw hum)
  · exact .inr h2

/-- **The companion fact across a write at a free or entry-covered slot holding no mutable
    borrow.** -/
theorem Env.SoftR_m537.slotWrite {Ω : Env} (hEC : ∀ (π : Path) (Y : PathElems), EC π → EC (π ++ Y))
    {i : Nat} {b : BC.Binder} {root out u x : Value} {W : PathElems}
    (h : Env.SoftR_m537 R EC dy Ω) (hget : Ω.bindings[i]? = some (b, root))
    (hm : Read root W u) (hw : Write root W x out)
    (hu : ∀ ℓ β₀ β τ0 τ w, u ≠ .mutBorrow ℓ β₀ β τ0 τ w)
    (hs : R i → root.FreeP_m402A dy W ∨ EC ⟨i, W⟩) :
    Env.SoftR_m537 R EC dy (Ω.update i out) :=
  h.update hget hm hw fun hi Y _ _ _ =>
    (hs hi).elim (fun hf => .inl (hf.arrival hm hw hu Y)) fun he => .inr (hEC _ Y he)

/-- **The companion fact across a write whose soft slots below its root are free in it.** -/
theorem Env.SoftR_m537.writeGate {Ω : Env} {i : Nat} {b : BC.Binder}
    {root out u x : Value} {W : PathElems}
    (h : Env.SoftR_m537 R EC dy Ω) (hget : Ω.bindings[i]? = some (b, root))
    (hm : Read root W u) (hw : Write root W x out)
    (hbelow : ∀ e Y n, Read x (e :: Y) n → n.SoftSlotC_m210C → x.FreeP_m402A dy (e :: Y))
    (hat : ¬ x.SoftSlotC_m210C) : Env.SoftR_m537 R EC dy (Ω.update i out) := by
  refine h.update hget hm hw fun _ Y n hr hn => ?_
  cases Y with
  | nil => exact absurd (Read.det hr (.base rfl rfl) ▸ hn) hat
  | cons e Y =>
      rcases hbelow e Y n hr hn with hns | hp
      · exact .inl (.inl fun hs =>
          hns ((Value.FoldedSpineAlong.append_iff_tuD hw.readback).mp hs).2)
      · exact .inl (.inr (hp.of_sub hw.readback))

/-- **The companion fact across a same-shape rewrite.** -/
theorem Env.SoftR_m537.same {Ω : Env} {i : Nat} {b : BC.Binder}
    {root out x u : Value} {W : PathElems}
    (h : Env.SoftR_m537 R EC dy Ω) (hget : Ω.bindings[i]? = some (b, root))
    (hw : Write root W x out) (hr : Read root W u)
    (hH : Value.WalkHeadEqTuD u x) (hH' : Value.WalkHeadEqTuD x u)
    (hSo : x.SoftSlotC_m210C → u.SoftSlotC_m210C)
    (hum : ∀ ℓ β₀ β τ0 τ w, u = .mutBorrow ℓ β₀ β τ0 τ w → dy β₀ →
      ∃ ℓ' β' τ0' τ' w', x = .mutBorrow ℓ' β₀ β' τ0' τ' w') :
    Env.SoftR_m537 R EC dy (Ω.update i out) := by
  have hwr := Write.reverse_tuD hw hr
  have hrx := hw.readback
  have hlt : i < Ω.bindings.length := (List.getElem?_eq_some_iff.mp hget).1
  intro j b' r P m hj hb hrm hm
  rw [Env.bindings_update Ω i out hget] at hb
  by_cases hji : j = i
  · subst hji
    rw [List.getElem?_set_self hlt] at hb
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
    have hfree : root.FreeP_m402A dy P ∨ EC ⟨j, P⟩ := by
      obtain ⟨m', hrm', hk⟩ := Write.read_same_tuD hwr hrx hH'.1 hrm
      rcases hk with ⟨-, hmx, hmn⟩ | hmm | ⟨Z, -, hZ, hwZ⟩
      · rw [hmn] at hrm'
        rw [hmx] at hm
        exact h j b root P u hj hget hrm' (hSo hm)
      · rw [hmm] at hrm'
        exact h j b root P m hj hget hrm' hm
      · obtain ⟨y, -, hy, -, -⟩ := Write.split (π₀ := Z) (π₁ := [])
          (by rw [List.append_nil]; exact hwZ)
        exact (hm.leaf_m360A hZ hy).elim
    rcases hfree with h1 | h2
    · exact .inl (Value.FreeP_m402A.write_same h1 hw hr hH hH' hum)
    · exact .inr h2
  · rw [List.getElem?_set_ne (Ne.symm hji)] at hb
    exact h j b' r P m hj hb hrm hm

/-! ### Slots -/

/-- A free or entry-covered slot stays so across a write at a disjoint path. -/
theorem Env.SlotFreeR_m537.envWrite {a Ω₁ : Env} {π_b π_l : Path}
    {x₁ : Value} (h : Env.SlotFreeR_m537 R EC dy a π_l) (hw : EnvWrite a π_b x₁ Ω₁)
    (hdisj : Path.Disjoint π_b π_l) : Env.SlotFreeR_m537 R EC dy Ω₁ π_l := by
  obtain ⟨b, root₀, out, u, hget, hu, hwr, rfl⟩ := EnvWrite.decomp_m360A hw
  intro b' root hi hb
  have hlt : π_b.pos < a.bindings.length := (List.getElem?_eq_some_iff.mp hget).1
  rw [Env.bindings_update a π_b.pos out hget] at hb
  by_cases hp : π_b.pos = π_l.pos
  · rw [← hp, List.getElem?_set_self hlt] at hb
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
    rcases h b root₀ hi (hp ▸ hget) with h1 | h2
    · exact .inl (h1.write hu hwr fun h' => hdisj.1 ⟨hp, h'⟩)
    · exact .inr h2
  · rw [List.getElem?_set_ne hp] at hb
    exact h b' root hi hb

/-- **A slot from the run fact**: a subject of a dying lifetime that is not hidden. -/
theorem Env.RunR_m537.slotAt {E Ω : Env} (h : Env.RunR_m537 R EC dy E Ω) {π : Path} {u : Value}
    {a : Lifetime} (hr : EnvRead Ω π u) (hu : u.SubjA_m402A [] a) (hd : dy a)
    (hh : a ∉ Ω.hidden) (hhE : a ∉ E.hidden) : Env.SlotFreeR_m537 R EC dy Ω π := by
  intro b root hi hb
  cases hr with
  | base hl hrd =>
      have hl' : Ω.lookup π.pos = some root := by simp [Env.lookup, hb]
      rw [hl'] at hl
      cases hl
      rcases h.1 π.pos b root π.projs a hi hb (Value.SubjA_m402A.of_read hrd hu) hd with
          h1 | h2 | h3
      · exact .inl h1
      · exact ((h2.hiddenIn_m360A hb).elim hh hhE).elim
      · exact .inr h3

/-- **A slot from the companion fact**: a soft slot. -/
theorem Env.SoftR_m537.slotAt {Ω : Env} (h : Env.SoftR_m537 R EC dy Ω)
    {π : Path} {u : Value} (hr : EnvRead Ω π u) (hu : u.SoftSlotC_m210C) :
    Env.SlotFreeR_m537 R EC dy Ω π := by
  intro b root hi hb
  cases hr with
  | base hl hrd =>
      have hl' : Ω.lookup π.pos = some root := by simp [Env.lookup, hb]
      rw [hl'] at hl
      cases hl
      exact h π.pos b root π.projs u hi hb hrd hu

end Soft

/-! ### Environment-level forms -/

section EnvForms
variable {R : Nat → Prop} {EC : Path → Prop} {S : Value → PathElems → Lifetime → Prop}
  {g dy : Lifetime → Prop} {E : Env}

theorem Env.SynRunR_m537.envSlot {Ω Ω' : Env} (K : Env.SubjKit_m402A S)
    (hEC : ∀ (π : Path) (Y : PathElems), EC π → EC (π ++ Y)) {π : Path} {x u : Value}
    (h : Env.SynRunR_m537 R EC S g dy E Ω) (hr : EnvRead Ω π u) (hw : EnvWrite Ω π x Ω')
    (hu : ∀ ℓ β₀ β τ0 τ w, u ≠ .mutBorrow ℓ β₀ β τ0 τ w) (hs : Env.SlotFreeR_m537 R EC dy Ω π) :
    Env.SynRunR_m537 R EC S g dy E Ω' := by
  obtain ⟨b, root, out, hget, hu', hwr, rfl⟩ := EnvWrite.decompR_m360A hr hw
  exact h.slotWrite K hEC hget hu' hwr hu fun hi => hs b root hi hget

theorem Env.SynRunR_m537.envLeaf {Ω Ω' : Env} (K : Env.SubjKit_m402A S) {π : Path} {x : Value}
    (h : Env.SynRunR_m537 R EC S g dy E Ω) (hw : EnvWrite Ω π x Ω')
    (hxS : ∀ e Y, ¬ x.FoldedSpineAlong (e :: Y)) (hxL : ∀ a, ¬ S x [] a) :
    Env.SynRunR_m537 R EC S g dy E Ω' := by
  obtain ⟨b, root, out, u, hget, hu, hwr, rfl⟩ := EnvWrite.decomp_m360A hw
  exact h.leaf K hget hu hwr hxS hxL

theorem Env.SynRunR_m537.envGate {Ω Ω' : Env} (K : Env.SubjKit_m402A S) {π : Path} {x u : Value}
    (h : Env.SynRunR_m537 R EC S g dy E Ω) (hr : EnvRead Ω π u) (hw : EnvWrite Ω π x Ω')
    (hbelow : ∀ e Y a, S x (e :: Y) a → x.FreeP_m402A dy (e :: Y))
    (hat : ∀ a, S x [] a → S u [] a)
    (hum : ∀ ℓ β₀ β τ0 τ w, u = .mutBorrow ℓ β₀ β τ0 τ w → dy β₀ →
      ∃ ℓ' β' τ0' τ' w', x = .mutBorrow ℓ' β₀ β' τ0' τ' w') :
    Env.SynRunR_m537 R EC S g dy E Ω' := by
  obtain ⟨b, root, out, hget, hu, hwr, rfl⟩ := EnvWrite.decompR_m360A hr hw
  exact h.writeGate K hget hu hwr hbelow hat hum

theorem Env.SynRunR_m537.envSame {Ω Ω' : Env} (K : Env.SubjKit_m402A S) {π : Path} {x u : Value}
    (h : Env.SynRunR_m537 R EC S g dy E Ω) (hr : EnvRead Ω π u) (hw : EnvWrite Ω π x Ω')
    (hH : Value.WalkHeadEqTuD u x) (hH' : Value.WalkHeadEqTuD x u)
    (hat : ∀ a, S x [] a → S u [] a)
    (hum : ∀ ℓ β₀ β τ0 τ w, u = .mutBorrow ℓ β₀ β τ0 τ w → dy β₀ →
      ∃ ℓ' β' τ0' τ' w', x = .mutBorrow ℓ' β₀ β' τ0' τ' w') :
    Env.SynRunR_m537 R EC S g dy E Ω' := by
  obtain ⟨b, root, out, hget, hu, hwr, rfl⟩ := EnvWrite.decompR_m360A hr hw
  exact h.same K hget hwr hu hH hH' hat hum

theorem Env.SoftR_m537.envSlot {Ω Ω' : Env}
    (hEC : ∀ (π : Path) (Y : PathElems), EC π → EC (π ++ Y)) {π : Path} {x u : Value}
    (h : Env.SoftR_m537 R EC dy Ω) (hr : EnvRead Ω π u) (hw : EnvWrite Ω π x Ω')
    (hu : ∀ ℓ β₀ β τ0 τ w, u ≠ .mutBorrow ℓ β₀ β τ0 τ w) (hs : Env.SlotFreeR_m537 R EC dy Ω π) :
    Env.SoftR_m537 R EC dy Ω' := by
  obtain ⟨b, root, out, hget, hu', hwr, rfl⟩ := EnvWrite.decompR_m360A hr hw
  exact h.slotWrite hEC hget hu' hwr hu fun hi => hs b root hi hget

theorem Env.SoftR_m537.envBare {Ω Ω' : Env} {π : Path} {x u : Value}
    (h : Env.SoftR_m537 R EC dy Ω) (hr : EnvRead Ω π u) (hw : EnvWrite Ω π x Ω')
    (hc : ∀ e, x.childAt e = none) (hat : x.SoftSlotC_m210C → u.SoftSlotC_m210C)
    (hum : ∀ ℓ β₀ β τ0 τ w, u = .mutBorrow ℓ β₀ β τ0 τ w → dy β₀ →
      ∃ ℓ' β' τ0' τ' w', x = .mutBorrow ℓ' β₀ β' τ0' τ' w') :
    Env.SoftR_m537 R EC dy Ω' := by
  obtain ⟨b, root, out, hget, hu, hwr, rfl⟩ := EnvWrite.decompR_m360A hr hw
  exact h.bare hget hu hwr hc hat hum

theorem Env.SoftR_m537.envLeaf {Ω Ω' : Env} {π : Path} {x : Value}
    (h : Env.SoftR_m537 R EC dy Ω) (hw : EnvWrite Ω π x Ω')
    (hxS : ∀ e Y, ¬ x.FoldedSpineAlong (e :: Y)) (hxs : ¬ x.SoftSlotC_m210C) :
    Env.SoftR_m537 R EC dy Ω' := by
  obtain ⟨b, root, out, u, hget, hu, hwr, rfl⟩ := EnvWrite.decomp_m360A hw
  exact h.writeGate hget hu hwr (fun e Y _ _ _ => .inl (hxS e Y)) hxs

theorem Env.SoftR_m537.envGate {Ω Ω' : Env} {π : Path} {x : Value}
    (h : Env.SoftR_m537 R EC dy Ω) (hw : EnvWrite Ω π x Ω')
    (hbelow : ∀ e Y n, Read x (e :: Y) n → n.SoftSlotC_m210C → x.FreeP_m402A dy (e :: Y))
    (hxs : ¬ x.SoftSlotC_m210C) : Env.SoftR_m537 R EC dy Ω' := by
  obtain ⟨b, root, out, u, hget, hu, hwr, rfl⟩ := EnvWrite.decomp_m360A hw
  exact h.writeGate hget hu hwr hbelow hxs

theorem Env.SoftR_m537.envSame {Ω Ω' : Env} {π : Path} {x u : Value}
    (h : Env.SoftR_m537 R EC dy Ω) (hr : EnvRead Ω π u) (hw : EnvWrite Ω π x Ω')
    (hH : Value.WalkHeadEqTuD u x) (hH' : Value.WalkHeadEqTuD x u)
    (hSo : x.SoftSlotC_m210C → u.SoftSlotC_m210C)
    (hum : ∀ ℓ β₀ β τ0 τ w, u = .mutBorrow ℓ β₀ β τ0 τ w → dy β₀ →
      ∃ ℓ' β' τ0' τ' w', x = .mutBorrow ℓ' β₀ β' τ0' τ' w') :
    Env.SoftR_m537 R EC dy Ω' := by
  obtain ⟨b, root, out, hget, hu, hwr, rfl⟩ := EnvWrite.decompR_m360A hr hw
  exact h.same hget hwr hu hH hH' hSo hum

end EnvForms

/-! ### One step of the End run -/

section Step
variable {R : Nat → Prop} {EC : Path → Prop}

/-- **The run clause across ReorgEnd-EnlargeCyclicSets** (`EnlargeCyclicSets.synRunG_m402A`). -/
theorem EnlargeCyclicSets.synRunR_m537 {G : BC.LftCtx}
    {S : Value → PathElems → Lifetime → Prop} {g dy : Lifetime → Prop} {E Ω Ω' : Env}
    (N : Env.SubjNode_m402A S) (he : EnlargeCyclicSets G Ω Ω')
    (hN : Env.SynRunR_m537 R EC S g dy E Ω) : Env.SynRunR_m537 R EC S g dy E Ω' := by
  have K := N.kit
  induction he with
  | refl => exact hN
  | tail _ hs ih =>
      cases hs with
      | mutable hb hl _ _ hw₁ hw₂ =>
          have hl₁ := EnvWrite.enlargeMut_loan_read hb hl hw₁
          exact (ih.envLeaf K hw₁ (fun _ _ h => by simp [Value.FoldedSpineAlong] at h)
            fun _ => N.none rfl rfl).envGate K hl₁ hw₂
            (Value.noChild_free_m402A (fun e => by
              cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl))
            (fun _ hx => absurd hx (N.none rfl rfl)) fun _ _ _ _ _ _ he => by cases he
      | reserved hl hb _ _ hw₁ hw₂ =>
          have hb₁ := EnvWrite.enlargeRes_borrow_read hl hb hw₁
          exact (ih.envSame K hl hw₁ Value.headEq_cyclicResLoan_m402A
            Value.headEq_cyclicResLoan_m402A (fun _ hx => N.head Value.SameHead_m402A.crl hx)
            fun _ _ _ _ _ _ he => by cases he).envGate K hb₁ hw₂
            (Value.noChild_free_m402A (fun e => by
              cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl))
            (fun _ hx => absurd hx (N.none rfl rfl)) fun _ _ _ _ _ _ he => by cases he

/-- **One step of the End run keeps the V1 clauses at the positions `R`** (any subject kind with
    its node facts `N`, any gate and chain environment), given the run fact of the End's own
    context at the step's source (the free or entry-covered slots). -/
theorem DirectReorgEnd.synRunR_m537 {Δ : TyVarCtx} {G : BC.LftCtx}
    (hEC : ∀ (π : Path) (Y : PathElems), EC π → EC (π ++ Y))
    {S : Value → PathElems → Lifetime → Prop} {g : Lifetime → Prop} {E E' a b : Env}
    (N : Env.SubjNode_m402A S) (h : DirectReorgEnd D Δ G a b)
    (hdy : ∀ α₀, α₀ ∉ G.live → α₀ ∉ a.hidden ∧ α₀ ∉ E.hidden)
    (hR : Env.RunR_m537 R EC (· ∉ G.live) E a)
    (hN : Env.SynRunR_m537 R EC S g (· ∉ G.live) E' a) :
    Env.SynRunR_m537 R EC S g (· ∉ G.live) E' b := by
  have K := N.kit
  have hdead : ∀ {α₀ : Lifetime}, BC.LftDead G (some α₀) → α₀ ∉ a.hidden ∧ α₀ ∉ E.hidden :=
    fun hd => hdy _ (Env.notLive_of_dead_m360A hd)
  cases h with
  | deadMutBorrow _ hw =>
      exact hN.envLeaf K hw (fun _ _ h => by simp [Value.FoldedSpineAlong] at h)
        fun _ => N.none rfl rfl
  | pinnedMutBorrowReset _ _ hw =>
      exact hN.envLeaf K hw (fun _ _ h => by simp [Value.FoldedSpineAlong] at h)
        fun _ => N.none rfl rfl
  | deadShrBorrow _ hw =>
      exact hN.envLeaf K hw (fun _ _ h => by simp [Value.FoldedSpineAlong] at h)
        fun _ => N.none rfl rfl
  | shrBorrowKeep _ _ _ hw =>
      exact hN.envLeaf K hw (fun _ _ h => by simp [Value.FoldedSpineAlong] at h)
        fun _ => N.none rfl rfl
  | shrBorrowKill _ _ hw =>
      exact hN.envLeaf K hw (fun _ _ h => by simp [Value.FoldedSpineAlong] at h)
        fun _ => N.none rfl rfl
  | shrLoan hr _ hw =>
      exact hN.envSame K hr hw Value.headEq_shrLoan_m402A Value.headEq_shrLoan_m402A
        (fun _ hx => absurd hx (N.none rfl rfl)) fun _ _ _ _ _ _ he => by cases he
  | mutBorrowKeep hr _ _ hw =>
      exact hN.envSame K hr hw Value.walkHeadEq_mutBorrow_tuD Value.walkHeadEq_mutBorrow_tuD
        (fun _ hx => N.head Value.SameHead_m402A.mb hx) fun _ _ _ _ _ _ he _ => by
          simp only [Value.mutBorrow.injEq] at he
          obtain ⟨rfl, rfl, -⟩ := he
          exact ⟨_, _, _, _, _, rfl⟩
  | mutBorrowKill _ hl hdisj hdα _ hw₁ _ _ _ hw₂ =>
      have h₁ := hN.envLeaf K hw₁ (fun _ _ h => by simp [Value.FoldedSpineAlong] at h)
        fun _ => N.none rfl rfl
      exact h₁.envSlot K hEC ((EnvWrite.read_disjoint hw₁ hdisj).mpr hl) hw₂
        (fun _ _ _ _ _ _ he => by cases he)
        ((hR.slotAt hl (.inl (.inl (.inl (.inl ⟨_, _, _, _, _, .base rfl rfl⟩))))
          (Env.notLive_of_dead_m360A hdα) (hdead hdα).1 (hdead hdα).2).envWrite hw₁ hdisj)
  | virtualMutLoan hl hdα _ _ _ _ hw =>
      exact hN.envSlot K hEC hl hw (fun _ _ _ _ _ _ he => by cases he)
        (hR.slotAt hl (.inl (.inl (.inl (.inr ⟨_, _, _, _, .base rfl rfl⟩))))
          (Env.notLive_of_dead_m360A hdα) (hdead hdα).1 (hdead hdα).2)
  | fakeMutLoan hr _ hw =>
      exact hN.envSame K hr hw Value.headEq_fakeMutLoan_m402A Value.headEq_fakeMutLoan_m402A
        (fun _ hx => absurd hx (N.none rfl rfl)) fun _ _ _ _ _ _ he => by cases he
  | cyclicMutBorrowKeep _ hw =>
      exact hN.envLeaf K hw (fun _ _ h => by simp [Value.FoldedSpineAlong] at h)
        fun _ => N.none rfl rfl
  | cyclicMutLoan hr _ hw =>
      exact hN.envGate K hr hw (Value.noChild_free_m402A (fun e => by
          cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl))
        (fun _ hx => absurd hx (N.none rfl rfl)) fun _ _ _ _ _ _ he => by cases he
  | mutBorrowCyclic _ _ _ _ _ hw =>
      exact hN.envLeaf K hw (fun _ _ h => by simp [Value.FoldedSpineAlong] at h)
        fun _ => N.none rfl rfl
  | pinnedMutBorrowKill _ hl hdisj hdα _ hw₁ _ _ _ hw₂ =>
      have h₁ := hN.envLeaf K hw₁ (fun _ _ h => by simp [Value.FoldedSpineAlong] at h)
        fun _ => N.none rfl rfl
      exact h₁.envSlot K hEC ((EnvWrite.read_disjoint hw₁ hdisj).mpr hl) hw₂
        (fun _ _ _ _ _ _ he => by cases he)
        ((hR.slotAt hl (.inl (.inl (.inl (.inl ⟨_, _, _, _, _, .base rfl rfl⟩))))
          (Env.notLive_of_dead_m360A hdα) (hdead hdα).1 (hdead hdα).2).envWrite hw₁ hdisj)
  | pinnedMutBorrowCyclic _ _ _ _ _ hw =>
      exact hN.envLeaf K hw (fun _ _ h => by simp [Value.FoldedSpineAlong] at h)
        fun _ => N.none rfl rfl
  | cyclicMutBorrow _ hl hdisj hw₁ _ _ _ hw₂ =>
      have h₁ := hN.envLeaf K hw₁ (fun _ _ h => by simp [Value.FoldedSpineAlong] at h)
        fun _ => N.none rfl rfl
      exact h₁.envSlot K hEC ((EnvWrite.read_disjoint hw₁ hdisj).mpr hl) hw₂
        (fun _ _ _ _ _ _ he => by cases he)
        ((hR.2.slotAt hl (.inl ⟨_, _, _, _, _, _, rfl⟩)).envWrite hw₁ hdisj)
  | resBorrowKeep hr _ _ hw =>
      exact hN.envGate K hr hw (Value.noChild_free_m402A (fun e => by
          cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl))
        (fun _ hx => N.head Value.SameHead_m402A.rb hx) fun _ _ _ _ _ _ he => by cases he
  | @resBorrowActivate π_l π_b π_src res_l res_b vis vis' ℓ α₀ α_b β₀ β'_l α_l β_b β_l τ_p_l
      τ_f_l τ_p_b τ_f_b_0 τ_f_b τ_s_l τ_s_b v_c v_p v_b v'_b v_l v'_l v''_l v_src Ω₁ P_src Α_b
      hl hb hdα hdisj _ _ _ hvb hv'b _ _ _ _ _ hw₁ hw₂ =>
      have hsub : (Value.resLoan res_l ℓ α₀ α_l τ_p_l v_c vis β₀ β_l τ_f_l τ_s_l).SubjA_m402A
          [] α₀ := by
        cases res_l with
        | true => exact .inl (.inl (.inr ⟨ℓ, α₀, α_l, τ_p_l, v_c, vis, β₀, β_l, τ_f_l, τ_s_l,
            .base rfl rfl, .inl rfl⟩))
        | false => exact .inl (.inr (.inl ⟨ℓ, α_l, τ_p_l, v_c, vis, β₀, β_l, τ_f_l, τ_s_l,
            .base rfl rfl⟩))
      have h₁ := hN.envSlot K hEC hl hw₁ (fun _ _ _ _ _ _ he => by cases he)
        (hR.slotAt hl hsub (Env.notLive_of_dead_m360A hdα) (hdead hdα).1 (hdead hdα).2)
      have hb₁ := (EnvWrite.read_disjoint hw₁ hdisj).mpr hb
      cases res_b with
      | false =>
          rw [if_neg Bool.false_ne_true] at hv'b
          subst hv'b
          exact h₁.envSlot K hEC hb₁ hw₂ (fun _ _ _ _ _ _ he => by cases he)
            ((hR.2.slotAt hb (.inr (.inr ⟨_, _, _, _, _, _, _, _, _, rfl⟩))).envWrite hw₁ hdisj)
      | true =>
          rw [if_pos rfl] at hv'b
          subst hv'b hvb
          by_cases hβ : β₀ = α₀
          · subst hβ
            exact h₁.envGate K hb₁ hw₂
              (fun e Y _ _ => Value.arbMb_free_m402A (Env.notLive_of_dead_m360A hdα) e Y)
              (fun _ hx => absurd hx (N.none rfl rfl)) fun _ _ _ _ _ _ he => by cases he
          · exact h₁.envSlot K hEC hb₁ hw₂ (fun _ _ _ _ _ _ he => by cases he)
              ((hR.slotAt hb (.inr ⟨true, ℓ, α_b, τ_p_b, τ_s_b, β₀, β_b, τ_f_b_0, τ_f_b,
                .base rfl rfl, hβ⟩) (Env.notLive_of_dead_m360A hdα) (hdead hdα).1
                (hdead hdα).2).envWrite hw₁ hdisj)
  | @resBorrowCyclic π_l Pi_b res_l res_b vis vis' ℓ Α_c α₀ α_b β₀ β'_l α_l β_b β_l τ_p_l τ_f_l
      τ_p_b τ_f_b_0 τ_f_b τ_s_l τ_s_b v_c v'_c v_b v'_b v_l v'_l v''_l hl _ hdα _ _ _ _ _ _ _ _
      hw =>
      have hsub : (Value.resLoan res_l ℓ α₀ α_l τ_p_l v_c vis β₀ β_l τ_f_l τ_s_l).SubjA_m402A
          [] α₀ := by
        cases res_l with
        | true => exact .inl (.inl (.inr ⟨ℓ, α₀, α_l, τ_p_l, v_c, vis, β₀, β_l, τ_f_l, τ_s_l,
            .base rfl rfl, .inl rfl⟩))
        | false => exact .inl (.inr (.inl ⟨ℓ, α_l, τ_p_l, v_c, vis, β₀, β_l, τ_f_l, τ_s_l,
            .base rfl rfl⟩))
      exact hN.envSlot K hEC hl hw (fun _ _ _ _ _ _ he => by cases he)
        (hR.slotAt hl hsub (Env.notLive_of_dead_m360A hdα) (hdead hdα).1 (hdead hdα).2)
  | @cyclicResBorrow π_l π_b π_src vis ℓ Α_c β₀ β β_b τ_f τ_b_0 τ_b τ_p τs τs' v_c v_p v_src Ω₁
      P_src Α_b hl hb hdisj _ _ _ hw₁ hw₂ =>
      have h₁ := hN.envGate K hl hw₁ (Value.noChild_free_m402A (fun e => by
          cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl))
        (fun _ hx => N.head Value.SameHead_m402A.ml_crl hx) fun _ _ _ _ _ _ he => by cases he
      exact h₁.envSlot K hEC ((EnvWrite.read_disjoint hw₁ hdisj).mpr hb) hw₂
        (fun _ _ _ _ _ _ he => by cases he)
        ((hR.2.slotAt hb (.inr (.inl ⟨_, _, _, _, _, _, _, _, rfl⟩))).envWrite hw₁ hdisj)
  | cyclicResBorrowMutReturn hl _ hβ₀ _ _ _ _ _ _ _ hw =>
      exact hN.envSlot K hEC hl hw (fun _ _ _ _ _ _ he => by cases he)
        (hR.slotAt hl (.inl (.inr (.inr ⟨_, _, _, _, _, _, _, .base rfl rfl⟩)))
          (Env.notLive_of_dead_m360A hβ₀) (hdead hβ₀).1 (hdead hβ₀).2)
  | cyclicResBorrowKeep hr _ _ hw =>
      exact hN.envGate K hr hw (Value.noChild_free_m402A (fun e => by
          cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl))
        (fun _ hx => absurd hx (N.none rfl rfl)) fun _ _ _ _ _ _ he => by cases he
  | activatedResBorrow hr _ _ hw =>
      exact hN.envSame K hr hw Value.headEq_activatedResBorrow_tuD.1
        Value.headEq_activatedResBorrow_tuD.1 (fun _ hx => absurd hx (N.none rfl rfl))
        fun _ _ _ _ _ _ he => by cases he
  | resLoanKeep hr _ _ hw =>
      exact hN.envSame K hr hw Value.headEq_resLoan_tuD.1 Value.headEq_resLoan_tuD.1
        (fun _ hx => N.head Value.SameHead_m402A.rl hx) fun _ _ _ _ _ _ he => by cases he
  | activatedResLoan hr _ _ hw =>
      exact hN.envSame K hr hw Value.headEq_activatedResLoan_tuD.1
        Value.headEq_activatedResLoan_tuD.1 (fun _ hx => absurd hx (N.none rfl rfl))
        fun _ _ _ _ _ _ he => by cases he
  | enlargeCyclicSets he => exact EnlargeCyclicSets.synRunR_m537 N he hN

/-- **One step of the End run keeps the soft-slot companion at the positions `R`**, given the run
    fact at the step's source. -/
theorem DirectReorgEnd.softR_m537 {Δ : TyVarCtx} {G : BC.LftCtx}
    (hEC : ∀ (π : Path) (Y : PathElems), EC π → EC (π ++ Y)) {E a b : Env}
    (h : DirectReorgEnd D Δ G a b)
    (hdy : ∀ α₀, α₀ ∉ G.live → α₀ ∉ a.hidden ∧ α₀ ∉ E.hidden)
    (hR : Env.RunR_m537 R EC (· ∉ G.live) E a) : Env.SoftR_m537 R EC (· ∉ G.live) b := by
  have hdead : ∀ {α₀ : Lifetime}, BC.LftDead G (some α₀) → α₀ ∉ a.hidden ∧ α₀ ∉ E.hidden :=
    fun hd => hdy _ (Env.notLive_of_dead_m360A hd)
  have hS := hR.2
  cases h with
  | deadMutBorrow _ hw =>
      exact hS.envLeaf hw (fun _ _ h => by simp [Value.FoldedSpineAlong] at h)
        (Value.not_softC_m284A rfl)
  | pinnedMutBorrowReset _ _ hw =>
      exact hS.envLeaf hw (fun _ _ h => by simp [Value.FoldedSpineAlong] at h)
        (Value.not_softC_m284A rfl)
  | deadShrBorrow _ hw =>
      exact hS.envLeaf hw (fun _ _ h => by simp [Value.FoldedSpineAlong] at h)
        (Value.not_softC_m284A rfl)
  | shrBorrowKeep _ _ _ hw =>
      exact hS.envLeaf hw (fun _ _ h => by simp [Value.FoldedSpineAlong] at h)
        (Value.not_softC_m284A rfl)
  | shrBorrowKill _ _ hw =>
      exact hS.envLeaf hw (fun _ _ h => by simp [Value.FoldedSpineAlong] at h)
        (Value.not_softC_m284A rfl)
  | shrLoan hr _ hw =>
      exact hS.envSame hr hw Value.headEq_shrLoan_m402A Value.headEq_shrLoan_m402A
        (fun hx => absurd hx (Value.not_softC_m284A rfl)) fun _ _ _ _ _ _ he => by cases he
  | mutBorrowKeep hr _ _ hw =>
      exact hS.envSame hr hw Value.walkHeadEq_mutBorrow_tuD Value.walkHeadEq_mutBorrow_tuD
        (fun hx => absurd hx (Value.not_softC_m284A rfl)) fun _ _ _ _ _ _ he _ => by
          simp only [Value.mutBorrow.injEq] at he
          obtain ⟨rfl, rfl, -⟩ := he
          exact ⟨_, _, _, _, _, rfl⟩
  | mutBorrowKill _ hl hdisj hdα _ hw₁ _ _ _ hw₂ =>
      have h₁ := hS.envLeaf hw₁ (fun _ _ h => by simp [Value.FoldedSpineAlong] at h)
        (Value.not_softC_m284A rfl)
      exact h₁.envSlot hEC ((EnvWrite.read_disjoint hw₁ hdisj).mpr hl) hw₂
        (fun _ _ _ _ _ _ he => by cases he)
        ((hR.slotAt hl (.inl (.inl (.inl (.inl ⟨_, _, _, _, _, .base rfl rfl⟩))))
          (Env.notLive_of_dead_m360A hdα) (hdead hdα).1 (hdead hdα).2).envWrite hw₁ hdisj)
  | virtualMutLoan hl hdα _ _ _ _ hw =>
      exact hS.envSlot hEC hl hw (fun _ _ _ _ _ _ he => by cases he)
        (hR.slotAt hl (.inl (.inl (.inl (.inr ⟨_, _, _, _, .base rfl rfl⟩))))
          (Env.notLive_of_dead_m360A hdα) (hdead hdα).1 (hdead hdα).2)
  | fakeMutLoan hr _ hw =>
      exact hS.envSame hr hw Value.headEq_fakeMutLoan_m402A Value.headEq_fakeMutLoan_m402A
        (fun hx => absurd hx (Value.not_softC_m284A rfl)) fun _ _ _ _ _ _ he => by cases he
  | cyclicMutBorrowKeep _ hw =>
      exact hS.envLeaf hw (fun _ _ h => by simp [Value.FoldedSpineAlong] at h)
        (Value.not_softC_m284A rfl)
  | cyclicMutLoan hr _ hw =>
      exact hS.envBare hr hw (fun e => by
          cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
        (fun _ => .inl ⟨_, _, _, _, _, _, rfl⟩) fun _ _ _ _ _ _ he => by cases he
  | mutBorrowCyclic _ _ _ _ _ hw =>
      exact hS.envLeaf hw (fun _ _ h => by simp [Value.FoldedSpineAlong] at h)
        (Value.not_softC_m284A rfl)
  | pinnedMutBorrowKill _ hl hdisj hdα _ hw₁ _ _ _ hw₂ =>
      have h₁ := hS.envLeaf hw₁ (fun _ _ h => by simp [Value.FoldedSpineAlong] at h)
        (Value.not_softC_m284A rfl)
      exact h₁.envSlot hEC ((EnvWrite.read_disjoint hw₁ hdisj).mpr hl) hw₂
        (fun _ _ _ _ _ _ he => by cases he)
        ((hR.slotAt hl (.inl (.inl (.inl (.inl ⟨_, _, _, _, _, .base rfl rfl⟩))))
          (Env.notLive_of_dead_m360A hdα) (hdead hdα).1 (hdead hdα).2).envWrite hw₁ hdisj)
  | pinnedMutBorrowCyclic _ _ _ _ _ hw =>
      exact hS.envLeaf hw (fun _ _ h => by simp [Value.FoldedSpineAlong] at h)
        (Value.not_softC_m284A rfl)
  | cyclicMutBorrow _ hl hdisj hw₁ _ _ _ hw₂ =>
      have h₁ := hS.envLeaf hw₁ (fun _ _ h => by simp [Value.FoldedSpineAlong] at h)
        (Value.not_softC_m284A rfl)
      exact h₁.envSlot hEC ((EnvWrite.read_disjoint hw₁ hdisj).mpr hl) hw₂
        (fun _ _ _ _ _ _ he => by cases he)
        ((hS.slotAt hl (.inl ⟨_, _, _, _, _, _, rfl⟩)).envWrite hw₁ hdisj)
  | @resBorrowKeep π res ℓ α₀ α β₀ β τ_p τ_f_0 τ_f τs hr _ _ hw =>
      refine hS.envBare hr hw (fun e => by
          cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
        (fun hs => ?_) fun _ _ _ _ _ _ he => by cases he
      cases res with
      | false => exact .inr (.inr ⟨_, _, _, _, _, _, _, _, _, rfl⟩)
      | true => exact absurd hs (Value.not_softC_m284A rfl)
  | @resBorrowActivate π_l π_b π_src res_l res_b vis vis' ℓ α₀ α_b β₀ β'_l α_l β_b β_l τ_p_l
      τ_f_l τ_p_b τ_f_b_0 τ_f_b τ_s_l τ_s_b v_c v_p v_b v'_b v_l v'_l v''_l v_src Ω₁ P_src Α_b
      hl hb hdα hdisj _ _ _ hvb hv'b _ _ _ _ _ hw₁ hw₂ =>
      have hsub : (Value.resLoan res_l ℓ α₀ α_l τ_p_l v_c vis β₀ β_l τ_f_l τ_s_l).SubjA_m402A
          [] α₀ := by
        cases res_l with
        | true => exact .inl (.inl (.inr ⟨ℓ, α₀, α_l, τ_p_l, v_c, vis, β₀, β_l, τ_f_l, τ_s_l,
            .base rfl rfl, .inl rfl⟩))
        | false => exact .inl (.inr (.inl ⟨ℓ, α_l, τ_p_l, v_c, vis, β₀, β_l, τ_f_l, τ_s_l,
            .base rfl rfl⟩))
      have h₁ := hS.envSlot hEC hl hw₁ (fun _ _ _ _ _ _ he => by cases he)
        (hR.slotAt hl hsub (Env.notLive_of_dead_m360A hdα) (hdead hdα).1 (hdead hdα).2)
      have hb₁ := (EnvWrite.read_disjoint hw₁ hdisj).mpr hb
      cases res_b with
      | false =>
          rw [if_neg Bool.false_ne_true] at hv'b
          subst hv'b
          exact h₁.envSlot hEC hb₁ hw₂ (fun _ _ _ _ _ _ he => by cases he)
            ((hS.slotAt hb (.inr (.inr ⟨_, _, _, _, _, _, _, _, _, rfl⟩))).envWrite hw₁ hdisj)
      | true =>
          rw [if_pos rfl] at hv'b
          subst hv'b hvb
          by_cases hβ : β₀ = α₀
          · subst hβ
            exact h₁.envGate hw₂
              (fun e Y _ _ _ => Value.arbMb_free_m402A (Env.notLive_of_dead_m360A hdα) e Y)
              (Value.not_softC_m284A rfl)
          · exact h₁.envSlot hEC hb₁ hw₂ (fun _ _ _ _ _ _ he => by cases he)
              ((hR.slotAt hb (.inr ⟨true, ℓ, α_b, τ_p_b, τ_s_b, β₀, β_b, τ_f_b_0, τ_f_b,
                .base rfl rfl, hβ⟩) (Env.notLive_of_dead_m360A hdα) (hdead hdα).1
                (hdead hdα).2).envWrite hw₁ hdisj)
  | @resBorrowCyclic π_l Pi_b res_l res_b vis vis' ℓ Α_c α₀ α_b β₀ β'_l α_l β_b β_l τ_p_l τ_f_l
      τ_p_b τ_f_b_0 τ_f_b τ_s_l τ_s_b v_c v'_c v_b v'_b v_l v'_l v''_l hl _ hdα _ _ _ _ _ _ _ _
      hw =>
      have hsub : (Value.resLoan res_l ℓ α₀ α_l τ_p_l v_c vis β₀ β_l τ_f_l τ_s_l).SubjA_m402A
          [] α₀ := by
        cases res_l with
        | true => exact .inl (.inl (.inr ⟨ℓ, α₀, α_l, τ_p_l, v_c, vis, β₀, β_l, τ_f_l, τ_s_l,
            .base rfl rfl, .inl rfl⟩))
        | false => exact .inl (.inr (.inl ⟨ℓ, α_l, τ_p_l, v_c, vis, β₀, β_l, τ_f_l, τ_s_l,
            .base rfl rfl⟩))
      exact hS.envSlot hEC hl hw (fun _ _ _ _ _ _ he => by cases he)
        (hR.slotAt hl hsub (Env.notLive_of_dead_m360A hdα) (hdead hdα).1 (hdead hdα).2)
  | cyclicResBorrow hl hb hdisj _ _ _ hw₁ hw₂ =>
      have h₁ := hS.envGate hw₁ (fun e Y n hr _ => absurd (Value.noChild_read_m402A (fun e' => by
          cases e' with | var | deref | loan | cycle | bot | field | ifThenElse => rfl) hr)
          (List.cons_ne_nil e Y))
        (Value.not_softC_m284A rfl)
      exact h₁.envSlot hEC ((EnvWrite.read_disjoint hw₁ hdisj).mpr hb) hw₂
        (fun _ _ _ _ _ _ he => by cases he)
        ((hS.slotAt hb (.inr (.inl ⟨_, _, _, _, _, _, _, _, rfl⟩))).envWrite hw₁ hdisj)
  | cyclicResBorrowMutReturn hl _ hβ₀ _ _ _ _ _ _ _ hw =>
      exact hS.envSlot hEC hl hw (fun _ _ _ _ _ _ he => by cases he)
        (hR.slotAt hl (.inl (.inr (.inr ⟨_, _, _, _, _, _, _, .base rfl rfl⟩)))
          (Env.notLive_of_dead_m360A hβ₀) (hdead hβ₀).1 (hdead hβ₀).2)
  | cyclicResBorrowKeep hr _ _ hw =>
      exact hS.envBare hr hw (fun e => by
          cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
        (fun _ => .inr (.inl ⟨_, _, _, _, _, _, _, _, rfl⟩)) fun _ _ _ _ _ _ he => by cases he
  | activatedResBorrow hr _ _ hw =>
      exact hS.envSame hr hw Value.headEq_activatedResBorrow_tuD.1
        Value.headEq_activatedResBorrow_tuD.1 (fun hx => absurd hx (Value.not_softC_m284A rfl))
        fun _ _ _ _ _ _ he => by cases he
  | resLoanKeep hr _ _ hw =>
      exact hS.envSame hr hw Value.headEq_resLoan_tuD.1 Value.headEq_resLoan_tuD.1
        (fun hx => absurd hx (Value.not_softC_m284A rfl)) fun _ _ _ _ _ _ he => by cases he
  | activatedResLoan hr _ _ hw =>
      exact hS.envSame hr hw Value.headEq_activatedResLoan_tuD.1
        Value.headEq_activatedResLoan_tuD.1 (fun hx => absurd hx (Value.not_softC_m284A rfl))
        fun _ _ _ _ _ _ he => by cases he
  | enlargeCyclicSets he =>
      clear hR hdead hdy
      induction he with
      | refl => exact hS
      | tail _ hs ih =>
          cases hs with
          | mutable hb hl _ _ hw₁ hw₂ =>
              have hl₁ := EnvWrite.enlargeMut_loan_read hb hl hw₁
              exact (ih.envLeaf hw₁ (fun _ _ h => by simp [Value.FoldedSpineAlong] at h)
                (Value.not_softC_m284A rfl)).envBare hl₁ hw₂ (fun e => by
                  cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
                (fun _ => .inl ⟨_, _, _, _, _, _, rfl⟩) fun _ _ _ _ _ _ he => by cases he
          | reserved hl hb _ _ hw₁ hw₂ =>
              have hb₁ := EnvWrite.enlargeRes_borrow_read hl hb hw₁
              exact (ih.envSame hl hw₁ Value.headEq_cyclicResLoan_m402A
                Value.headEq_cyclicResLoan_m402A (fun hx => absurd hx (Value.not_softC_m284A rfl))
                fun _ _ _ _ _ _ he => by cases he).envBare hb₁ hw₂ (fun e => by
                  cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
                (fun _ => .inr (.inl ⟨_, _, _, _, _, _, _, _, rfl⟩)) fun _ _ _ _ _ _ he => by
                  cases he

/-- **One step keeps the run fact at the positions `R`.** -/
theorem DirectReorgEnd.runR_m537 {Δ : TyVarCtx} {G : BC.LftCtx}
    (hEC : ∀ (π : Path) (Y : PathElems), EC π → EC (π ++ Y)) {E a b : Env}
    (h : DirectReorgEnd D Δ G a b)
    (hdy : ∀ α₀, α₀ ∉ G.live → α₀ ∉ a.hidden ∧ α₀ ∉ E.hidden)
    (hR : Env.RunR_m537 R EC (· ∉ G.live) E a) : Env.RunR_m537 R EC (· ∉ G.live) E b :=
  ⟨h.synRunR_m537 hEC Env.subjNodeA_m402A hdy hR hR.1, h.softR_m537 hEC hdy hR⟩

/-- **Along the End's checked run**: the run fact and the clauses at the positions `R`. -/
theorem ReorgEnd.Checked.synRunR_m537 {Δ : TyVarCtx} {G : BC.LftCtx}
    (hEC : ∀ (π : Path) (Y : PathElems), EC π → EC (π ++ Y))
    {S : Value → PathElems → Lifetime → Prop} {g : Lifetime → Prop} {E E' Ω Ω' : Env}
    (N : Env.SubjNode_m402A S) (hc : ReorgEnd.Checked D Δ G Ω Ω')
    (hdy : ∀ a, ReorgEnd.Checked D Δ G Ω a → ∀ α₀, α₀ ∉ G.live → α₀ ∉ a.hidden ∧ α₀ ∉ E.hidden)
    (hR : Env.RunR_m537 R EC (· ∉ G.live) E Ω)
    (hN : Env.SynRunR_m537 R EC S g (· ∉ G.live) E' Ω) :
    Env.RunR_m537 R EC (· ∉ G.live) E Ω' ∧ Env.SynRunR_m537 R EC S g (· ∉ G.live) E' Ω' := by
  induction hc with
  | refl => exact ⟨hR, hN⟩
  | tail hprefix hlast ih =>
      obtain ⟨hR₁, hN₁⟩ := ih
      have hs := hlast.2.2.1
      exact ⟨hs.runR_m537 hEC (hdy _ hprefix) hR₁,
        hs.synRunR_m537 hEC N (hdy _ hprefix) hR₁ hN₁⟩

/-- **Across the ending of the hard shared borrows** (leaf writes). -/
theorem ShrEnvEnd.synRunR_m537 {G : BC.LftCtx}
    {S : Value → PathElems → Lifetime → Prop} {g dy : Lifetime → Prop} {E E' Ω Ω' : Env}
    (N : Env.SubjNode_m402A S) (hs : ShrEnvEnd G Ω Ω')
    (hR : Env.RunR_m537 R EC dy E Ω) (hN : Env.SynRunR_m537 R EC S g dy E' Ω) :
    Env.RunR_m537 R EC dy E Ω' ∧ Env.SynRunR_m537 R EC S g dy E' Ω' := by
  induction hs with
  | refl => exact ⟨hR, hN⟩
  | tail _ hst ih =>
      obtain ⟨hR₁, hN₁⟩ := ih
      cases hst with
      | @kill π ℓ α₀ τ₀ α τ _ _ hw =>
          have hxS : ∀ e Y, ¬ (Value.deadShrBorrow none τ₀ τ none).FoldedSpineAlong (e :: Y) :=
            fun e _ h => by
              cases e with
              | var | deref | loan | cycle | bot | field | ifThenElse =>
                simp [Value.FoldedSpineAlong] at h
          exact ⟨⟨hR₁.1.envLeaf Env.subjKitA_m402A hw hxS fun _ => Env.subjNodeA_m402A.none rfl rfl,
            hR₁.2.envLeaf hw hxS (Value.not_softC_m284A rfl)⟩,
            hN₁.envLeaf N.kit hw hxS fun _ => N.none rfl rfl⟩

end Step

/-! ### The entry, the exit -/

/-- **The soft slots at a state with closed cycles, well formed and valid**
    (`Env.SoftP_m402A.entry` at any position). -/
theorem Env.SoftR_m537.entry {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {ad : Bool}
    (R : Nat → Prop) (EC : Path → Prop) (dy : Lifetime → Prop) (hc : Ω.ClosedCycles)
    (hwf : Env.WellFormedAndLive D Δ Γ Ω ad) : Env.SoftR_m537 R EC dy Ω := by
  intro i b root P n _ hb hr hn
  rcases hn with ⟨vis, ℓ, Α_c, α, τ_f, τs, rfl⟩ | ⟨ℓ, Α_c, β₀, β, τ₀, τ, τ_p, τs, rfl⟩ |
      ⟨ℓ, α₀, α, τ_p, τs, β₀, β, τ₀, τ_f, rfl⟩
  · exact .inl (.inl (hc.cml_offSpine_m210C hb hr))
  · exact .inl (.inl (hc.crb_offSpine_m210C hb hr))
  · exfalso
    have hE : EnvRead Ω ⟨i, P⟩ (.resBorrow false ℓ α₀ α τ_p τs β₀ β τ₀ τ_f) :=
      EnvRead.iff_bindings.mpr ⟨_, _, hb, hr⟩
    have hv := hwf.allLive_read_hctx hE
    obtain ⟨Α, hw⟩ := hwf.wellFormed_of_envRead_hctx hE
    simp only [Value.AllValidLifetimes] at hv
    simp only [Value.WellFormed] at hw
    obtain ⟨-, -, -, hdead, -⟩ := hw
    have hα : BC.LftDead (Env.hctx Γ Ω) (some α) := by simpa using hdead
    cases hα with
    | dead he hn => cases he; exact hn hv.2.1
    | emptyDead he => cases he

/-- **The V1 clauses at the positions `R` across the End's runtime part** (the hard shared-borrow
    batch and the checked run), from their plain forms at the End's entry (`hNF`: `outer_nf_syn`'s
    form at the dying lifetimes; `hN`: the carried clause): carried in run form with the pending
    exemption at the dying lifetimes, discharged at the run's end by `noLifetimeFor`. -/
theorem Env.endRunPlainR_m537 {Δ : TyVarCtx} {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω Ω_f : Env} {R : Nat → Prop} {EC : Path → Prop}
    (hEC : ∀ (π : Path) (Y : PathElems), EC π → EC (π ++ Y))
    {S : Value → PathElems → Lifetime → Prop} {g : Lifetime → Prop} {E' : Env}
    (N : Env.SubjNode_m402A S) (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hchecked : ReorgEnd.Checked D Δ (Env.hctx (Γ.kill Alpha) Ω)
      (Ω.endHardShrBorrows (Env.hctx (Γ.kill Alpha) Ω)) Ω_f)
    (hnone : Ω_f.noLifetimeFor (Γ.kill Alpha))
    (hNF : Env.SynPlainR_m537 R EC Value.SubjA_m402A
      (· ∉ (Env.hctx (Γ.kill Alpha) Ω).live) Ω Ω)
    (hN : Env.SynPlainR_m537 R EC S g E' Ω) :
    Env.SynPlainR_m537 R EC S g E' Ω_f := by
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  have hshr := Env.endHardShrBorrows_shr (Γ := Env.hctx (Γ.kill Alpha) Ω)
    (fun _ hα => BC.LftDead.dead rfl hα) Ω
  obtain ⟨hR₁, hN₁⟩ := hshr.synRunR_m537 N
    ⟨Env.SynRunR_m537.of_plain _ hNF, Env.SoftR_m537.entry R EC _ hinv.closedCycles hwf⟩
    (Env.SynRunR_m537.of_plain (· ∉ (Env.hctx (Γ.kill Alpha) Ω).live) hN)
  have hdy : ∀ a, ReorgEnd.Checked D Δ (Env.hctx (Γ.kill Alpha) Ω)
      (Ω.endHardShrBorrows (Env.hctx (Γ.kill Alpha) Ω)) a →
      ∀ α₀, α₀ ∉ (Env.hctx (Γ.kill Alpha) Ω).live → α₀ ∉ a.hidden ∧ α₀ ∉ Ω.hidden :=
    fun a ha α₀ hα => by
      refine ⟨fun hh' => hα ?_, fun hh' => hα ?_⟩
      · have hctxa : Env.hctx (Γ.kill Alpha) a = Env.hctx (Γ.kill Alpha) Ω :=
          ReorgEnd.hctx_eq ((ShrEnvEnd.reorgEnd (D := D) (Δ := Δ) hshr).trans ha.toReorgEnd)
        rw [← hctxa, Env.hctx_live_mem_iff]
        exact .inr hh'
      · exact (Env.hctx_live_mem_iff _ _ _).2 (.inr hh')
  obtain ⟨-, hN₂⟩ := hchecked.synRunR_m537 hEC N hdy hR₁ hN₁
  have hctxf : Env.hctx (Γ.kill Alpha) Ω_f = Env.hctx (Γ.kill Alpha) Ω :=
    ReorgEnd.hctx_eq ((ShrEnvEnd.reorgEnd (D := D) (Δ := Δ) hshr).trans hchecked.toReorgEnd)
  refine hN₂.to_plain fun i b root Q ℓ β₀ β τ0 τ w _ hb hr hd => hd ?_
  rw [← hctxf]
  exact Env.noLifetimeFor_mb_m402A hnone hb hr

/-! ### No pinnable subject outside the entry cover -/

/-- One step of the folded spine: a spine head with a child there (`Value.foldedSpineAlong_single_iff_m443A`,
    restated below the call kit). -/
theorem Value.foldedSpineAlong_single_iff_m537 (v : Value) (e : PathElem) :
    v.FoldedSpineAlong [e] ↔ v.pinSpineHead = true ∧ (v.childAt e).isSome := by
  cases v with
  | lit | var | tuple | variants | mutLoan | mutBorrow | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow
  | pinnedMutBorrow | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow
  | resBorrow | activatedResBorrow | cyclicResBorrow | activatedResLoan | cyclicResLoan | box
  | adt | bot | fnPtr | ifThenElse =>
      cases e with
      | var | deref | loan | cycle | bot | field | ifThenElse =>
          simp [Value.FoldedSpineAlong, Value.pinSpineHead, Value.childAt,
            List.getElem?_eq_some_iff]
  | resLoan res =>
      cases res with
      | true | false =>
          cases e with
          | var | deref | loan | cycle | bot | field | ifThenElse =>
              simp [Value.FoldedSpineAlong, Value.pinSpineHead, Value.childAt]

/-- A node with a child it does not pass on the folded spine, by a non-`var` step, blocks pinning
    for every set of lifetimes (m532I's K2b head, `reports/bc3-wI-m532.md` cp. 2). -/
theorem Value.pinBlocks_of_offHead_m537 {v c : Value} {e : PathElem} (hc : v.childAt e = some c)
    (he : e ≠ .var) (hs : ¬ v.FoldedSpineAlong [e]) (K : Lifetime → Prop) : v.PinBlocks K := by
  have hh : v.pinSpineHead = false := by
    cases hp : v.pinSpineHead with
    | false => rfl
    | true => exact absurd ((Value.foldedSpineAlong_single_iff_m537 v e).mpr
        ⟨hp, by rw [hc]; rfl⟩) hs
  cases v with
  | bot | deadMutBorrow | deadShrBorrow | pinnedMutBorrow | cyclicMutBorrow | cyclicResLoan
  | virtualMutLoan => trivial
  | resLoan res =>
      cases res with
      | false => trivial
      | true => simp [Value.pinSpineHead] at hh
  | var =>
      cases e with
      | var => exact absurd rfl he
      | deref | loan | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc
  | lit | mutLoan | cyclicMutLoan | shrBorrow | resBorrow | cyclicResBorrow | fnPtr =>
      cases e with
      | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc
  | tuple | variants | mutBorrow | fakeMutLoan | shrLoan | box | adt | ifThenElse | activatedResBorrow
  | activatedResLoan => simp [Value.pinSpineHead] at hh

/-- **A read path off the folded spine with no `var` step crosses a node blocking pinning for every
    set of lifetimes**, strictly above its end (m532I's K2b). -/
theorem Value.offSpine_blocked_m537 : ∀ {X : PathElems} {v x : Value}, Read v X x →
    PathElem.var ∉ X → ¬ v.FoldedSpineAlong X →
    ∃ (P₁ : PathElems) (e : PathElem) (P₂ : PathElems) (y : Value),
      X = P₁ ++ e :: P₂ ∧ Read v P₁ y ∧ ∀ K, y.PinBlocks K
  | [], _, _, _, _, hns => absurd trivial hns
  | e :: X, v, x, hr, hv, hns => by
      obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
      have he : e ≠ .var := fun h => hv (h ▸ List.mem_cons_self ..)
      by_cases h1 : v.FoldedSpineAlong [e]
      · have hcs : ¬ c.FoldedSpineAlong X := fun hcs =>
          hns (Value.foldedSpineAlong_cons_iff.mpr ⟨h1, c, hc, hcs⟩)
        obtain ⟨P₁, e', P₂, y, hX, hry, hb⟩ :=
          Value.offSpine_blocked_m537 hrc (fun h => hv (List.mem_cons_of_mem _ h)) hcs
        exact ⟨e :: P₁, e', P₂, y, by rw [hX]; rfl, Read.cons_iff.mpr ⟨c, hc, hry⟩, hb⟩
      · exact ⟨[], e, X, v, rfl, .base rfl rfl, Value.pinBlocks_of_offHead_m537 hc he h1⟩

/-- **The EC-only pinning invariant from the borrow clause at the positions `R`**: a pinnable
    subject is not off the folded spine (a blocker would lie above it), not chain-landed (the fold
    hiding its chain blocks pinning for it), hence entry-covered. -/
theorem Env.SynPlainR_m537.pinInvEC_m537 {R : Nat → Prop} {EC : Path → Prop}
    {g : Lifetime → Prop} {H : Lifetime → Lifetime → Prop} {E s : Env}
    (h : Env.SynPlainR_m537 R EC Value.MbAt_m402A g E s)
    (hH : ∀ α₀ η, (η = α₀ ∨ η ∈ E.chain α₀) → H α₀ η) :
    Env.PinInvEC_m537 R EC g H s := by
  rintro π hR ⟨ℓ, α₀, α, τ_p_0, τ_p, w, hr, hg, hvar, hpin⟩
  obtain ⟨b, root, hb, hrd⟩ := EnvRead.iff_bindings.mp hr
  have hl : s.lookup π.pos = some root := by simp [Env.lookup, hb]
  rcases h π.pos b root π.projs α₀ hR hb ⟨ℓ, α, τ_p_0, τ_p, w, hrd⟩ hg with hns | hch | hec
  · exfalso
    obtain ⟨P₁, e, P₂, y, hX, hry, hblk⟩ := Value.offSpine_blocked_m537 hrd hvar hns
    exact hpin P₁ e P₂ y hX (.base hl hry) (hblk _)
  · exfalso
    obtain ⟨Q, e, S', T, n, αs, τs, υs, ηs, ζ, φ, hP, hrQ, hη⟩ := hch
    refine hpin Q e S' _ hP (.base hl hrQ) ?_
    simp only [Value.PinBlocks, Value.ownHidden, Value.foldInfo]
    rcases hη with hη | ⟨η, hη, hc⟩
    · exact ⟨α₀, hη, hH α₀ α₀ (.inl rfl)⟩
    · exact ⟨η, hη, hH α₀ η (.inr hc)⟩
  · exact hec

/-- **The EC-only pinning invariant across the metadata End** (a subject after it was one before:
    same kinds, same initial lifetime, pin blockers kept; `Env.PinInv_m447A.endLifetimes_m451A`). -/
theorem Env.PinInvEC_m537.endLifetimes_m537 {R : Nat → Prop} {EC : Path → Prop}
    {g : Lifetime → Prop} {H : Lifetime → Lifetime → Prop} {Γk : BC.LftCtx} {Ω Ω' : Env}
    (hJ : Env.PinInvEC_m537 R EC g H Ω) (hend : Env.EndLifetimes D Γk Ω Ω') :
    Env.PinInvEC_m537 R EC g H Ω' := by
  rintro π hR ⟨ℓ, α₀, α, τ_p_0, τ_p, w, hr, hg, hvar, hpin⟩
  obtain ⟨v, hv, hve⟩ := hend.read_right hr
  obtain ⟨τ_p_0', τ_p', w₀, rfl⟩ := Value.EndLifetimes.inv_mb_m149A hve
  refine hJ π hR ⟨ℓ, α₀, α, τ_p_0', τ_p', w₀, hv, hg, hvar, fun P₁ e P₂ y hP hy hb => ?_⟩
  obtain ⟨y', hy', hye⟩ := hend.read_left hy
  exact hpin P₁ e P₂ y' hP hy' (hye.pinBlocks_m149A _ hb)

/-- **The EC-only pinning invariant across the closing drop**, the entry cover read at the
    corresponding source path (`Env.PinInv_m447A.dropDeadHidden_m451A`). -/
theorem Env.PinInvEC_m537.dropDeadHidden_m537 {R : Nat → Prop} {EC : Path → Prop}
    {g : Lifetime → Prop} {H : Lifetime → Lifetime → Prop} {Ω : Env}
    (hJ : Env.PinInvEC_m537 R EC g H Ω) :
    Env.PinInvEC_m537 R (Env.ECDrop_m451A Ω EC) g H Ω.dropDeadHidden := by
  rintro ⟨p, Q⟩ hR ⟨ℓ, α₀, α, τ_p_0, τ_p, w, hr, hg, hvar, hpin⟩
  obtain ⟨root', hl, hrd⟩ : ∃ r, Ω.dropDeadHidden.lookup p = some r ∧
      Read r Q (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) := by
    cases hr with
    | base hl hrd => exact ⟨_, hl, hrd⟩
  have hget : ∃ b r, Ω.bindings[p]? = some (b, r) ∧ root' = r.dropDeadHidden := by
    simp only [Env.lookup, Env.bindings_dropDeadHidden, List.getElem?_map] at hl
    obtain ⟨⟨b, r⟩, hbr, hroot⟩ := Option.map_eq_some_iff.mp
      (Option.map_map _ _ _ ▸ hl)
    exact ⟨b, r, hbr, by simpa using hroot.symm⟩
  obtain ⟨b, r, hbr, rfl⟩ := hget
  have hlr : Ω.lookup p = some r := by simp [Env.lookup, hbr]
  obtain ⟨Q', u', hr', hcorr, hu⟩ := Read.dropDeadHidden_corr Q hrd
  obtain ⟨c', rfl⟩ : ∃ c', u' = .mutBorrow ℓ α₀ α τ_p_0 τ_p c' := by
    rcases hu with hu | ⟨hu, hx⟩
    · exact ⟨w, hu.symm⟩
    · cases u' with
      | mutBorrow =>
          simp only [Value.dropDeadHidden, Value.mutBorrow.injEq] at hu
          obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hu
          exact ⟨_, rfl⟩
      | shrLoan vis ℓ' a w' =>
          cases vis with
          | false =>
            cases a with
            | none => exact absurd rfl (hx ℓ' w')
            | some => simp [Value.dropDeadHidden] at hu
          | true => cases a with | none | some => simp [Value.dropDeadHidden] at hu
      | bot v =>
          cases v with | none | some => simp [Value.dropDeadHidden] at hu
      | _ => simp [Value.dropDeadHidden] at hu
  refine ⟨b, r, Q', hbr, hcorr, hJ ⟨p, Q'⟩ hR ⟨ℓ, α₀, α, τ_p_0, τ_p, c', .base hlr hr', hg,
    hcorr.var_m451A hvar, fun P₁ e P₂ y hP hy hb => ?_⟩⟩
  have hy' : Read r P₁ y := (EnvRead.root_iff_m380A hlr).mp hy
  rcases hcorr.prefix_back_m451A hP hy' with ⟨ℓ', w', rfl⟩ | ⟨A, e', B, y', hQ, hA, hiff⟩
  · exact Value.shrLoanNone_not_pinBlocks_m451A hb
  · exact hpin A e' B y' hQ ((EnvRead.root_iff_m380A hl).mpr hA) ((hiff _).mpr hb)

/-- **The EC-only pinning invariant at the walk's start**, from the End run's exit. -/
theorem ReorgEnd.pinStartEC_m537 {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω_f Ω' : Env} {R : Nat → Prop} {EC : Path → Prop}
    {g : Lifetime → Prop} {H : Lifetime → Lifetime → Prop}
    (hend : Env.EndLifetimes D (Γ.kill Alpha) Ω_f Ω')
    (hJ : Env.PinInvEC_m537 R EC g H Ω_f) :
    Env.PinInvEC_m537 R (Env.ECDrop_m451A Ω' EC) g H Ω'.dropDeadHidden :=
  (hJ.endLifetimes_m537 hend).dropDeadHidden_m537

/-- **The view-pinnable EC-only pinning invariant from the view-borrow clause at the positions `R`**. -/
theorem Env.SynPlainR_m537.pinInvECV_m625A {R : Nat → Prop} {EC : Path → Prop}
    {g : Lifetime → Prop} {H : Lifetime → Lifetime → Prop} {E s : Env}
    (h : Env.SynPlainR_m537 R EC Value.MbViewAt_m625A g E s)
    (hH : ∀ a η, (η = a ∨ η ∈ E.chain a) → H a η) :
    Env.PinInvECV_m625A R EC g H s := by
  rintro π hR ⟨ℓ, α₀, a, τ_p_0, τ_p, w, hr, hg, hvar, hpin⟩
  obtain ⟨b, root, hb, hrd⟩ := EnvRead.iff_bindings.mp hr
  have hl : s.lookup π.pos = some root := by simp [Env.lookup, hb]
  rcases h π.pos b root π.projs a hR hb ⟨ℓ, α₀, τ_p_0, τ_p, w, hrd⟩ hg with hns | hch | hec
  · exfalso
    obtain ⟨P₁, e, P₂, y, hX, hry, hblk⟩ := Value.offSpine_blocked_m537 hrd hvar hns
    exact hpin P₁ e P₂ y hX (.base hl hry) (hblk _)
  · exfalso
    obtain ⟨Q, e, S', T, n, αs, τs, υs, ηs, ζ, φ, hP, hrQ, hη⟩ := hch
    refine hpin Q e S' _ hP (.base hl hrQ) ?_
    simp only [Value.PinBlocks, Value.ownHidden, Value.foldInfo]
    rcases hη with hη | ⟨η, hη, hc⟩
    · exact ⟨a, hη, hH a a (.inl rfl)⟩
    · exact ⟨η, hη, hH a η (.inr hc)⟩
  · exact hec

/-- **The view-pinnable EC-only pinning invariant across the metadata End**. -/
theorem Env.PinInvECV_m625A.endLifetimes_m625A {R : Nat → Prop} {EC : Path → Prop}
    {g : Lifetime → Prop} {H : Lifetime → Lifetime → Prop} {Γk : BC.LftCtx} {Ω Ω' : Env}
    (hJ : Env.PinInvECV_m625A R EC g H Ω) (hend : Env.EndLifetimes D Γk Ω Ω') :
    Env.PinInvECV_m625A R EC g H Ω' := by
  rintro π hR ⟨ℓ, α₀, a, τ_p_0, τ_p, w, hr, hg, hvar, hpin⟩
  obtain ⟨v, hv, hve⟩ := hend.read_right hr
  obtain ⟨τ_p_0', τ_p', w₀, rfl⟩ := Value.EndLifetimes.inv_mb_m149A hve
  refine hJ π hR ⟨ℓ, α₀, a, τ_p_0', τ_p', w₀, hv, hg, hvar, fun P₁ e P₂ y hP hy hb => ?_⟩
  obtain ⟨y', hy', hye⟩ := hend.read_left hy
  exact hpin P₁ e P₂ y' hP hy' (hye.pinBlocks_m149A _ hb)

/-- **The view-pinnable EC-only pinning invariant across the closing drop**. -/
theorem Env.PinInvECV_m625A.dropDeadHidden_m625A {R : Nat → Prop} {EC : Path → Prop}
    {g : Lifetime → Prop} {H : Lifetime → Lifetime → Prop} {Ω : Env}
    (hJ : Env.PinInvECV_m625A R EC g H Ω) :
    Env.PinInvECV_m625A R (Env.ECDrop_m451A Ω EC) g H Ω.dropDeadHidden := by
  rintro ⟨p, Q⟩ hR ⟨ℓ, α₀, a, τ_p_0, τ_p, w, hr, hg, hvar, hpin⟩
  obtain ⟨root', hl, hrd⟩ : ∃ r, Ω.dropDeadHidden.lookup p = some r ∧
      Read r Q (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) := by
    cases hr with
    | base hl hrd => exact ⟨_, hl, hrd⟩
  have hget : ∃ b r, Ω.bindings[p]? = some (b, r) ∧ root' = r.dropDeadHidden := by
    simp only [Env.lookup, Env.bindings_dropDeadHidden, List.getElem?_map] at hl
    obtain ⟨⟨b, r⟩, hbr, hroot⟩ := Option.map_eq_some_iff.mp
      (Option.map_map _ _ _ ▸ hl)
    exact ⟨b, r, hbr, by simpa using hroot.symm⟩
  obtain ⟨b, r, hbr, rfl⟩ := hget
  have hlr : Ω.lookup p = some r := by simp [Env.lookup, hbr]
  obtain ⟨Q', u', hr', hcorr, hu⟩ := Read.dropDeadHidden_corr Q hrd
  obtain ⟨c', rfl⟩ : ∃ c', u' = .mutBorrow ℓ α₀ (some a) τ_p_0 τ_p c' := by
    rcases hu with hu | ⟨hu, hx⟩
    · exact ⟨w, hu.symm⟩
    · cases u' with
      | mutBorrow =>
          simp only [Value.dropDeadHidden, Value.mutBorrow.injEq] at hu
          obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hu
          exact ⟨_, rfl⟩
      | shrLoan vis ℓ' a' w' =>
          cases vis with
          | false =>
            cases a' with
            | none => exact absurd rfl (hx ℓ' w')
            | some => simp [Value.dropDeadHidden] at hu
          | true => cases a' with | none | some => simp [Value.dropDeadHidden] at hu
      | bot v =>
          cases v with | none | some => simp [Value.dropDeadHidden] at hu
      | _ => simp [Value.dropDeadHidden] at hu
  refine ⟨b, r, Q', hbr, hcorr, hJ ⟨p, Q'⟩ hR ⟨ℓ, α₀, a, τ_p_0, τ_p, c', .base hlr hr', hg,
    hcorr.var_m451A hvar, fun P₁ e P₂ y hP hy hb => ?_⟩⟩
  have hy' : Read r P₁ y := (EnvRead.root_iff_m380A hlr).mp hy
  rcases hcorr.prefix_back_m451A hP hy' with ⟨ℓ', w', rfl⟩ | ⟨A, e', B, y', hQ, hA, hiff⟩
  · exact Value.shrLoanNone_not_pinBlocks_m451A hb
  · exact hpin A e' B y' hQ ((EnvRead.root_iff_m380A hl).mpr hA) ((hiff _).mpr hb)

/-- **The view-pinnable EC-only pinning invariant at the walk's start**, from the End run's exit. -/
theorem ReorgEnd.pinStartECV_m625A {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω_f Ω' : Env} {R : Nat → Prop} {EC : Path → Prop}
    {g : Lifetime → Prop} {H : Lifetime → Lifetime → Prop}
    (hend : Env.EndLifetimes D (Γ.kill Alpha) Ω_f Ω')
    (hJ : Env.PinInvECV_m625A R EC g H Ω_f) :
    Env.PinInvECV_m625A R (Env.ECDrop_m451A Ω' EC) g H Ω'.dropDeadHidden :=
  (hJ.endLifetimes_m625A hend).dropDeadHidden_m625A

end BorrowCheck.LLBCA

end
