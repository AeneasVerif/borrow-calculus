module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.MembersUnexposed
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.TrackedUncrossableXEnd
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.SoftSlots
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.EndPhaseChains
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.OuterProt

/-!
# The run-carried soft-slot fact along the End run (round m284A)

Round m284A (item 2 of the m284A prompt; `reports/bc3-wC-m210.md` cp. 2, "not done: the transport of
`Env.SoftSlotsC_m210C` along the run"). The soft slots a give-back writes at (cyclic mutable loans,
cyclic reserved borrows, reserved borrows `res = false`: `Value.SoftSlotC_m210C`) of the named
bindings outside the current frame are landed chain-free at the End's entry
(`Env.SoftSlotsC_m210C.entry`, from the stored `closed_cycles` and well-formedness) and stay so along
the End's runtime cleanup:

* the soft slots are leaves (`Value.SoftSlotC_m210C.childAt_none_m284A`), so a write keeps a soft slot
  not at or below it in place, and its chain-free landing (`Value.LandedFreeD.write_tuD`);
* a soft slot at or below the write is a node of the written value: buried in it
  (`Value.SoftBuried_m284A`: off its folded spines or in its activated content), arrived at a slot
  landed chain-free (the arrival, `Value.LandedFreeD.arrival_tuD`, with the former row
  `Env.P3DTransportOpen.outerSlotRobust` (deleted, round m430A) at a live reservation, as in the P3-N slot write), or a
  same-head rewrite of a soft slot (`Value.ExposedMB.write_back_same_m23`);
* the dying outer loans are threaded alongside (`Env.OuterLoansLandedD.giveBackC_m284A`: the
  landing half of a give-back from the carried fact).

`ReorgEnd.Checked.dyingSoftC_m284A` carries both along a checked run;
`Env.SoftSlotsC_m210C.endEntry_m284A` gives the carried fact at the run's start. With them the End
run's P3-N transport (`Env.TrackedUnexposed.endRun_m229B`) reads `Env.TrackedUnexposed.giveBackC_m210C`
instead of `Env.TrackedUnexposed.giveBack`, and no longer the row
`Env.P3DTransportOpen.softSlotFold` (through `ReorgEnd.Checked.softSlotsLanded`).

Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

variable {D : BC.DeclCtx}

/-! ### Node facts -/

/-- The kind of a soft slot of `Value.SoftSlotC_m210C`, as a boolean on the root constructor. -/
def Value.isSoftC_m284A : Value → Bool
  | .cyclicMutLoan .. => true
  | .cyclicResBorrow .. => true
  | .resBorrow false .. => true
  | _ => false

/-- A soft slot has the soft kind. -/
theorem Value.SoftSlotC_m210C.isSoftC_m284A {n : Value} (h : n.SoftSlotC_m210C) :
    n.isSoftC_m284A = true := by
  rcases h with ⟨_, _, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, _, _, _, rfl⟩ |
      ⟨_, _, _, _, _, _, _, _, _, rfl⟩
  · rfl
  · rfl
  · rfl

/-- A node of another kind is no soft slot. -/
theorem Value.not_softC_m284A {n : Value} (hn : n.isSoftC_m284A = false) :
    ¬ n.SoftSlotC_m210C := fun h => by
  rw [h.isSoftC_m284A] at hn
  exact Bool.noConfusion hn

/-- A soft slot is a leaf. -/
theorem Value.SoftSlotC_m210C.childAt_none_m284A {n : Value} (h : n.SoftSlotC_m210C)
    (e : PathElem) : n.childAt e = none := by
  rcases h with ⟨_, _, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, _, _, _, rfl⟩ |
      ⟨_, _, _, _, _, _, _, _, _, rfl⟩
  · cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl
  · cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl
  · cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl

/-- No folded spine goes below a soft slot. -/
theorem Value.SoftSlotC_m210C.not_spine_m284A {n : Value} (h : n.SoftSlotC_m210C)
    (e : PathElem) (Y : PathElems) : ¬ n.FoldedSpineAlong (e :: Y) := by
  rcases h with ⟨_, _, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, _, _, _, rfl⟩ |
      ⟨_, _, _, _, _, _, _, _, _, rfl⟩
  · simp [Value.FoldedSpineAlong]
  · simp [Value.FoldedSpineAlong]
  · simp [Value.FoldedSpineAlong]

/-- A soft slot holds no live reservation. -/
theorem Value.SoftSlotC_m210C.not_holds_m284A {n : Value} (h : n.SoftSlotC_m210C) :
    ¬ n.HoldsLiveRes := by
  rcases h with ⟨_, _, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, _, _, _, rfl⟩ |
      ⟨_, _, _, _, _, _, _, _, _, rfl⟩
  · exact fun h => h
  · exact fun h => h
  · exact fun h => h

/-- A soft slot is not a link (round m292A). -/
theorem Value.SoftSlotC_m210C.not_link_m292A {n : Value} (h : n.SoftSlotC_m210C) :
    ¬ n.IsLink_m288I := by
  rcases h with ⟨_, _, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, _, _, _, rfl⟩ |
      ⟨_, _, _, _, _, _, _, _, _, rfl⟩
  · exact fun h => h.elim
  · exact fun h => h.elim
  · exact fun h => h.elim

/-- A soft slot is inert for the deep walk. -/
theorem Value.SoftSlotC_m210C.inert_m284A {n : Value} (h : n.SoftSlotC_m210C) : n.InertTuD := by
  rcases h with ⟨_, _, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, _, _, _, rfl⟩ |
      ⟨_, _, _, _, _, _, _, _, _, rfl⟩
  · exact ⟨(fun _ _ _ _ _ h => by cases h), (fun _ h => by cases h),
      (fun _ _ _ _ _ _ h => by cases h), (fun _ h => by cases h),
      (fun _ _ _ _ _ _ _ _ _ h => by cases h), (fun _ _ _ _ _ h => by cases h),
      (fun _ _ _ _ _ _ h => by cases h),
      Value.not_loanAt_tuD (fun _ _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ h => by cases h),
      fun h => h,
      fun _ _ _ _ _ h => by cases h⟩
  · exact ⟨(fun _ _ _ _ _ h => by cases h), (fun _ h => by cases h),
      (fun _ _ _ _ _ _ h => by cases h), (fun _ h => by cases h),
      (fun _ _ _ _ _ _ _ _ _ h => by cases h), (fun _ _ _ _ _ h => by cases h),
      (fun _ _ _ _ _ _ h => by cases h),
      Value.not_loanAt_tuD (fun _ _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ h => by cases h),
      fun h => h,
      fun _ _ _ _ _ h => by cases h⟩
  · exact ⟨(fun _ _ _ _ _ h => by cases h), (fun _ h => by cases h),
      (fun _ _ _ _ _ _ h => by cases h), (fun _ h => by cases h),
      (fun _ _ _ _ _ _ _ _ _ h => by cases h), (fun _ _ _ _ _ h => by cases h),
      (fun _ _ _ _ _ _ h => by cases h),
      Value.not_loanAt_tuD (fun _ _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ h => by cases h),
      fun h => h,
      fun _ _ _ _ _ h => by cases h⟩

/-- Chain-free landing excludes exposure. -/
theorem Value.LandedFreeD.not_exposed_m284A {root : Value} {P : PathElems}
    (h : root.LandedFreeD D P) : ¬ root.ExposedMB D P := by
  rintro ⟨hs, hb, ha⟩
  rcases h with h | h | h
  · exact h hs
  · exact hb h
  · exact ha h

/-- A position that is not exposed is landed chain-free. -/
theorem Value.LandedFreeD.of_not_exposed_m284A {root : Value} {P : PathElems}
    (h : ¬ root.ExposedMB D P) : root.LandedFreeD D P := by
  by_cases hs : root.FoldedSpineAlong P
  · by_cases hb : root.BelowBotD D P
    · exact .inr (.inl hb)
    · by_cases ha : root.InArlArbContent P
      · exact .inr (.inr ha)
      · exact absurd ⟨hs, hb, ha⟩ h
  · exact .inl hs

/-! ### Buried soft slots -/

/-- Proof-only (round m284A): every soft slot inside `x` is off `x`'s folded spines or in its
    activated content (the soft-slot twin of `Value.MBBuried_m53A`). -/
def Value.SoftBuried_m284A (x : Value) : Prop :=
  ∀ (X : PathElems) (n : Value), Read x X n → n.SoftSlotC_m210C →
    ¬ x.FoldedSpineAlong X ∨ x.InArlArbContent X

/-- A node of another kind with no folded spine below it buries every soft slot. -/
theorem Value.SoftBuried_m284A.of_noSpine {x : Value}
    (hxS : ∀ e Y, ¬ x.FoldedSpineAlong (e :: Y)) (hxs : x.isSoftC_m284A = false) :
    x.SoftBuried_m284A := by
  intro X n hr hn
  cases X with
  | nil =>
      obtain rfl := Read.det hr (.base rfl rfl)
      exact absurd hn (Value.not_softC_m284A hxs)
  | cons e Y => exact .inl (hxS e Y)

/-- A conditional choice of two burying values buries. -/
theorem Value.SoftBuried_m284A.ite {c : Bool} {a b : Value} (ha : a.SoftBuried_m284A)
    (hb : b.SoftBuried_m284A) : (if c then a else b).SoftBuried_m284A := by
  split
  · exact ha
  · exact hb

/-- An activated reserved loan buries its soft slots (its content is activated content). -/
theorem Value.softBuried_activatedResLoan_m284A {α : Option Lifetime} {τ_p τ_c : BC.Ty}
    {β : Option Lifetime} {τ_f : BC.Ty} {c : Value} :
    (Value.activatedResLoan α τ_p τ_c β τ_f c).SoftBuried_m284A := by
  intro X n hr hn
  cases X with
  | nil =>
      obtain rfl := Read.det hr (.base rfl rfl)
      exact absurd hn (Value.not_softC_m284A rfl)
  | cons e Y =>
      cases e with
      | loan => exact .inr ⟨[], Y, _, rfl, .base rfl rfl, .inr ⟨_, _, _, _, _, _, rfl⟩⟩
      | var | deref | cycle | bot | field | ifThenElse =>
          exact .inl fun hs => by simp [Value.FoldedSpineAlong] at hs

/-- An activated reserved borrow buries its soft slots. -/
theorem Value.softBuried_activatedResBorrow_m284A {α : Option Lifetime} {τ_p : BC.Ty}
    {β : Option Lifetime} {τ_f : BC.Ty} {c : Value} :
    (Value.activatedResBorrow α τ_p β τ_f c).SoftBuried_m284A := by
  intro X n hr hn
  cases X with
  | nil =>
      obtain rfl := Read.det hr (.base rfl rfl)
      exact absurd hn (Value.not_softC_m284A rfl)
  | cons e Y =>
      cases e with
      | loan => exact .inr ⟨[], Y, _, rfl, .base rfl rfl, .inl ⟨_, _, _, _, _, rfl⟩⟩
      | var | deref | cycle | bot | field | ifThenElse =>
          exact .inl fun hs => by simp [Value.FoldedSpineAlong] at hs

/-- A cyclic reserved loan buries its soft slots (no folded spine passes it). -/
theorem Value.softBuried_cyclicResLoan_m284A {vis : Bool} {ℓ : LoanId} {Α_c : BC.LftSet}
    {β₀ β : Lifetime} {τ_f : BC.Ty} {τs : List BC.Ty} {c : Value} :
    (Value.cyclicResLoan vis ℓ Α_c β₀ β τ_f τs c).SoftBuried_m284A :=
  Value.SoftBuried_m284A.of_noSpine (fun e Y hs => by
    cases e with
    | var | deref | loan | cycle | bot | field | ifThenElse =>
      simp [Value.FoldedSpineAlong] at hs) rfl

/-- A mutable loan buries its soft slots (it has none). -/
theorem Value.softBuried_mutLoan_m284A {vis : Bool} {ℓ : LoanId} {β₀ β : Lifetime} {τ_f : BC.Ty}
    {τs : List BC.Ty} : (Value.mutLoan vis ℓ β₀ β τ_f τs).SoftBuried_m284A :=
  Value.SoftBuried_m284A.of_noSpine (fun e Y hs => by
    cases e with
    | var | deref | loan | cycle | bot | field | ifThenElse =>
      simp [Value.FoldedSpineAlong] at hs) rfl

/-- A fake mutable loan over a burying value buries. -/
theorem Value.SoftBuried_m284A.fakeMutLoan {α : Option Lifetime} {v : Value}
    (h : v.SoftBuried_m284A) : (Value.fakeMutLoan α v).SoftBuried_m284A := by
  intro X n hr hn
  cases X with
  | nil =>
      obtain rfl := Read.det hr (.base rfl rfl)
      exact absurd hn (Value.not_softC_m284A rfl)
  | cons e Y =>
      cases e with
      | loan =>
          obtain ⟨c, hc, hcY⟩ := Read.cons_iff.mp hr
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          rcases h Y n hcY hn with hsp | ⟨Q₀, R, u, hY, hru, hu⟩
          · exact .inl fun hs => hsp (by simpa [Value.FoldedSpineAlong] using hs)
          · exact .inr ⟨.loan :: Q₀, R, u, by rw [hY]; rfl,
              Read.cons_iff.mpr ⟨_, rfl, hru⟩, hu⟩
      | var | deref | cycle | bot | field | ifThenElse =>
          exact .inl fun hs => by simp [Value.FoldedSpineAlong] at hs

/-! ### The write transports -/

/-- **The carried fact across the update of one binding**, from the fact at the new value of that
    binding when it is a named binding outside the current frame (`hback`). -/
theorem Env.SoftSlotsC_m210C.update_m284A {Ω : Env} {p : Nat} {b : BC.Binder}
    {root out : Value} (h : Env.SoftSlotsC_m210C D Ω)
    (hget : Ω.bindings[p]? = some (b, root))
    (hback : ∀ x, b = .named x → Ω.curFrame.bindings.length ≤ p →
      ∀ P n, Read out P n → n.SoftSlotC_m210C → out.LandedFreeD D P) :
    Env.SoftSlotsC_m210C D (Ω.update p out) := by
  intro i x root' P n hi hb hr hn
  rw [Env.curFrame_bindings_length_update] at hi
  rw [Env.bindings_update Ω p out hget] at hb
  by_cases hip : i = p
  · subst hip
    rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp hget).1] at hb
    simp only [Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    exact hback x rfl hi P n hr hn
  · rw [List.getElem?_set_ne (Ne.symm hip)] at hb
    exact h i x root' P n hi hb hr hn

/-- **The value-level core**: a write keeps the soft slots not at or below it in place (they are
    leaves, so not strictly above it either), and their chain-free landing by `hkeep`
    (`Value.LandedFreeD.write_tuD`, or `Value.LandedFreeD.write_slot_m284A` at an arrival), given
    the soft slots of the written value (`hbelow`). -/
theorem Value.softFree_write_m284A {root out x u : Value} {W : PathElems}
    (hfree : ∀ P n, Read root P n → n.SoftSlotC_m210C → root.LandedFreeD D P)
    (hw : Write root W x out) (hu : Read root W u)
    (hkeep : ∀ P n, Read root P n → n.SoftSlotC_m210C → ¬ W <+: P → root.LandedFreeD D P →
      out.LandedFreeD D P)
    (hbelow : ∀ X n, Read x X n → n.SoftSlotC_m210C → out.LandedFreeD D (W ++ X)) :
    ∀ P n, Read out P n → n.SoftSlotC_m210C → out.LandedFreeD D P := by
  intro P n hr hn
  by_cases hWP : W <+: P
  · obtain ⟨X, rfl⟩ := hWP
    obtain ⟨m, hm, hmX⟩ := Read.split hr
    obtain rfl := Read.det hm hw.readback
    exact hbelow X n hmX hn
  · obtain ⟨n', hr', hk⟩ := Write.read_not_below_tuD (Write.reverse_tuD hw hu) hr hWP
    rcases hk with rfl | ⟨Z, -, hZ, hwZ⟩
    · exact hkeep P _ hr' hn hWP (hfree P _ hr' hn)
    · exfalso
      cases Z with
      | nil => exact hZ rfl
      | cons e Z =>
          obtain ⟨c, -, hc, -, -⟩ := Write.cons_tuD hwZ
          rw [hn.childAt_none_m284A e] at hc
          cases hc

/-- **The carried fact across an environment write**, given the soft slots of the written value
    at the written binding (`hbelow`). -/
theorem Env.SoftSlotsC_m210C.envWrite_m284A {Ω Ω' : Env} {π : Path} {x : Value}
    (h : Env.SoftSlotsC_m210C D Ω) (hw : EnvWrite Ω π x Ω')
    (hkeep : ∀ (x' : String) (root out u : Value), Ω.curFrame.bindings.length ≤ π.pos →
      Ω.bindings[π.pos]? = some (.named x', root) → Write root π.projs x out →
      Read root π.projs u →
      ∀ P n, Read root P n → n.SoftSlotC_m210C → ¬ π.projs <+: P → root.LandedFreeD D P →
        out.LandedFreeD D P)
    (hbelow : ∀ (x' : String) (root out u : Value), Ω.curFrame.bindings.length ≤ π.pos →
      Ω.bindings[π.pos]? = some (.named x', root) → Write root π.projs x out →
      Read root π.projs u →
      ∀ X n, Read x X n → n.SoftSlotC_m210C → out.LandedFreeD D (π.projs ++ X)) :
    Env.SoftSlotsC_m210C D Ω' := by
  obtain ⟨p, W⟩ := π
  cases hw with
  | @base root out hl hwr hΩ =>
  obtain ⟨⟨b, root₀⟩, hget, hroot⟩ := Option.map_eq_some_iff.mp hl
  change root₀ = root at hroot
  subst hroot hΩ
  obtain ⟨u, hu⟩ := Write.read_source_tuD hwr
  refine h.update_m284A hget fun x' hb hi => ?_
  subst hb
  exact Value.softFree_write_m284A (fun P n hr hn => h p x' root₀ P n hi hget hr hn) hwr hu
    (hkeep x' root₀ out u hi hget hwr hu) (hbelow x' root₀ out u hi hget hwr hu)

/-- **Across the write of a value burying its soft slots.** -/
theorem Env.SoftSlotsC_m210C.selfWrite_m284A {Ω Ω' : Env} {π : Path} {x : Value}
    (h : Env.SoftSlotsC_m210C D Ω) (hw : EnvWrite Ω π x Ω') (hx : x.SoftBuried_m284A)
    (hxH : ¬ x.HoldsLiveRes := by exact fun h => h) :
    Env.SoftSlotsC_m210C D Ω' := by
  refine h.envWrite_m284A hw
    (fun _ _ _ _ _ _ hwr hu P _ _ _ hWP hP => hP.write_tuD hwr hu hWP fun h => absurd h hxH)
    fun _ _ out _ _ _ hwr _ X n hr hn => ?_
  rcases hx X n hr hn with hsp | ⟨Q₀, R, u, hX, hru, hu⟩
  · exact .inl fun hs => hsp ((Value.FoldedSpineAlong.append_iff_tuD hwr.readback).mp hs).2
  · exact .inr (.inr ⟨π.projs ++ Q₀, R, u, by rw [hX, List.append_assoc],
      hwr.readback.append hru, hu⟩)

/-- **Across the write of a given-back value at a slot landed chain-free** (`hslot`; the twin of
    `Env.TrackedUnexposed.slotWrite`): an arrived soft slot is landed chain-free
    (`Value.LandedFreeD.arrival_tuD`, with the former residue
    `Env.P3DTransportOpen.outerSlotRobust` (deleted, round m430A) at a live reservation until round m328B, now the slot
    premise `hsafe`, `Value.BelowBotD.arrivalT_m328B`). -/
theorem Env.SoftSlotsC_m210C.slotWrite_m284A {Ω Ω' : Env} {π_l : Path} {x : Value}
    (h : Env.SoftSlotsC_m210C D Ω) (hw : EnvWrite Ω π_l x Ω')
    (hslot : ∀ k x root, Call.Env.outOffset (k + 1) Ω ≤ π_l.pos →
      Ω.bindings[π_l.pos]? = some (.named x, root) → root.LandedFreeD D π_l.projs)
    (hsafe : Env.SlotSafeAt_m328B D Ω π_l x) :
    Env.SoftSlotsC_m210C D Ω' := by
  refine h.envWrite_m284A hw
    (fun _ _ _ _ _ _ hwr hu P n hrP hn hWP hP => hP.write_slot_m284A hwr hu hWP
      ⟨n, hrP, hn.not_link_m292A⟩)
    fun x' root out u hi hb hwr hu X n hr _ => ?_
  have h0 : Call.Env.outOffset (0 + 1) Ω ≤ π_l.pos := by
    simp only [Call.Env.outOffset, Nat.add_zero]
    exact hi
  exact (hslot 0 x' root h0 hb).arrival_tuD hwr hu fun hsp hna hbb₀ =>
    Value.BelowBotD.arrivalT_m328B (hsafe 0 x' root h0 hb) hwr ⟨n, hr⟩ hsp hna hbb₀

/-- **Across a same-children node rewrite** (the twin of `Env.TrackedUnexposed.envWrite_same`):
    a soft slot below the rewritten node was there before; one at it is a soft slot rewritten
    (`hK`); their exposure pulls back (`Value.ExposedMB.write_back_same_m23`). -/
theorem Env.SoftSlotsC_m210C.envWrite_same_m284A {Ω Ω' : Env} {π : Path} {u x : Value}
    (h : Env.SoftSlotsC_m210C D Ω) (hr : EnvRead Ω π u) (hw : EnvWrite Ω π x Ω')
    (hc : ∀ e, x.childAt e = u.childAt e)
    (hS : ∀ Y, x.FoldedSpineAlong Y → u.FoldedSpineAlong Y)
    (hK : x.SoftSlotC_m210C → u.SoftSlotC_m210C)
    (hH : Value.WalkHeadEqTuD u x) (hA : Value.AnchorHeadEqTuD u x) :
    Env.SoftSlotsC_m210C D Ω' := by
  have hxH : x.HoldsLiveRes → u.HoldsLiveRes := by
    obtain ⟨-, -, -, -, -, -, -, -, -, hh⟩ := hH
    exact hh.1
  refine h.envWrite_m284A hw (fun x' root _ u' _ hb hwr hu' P _ _ _ hWP hP => ?_)
    fun x' root out u' hi hb hwr hu' X n hrX hn => ?_
  · obtain ⟨b₀, root₀, hb₀, hrd⟩ := EnvRead.iff_bindings.mp hr
    rw [hb] at hb₀
    simp only [Option.some.injEq, Prod.mk.injEq] at hb₀
    obtain ⟨-, rfl⟩ := hb₀
    obtain rfl := Read.det hu' hrd
    exact hP.write_tuD hwr hu' hWP hxH
  obtain ⟨b₀, root₀, hb₀, hrd⟩ := EnvRead.iff_bindings.mp hr
  rw [hb] at hb₀
  simp only [Option.some.injEq, Prod.mk.injEq] at hb₀
  obtain ⟨-, rfl⟩ := hb₀
  obtain rfl := Read.det hu' hrd
  have hold : ∃ n₀, Read root (π.projs ++ X) n₀ ∧ n₀.SoftSlotC_m210C := by
    cases X with
    | nil =>
        obtain rfl := Read.det hrX (.base rfl rfl)
        refine ⟨_, ?_, hK hn⟩
        simpa using hrd
    | cons e Y =>
        obtain ⟨c, hce, hcY⟩ := Read.cons_iff.mp hrX
        rw [hc e] at hce
        exact ⟨n, hrd.append (Read.cons_iff.mpr ⟨c, hce, hcY⟩), hn⟩
  obtain ⟨n₀, hr₀, hn₀⟩ := hold
  have hfree := h π.pos x' root (π.projs ++ X) n₀ hi hb hr₀ hn₀
  exact Value.LandedFreeD.of_not_exposed_m284A fun hx =>
    hfree.not_exposed_m284A (hx.write_back_same_m23 hrd hwr hS hH hA)

/-- **Across the rewrite of a soft slot by a soft slot** (the in-place End rules on cyclic mutable
    loans, cyclic reserved borrows and reserved borrows, and the enlargement of cyclic sets): both
    are inert leaves. -/
theorem Env.SoftSlotsC_m210C.envWrite_soft_m284A {Ω Ω' : Env} {π : Path} {u x : Value}
    (h : Env.SoftSlotsC_m210C D Ω) (hr : EnvRead Ω π u) (hw : EnvWrite Ω π x Ω')
    (hu : u.SoftSlotC_m210C) (hx : x.SoftSlotC_m210C) : Env.SoftSlotsC_m210C D Ω' := by
  have hc : ∀ e, x.childAt e = u.childAt e := fun e => by
    rw [hx.childAt_none_m284A e, hu.childAt_none_m284A e]
  have hs : ∀ e, u.FoldedSpineAlong [e] ↔ x.FoldedSpineAlong [e] := fun e =>
    ⟨fun h' => absurd h' (hu.not_spine_m284A e []), fun h' => absurd h' (hx.not_spine_m284A e [])⟩
  have hhold : x.HoldsLiveRes ↔ u.HoldsLiveRes :=
    ⟨fun h' => absurd h' hx.not_holds_m284A, fun h' => absurd h' hu.not_holds_m284A⟩
  obtain ⟨hH, hA⟩ := Value.headEq_of_inert_m23 hc hs hu.inert_m284A hx.inert_m284A hhold
  refine h.envWrite_same_m284A hr hw hc (fun Y hY => ?_) (fun _ => hu) hH hA
  cases Y with
  | nil => trivial
  | cons e Y => exact absurd hY (hx.not_spine_m284A e Y)

/-- **Across the ending of the hard shared borrows**: leaf writes. -/
theorem Env.SoftSlotsC_m210C.shrEnvEnd_m284A {Γ : LftCtx} {Ω Ω' : Env}
    (h : Env.SoftSlotsC_m210C D Ω) (hs : ShrEnvEnd Γ Ω Ω') : Env.SoftSlotsC_m210C D Ω' := by
  induction hs with
  | refl => exact h
  | tail _ hs ih =>
      cases hs with
      | kill _ _ hw =>
          exact ih.selfWrite_m284A hw (Value.SoftBuried_m284A.of_noSpine (fun e Y hs => by
            cases e with
            | var | deref | loan | cycle | bot | field | ifThenElse =>
              simp [Value.FoldedSpineAlong] at hs) rfl)

/-- **Across `ReorgEnd-EnlargeCyclicSets`**: the borrow (resp. loan) half is a node keeping its
    content, which no folded spine enters; the other half is a soft slot rewritten. -/
theorem Env.SoftSlotsC_m210C.enlargeCyclicSets_m284A {Γ : LftCtx} {Ω Ω' : Env}
    (h : Env.SoftSlotsC_m210C D Ω) (he : EnlargeCyclicSets Γ Ω Ω') :
    Env.SoftSlotsC_m210C D Ω' := by
  induction he with
  | refl => exact h
  | tail _ hs ih =>
      cases hs with
      | mutable hb hl _ _ hw₁ hw₂ =>
          have hl₁ := EnvWrite.enlargeMut_loan_read hb hl hw₁
          exact (ih.selfWrite_m284A hw₁ (Value.SoftBuried_m284A.of_noSpine (fun e Y hs => by
            cases e with
            | var | deref | loan | cycle | bot | field | ifThenElse =>
              simp [Value.FoldedSpineAlong] at hs) rfl)).envWrite_soft_m284A hl₁ hw₂
            (.inl ⟨_, _, _, _, _, _, rfl⟩) (.inl ⟨_, _, _, _, _, _, rfl⟩)
      | reserved hl hb _ _ hw₁ hw₂ =>
          have hb₁ := EnvWrite.enlargeRes_borrow_read hl hb hw₁
          exact (ih.selfWrite_m284A hw₁ Value.softBuried_cyclicResLoan_m284A).envWrite_soft_m284A
            hb₁ hw₂ (.inr (.inl ⟨_, _, _, _, _, _, _, _, rfl⟩))
            (.inr (.inl ⟨_, _, _, _, _, _, _, _, rfl⟩))

/-! ### The give-backs -/

/-- **The carried fact across a give-back** (the case split of
    `Env.TrackedUnexposed.giveBackC_m210C`): the arrivals by `slotWrite_m284A` at a dying hard or
    soft slot (`hdl`) or at a carried soft slot (`hsl`); the in-place reserved changes write values
    burying their soft slots, and the new borrow of ReorgEnd-ReservedBorrow-Activate at `res = false`
    / ReorgEnd-CyclicReservedBorrow arrives at the reserved borrow's soft slot. -/
theorem Env.SoftSlotsC_m210C.giveBack_m284A {Δ : TyVarCtx} {G : BC.LftCtx} {a b : Env}
    (hg : DirectReorgEnd.GiveBack D Δ G a b) (hsl : Env.SoftSlotsC_m210C D a)
    (hdl : Env.DyingOuterLanded D G a) (hG : ∀ α₀, α₀ ∉ G.live → α₀ ∉ a.hidden)
    (hds : Env.DyingOuterSafe_m328B D G a) :
    Env.SoftSlotsC_m210C D b := by
  have hdead : ∀ {Ω₁ : Env} {π : Path} {α : Option Lifetime} {τ₁ τ₂ τ₃ τ₄ : BC.Ty},
      EnvWrite a π (.deadMutBorrow α τ₁ τ₂ τ₃ τ₄ none) Ω₁ → Env.SoftSlotsC_m210C D Ω₁ :=
    fun hw => hsl.selfWrite_m284A hw (Value.SoftBuried_m284A.of_noSpine (fun e Y hs => by
      cases e with
      | var | deref | loan | cycle | bot | field | ifThenElse =>
        simp [Value.FoldedSpineAlong] at hs) rfl)
  cases hg with
  | mutBorrowKill _ hl hdisj hd _ hw₁ _ _ _ hw₂ =>
      exact (hdead hw₁).slotWrite_m284A hw₂ (Env.slot_envWrite_tuD hw₁ hdisj
        (hdl.slot_tuD hG hl (.inl (.inl ⟨_, _, _, _, _, .base rfl rfl⟩)) hd))
        ((hds.slotDead_m328B hl (.inl (.inl (.inl ⟨_, _, _, _, _, .base rfl rfl⟩))) hd).envWrite_m328B hw₁ hdisj hl fun h => h.elim)
  | pinnedMutBorrowKill _ hl hdisj hd _ hw₁ _ _ _ hw₂ =>
      exact (hdead hw₁).slotWrite_m284A hw₂ (Env.slot_envWrite_tuD hw₁ hdisj
        (hdl.slot_tuD hG hl (.inl (.inl ⟨_, _, _, _, _, .base rfl rfl⟩)) hd))
        ((hds.slotDead_m328B hl (.inl (.inl (.inl ⟨_, _, _, _, _, .base rfl rfl⟩))) hd).envWrite_m328B hw₁ hdisj hl fun h => h.elim)
  | virtualMutLoan hl hd _ _ _ _ hw =>
      exact hsl.slotWrite_m284A hw (hdl.slot_tuD hG hl (.inl (.inr ⟨_, _, _, _, .base rfl rfl⟩))
        hd) (hds.slotDead_m328B hl (.inl (.inl (.inr ⟨_, _, _, _, .base rfl rfl⟩))) hd)
  | cyclicMutBorrow _ hl hdisj hw₁ _ _ _ hw₂ =>
      exact (hdead hw₁).slotWrite_m284A hw₂ (Env.slot_envWrite_tuD hw₁ hdisj
        (hsl.slot hl (.inl ⟨_, _, _, _, _, _, rfl⟩))) ((hds.slot_m328B hl trivial).envWrite_m328B hw₁ hdisj hl fun h => h.elim)
  | cyclicResBorrowMutReturn hl _ hβ₀ _ _ _ _ _ _ _ hw =>
      exact hsl.slotWrite_m284A hw (hdl.softSlot_m130I hG hl rfl hβ₀) (hds.slotDead_m328B hl (.inr rfl) hβ₀)
  | resBorrowCyclic _ _ _ _ _ _ _ _ hvl hv'l hv''l hw =>
      subst hvl hv'l hv''l
      exact hsl.selfWrite_m284A hw
        (.ite Value.softBuried_activatedResLoan_m284A
          (.ite (Value.SoftBuried_m284A.fakeMutLoan Value.softBuried_cyclicResLoan_m284A)
            Value.softBuried_cyclicResLoan_m284A)) (Value.not_holds_ite_m284A (fun h => h) (Value.not_holds_ite_m284A (fun h => h) (fun h => h)))
  | resBorrowActivate _ hb _ hdisj _ _ _ hvb hv'b _ _ hvl hv'l hv''l hw₁ hw₂ =>
      subst hvl hv'l hv''l hv'b
      have h₁ := hsl.selfWrite_m284A hw₁
        (.ite Value.softBuried_activatedResLoan_m284A
          (.ite (Value.SoftBuried_m284A.fakeMutLoan Value.softBuried_mutLoan_m284A)
            Value.softBuried_mutLoan_m284A)) (Value.not_holds_ite_m284A (fun h => h) (Value.not_holds_ite_m284A (fun h => h) (fun h => h)))
      split at hw₂
      · exact h₁.selfWrite_m284A hw₂ Value.softBuried_activatedResBorrow_m284A
      · rename_i hres
        have hres' := Bool.eq_false_iff.mpr hres
        subst hres'
        exact h₁.slotWrite_m284A hw₂ (Env.slot_envWrite_tuD hw₁ hdisj
          (hsl.slot hb (.inr (.inr ⟨_, _, _, _, _, _, _, _, _, rfl⟩))) (Value.not_holds_ite_m284A (fun h => h) (Value.not_holds_ite_m284A (fun h => h) (fun h => h))))
          (.of_not_topHolds (by rw [hvb]; exact Value.not_topHolds_m328B (fun h => h) rfl))
  | cyclicResBorrow _ hb hdisj _ _ _ hw₁ hw₂ =>
      exact (hsl.selfWrite_m284A hw₁ Value.softBuried_mutLoan_m284A).slotWrite_m284A hw₂
        (Env.slot_envWrite_tuD hw₁ hdisj (hsl.slot hb (.inr (.inl ⟨_, _, _, _, _, _, _, _, rfl⟩))))
        (.of_not_topHolds (Value.not_topHolds_m328B (fun h => h) rfl))

/-- **The landing half of a give-back from the carried soft-slot fact** (`Env.OuterLoansLandedD.giveBack`
    with `Env.SoftSlotsC_m210C` in place of `Env.BorrowSlotsLanded_m130I`): the borrow written by
    ReorgEnd-ReservedBorrow-Activate at `res = true` is an activated reserved borrow, self-landed. -/
theorem Env.OuterLoansLandedD.giveBackC_m284A {Δ : TyVarCtx} {G : BC.LftCtx}
    {Φ : Nat → Finset Lifetime} {a b : Env}
    (hg : DirectReorgEnd.GiveBack D Δ G a b)
    (h : Env.OuterLoansLandedD D Φ a) (hdl : Env.DyingOuterLanded D G a)
    (hG : ∀ α₀, α₀ ∉ G.live → α₀ ∉ a.hidden) (hsl : Env.SoftSlotsC_m210C D a)
    (hC : Env.ChainSubTuD a b) (hds : Env.DyingOuterSafe_m328B D G a) :
    Env.OuterLoansLandedD D Φ b := by
  have hdeadEnd : ∀ {α : Option Lifetime} {τ₁ τ₂ τ₃ τ₄ : BC.Ty},
      (∀ e Y, ¬ (Value.deadMutBorrow α τ₁ τ₂ τ₃ τ₄ none).FoldedSpineAlong (e :: Y)) ∧
        ∀ β, ¬ (Value.deadMutBorrow α τ₁ τ₂ τ₃ τ₄ none).LoanAt [] β := fun {_ _ _ _ _} =>
    ⟨fun e Y hs => by
      cases e with
      | var | deref | loan | cycle | bot | field | ifThenElse =>
        simp [Value.FoldedSpineAlong] at hs,
     Value.not_loanAt_tuD (fun _ _ _ _ _ _ he => by cases he) (fun _ _ _ _ _ he => by cases he)⟩
  have hIn : Env.OuterLoansLandedIn D Φ a fun _ => a := h
  cases hg with
  | mutBorrowKill _ hl hdisj hdead _ hw₁ _ _ _ hw₂ =>
      refine Env.OuterLoansLandedIn.toD ?_ hC
      exact ((hIn.envWrite_deadEnd hw₁ hdeadEnd.1 hdeadEnd.2).slotWrite hw₂
        ((Env.slot_envWrite_tuD hw₁ hdisj (hdl.slot_tuD hG hl
          (.inl (.inl ⟨_, _, _, _, _, .base rfl rfl⟩)) hdead)))
        ((hds.slotDead_m328B hl (.inl (.inl (.inl ⟨_, _, _, _, _, .base rfl rfl⟩))) hdead).envWrite_m328B hw₁ hdisj hl fun h => h.elim))
  | pinnedMutBorrowKill _ hl hdisj hdead _ hw₁ _ _ _ hw₂ =>
      refine Env.OuterLoansLandedIn.toD ?_ hC
      exact ((hIn.envWrite_deadEnd hw₁ hdeadEnd.1 hdeadEnd.2).slotWrite hw₂
        ((Env.slot_envWrite_tuD hw₁ hdisj (hdl.slot_tuD hG hl
          (.inl (.inl ⟨_, _, _, _, _, .base rfl rfl⟩)) hdead)))
        ((hds.slotDead_m328B hl (.inl (.inl (.inl ⟨_, _, _, _, _, .base rfl rfl⟩))) hdead).envWrite_m328B hw₁ hdisj hl fun h => h.elim))
  | virtualMutLoan hl hdead _ _ _ _ hw =>
      refine Env.OuterLoansLandedIn.toD ?_ hC
      exact hIn.slotWrite hw ((hdl.slot_tuD hG hl
        (.inl (.inr ⟨_, _, _, _, .base rfl rfl⟩)) hdead)) (hds.slotDead_m328B hl (.inl (.inl (.inr ⟨_, _, _, _, .base rfl rfl⟩))) hdead)
  | cyclicMutBorrow _ hl hdisj hw₁ _ _ _ hw₂ =>
      refine Env.OuterLoansLandedIn.toD ?_ hC
      exact ((hIn.envWrite_deadEnd hw₁ hdeadEnd.1 hdeadEnd.2).slotWrite hw₂
        ((Env.slot_envWrite_tuD hw₁ hdisj
          (hsl.slot hl (.inl ⟨_, _, _, _, _, _, rfl⟩)))) ((hds.slot_m328B hl trivial).envWrite_m328B hw₁ hdisj hl fun h => h.elim))
  | @resBorrowCyclic π_l Pi_b res_l res_b vis vis' ℓ Α_c α₀ α_b β₀ β'_l α_l β_b β_l τ_p_l τ_f_l
      τ_p_b τ_f_b_0 τ_f_b τ_s_l τ_s_b v_c v'_c v_b v'_b v_l v'_l v''_l
      hl _ hdead _ _ _ _ _ hvl hv'l hv''l hw =>
      subst hvl hv'l hv''l
      cases res_l with
      | true =>
          exact Env.OuterLoansLandedIn.toD (hIn.selfWrite hw
            Value.selfLanded_activatedResLoan_tuD Value.selfLandedSoft_activatedResLoan_m130I) hC
      | false =>
          exact Env.OuterLoansLandedIn.toD (hIn.slotWrite hw ((hdl.softSlot_m130I hG hl rfl hdead))
            (hds.slotDead_m328B hl (.inr rfl) hdead)) hC
  | @resBorrowActivate π_l π_b π_src res_l res_b vis vis' ℓ α₀ α_b β₀ β'_l α_l β_b β_l τ_p_l
      τ_f_l τ_p_b τ_f_b_0 τ_f_b τ_s_l τ_s_b v_c v_p v_b v'_b v_l v'_l v''_l v_src Ω₁ P_src Α_b
      hl hb hdead hdisj _ _ _ hvb hv'b _ _ hvl hv'l hv''l hw₁ hw₂ =>
      have hIn₁ : Env.OuterLoansLandedIn D Φ Ω₁ fun _ => a := by
        cases res_l with
        | true =>
            subst hv''l
            exact hIn.selfWrite hw₁ Value.selfLanded_activatedResLoan_tuD
              Value.selfLandedSoft_activatedResLoan_m130I
        | false =>
            exact hIn.slotWrite hw₁ ((hdl.softSlot_m130I hG hl rfl hdead))
              (hds.slotDead_m328B hl (.inr rfl) hdead)
      cases res_b with
      | true =>
          subst hv'b
          exact Env.OuterLoansLandedIn.toD (hIn₁.selfWrite hw₂
            Value.selfLanded_activatedResBorrow_tuD
            Value.selfLandedSoft_activatedResBorrow_m130I) hC
      | false =>
          exact Env.OuterLoansLandedIn.toD (hIn₁.slotWrite hw₂ (Env.slot_envWrite_tuD hw₁ hdisj
              (hsl.slot hb (.inr (.inr ⟨_, _, _, _, _, _, _, _, _, rfl⟩)))
              (by
                subst hvl hv'l hv''l
                exact Value.not_holds_ite_m284A (fun h => h)
                  (Value.not_holds_ite_m284A (fun h => h) (fun h => h))))
              (.of_not_topHolds (by
                rw [hv'b, hvb]
                exact Value.not_topHolds_m328B (fun h => h) rfl))) hC
  | @cyclicResBorrow π_l π_b π_src vis ℓ Α_c β₀ β β_b τ_f τ_b_0 τ_b τ_p τs τs' v_c v_p v_src Ω₁
      P_src Α_b hl hb hdisj _ _ _ hw₁ hw₂ =>
      have hslb := (Env.slot_envWrite_tuD hw₁ hdisj (hsl.slot hb (.inr (.inl ⟨_, _, _, _, _, _, _, _,
          rfl⟩))))
      refine Env.OuterLoansLandedIn.toD ((hIn.nodeSwap_m130I hw₁ hl
        (fun _ _ hh => hh) (fun hh => hh) ?_).slotWrite hw₂ hslb (.of_not_topHolds (Value.not_topHolds_m328B (fun h => h) rfl))) hC
      intro X a' hX
      have hX0 : X = [] := by
        obtain ⟨y, hy, -⟩ := hX.split_tuD
        cases X with
        | nil => rfl
        | cons e X =>
            obtain ⟨c, hc, -⟩ := Read.cons_iff.mp hy
            simp [Value.childAt] at hc
      subst hX0
      refine ⟨rfl, ?_⟩
      rcases hX with hX | hX
      · obtain rfl := hX.mutLoan_tuD
        exact .inr (.inr ⟨vis, ℓ, Α_c, β, τ_f, τs, v_c, .base rfl rfl⟩)
      · exact absurd hX Value.not_softLoanAt_mutLoan_m130I
  | cyclicResBorrowMutReturn hl _ hβ₀ _ _ _ _ _ _ _ hw =>
      refine Env.OuterLoansLandedIn.toD ?_ hC
      exact hIn.slotWrite hw ((hdl.softSlot_m130I hG hl rfl hβ₀)) (hds.slotDead_m328B hl (.inr rfl) hβ₀)


/-! ### One step, the run, the entry -/

/-- A node with no folded spine below it and of another kind than the soft slots buries them. -/
theorem Value.softBuried_noSpine_m284A {x : Value} (hxS : ∀ e Y, ¬ x.FoldedSpineAlong (e :: Y))
    (hxs : x.isSoftC_m284A = false) : x.SoftBuried_m284A :=
  Value.SoftBuried_m284A.of_noSpine hxS hxs

/-- **The carried fact across one End-phase step** (twin of `DirectReorgEnd.trackedUnexposed_m229B`),
    given it across the step when it is a give-back (`hgb`). -/
theorem DirectReorgEnd.softSlotsC_m284A {Δ : TyVarCtx} {Γ : LftCtx} {Ω Ω' : Env}
    (h : DirectReorgEnd D Δ Γ Ω Ω')
    (hgb : DirectReorgEnd.GiveBack D Δ Γ Ω Ω' →
      Env.SoftSlotsC_m210C D Ω → Env.SoftSlotsC_m210C D Ω')
    (hsc : Env.SoftSlotsC_m210C D Ω) : Env.SoftSlotsC_m210C D Ω' := by
  cases h with
  | deadMutBorrow _ hw =>
      exact hsc.selfWrite_m284A hw (Value.softBuried_noSpine_m284A (fun e Y h => by
        cases e with
        | deref | loan | bot | var | cycle | field _ | ifThenElse =>
            simp [Value.FoldedSpineAlong] at h) rfl)
  | pinnedMutBorrowReset _ _ hw =>
      exact hsc.selfWrite_m284A hw (Value.softBuried_noSpine_m284A (fun e Y h => by
        cases e with
        | deref | loan | bot | var | cycle | field _ | ifThenElse =>
            simp [Value.FoldedSpineAlong] at h) rfl)
  | deadShrBorrow _ hw =>
      exact hsc.selfWrite_m284A hw (Value.softBuried_noSpine_m284A (fun e Y h => by
        cases e with
        | deref | loan | bot | var | cycle | field _ | ifThenElse =>
            simp [Value.FoldedSpineAlong] at h) rfl)
  | shrBorrowKeep _ _ _ hw =>
      exact hsc.selfWrite_m284A hw (Value.softBuried_noSpine_m284A (fun e Y h => by
        cases e with
        | deref | loan | bot | var | cycle | field _ | ifThenElse =>
            simp [Value.FoldedSpineAlong] at h) rfl)
  | shrBorrowKill _ _ hw =>
      exact hsc.selfWrite_m284A hw (Value.softBuried_noSpine_m284A (fun e Y h => by
        cases e with
        | deref | loan | bot | var | cycle | field _ | ifThenElse =>
            simp [Value.FoldedSpineAlong] at h) rfl)
  | shrLoan hr _ hw =>
      exact hsc.envWrite_same_m284A hr hw
          (PathElem.forall_tu rfl rfl rfl rfl rfl (fun _ => rfl) rfl)
          (fun Y h => by
            cases Y with
            | nil => trivial
            | cons e Y =>
                cases e with
                | loan => simpa [Value.FoldedSpineAlong] using h
                | deref | bot | var | cycle | field _ | ifThenElse =>
                    simp [Value.FoldedSpineAlong] at h)
          (fun h => absurd h (Value.not_softC_m284A rfl))
          (by
            refine (Value.headEq_of_inert_m23 ?_ ?_ Value.inert_shrLoan_tuD
              Value.inert_shrLoan_tuD ?_).1
            · exact PathElem.forall_tu rfl rfl rfl rfl rfl (fun _ => rfl) rfl
            · intro e
              cases e with
              | var | deref | loan | cycle | bot | field | ifThenElse =>
                simp [Value.FoldedSpineAlong]
            · exact Iff.rfl)
          (by
            refine (Value.headEq_of_inert_m23 ?_ ?_ Value.inert_shrLoan_tuD
              Value.inert_shrLoan_tuD ?_).2
            · exact PathElem.forall_tu rfl rfl rfl rfl rfl (fun _ => rfl) rfl
            · intro e
              cases e with
              | var | deref | loan | cycle | bot | field | ifThenElse =>
                simp [Value.FoldedSpineAlong]
            · exact Iff.rfl)
  | mutBorrowKeep hr _ _ hw =>
      exact hsc.envWrite_same_m284A hr hw
          (PathElem.forall_tu rfl rfl rfl rfl rfl (fun _ => rfl) rfl)
          (fun Y h => by
            cases Y with
            | nil => trivial
            | cons e Y =>
                cases e with
                | deref => simpa [Value.FoldedSpineAlong] using h
                | loan | bot | var | cycle | field _ | ifThenElse =>
                    simp [Value.FoldedSpineAlong] at h)
          (fun h => absurd h (Value.not_softC_m284A rfl))
          Value.walkHeadEq_mutBorrow_tuD
          Value.anchorHeadEq_mutBorrow_tuD
  | mutBorrowKill h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 =>
      exact hgb (.mutBorrowKill h1 h2 h3 h4 h5 h6 h7 h8 h9 h10) hsc
  | virtualMutLoan h1 h2 h3 h4 h5 h6 h7 =>
      exact hgb (.virtualMutLoan h1 h2 h3 h4 h5 h6 h7) hsc
  | fakeMutLoan hr _ hw =>
      exact hsc.envWrite_same_m284A hr hw
          (PathElem.forall_tu rfl rfl rfl rfl rfl (fun _ => rfl) rfl)
          (fun Y h => by
            cases Y with
            | nil => trivial
            | cons e Y =>
                cases e with
                | loan => simpa [Value.FoldedSpineAlong] using h
                | deref | bot | var | cycle | field _ | ifThenElse =>
                    simp [Value.FoldedSpineAlong] at h)
          (fun h => absurd h (Value.not_softC_m284A rfl))
          (by
            refine (Value.headEq_of_inert_m23 ?_ ?_ Value.inert_fakeMutLoan_tuD
              Value.inert_fakeMutLoan_tuD ?_).1
            · exact PathElem.forall_tu rfl rfl rfl rfl rfl (fun _ => rfl) rfl
            · intro e
              cases e with
              | var | deref | loan | cycle | bot | field | ifThenElse =>
                simp [Value.FoldedSpineAlong]
            · exact Iff.rfl)
          (by
            refine (Value.headEq_of_inert_m23 ?_ ?_ Value.inert_fakeMutLoan_tuD
              Value.inert_fakeMutLoan_tuD ?_).2
            · exact PathElem.forall_tu rfl rfl rfl rfl rfl (fun _ => rfl) rfl
            · intro e
              cases e with
              | var | deref | loan | cycle | bot | field | ifThenElse =>
                simp [Value.FoldedSpineAlong]
            · exact Iff.rfl)
  | cyclicMutBorrowKeep _ hw =>
      exact hsc.selfWrite_m284A hw (Value.softBuried_noSpine_m284A (fun e Y h => by
        cases e with
        | deref | loan | bot | var | cycle | field _ | ifThenElse =>
            simp [Value.FoldedSpineAlong] at h) rfl)
  | cyclicMutLoan hr _ hw =>
      exact hsc.envWrite_soft_m284A hr hw (.inl ⟨_, _, _, _, _, _, rfl⟩)
        (.inl ⟨_, _, _, _, _, _, rfl⟩)
  | mutBorrowCyclic _ _ _ _ _ hw =>
      exact hsc.selfWrite_m284A hw (Value.softBuried_noSpine_m284A (fun e Y h => by
        cases e with
        | deref | loan | bot | var | cycle | field _ | ifThenElse =>
            simp [Value.FoldedSpineAlong] at h) rfl)
  | pinnedMutBorrowKill h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 =>
      exact hgb (.pinnedMutBorrowKill h1 h2 h3 h4 h5 h6 h7 h8 h9 h10) hsc
  | pinnedMutBorrowCyclic _ _ _ _ _ hw =>
      exact hsc.selfWrite_m284A hw (Value.softBuried_noSpine_m284A (fun e Y h => by
        cases e with
        | deref | loan | bot | var | cycle | field _ | ifThenElse =>
            simp [Value.FoldedSpineAlong] at h) rfl)
  | cyclicMutBorrow h1 h2 h3 h4 h5 h6 h7 h8 =>
      exact hgb (.cyclicMutBorrow h1 h2 h3 h4 h5 h6 h7 h8) hsc
  | @resBorrowKeep _ res _ _ _ _ _ _ _ _ _ hr _ _ hw =>
      cases res with
      | false =>
          exact hsc.envWrite_soft_m284A hr hw (.inr (.inr ⟨_, _, _, _, _, _, _, _, _, rfl⟩))
            (.inr (.inr ⟨_, _, _, _, _, _, _, _, _, rfl⟩))
      | true =>
          exact hsc.selfWrite_m284A hw (Value.softBuried_noSpine_m284A (fun e Y h => by
            cases e with
            | deref | loan | bot | var | cycle | field _ | ifThenElse =>
                simp [Value.FoldedSpineAlong] at h) rfl)
  | resBorrowActivate h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 =>
      exact hgb (.resBorrowActivate h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16) hsc
  | resBorrowCyclic h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 =>
      exact hgb (.resBorrowCyclic h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12) hsc
  | cyclicResBorrow h1 h2 h3 h4 h5 h6 h7 h8 =>
      exact hgb (.cyclicResBorrow h1 h2 h3 h4 h5 h6 h7 h8) hsc
  | cyclicResBorrowMutReturn h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 =>
      exact hgb (.cyclicResBorrowMutReturn h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11) hsc
  | cyclicResBorrowKeep hr _ _ hw =>
      exact hsc.envWrite_soft_m284A hr hw (.inr (.inl ⟨_, _, _, _, _, _, _, _, rfl⟩))
        (.inr (.inl ⟨_, _, _, _, _, _, _, _, rfl⟩))
  | activatedResBorrow hr _ _ hw =>
      exact hsc.envWrite_same_m284A hr hw
          (PathElem.forall_tu rfl rfl rfl rfl rfl (fun _ => rfl) rfl)
          (fun Y h => by
            cases Y with
            | nil => trivial
            | cons e Y =>
                cases e with
                | loan => simpa [Value.FoldedSpineAlong] using h
                | deref | bot | var | cycle | field _ | ifThenElse =>
                    simp [Value.FoldedSpineAlong] at h)
          (fun h => absurd h (Value.not_softC_m284A rfl))
          Value.headEq_activatedResBorrow_tuD.1
          Value.headEq_activatedResBorrow_tuD.2
  | @resLoanKeep _ res _ _ _ _ _ _ _ _ _ _ hr _ _ hw =>
      cases res with
      | false =>
          exact hsc.envWrite_same_m284A hr hw
              (PathElem.forall_tu rfl rfl rfl rfl rfl (fun _ => rfl) rfl)
              (fun Y h => by
            cases Y with
            | nil => trivial
            | cons e Y =>
                cases e with
                | deref | loan | bot | var | cycle | field _ | ifThenElse =>
                    simp [Value.FoldedSpineAlong] at h)
              (fun h => absurd h (Value.not_softC_m284A rfl))
              Value.headEq_resLoan_tuD.1
              Value.headEq_resLoan_tuD.2.1
      | true =>
          exact hsc.envWrite_same_m284A hr hw
              (PathElem.forall_tu rfl rfl rfl rfl rfl (fun _ => rfl) rfl)
              (fun Y h => by
            cases Y with
            | nil => trivial
            | cons e Y =>
                cases e with
                | loan => simpa [Value.FoldedSpineAlong] using h
                | deref | bot | var | cycle | field _ | ifThenElse =>
                    simp [Value.FoldedSpineAlong] at h)
              (fun h => absurd h (Value.not_softC_m284A rfl))
              Value.headEq_resLoan_tuD.1
              Value.headEq_resLoan_tuD.2.1
  | activatedResLoan hr _ _ hw =>
      exact hsc.envWrite_same_m284A hr hw
          (PathElem.forall_tu rfl rfl rfl rfl rfl (fun _ => rfl) rfl)
          (fun Y h => by
            cases Y with
            | nil => trivial
            | cons e Y =>
                cases e with
                | loan => simpa [Value.FoldedSpineAlong] using h
                | deref | bot | var | cycle | field _ | ifThenElse =>
                    simp [Value.FoldedSpineAlong] at h)
          (fun h => absurd h (Value.not_softC_m284A rfl))
          Value.headEq_activatedResLoan_tuD.1
          Value.headEq_activatedResLoan_tuD.2
  | enlargeCyclicSets he =>
      exact hsc.enlargeCyclicSets_m284A he

/-- **The dying outer loans and the carried soft-slot fact along a checked run** (replaces
    `ReorgEnd.Checked.dyingOuterLanded` with its per-state slot producer
    `ReorgEnd.Checked.softSlotsLanded`, which reads the row `Env.P3DTransportOpen.softSlotFold`):
    both are carried step by step, the give-backs' landing half by
    `Env.OuterLoansLandedD.giveBackC_m284A`, the soft slots by `DirectReorgEnd.softSlotsC_m284A`. -/
theorem ReorgEnd.Checked.dyingSoftC_m284A {Δ : TyVarCtx} {G : BC.LftCtx} {Ω Ω' : Env}
    (hc : ReorgEnd.Checked D Δ G Ω Ω')
    (hC : ∀ a b, ReorgEnd.Checked D Δ G Ω a → DirectReorgEnd D Δ G a b →
      Env.ChainSubTuD a b)
    (hds : ∀ a, ReorgEnd.Checked D Δ G Ω a → Env.DyingOuterSafe_m328B D G a)
    (h : Env.DyingOuterLanded D G Ω ∧ Env.SoftSlotsC_m210C D Ω) :
    Env.DyingOuterLanded D G Ω' ∧ Env.SoftSlotsC_m210C D Ω' := by
  induction hc with
  | refl => exact h
  | tail hprefix hlast ih =>
      obtain ⟨-, -, hs, Γ₀, Alpha, -, hG, -⟩ := hlast
      have hGh : ∀ α₀, α₀ ∉ G.live → α₀ ∉ _ := fun α₀ hα hh => hα (by
        rw [hG, Env.hctx_live_mem_iff]
        exact .inr hh)
      exact ⟨(hs.p3D (fun hg hP => Env.P3D.of_landing_tuD
          (hP.2.giveBackC_m284A hg hP.2 hGh ih.2 (hC _ _ hprefix hs) (hds _ hprefix)))
        (hC _ _ hprefix hs) (Env.P3D.of_landing_tuD ih.1)).2,
        hs.softSlotsC_m284A (fun hg hsc => hsc.giveBack_m284A hg ih.1 hGh (hds _ hprefix)) ih.2⟩

/-- **The carried fact at the start of the End's checked run**: at the End's entry (a state of the
    invariant: closed cycles, well formed and valid, `Env.SoftSlotsC_m210C.entry`), then across the
    ending of the hard shared borrows. -/
theorem Env.SoftSlotsC_m210C.endEntry_m284A {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ξ : BC.LftCtx}
    {Ω : Env} (hinv : Env.SimInvariant D Δ Γ [] Ω) :
    Env.SoftSlotsC_m210C D (Ω.endHardShrBorrows Ξ) := by
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  exact (Env.SoftSlotsC_m210C.entry hinv.closedCycles hwf).shrEnvEnd_m284A
    (Env.endHardShrBorrows_shr (Γ := Ξ) (fun _ hα => BC.LftDead.dead rfl hα) Ω)
