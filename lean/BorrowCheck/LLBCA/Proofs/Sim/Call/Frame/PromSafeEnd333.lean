module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.SlotSafeEnd328
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.EndPromise316

/-!
# The promise-slot fact along the End run (round m333B, promise twins, step 2)

`Env.DyingPromSafe_m333B D L Φ G Ω` (every give-back slot in the content of a tracked exposed
borrow of an outer named binding is promise-safe, `Value.PromSlotSafe_m333B`) carried across the
writes of the End's checked run: the borrow layer (a borrow after a write not at or above it was
one before, `Write.mutBorrow_back_m55A`, exposed before, `Value.ExposedMB.write_back_nl_m292A`) and
the content layer (the promise twins of the root kit of `Call/Frame/SlotSafeEnd328.lean`).

Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx}

/-! ### The carried fact across one write -/

/-- **The carried fact across the update of one binding**, from the fact at the new value of that
    binding when it is a named binding outside the frames of depth `< k + 1` (`hback`). -/
theorem Env.DyingPromSafe_m333B.update_m333B {L Φ : Nat → Finset Lifetime} {G : BC.LftCtx}
    {Ω : Env} {p : Nat} {b : BC.Binder} {root out : Value}
    (h : Env.DyingPromSafe_m333B D L Φ G Ω) (hget : Ω.bindings[p]? = some (b, root))
    (hback : ∀ k, Call.Env.outOffset (k + 1) Ω ≤ p → ∀ x, b = .named x →
      ∀ (S : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty)
        (w : Value) (Y : PathElems) (n : Value), Read out S (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
        ((α₀ ∈ L k ∧ α₀ ∉ Φ k) ∨ ∃ c, α = some c ∧ c ∈ L k ∧ c ∉ Φ k) →
        out.ExposedMB D S → Read w Y n → n.GbSlot_m328B G → Value.PromSlotSafe_m333B D w τ_p Y) :
    Env.DyingPromSafe_m333B D L Φ G (Ω.update p out) := by
  have hl : Ω.lookup p = some root := by simp [Env.lookup, hget]
  have hew : EnvWrite Ω ⟨p, []⟩ out (Ω.update p out) := .base hl (.base rfl rfl) rfl
  have hoff := Call.EnvWrite.outOffset_eq hew
  intro k i x root' S ℓ α₀ α τ_p_0 τ_p w Y n hk hb hm htr hx hr hn
  rw [hoff] at hk
  rw [Env.bindings_update Ω p out hget] at hb
  by_cases hip : i = p
  · subst hip
    rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp hget).1] at hb
    simp only [Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    exact hback k hk x rfl S ℓ α₀ α τ_p_0 τ_p w Y n hm htr hx hr hn
  · rw [List.getElem?_set_ne (Ne.symm hip)] at hb
    exact h k i x root' S ℓ α₀ α τ_p_0 τ_p w Y n hk hb hm htr hx hr hn

/-- **The value-level core**: a write keeps the promise-safe give-back slots of the tracked exposed
    borrows not at or below it (the borrow and its exposure pull back; in its content, a write not
    at or above the slot keeps it safe, `Value.PromSlotSafe_m333B.write_off_m333B`), given the
    borrows of the written value (`hA`) and the slots it brings into the content of a borrow above
    it (`hB`). -/
theorem Value.promSafe_write_m333B {G : BC.LftCtx} {T : Lifetime → Option Lifetime → Prop}
    {root out x u : Value} {W : PathElems}
    (hfree : ∀ (S : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
      (τ_p_0 τ_p : BC.Ty) (w : Value) (Y : PathElems) (n : Value),
      Read root S (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) → T α₀ α → root.ExposedMB D S → Read w Y n →
      n.GbSlot_m328B G → Value.PromSlotSafe_m333B D w τ_p Y)
    (hw : Write root W x out) (hu : Read root W u)
    (hA : ∀ (S' : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
      (τ_p_0 τ_p : BC.Ty) (w : Value), Read x S' (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) → T α₀ α →
      out.ExposedMB D (W ++ S') → ∀ Y n, Read w Y n → n.GbSlot_m328B G →
      Value.PromSlotSafe_m333B D w τ_p Y)
    (hB : ∀ (S : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
      (τ_p_0 τ_p : BC.Ty) (w₀ w : Value) (Yb : PathElems), W = S ++ .deref :: Yb →
      Read root S (.mutBorrow ℓ α₀ α τ_p_0 τ_p w₀) → T α₀ α → root.ExposedMB D S →
      (∀ Y n, Read w₀ Y n → n.GbSlot_m328B G → Value.PromSlotSafe_m333B D w₀ τ_p Y) →
      Write w₀ Yb x w → Read w₀ Yb u →
      ∀ X n, Read x X n → n.GbSlot_m328B G → Value.PromSlotSafe_m333B D w τ_p (Yb ++ X)) :
    ∀ (S : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty)
      (w : Value) (Y : PathElems) (n : Value),
      Read out S (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) → T α₀ α → out.ExposedMB D S → Read w Y n →
      n.GbSlot_m328B G → Value.PromSlotSafe_m333B D w τ_p Y := by
  intro S ℓ α₀ α τ_p_0 τ_p w Y n hm htr hx hr hn
  by_cases hWS : W <+: S
  · obtain ⟨S', rfl⟩ := hWS
    obtain ⟨m, hm₁, hm₂⟩ := Read.split hm
    obtain rfl := Read.det hm₁ hw.readback
    exact hA S' ℓ α₀ α τ_p_0 τ_p w hm₂ htr hx Y n hr hn
  · obtain ⟨w₀, hm₀, hk⟩ := Write.mutBorrow_back_m55A hw hu hm hWS
    have hx₀ := hx.write_back_nl_m292A hw hu hWS ⟨_, hm₀, fun h => h.elim⟩
    have hf₀ : ∀ Y n, Read w₀ Y n → n.GbSlot_m328B G → Value.PromSlotSafe_m333B D w₀ τ_p Y :=
      fun Y n => hfree S ℓ α₀ α τ_p_0 τ_p w₀ Y n hm₀ htr hx₀
    rcases hk with ⟨-, rfl⟩ | ⟨Yb, rfl, hwv, hrv⟩
    · exact hf₀ Y n hr hn
    · by_cases hYb : Yb <+: Y
      · obtain ⟨X, rfl⟩ := hYb
        obtain ⟨m, hm₁, hm₂⟩ := Read.split hr
        obtain rfl := Read.det hm₁ hwv.readback
        exact hB S ℓ α₀ α τ_p_0 τ_p w₀ w Yb rfl hm₀ htr hx₀ hf₀ hwv hrv X n hm₂ hn
      · obtain ⟨n₀, hr₀, hk'⟩ := Write.read_not_below_tuD (Write.reverse_tuD hwv hrv) hr hYb
        have hn₀ : n₀.GbSlot_m328B G := by
          rcases hk' with rfl | ⟨Z, -, hZ, hwZ⟩
          · exact hn
          · exact (Write.gbSlot_below_m328B hwZ hZ).mpr hn
        exact (hf₀ Y n₀ hr₀ hn₀).write_off_m333B hwv hrv hYb hr₀ hn₀.not_link

/-! ### The promise twins of the root kit -/

theorem Value.PromSlotSafe_m333B.of_offSpine {w : Value} {τ : BC.Ty} {Y : PathElems}
    (h : ¬ w.FoldedSpineAlong Y) : Value.PromSlotSafe_m333B D w τ Y :=
  fun hs => absurd hs h

theorem Value.PromSlotSafe_m333B.of_arl {w : Value} {τ : BC.Ty} {Y : PathElems}
    (h : w.InArlArbContent Y) : Value.PromSlotSafe_m333B D w τ Y :=
  fun _ hna => absurd h hna

/-- **Across a same-shape rewrite** (twin of `Value.SlotSafe_m310B.write_same_m328B`). -/
theorem Value.PromSlotSafe_m333B.write_same_m333B {w₀ w x u : Value} {W Y : PathElems}
    {τ : BC.Ty} (h : Value.PromSlotSafe_m333B D w₀ τ Y) (hw : Write w₀ W x w)
    (hu : Read w₀ W u) (hH : Value.WalkHeadEqTuD u x) (hA : Value.AnchorHeadEqTuD u x)
    (hH' : Value.WalkHeadEqTuD x u) (hA' : Value.AnchorHeadEqTuD x u)
    (hL : x.IsLink_m288I ↔ u.IsLink_m288I) : Value.PromSlotSafe_m333B D w τ Y := by
  intro hsp' hna' hcb'
  have hrev := Write.reverse_tuD hw hu
  have hsp := Value.FoldedSpineAlong.write_same_tuD hsp' hrev hw.readback hH'
  have hna : ¬ w₀.InArlArbContent Y := fun h' => hna' (h'.write_same_tuD hw hu hH hA)
  have hcb : Value.PromiseCovers D w₀ τ Y ∨ w₀.BelowBotD D Y := by
    rcases hcb' with ⟨S₁, S₂, B, rfl, hst⟩ | hbb'
    · exact .inl ⟨S₁, S₂, B, rfl, hst.write_same_tuD hrev hw.readback hH'⟩
    · exact .inr (hbb'.write_same_tuD hrev hw.readback hH' hA')
  obtain ⟨P, hPY, hbP, hlink⟩ := h hsp hna hcb
  refine ⟨P, hPY, ?_, fun Z Z' m hYZ hZP hm hl => ?_⟩
  · rcases hbP with ⟨B, hst⟩ | hbb
    · exact .inl ⟨B, hst.write_same_tuD hw hu hH⟩
    · exact .inr (hbb.write_same_tuD hw hu hH hA)
  · obtain ⟨m₀, hm₀, hl₀⟩ := Write.linkAlong_read_same_m328B hrev hw.readback
      (fun e => (hH.1 e).symm) hL.mp hm hl
    exact hlink Z Z' m₀ hYZ hZP hm₀ hl₀

/-- The promise walk or the deep `⊥` at `Y` pulls back across a write AT `Y` over a non-holder. -/
theorem Value.promCover_write_at_back_m333B {w₀ w x u : Value} {Y : PathElems} {τ : BC.Ty}
    (hw : Write w₀ Y x w) (hu : Read w₀ Y u) (huH : ¬ u.HoldsLiveRes)
    (hcb : Value.PromiseCovers D w τ Y ∨ w.BelowBotD D Y) :
    Value.PromiseCovers D w₀ τ Y ∨ w₀.BelowBotD D Y := by
  have hrev := Write.reverse_tuD hw hu
  rcases hcb with ⟨S₁, S₂, B, rfl, hst⟩ | hbb
  · refine .inl ⟨S₁, S₂, B, rfl, hst.write_link_m288I hrev
      (fun e T he => by simpa using congrArg List.length he) (fun _ _ _ _ _ => huH) ?_⟩
    intro _ hx
    exact absurd hx huH
  · exact .inr (hbb.write_at_m1w3 hrev hw.readback (fun _ _ => huH) huH)

/-- **Below an arrival at a promise-safe slot covered by the promise or deep below `⊥`** (twin of
    `Value.SlotSafe_m310B.arrival_cut_m328B`): the cut sits strictly above the slot, so it cuts
    every path through the arrived value. -/
theorem Value.PromSlotSafe_m333B.arrival_cut_m333B {w₀ w x u : Value} {Y X : PathElems}
    {τ : BC.Ty} (h : Value.PromSlotSafe_m333B D w₀ τ Y) (hw : Write w₀ Y x w)
    (hu : Read w₀ Y u) (hcb : Value.PromiseCovers D w₀ τ Y ∨ w₀.BelowBotD D Y) :
    Value.PromSlotSafe_m333B D w τ (Y ++ X) := by
  intro hsp' hna' _
  have hrev := Write.reverse_tuD hw hu
  have hspY : w₀.FoldedSpineAlong Y :=
    Value.FoldedSpineAlong.write_tuD
      ((Value.FoldedSpineAlong.append_iff_tuD hw.readback).mp hsp').1 hrev
      fun e T he => by simpa using congrArg List.length he
  have hnaY : ¬ w₀.InArlArbContent Y := fun h' => hna' (h'.arrival_m55A hw)
  obtain ⟨P, hPY, hbP, hlink⟩ := h hspY hnaY hcb
  have hYP : ¬ Y <+: P := fun h' => by
    obtain rfl : P = Y := hPY.eq_of_length (le_antisymm hPY.length_le h'.length_le)
    exact hlink P [] u (by simp) (List.prefix_refl _) hu Value.LinkAlong_m288I.nil
  refine ⟨P, hPY.trans (List.prefix_append Y X), ?_, fun Z Z'' m' hYX hZP hm' hl' => ?_⟩
  · rcases hbP with ⟨B, hst⟩ | hbb
    · refine .inl ⟨B, hst.write_link_m288I hw (fun e T he => hYP ⟨e :: T, he.symm⟩)
        (fun he => absurd ⟨[], by rw [List.append_nil, he]⟩ hYP) ?_⟩
      intro _ _ Z₁ Z₁' m₁ _ hW hZ hm₁ hl₁ _
      exact (hlink Z₁ Z₁' m₁ hW hZ hm₁ hl₁).elim
    · exact .inr (hbb.write_link_m288I hw hYP (fun h' => hnaY (h'.mono_m328B hPY)) hlink)
  · obtain ⟨Z', hZ'⟩ := hZP.trans hPY
    have hZ'' : Z'' = Z' ++ X := by
      rw [← hZ', List.append_assoc] at hYX
      exact (List.append_cancel_left hYX).symm
    subst hZ''
    have hYZ : ¬ Y <+: Z := fun h' => hYP (h'.trans hZP)
    obtain ⟨m₀, hm₀, hl₀⟩ := Write.linkAlong_read_m328B hrev hw.readback hm'
      (Value.LinkAlong_m288I.of_append_m328B hl') hYZ
      (fun e T hT => by
        rw [hZ'] at hT
        simpa using congrArg List.length hT)
    exact hlink Z Z' m₀ hZ'.symm hZP hm₀ hl₀

/-- **Across a write AT a promise-safe slot over a non-holder** (twin of
    `Value.SlotSafe_m310B.write_at_m328B`). -/
theorem Value.PromSlotSafe_m333B.write_at_m333B {w₀ w x u : Value} {Y : PathElems} {τ : BC.Ty}
    (h : Value.PromSlotSafe_m333B D w₀ τ Y) (hw : Write w₀ Y x w) (hu : Read w₀ Y u)
    (huH : ¬ u.HoldsLiveRes) : Value.PromSlotSafe_m333B D w τ Y := by
  intro hsp' hna' hcb'
  have := Value.PromSlotSafe_m333B.arrival_cut_m333B (X := []) h hw hu
    (Value.promCover_write_at_back_m333B hw hu huH hcb')
  rw [List.append_nil] at this
  exact this hsp' hna' hcb'

/-- **Below a fake mutable loan written at a promise-safe slot over a non-holder** (twin of
    `Value.SlotSafe_m310B.write_fml_m328B`): a cover or deep `⊥` below the fake loan is one at it
    (`Value.StructAtD.trunc_loan_tuD`, `Value.BelowBotD.trunc_loan_tuD`), so at the old slot. -/
theorem Value.PromSlotSafe_m333B.write_fml_m333B {w₀ w u n : Value} {Y : PathElems}
    {α : Option Lifetime} {τ : BC.Ty} (h : Value.PromSlotSafe_m333B D w₀ τ Y)
    (hw : Write w₀ Y (.fakeMutLoan α n) w) (hu : Read w₀ Y u) (huH : ¬ u.HoldsLiveRes) :
    Value.PromSlotSafe_m333B D w τ (Y ++ [.loan]) := by
  intro hsp' hna' hcb'
  have hcbY : Value.PromiseCovers D w τ Y ∨ w.BelowBotD D Y := by
    rcases hcb' with ⟨S₁, S₂, B, hY, hst⟩ | hbb'
    · by_cases hS₂ : S₂ = []
      · subst hS₂
        rw [List.append_nil] at hY
        exact .inl ⟨Y, [], B, by simp, hst.trunc_loan_tuD hY.symm hw.readback
          (fun h' => h'.elim)⟩
      · obtain ⟨S₂', e, rfl⟩ := List.eq_nil_or_concat S₂ |>.resolve_left hS₂
        have hY' : Y = S₁ ++ S₂' := by
          have h' : Y ++ [.loan] = (S₁ ++ S₂') ++ [e] := by
            rw [hY, List.concat_eq_append, List.append_assoc]
          exact (List.append_inj' h' rfl).1
        exact .inl ⟨S₁, S₂', B, hY', hst⟩
    · exact .inr (hbb'.trunc_loan_tuD hw.readback (fun h' => h'.elim)
        fun Z hZ ⟨α₁, τ_p, τ_c, β, τ_f, c, hrL⟩ =>
          hna' ⟨Z, [.loan], _, by rw [hZ]; simp, hrL, .inr ⟨α₁, τ_p, τ_c, β, τ_f, c, rfl⟩⟩)
  exact h.arrival_cut_m333B hw hu (Value.promCover_write_at_back_m333B hw hu huH hcbY)
    hsp' hna' hcb'

/-- **A non-link non-holder written at a slot promise-landed chain-free over a non-holder** (twin of
    `Value.SlotSafe_m310B.of_landedFree_nonLink_m333B`): every path strictly below is promise-safe. -/
theorem Value.PromSlotSafe_m333B.of_landedFree_nonLink_m333B {w₀ w x u : Value}
    {Y X : PathElems} {τ : BC.Ty} (hlf : Value.PromiseLandedFree_m316A D w₀ τ Y)
    (hw : Write w₀ Y x w) (hu : Read w₀ Y u) (huH : ¬ u.HoldsLiveRes)
    (hxH : ¬ x.HoldsLiveRes) (hxL : ¬ x.IsLink_m288I) (hX : X ≠ []) :
    Value.PromSlotSafe_m333B D w τ (Y ++ X) := by
  have hrev := Write.reverse_tuD hw hu
  have hcutY : ∀ Z Z' m, Y ++ X = Z ++ Z' → Z <+: Y → Read w Z m → m.LinkAlong_m288I Z' →
      False := by
    intro Z Z' m hWZ hZ hm hl
    obtain ⟨R, rfl⟩ := hZ
    have hZ' : Z' = R ++ X := by
      rw [List.append_assoc] at hWZ
      exact (List.append_cancel_left hWZ).symm
    subst hZ'
    obtain ⟨m', hm', hR⟩ := Read.split hw.readback
    obtain rfl := Read.det hm' hm
    have hlx := Value.LinkAlong_m288I.drop_m333B hl hR
    cases X with
    | nil => exact hX rfl
    | cons e X => exact hxL (Value.LinkAlong_m288I.cons_iff.mp hlx).1
  rcases hlf with ⟨S₁, S₂, B, rfl, hst⟩ | hoff | hbb | harl
  · intro _ _ _
    refine ⟨S₁, (List.prefix_append S₁ S₂).trans (List.prefix_append _ X), .inl ⟨B, ?_⟩,
      fun Z Z' m hWZ hZ hm hl => hcutY Z Z' m hWZ (hZ.trans (List.prefix_append S₁ S₂)) hm hl⟩
    refine hst.write_link_m288I hw (fun e T he => ?_) (fun he _ hn => ?_) ?_
    · have := congrArg List.length he
      simp only [List.length_append, List.length_cons] at this
      omega
    · obtain rfl := Read.det hn hu
      exact fun _ _ => hxH
    · intro _ hx
      exact absurd hx hxH
  · refine .of_offSpine fun hs => hoff ?_
    have hsY : w.FoldedSpineAlong Y :=
      ((Value.FoldedSpineAlong.append_iff_tuD hw.readback).mp hs).1
    exact Value.FoldedSpineAlong.write_tuD hsY hrev fun e T he => by
      simpa using congrArg List.length he
  · intro _ _ _
    exact ⟨Y, List.prefix_append Y X, .inr (hbb.write_at_m1w3 hw hu (fun _ _ => hxH) hxH), hcutY⟩
  · exact .of_arl ((harl.write_at_m1w3 hw).mono_m328B (List.prefix_append Y X))

/-! ### The environment forms -/

/-- **The carried fact across an environment write**, given, at the written binding when it is a
    named binding outside the frames of depth `< k + 1`, the borrows of the written value (`.1`) and
    the slots it brings into the content of a borrow above it (`.2`). -/
theorem Env.DyingPromSafe_m333B.envWrite_m333B {L Φ : Nat → Finset Lifetime} {G : BC.LftCtx}
    {Ω Ω' : Env} {π : Path} {x : Value} (h : Env.DyingPromSafe_m333B D L Φ G Ω)
    (hw : EnvWrite Ω π x Ω')
    (hstep : ∀ k (x' : String) (root out u : Value), Call.Env.outOffset (k + 1) Ω ≤ π.pos →
      Ω.bindings[π.pos]? = some (.named x', root) → Write root π.projs x out →
      Read root π.projs u →
      (∀ (S : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty)
        (w : Value) (Y : PathElems) (n : Value), Read root S (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
        ((α₀ ∈ L k ∧ α₀ ∉ Φ k) ∨ ∃ c, α = some c ∧ c ∈ L k ∧ c ∉ Φ k) → root.ExposedMB D S → Read w Y n → n.GbSlot_m328B G →
        Value.PromSlotSafe_m333B D w τ_p Y) →
      (∀ (S' : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
        (τ_p_0 τ_p : BC.Ty) (w : Value), Read x S' (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) → ((α₀ ∈ L k ∧ α₀ ∉ Φ k) ∨ ∃ c, α = some c ∧ c ∈ L k ∧ c ∉ Φ k) →
        out.ExposedMB D (π.projs ++ S') → ∀ Y n, Read w Y n → n.GbSlot_m328B G →
        Value.PromSlotSafe_m333B D w τ_p Y) ∧
      (∀ (S : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
        (τ_p_0 τ_p : BC.Ty) (w₀ w : Value) (Yb : PathElems), π.projs = S ++ .deref :: Yb →
        Read root S (.mutBorrow ℓ α₀ α τ_p_0 τ_p w₀) → ((α₀ ∈ L k ∧ α₀ ∉ Φ k) ∨ ∃ c, α = some c ∧ c ∈ L k ∧ c ∉ Φ k) → root.ExposedMB D S →
        (∀ Y n, Read w₀ Y n → n.GbSlot_m328B G → Value.PromSlotSafe_m333B D w₀ τ_p Y) →
        Write w₀ Yb x w → Read w₀ Yb u →
        ∀ X n, Read x X n → n.GbSlot_m328B G → Value.PromSlotSafe_m333B D w τ_p (Yb ++ X))) :
    Env.DyingPromSafe_m333B D L Φ G Ω' := by
  obtain ⟨p, W⟩ := π
  cases hw with
  | @base root out hl hwr hΩ =>
  obtain ⟨⟨b, root₀⟩, hget, hroot⟩ := Option.map_eq_some_iff.mp hl
  change root₀ = root at hroot
  subst hroot hΩ
  obtain ⟨u, hu⟩ := Write.read_source_tuD hwr
  refine h.update_m333B hget fun k hk x' hb => ?_
  subst hb
  have hfree := fun S ℓ α₀ α τ_p_0 τ_p w Y n hm htr hx hr hn =>
    h k p x' root₀ S ℓ α₀ α τ_p_0 τ_p w Y n hk hget hm htr hx hr hn
  obtain ⟨hA, hB⟩ := hstep k x' root₀ out u hk hget hwr hu hfree
  exact Value.promSafe_write_m333B hfree hwr hu hA hB

/-- **Across the write of a node with no folded spine below it, no mutable borrow and no give-back
    slot** (the kills, the dead ends): no borrow of it is exposed, no slot is on a spine below it. -/
theorem Env.DyingPromSafe_m333B.leafWrite_m333B {L Φ : Nat → Finset Lifetime} {G : BC.LftCtx}
    {Ω Ω' : Env} {π : Path} {x : Value} (h : Env.DyingPromSafe_m333B D L Φ G Ω)
    (hw : EnvWrite Ω π x Ω') (hxS : ∀ e Y, ¬ x.FoldedSpineAlong (e :: Y))
    (hxM : ∀ ℓ α₀ α τ_p_0 τ_p w, x ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w) (hxg : ¬ x.GbSlot_m328B G) :
    Env.DyingPromSafe_m333B D L Φ G Ω' := by
  refine h.envWrite_m333B hw fun k _ _ out _ _ _ hwr _ _ => ⟨?_, ?_⟩
  · intro S' ℓ α₀ α τ_p_0 τ_p w hm _ hx
    cases S' with
    | nil =>
        obtain rfl := Read.det hm (.base rfl rfl)
        exact absurd rfl (hxM ℓ α₀ α τ_p_0 τ_p w)
    | cons e T =>
        exact absurd ((Value.FoldedSpineAlong.append_iff_tuD hwr.readback).mp hx.1).2 (hxS e T)
  · intro _ _ _ _ _ _ _ _ Yb _ _ _ _ _ hwv _ X n hrX hn
    cases X with
    | nil =>
        obtain rfl := Read.det hrX (.base rfl rfl)
        exact absurd hn hxg
    | cons e T =>
        exact .of_offSpine fun hs =>
          hxS e T ((Value.FoldedSpineAlong.append_iff_tuD hwv.readback).mp hs).2

/-- An exposure of the target pulls back across a same-shape rewrite. -/
theorem Value.ExposedMB.write_same_back_m333B {root out x u : Value} {W S : PathElems}
    (h : out.ExposedMB D S) (hw : Write root W x out) (hu : Read root W u)
    (hH : Value.WalkHeadEqTuD u x) (hA : Value.AnchorHeadEqTuD u x)
    (hH' : Value.WalkHeadEqTuD x u) : root.ExposedMB D S :=
  ⟨Value.FoldedSpineAlong.write_same_tuD h.1 (Write.reverse_tuD hw hu) hw.readback hH',
    fun hb => h.2.1 (hb.write_same_tuD hw hu hH hA),
    fun hi => h.2.2 (hi.write_same_tuD hw hu hH hA)⟩

/-- **Across a same-shape rewrite with the same children** (the End rules rewriting a node's
    lifetimes in place): a borrow of the written node is a borrow of the replaced one (strictly
    below: the same children; at the node: `hself`), with its exposure; a slot below the written
    node is one of the replaced node, kept by `Value.PromSlotSafe_m333B.write_same_m333B`. -/
theorem Env.DyingPromSafe_m333B.envWrite_same_m333B {L Φ : Nat → Finset Lifetime}
    {G : BC.LftCtx} {Ω Ω' : Env} {π : Path} {u x : Value}
    (h : Env.DyingPromSafe_m333B D L Φ G Ω) (hr : EnvRead Ω π u) (hw : EnvWrite Ω π x Ω')
    (hH : Value.WalkHeadEqTuD u x) (hA : Value.AnchorHeadEqTuD u x)
    (hH' : Value.WalkHeadEqTuD x u) (hA' : Value.AnchorHeadEqTuD x u)
    (hL : x.IsLink_m288I ↔ u.IsLink_m288I) (hK : x.GbSlot_m328B G → u.GbSlot_m328B G)
    (hself : ∀ k (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty)
      (w : Value), x = .mutBorrow ℓ α₀ α τ_p_0 τ_p w → ((α₀ ∈ L k ∧ α₀ ∉ Φ k) ∨ ∃ c, α = some c ∧ c ∈ L k ∧ c ∉ Φ k) →
      ∃ α', u = .mutBorrow ℓ α₀ α' τ_p_0 τ_p w ∧
        ((α₀ ∈ L k ∧ α₀ ∉ Φ k) ∨ ∃ c, α' = some c ∧ c ∈ L k ∧ c ∉ Φ k)) :
    Env.DyingPromSafe_m333B D L Φ G Ω' := by
  refine h.envWrite_m333B hw fun k x' root out u' _ hb hwr hu' hfree => ?_
  obtain ⟨b₀, root₀, hb₀, hrd⟩ := EnvRead.iff_bindings.mp hr
  rw [hb] at hb₀
  simp only [Option.some.injEq, Prod.mk.injEq] at hb₀
  obtain ⟨-, rfl⟩ := hb₀
  obtain rfl := Read.det hu' hrd
  refine ⟨?_, ?_⟩
  · intro S' ℓ α₀ α τ_p_0 τ_p w hm htr hx
    have hx₀ := hx.write_same_back_m333B hwr hu' hH hA hH'
    cases S' with
    | nil =>
        obtain rfl := Read.det hm (.base rfl rfl)
        obtain ⟨α', rfl, htr'⟩ := hself k ℓ α₀ α τ_p_0 τ_p w rfl htr
        exact fun Y n hY hn => hfree _ ℓ α₀ α' τ_p_0 τ_p w Y n (by simpa using hrd) htr'
          (by simpa using hx₀) hY hn
    | cons e T =>
        obtain ⟨c, hce, hcT⟩ := Read.cons_iff.mp hm
        rw [hH.1 e] at hce
        exact fun Y n hY hn => hfree _ ℓ α₀ α τ_p_0 τ_p w Y n
          (hrd.append (Read.cons_iff.mpr ⟨c, hce, hcT⟩)) htr hx₀ hY hn
  · intro S ℓ α₀ α τ_p_0 τ_p w₀ w Yb _ _ _ _ hf₀ hwv hrv X n hrX hn
    have hold : ∃ n₀, Read w₀ (Yb ++ X) n₀ ∧ n₀.GbSlot_m328B G := by
      cases X with
      | nil =>
          obtain rfl := Read.det hrX (.base rfl rfl)
          exact ⟨_, by simpa using hrv, hK hn⟩
      | cons e T =>
          obtain ⟨c, hce, hcT⟩ := Read.cons_iff.mp hrX
          rw [hH.1 e] at hce
          exact ⟨n, hrv.append (Read.cons_iff.mpr ⟨c, hce, hcT⟩), hn⟩
    obtain ⟨n₀, hr₀, hn₀⟩ := hold
    exact (hf₀ _ n₀ hr₀ hn₀).write_same_m333B hwv hrv hH hA hH' hA' hL

/-- **Across a write at a give-back slot of a non-holder with no folded spine below it** (a mutable
    loan, a cyclic reserved loan written by the reserved activations): the node itself by
    `Value.PromSlotSafe_m333B.write_at_m333B`, below it off the spines. -/
theorem Env.DyingPromSafe_m333B.atSlot_m333B {L Φ : Nat → Finset Lifetime} {G : BC.LftCtx}
    {Ω Ω' : Env} {π : Path} {u x : Value} (h : Env.DyingPromSafe_m333B D L Φ G Ω)
    (hr : EnvRead Ω π u) (hw : EnvWrite Ω π x Ω') (hK : x.GbSlot_m328B G → u.GbSlot_m328B G)
    (huH : ¬ u.HoldsLiveRes) (hxS : ∀ e Y, ¬ x.FoldedSpineAlong (e :: Y))
    (hxM : ∀ ℓ α₀ α τ_p_0 τ_p w, x ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w) :
    Env.DyingPromSafe_m333B D L Φ G Ω' := by
  refine h.envWrite_m333B hw fun k x' root out u' _ hb hwr hu' _ => ⟨?_, ?_⟩
  · intro S' ℓ α₀ α τ_p_0 τ_p w hm _ hx
    cases S' with
    | nil =>
        obtain rfl := Read.det hm (.base rfl rfl)
        exact absurd rfl (hxM ℓ α₀ α τ_p_0 τ_p w)
    | cons e T =>
        exact absurd ((Value.FoldedSpineAlong.append_iff_tuD hwr.readback).mp hx.1).2 (hxS e T)
  · obtain ⟨b₀, root₀, hb₀, hrd⟩ := EnvRead.iff_bindings.mp hr
    rw [hb] at hb₀
    simp only [Option.some.injEq, Prod.mk.injEq] at hb₀
    obtain ⟨-, rfl⟩ := hb₀
    obtain rfl := Read.det hu' hrd
    intro _ _ _ _ _ _ _ _ Yb _ _ _ _ hf₀ hwv hrv X n hrX hn
    cases X with
    | nil =>
        obtain rfl := Read.det hrX (.base rfl rfl)
        rw [List.append_nil]
        exact (hf₀ _ _ hrv (hK hn)).write_at_m333B hwv hrv huH
    | cons e T =>
        exact .of_offSpine fun hs =>
          hxS e T ((Value.FoldedSpineAlong.append_iff_tuD hwv.readback).mp hs).2

/-- **Across a fake mutable loan written at a give-back slot over a non-holder** (the loan written
    by a reserved activation when the reservation's view is gone): the loan's node below it by
    `Value.PromSlotSafe_m333B.write_fml_m333B`, deeper nodes off the spines. -/
theorem Env.DyingPromSafe_m333B.fml_m333B {L Φ : Nat → Finset Lifetime} {G : BC.LftCtx}
    {Ω Ω' : Env} {π : Path} {u n' : Value} {α : Option Lifetime}
    (h : Env.DyingPromSafe_m333B D L Φ G Ω) (hr : EnvRead Ω π u) (hug : u.GbSlot_m328B G)
    (hw : EnvWrite Ω π (.fakeMutLoan α n') Ω') (huH : ¬ u.HoldsLiveRes)
    (hnS : ∀ e Y, ¬ n'.FoldedSpineAlong (e :: Y))
    (hnM : ∀ ℓ α₀ α τ_p_0 τ_p w, n' ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w) :
    Env.DyingPromSafe_m333B D L Φ G Ω' := by
  refine h.envWrite_m333B hw fun k x' root out u' _ hb hwr hu' _ => ⟨?_, ?_⟩
  · intro S' ℓ α₀ α' τ_p_0 τ_p w hm _ hx
    cases S' with
    | nil =>
        obtain ⟨⟩ := Read.det hm (.base rfl rfl)
    | cons e T =>
        obtain ⟨c, hc, hcT⟩ := Read.cons_iff.mp hm
        cases e with
        | loan =>
            simp only [Value.childAt, Option.some.injEq] at hc
            subst hc
            cases T with
            | nil =>
                obtain rfl := Read.det hcT (.base rfl rfl)
                exact absurd rfl (hnM ℓ α₀ α' τ_p_0 τ_p w)
            | cons e' T' =>
                have hs := (Value.FoldedSpineAlong.append_iff_tuD (hwr.readback.append
                  (Read.cons_iff.mpr ⟨_, rfl, .base rfl rfl⟩))).mp
                  (by simpa [List.append_assoc] using hx.1)
                exact absurd hs.2 (hnS e' T')
        | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc
  · obtain ⟨b₀, root₀, hb₀, hrd⟩ := EnvRead.iff_bindings.mp hr
    rw [hb] at hb₀
    simp only [Option.some.injEq, Prod.mk.injEq] at hb₀
    obtain ⟨-, rfl⟩ := hb₀
    obtain rfl := Read.det hu' hrd
    intro _ _ _ _ _ _ _ _ Yb _ _ _ _ hf₀ hwv hrv X m hrX hm
    cases X with
    | nil =>
        obtain rfl := Read.det hrX (.base rfl rfl)
        exact hm.elim
    | cons e Y =>
        obtain ⟨c, hc, hcY⟩ := Read.cons_iff.mp hrX
        cases e with
        | loan =>
            simp only [Value.childAt, Option.some.injEq] at hc
            subst hc
            cases Y with
            | nil => exact (hf₀ _ _ hrv hug).write_fml_m333B hwv hrv huH
            | cons e' Y' =>
                exact .of_offSpine fun hs => hnS e' Y'
                  (((Value.FoldedSpineAlong.append_iff_tuD (hwv.readback.append
                    (Read.cons_iff.mpr ⟨_, rfl, .base rfl rfl⟩))).mp
                    (by simpa [List.append_assoc] using hs)).2)
        | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc

/-- A borrow read below a node whose `loan` child is activated content is in activated content. -/
theorem Env.DyingPromSafe_m333B.actWrite_m333B {L Φ : Nat → Finset Lifetime} {G : BC.LftCtx}
    {Ω Ω' : Env} {π : Path} {x : Value} (h : Env.DyingPromSafe_m333B D L Φ G Ω)
    (hw : EnvWrite Ω π x Ω')
    (hxA : (∃ (α : Option Lifetime) (τ_p : BC.Ty) (β : Option Lifetime) (τ_f : BC.Ty)
        (c : Value), x = .activatedResBorrow α τ_p β τ_f c) ∨
      (∃ (α : Option Lifetime) (τ_p τ_c : BC.Ty) (β : Option Lifetime) (τ_f : BC.Ty)
        (c : Value), x = .activatedResLoan α τ_p τ_c β τ_f c)) :
    Env.DyingPromSafe_m333B D L Φ G Ω' := by
  have hxM : ∀ ℓ α₀ α τ_p_0 τ_p w, x ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w := by
    rintro _ _ _ _ _ _ rfl
    rcases hxA with ⟨_, _, _, _, _, h⟩ | ⟨_, _, _, _, _, _, h⟩
    · cases h
    · cases h
  have hxg : ¬ x.GbSlot_m328B G := by
    rcases hxA with ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, _, rfl⟩
    · exact fun h => h.elim
    · exact fun h => h.elim
  have hxc : ∀ e c, x.childAt e = some c → e = .loan := by
    intro e c hc
    rcases hxA with ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, _, rfl⟩
    · cases e with
      | loan => rfl
      | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc
    · cases e with
      | loan => rfl
      | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc
  refine h.envWrite_m333B hw fun k x' root out u' _ hb hwr hu' _ => ⟨?_, ?_⟩
  · intro S' ℓ α₀ α τ_p_0 τ_p w hm _ hx
    cases S' with
    | nil =>
        obtain rfl := Read.det hm (.base rfl rfl)
        exact absurd rfl (hxM ℓ α₀ α τ_p_0 τ_p w)
    | cons e T =>
        obtain ⟨c, hc, -⟩ := Read.cons_iff.mp hm
        obtain rfl := hxc e c hc
        exact absurd ⟨_, T, x, rfl, hwr.readback, hxA⟩ hx.2.2
  · intro _ _ _ _ _ _ _ _ Yb _ _ _ _ _ hwv _ X n hrX hn
    cases X with
    | nil =>
        obtain rfl := Read.det hrX (.base rfl rfl)
        exact absurd hn hxg
    | cons e T =>
        obtain ⟨c, hc, -⟩ := Read.cons_iff.mp hrX
        obtain rfl := hxc e c hc
        exact .of_arl ⟨Yb, T, x, rfl, hwv.readback, hxA⟩

/-- **Across an arrival at a give-back slot promise-landed chain-free** (the promise twin of
    `Env.DyingOuterSafe_m328B.arriveL_m333B`): an arrived borrow is not exposed (`harr`, G-SLOT at
    the root); in the content of a tracked exposed borrow above the slot, the slot is promise-landed
    chain-free (`hslotP`, the TCP-S / soft-slot fact): off the content's spine or in its activated
    content, every nested path is too; covered or deep below `⊥`, the slot is promise-safe (a
    give-back slot) and its cut covers the arrival (`Value.PromSlotSafe_m333B.arrival_cut_m333B`). -/
theorem Env.DyingPromSafe_m333B.arriveL_m333B {L Φ : Nat → Finset Lifetime} {G : BC.LftCtx}
    {Ω Ω' : Env} {π : Path} {x n : Value} (h : Env.DyingPromSafe_m333B D L Φ G Ω)
    (hw : EnvWrite Ω π x Ω') (hr : EnvRead Ω π n) (hng : n.GbSlot_m328B G)
    (harr : ∀ k xn root out, Call.Env.outOffset (k + 1) Ω ≤ π.pos →
      Ω.bindings[π.pos]? = some (.named xn, root) → Write root π.projs x out →
      ∀ (Z : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
        (τ_p_0 τ_p : BC.Ty) (w : Value), Read x Z (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
      ¬ out.ExposedMB D (π.projs ++ Z))
    (hslotP : ∀ k xn root, Call.Env.outOffset (k + 1) Ω ≤ π.pos →
      Ω.bindings[π.pos]? = some (.named xn, root) →
      ∀ (S : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty)
        (w₀ : Value) (Y : PathElems), π.projs = S ++ .deref :: Y →
        Read root S (.mutBorrow ℓ α₀ α τ_p_0 τ_p w₀) → ((α₀ ∈ L k ∧ α₀ ∉ Φ k) ∨ ∃ c, α = some c ∧ c ∈ L k ∧ c ∉ Φ k) →
        root.ExposedMB D S → Value.PromiseLandedFree_m316A D w₀ τ_p Y) :
    Env.DyingPromSafe_m333B D L Φ G Ω' := by
  refine h.envWrite_m333B hw fun k x' root out u hk hb hwr hu _ => ⟨?_, ?_⟩
  · intro S' ℓ α₀ α τ_p_0 τ_p w hm _ hx
    exact absurd hx (harr k x' root out hk hb hwr S' ℓ α₀ α τ_p_0 τ_p w hm)
  · have hl : Ω.lookup π.pos = some root := by simp [Env.lookup, hb]
    have hrn : Read root π.projs n := by
      cases hr with
      | base hl' hr' =>
          rw [hl] at hl'
          cases hl'
          exact hr'
    obtain rfl := Read.det hu hrn
    intro S ℓ α₀ α τ_p_0 τ_p w₀ w Yb hYb hm₀ htr hx₀ hf₀ hwv hrv X m _ _
    rcases hslotP k x' root hk hb S ℓ α₀ α τ_p_0 τ_p w₀ Yb hYb hm₀ htr hx₀ with
      hcov | hoff | hbb | harl
    · exact (hf₀ _ _ hrv hng).arrival_cut_m333B hwv hrv (.inl hcov)
    · exact .of_offSpine fun hs => hoff (Value.FoldedSpineAlong.write_tuD
        (Value.FoldedSpineAlong.of_append_tuD hs) (Write.reverse_tuD hwv hrv)
        fun e T he => by simpa using congrArg List.length he)
    · exact (hf₀ _ _ hrv hng).arrival_cut_m333B hwv hrv (.inr hbb)
    · exact .of_arl ((harl.write_at_m1w3 hwv).mono_m328B (List.prefix_append _ X))

/-- No borrow is exposed at or below a write at a slot landed chain-free at the root, of a node
    holding no live reservation. -/
theorem Value.LandedFreeD.noExposed_m333B {root out x u : Value} {W S' : PathElems}
    (hlf : root.LandedFreeD D W) (hw : Write root W x out) (hu : Read root W u)
    (hxH : ¬ x.HoldsLiveRes) : ¬ out.ExposedMB D (W ++ S') := by
  intro hx
  rcases hlf with hoff | hbb | harl
  · exact hoff (Value.FoldedSpineAlong.write_tuD
      (Value.FoldedSpineAlong.of_append_tuD hx.1) (Write.reverse_tuD hw hu)
      fun e T he => by simpa using congrArg List.length he)
  · exact hx.2.1 ((hbb.write_at_m1w3 hw hu (fun _ _ => hxH) hxH).mono_m288I
      (List.prefix_append W S'))
  · exact hx.2.2 ((harl.write_at_m1w3 hw).mono_m328B (List.prefix_append W S'))

/-- **Across a non-link node written at a landed soft slot** (the promise twin of
    `Env.DyingOuterSafe_m328B.softArrive_m333B`): the written node and the borrows in it are not
    exposed (the slot is landed chain-free at the root, `hslot`); in the content of a tracked
    exposed borrow above, the slot is promise-landed chain-free (`hslotP`, the soft-slot promise
    fact), so every path strictly below is promise-safe
    (`Value.PromSlotSafe_m333B.of_landedFree_nonLink_m333B`). -/
theorem Env.DyingPromSafe_m333B.softArrive_m333B {L Φ : Nat → Finset Lifetime} {G : BC.LftCtx}
    {Ω Ω' : Env} {π : Path} {x n : Value} (h : Env.DyingPromSafe_m333B D L Φ G Ω)
    (hw : EnvWrite Ω π x Ω') (hr : EnvRead Ω π n) (hnH : ¬ n.HoldsLiveRes)
    (hxH : ¬ x.HoldsLiveRes) (hxL : ¬ x.IsLink_m288I) (hxg : ¬ x.GbSlot_m328B G)
    (hslot : ∀ k x root, Call.Env.outOffset (k + 1) Ω ≤ π.pos →
      Ω.bindings[π.pos]? = some (.named x, root) → root.LandedFreeD D π.projs)
    (hslotP : ∀ k xn root, Call.Env.outOffset (k + 1) Ω ≤ π.pos →
      Ω.bindings[π.pos]? = some (.named xn, root) →
      ∀ (S : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty)
        (w₀ : Value) (Y : PathElems), π.projs = S ++ .deref :: Y →
        Read root S (.mutBorrow ℓ α₀ α τ_p_0 τ_p w₀) → ((α₀ ∈ L k ∧ α₀ ∉ Φ k) ∨ ∃ c, α = some c ∧ c ∈ L k ∧ c ∉ Φ k) →
        root.ExposedMB D S → Value.PromiseLandedFree_m316A D w₀ τ_p Y) :
    Env.DyingPromSafe_m333B D L Φ G Ω' := by
  refine h.envWrite_m333B hw fun k x' root out u hk hb hwr hu _ => ⟨?_, ?_⟩
  · intro S' _ _ _ _ _ _ _ _ hx
    exact absurd hx ((hslot k x' root hk hb).noExposed_m333B hwr hu hxH)
  · have hl : Ω.lookup π.pos = some root := by simp [Env.lookup, hb]
    have hrn : Read root π.projs n := by
      cases hr with
      | base hl' hr' =>
          rw [hl] at hl'
          cases hl'
          exact hr'
    obtain rfl := Read.det hu hrn
    intro S ℓ α₀ α τ_p_0 τ_p w₀ w Yb hYb hm₀ htr hx₀ _ hwv hrv X m hrX hm
    cases X with
    | nil =>
        obtain rfl := Read.det hrX (.base rfl rfl)
        exact absurd hm hxg
    | cons e T =>
        exact Value.PromSlotSafe_m333B.of_landedFree_nonLink_m333B
          (hslotP k x' root hk hb S ℓ α₀ α τ_p_0 τ_p w₀ Yb hYb hm₀ htr hx₀)
          hwv hrv hnH hxH hxL (List.cons_ne_nil e T)

/-! ### The give-backs -/

/-- **The promise-slot fact across a give-back** (the twin of `DirectReorgEnd.GiveBack.dyingSafe_m328B`):
    the borrow kills are dead ends (`leafWrite_m333B`); the borrowed values arrive at a give-back
    slot promise-landed chain-free (`arriveL_m333B`, the landing from TCP-S at the slot as a
    subject, `hslotSubj_m316A`, or from the soft-slot promise fact at a cyclic mutable loan,
    `hslotSoft_m316A`; an arrived borrow unexposed, `Env.arrFree_m316A`); the reserved activations'
    loan writes are activated loans, mutable or cyclic reserved loans over the reservation
    (`atSlot_m333B`), or a fake loan over one (`fml_m333B`); an activated borrow buries its
    content; the new borrow at a reserved borrow's slot by `softArrive_m333B`. No open input. -/
theorem DirectReorgEnd.GiveBack.dyingPromSafe_m333B {Δ : TyVarCtx} {G : BC.LftCtx}
    {L Φ : Nat → Finset Lifetime} {a b : Env} (hg : DirectReorgEnd.GiveBack D Δ G a b)
    (h : Env.DyingPromSafe_m333B D L Φ G a) (hT : Env.TrackedCrossPromise D L Φ a)
    (hsp : Env.SoftPromC_m316A D L Φ a) (hdl : Env.DyingOuterLanded D G a)
    (hsc : Env.SoftSlotsC_m210C D a) (hds : Env.DyingOuterSafe_m328B D G a)
    (hG : ∀ α₀, α₀ ∉ G.live → α₀ ∉ a.hidden) (hΦG : ∀ k, Φ k ⊆ G.live) :
    Env.DyingPromSafe_m333B D L Φ G b := by
  have hIn : Env.TrackedCrossPromiseIn_m55A D L Φ a a := hT.toIn_m55A
  have hdeadD : ∀ {α₀ : Lifetime}, BC.LftDead G (some α₀) → α₀ ∉ G.live := fun hd => by
    cases hd with
    | emptyDead hα_eq => cases hα_eq
    | dead hα_eq hn => cases hα_eq; exact hn
  have hΦd : ∀ {α₀ : Lifetime}, BC.LftDead G (some α₀) → ∀ k, α₀ ∉ Φ k :=
    fun hd k hm => hdeadD hd (hΦG k hm)
  have hdS : ∀ {α : Option Lifetime} {τ₁ τ₂ τ₃ τ₄ : BC.Ty} (e : PathElem) (Y : PathElems),
      ¬ (Value.deadMutBorrow α τ₁ τ₂ τ₃ τ₄ none).FoldedSpineAlong (e :: Y) := fun e Y hs => by
    cases e with
    | var | deref | loan | cycle | bot | field | ifThenElse =>
      simp [Value.FoldedSpineAlong] at hs
  have hdL : ∀ {α : Option Lifetime} {τ₁ τ₂ τ₃ τ₄ : BC.Ty} (β : Lifetime),
      ¬ (Value.deadMutBorrow α τ₁ τ₂ τ₃ τ₄ none).LoanAt [] β :=
    Value.not_loanAt_tuD (fun _ _ _ _ _ _ he => by cases he) (fun _ _ _ _ _ he => by cases he)
  have hhid₁ : ∀ {Ω₁ : Env} {π : Path} {α : Option Lifetime} {τ₁ τ₂ τ₃ τ₄ : BC.Ty}
      {a_s : Lifetime}, EnvWrite a π (.deadMutBorrow α τ₁ τ₂ τ₃ τ₄ none) Ω₁ → a_s ∉ a.hidden →
      a_s ∉ Ω₁.hidden := fun hw ha hh => by
    rcases EnvWrite.hidden_mem_m55A hw _ hh with hh | hh
    · exact ha hh
    · simp [Value.hidden] at hh
  have hdead₁ : ∀ {Ω₁ : Env} {π : Path} {α : Option Lifetime} {τ₁ τ₂ τ₃ τ₄ : BC.Ty},
      EnvWrite a π (.deadMutBorrow α τ₁ τ₂ τ₃ τ₄ none) Ω₁ →
      Env.DyingPromSafe_m333B D L Φ G Ω₁ :=
    fun hw => h.leafWrite_m333B hw hdS (fun _ _ _ _ _ _ he => by cases he) fun h => h.elim
  cases hg with
  | mutBorrowKill _ hl hdisj hdead _ hw₁ _ _ _ hw₂ =>
      have hha := hG _ (hdeadD hdead)
      have hIn₁ := hIn.envWrite_deadEnd hw₁ hdS hdL (fun _ hs => by simp [Value.SoftNode] at hs)
        (fun _ _ _ _ _ _ he => by cases he)
      have hr₂ := (hw₁.read_disjoint hdisj).mpr hl
      exact (hdead₁ hw₁).arriveL_m333B hw₂ hr₂ (hdeadD hdead)
        (Env.arrFree_m316A (Env.slot_envWrite_tuD hw₁ hdisj (hdl.slot_tuD hG hl
          (.inl (.inl ⟨_, _, _, _, _, .base rfl rfl⟩)) hdead))
          ((hds.slotDead_m328B hl (.inl (.inl (.inl ⟨_, _, _, _, _, .base rfl rfl⟩))) hdead).envWrite_m328B hw₁ hdisj hl fun h => h.elim))
        (hIn₁.hslotSubj_m316A hr₂ (.inl (.inl (.inl ⟨_, _, _, _, _, .base rfl rfl⟩)))
          (hΦd hdead) (hhid₁ hw₁ hha) hha)
  | pinnedMutBorrowKill _ hl hdisj hdead _ hw₁ _ _ _ hw₂ =>
      have hha := hG _ (hdeadD hdead)
      have hIn₁ := hIn.envWrite_deadEnd hw₁ hdS hdL (fun _ hs => by simp [Value.SoftNode] at hs)
        (fun _ _ _ _ _ _ he => by cases he)
      have hr₂ := (hw₁.read_disjoint hdisj).mpr hl
      exact (hdead₁ hw₁).arriveL_m333B hw₂ hr₂ (hdeadD hdead)
        (Env.arrFree_m316A (Env.slot_envWrite_tuD hw₁ hdisj (hdl.slot_tuD hG hl
          (.inl (.inl ⟨_, _, _, _, _, .base rfl rfl⟩)) hdead))
          ((hds.slotDead_m328B hl (.inl (.inl (.inl ⟨_, _, _, _, _, .base rfl rfl⟩))) hdead).envWrite_m328B hw₁ hdisj hl fun h => h.elim))
        (hIn₁.hslotSubj_m316A hr₂ (.inl (.inl (.inl ⟨_, _, _, _, _, .base rfl rfl⟩)))
          (hΦd hdead) (hhid₁ hw₁ hha) hha)
  | virtualMutLoan hl hdead _ _ _ _ hw =>
      have hha := hG _ (hdeadD hdead)
      exact h.arriveL_m333B hw hl (hdeadD hdead)
        (Env.arrFree_m316A (hdl.slot_tuD hG hl (.inl (.inr ⟨_, _, _, _, .base rfl rfl⟩)) hdead)
          (hds.slotDead_m328B hl (.inl (.inl (.inr ⟨_, _, _, _, .base rfl rfl⟩))) hdead))
        (hIn.hslotSubj_m316A hl (.inl (.inl (.inr ⟨_, _, _, _, .base rfl rfl⟩))) (hΦd hdead) hha
          hha)
  | cyclicMutBorrow _ hl hdisj hw₁ _ _ _ hw₂ =>
      have hs₁ := hsp.envWrite_deadEnd_m316A hw₁ hdS (fun _ _ _ _ _ _ he => by cases he)
        (fun _ _ h => absurd h (Value.not_softC_m284A rfl))
      have hr₂ := (hw₁.read_disjoint hdisj).mpr hl
      exact (hdead₁ hw₁).arriveL_m333B hw₂ hr₂ trivial
        (Env.arrFree_m316A (Env.slot_envWrite_tuD hw₁ hdisj
          (hsc.slot hl (.inl ⟨_, _, _, _, _, _, rfl⟩)))
          ((hds.slot_m328B hl trivial).envWrite_m328B hw₁ hdisj hl fun h => h.elim))
        (hs₁.hslotSoft_m316A hr₂ (.inl ⟨_, _, _, _, _, _, rfl⟩))
  | @resBorrowActivate π_l π_b π_src res_l res_b vis vis' ℓ α₀ α_b β₀ β'_l α_l β_b β_l τ_p_l
      τ_f_l τ_p_b τ_f_b_0 τ_f_b τ_s_l τ_s_b v_c v_p v_b v'_b v_l v'_l v''_l v_src Ω₁ P_src Α_b
      hl hb hdead hdisj _ _ _ hvb hv'b _ _ hvl hv'l hv''l hw₁ hw₂ =>
      have hha := hG _ (hdeadD hdead)
      have hl'' : ¬ v''_l.HoldsLiveRes := by
        subst hvl hv'l hv''l
        exact Value.not_holds_ite_m284A (fun h => h)
          (Value.not_holds_ite_m284A (fun h => h) (fun h => h))
      have hs₁ : Env.SoftPromC_m316A D L Φ Ω₁ := by
        subst hvl hv'l hv''l
        exact hsp.arriveP_m316A hw₁ hl
          (hIn.hslotSubj_m316A hl Value.resLoan_subj_m316A (hΦd hdead) hha hha)
          (.of_not_topHolds (Value.not_topHolds_ite_m328B (Value.not_topHolds_m328B (fun h => h) rfl)
            (Value.not_topHolds_ite_m328B (Value.not_topHolds_m328B (fun h => h) rfl)
              (Value.not_topHolds_m328B (fun h => h) rfl))))
          fun _ _ _ _ _ _ hwr _ _ _ _ _ _ _ hZ => Write.notExposed_m316A hwr
            (.ite Value.mbBuried_activatedResLoan_m53A
              (.ite (Value.MBBuried_m53A.fakeMutLoan Value.mbBuried_mutLoan_m95D)
                Value.mbBuried_mutLoan_m95D)) hZ
      have h₁ : Env.DyingPromSafe_m333B D L Φ G Ω₁ := by
        subst hvl hv'l hv''l
        cases res_l with
        | true => exact h.actWrite_m333B hw₁ (.inr ⟨_, _, _, _, _, _, rfl⟩)
        | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at hw₁
            split at hw₁
            · exact h.fml_m333B hl (hdeadD hdead) hw₁ (fun h => h) Value.mutLoan_noSpine_m328B
                fun _ _ _ _ _ _ he => by cases he
            · exact h.atSlot_m333B hl hw₁ (fun _ => hdeadD hdead) (fun h => h)
                Value.mutLoan_noSpine_m328B fun _ _ _ _ _ _ he => by cases he
      have hr₂ := (hw₁.read_disjoint hdisj).mpr hb
      subst hv'b
      cases res_b with
      | true => exact h₁.actWrite_m333B hw₂ (.inl ⟨_, _, _, _, _, rfl⟩)
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hw₂
          subst hvb
          exact h₁.softArrive_m333B hw₂ hr₂ (fun h => h) (fun h => h) (fun h => h) (fun h => h)
            (Env.slot_envWrite_tuD hw₁ hdisj
              (hsc.slot hb (.inr (.inr ⟨_, _, _, _, _, _, _, _, _, rfl⟩))) hl'')
            (hs₁.hslotSoft_m316A hr₂ (.inr (.inr ⟨_, _, _, _, _, _, _, _, _, rfl⟩)))
  | @resBorrowCyclic π_l Pi_b res_l res_b vis vis' ℓ Α_c α₀ α_b β₀ β'_l α_l β_b β_l τ_p_l τ_f_l
      τ_p_b τ_f_b_0 τ_f_b τ_s_l τ_s_b v_c v'_c v_b v'_b v_l v'_l v''_l
      hl _ hdead _ _ _ _ _ hvl hv'l hv''l hw =>
      subst hvl hv'l hv''l
      cases res_l with
      | true => exact h.actWrite_m333B hw (.inr ⟨_, _, _, _, _, _, rfl⟩)
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hw
          split at hw
          · exact h.fml_m333B hl (hdeadD hdead) hw (fun h => h)
              Value.cyclicResLoan_noSpine_m328B fun _ _ _ _ _ _ he => by cases he
          · exact h.atSlot_m333B hl hw (fun _ => hdeadD hdead) (fun h => h)
              Value.cyclicResLoan_noSpine_m328B fun _ _ _ _ _ _ he => by cases he
  | cyclicResBorrow hl hb hdisj _ _ _ hw₁ hw₂ =>
      have hs₁ := hsp.envWrite_kill_m316A hw₁ (fun e hs => by
          cases e with
          | var | deref | loan | cycle | bot | field | ifThenElse =>
            simp [Value.FoldedSpineAlong] at hs)
        (fun _ _ _ _ _ _ he => by cases he) (fun _ _ h => absurd h (Value.not_softC_m284A rfl))
      have hr₂ := (hw₁.read_disjoint hdisj).mpr hb
      exact (h.atSlot_m333B hl hw₁ (fun h => h) (fun h => h) Value.mutLoan_noSpine_m328B
        fun _ _ _ _ _ _ he => by cases he).softArrive_m333B hw₂ hr₂ (fun h => h) (fun h => h)
          (fun h => h) (fun h => h)
          (Env.slot_envWrite_tuD hw₁ hdisj (hsc.slot hb (.inr (.inl ⟨_, _, _, _, _, _, _, _, rfl⟩))))
          (hs₁.hslotSoft_m316A hr₂ (.inr (.inl ⟨_, _, _, _, _, _, _, _, rfl⟩)))
  | cyclicResBorrowMutReturn hl _ hβ₀ _ _ _ _ _ _ _ hw =>
      have hha := hG _ (hdeadD hβ₀)
      exact h.arriveL_m333B hw hl (hdeadD hβ₀)
        (Env.arrFree_m316A (hdl.softSlot_m130I hG hl rfl hβ₀)
          (hds.slotDead_m328B hl (.inr rfl) hβ₀))
        (hIn.hslotSubj_m316A hl (.inr (.inr ⟨_, _, _, _, _, _, _, .base rfl rfl⟩)) (hΦd hβ₀) hha
          hha)

/-! ### One step, the run, the entry -/

/-- **Across a rewrite of an inert node by an inert node with the same children** (twin of
    `Env.DyingOuterSafe_m328B.envWrite_inert_m328B`), no mutable borrow. -/
theorem Env.DyingPromSafe_m333B.envWrite_inert_m333B {L Φ : Nat → Finset Lifetime}
    {G : BC.LftCtx} {Ω Ω' : Env} {π : Path} {u x : Value}
    (h : Env.DyingPromSafe_m333B D L Φ G Ω) (hr : EnvRead Ω π u) (hw : EnvWrite Ω π x Ω')
    (hc : ∀ e, x.childAt e = u.childAt e)
    (hs : ∀ e, u.FoldedSpineAlong [e] ↔ x.FoldedSpineAlong [e])
    (hu : u.InertTuD) (hx : x.InertTuD) (hhold : x.HoldsLiveRes ↔ u.HoldsLiveRes)
    (hL : x.IsLink_m288I ↔ u.IsLink_m288I) (hK : x.GbSlot_m328B G → u.GbSlot_m328B G)
    (hxM : ∀ ℓ α₀ α τ_p_0 τ_p w, x ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w) :
    Env.DyingPromSafe_m333B D L Φ G Ω' := by
  obtain ⟨hH, hA⟩ := Value.headEq_of_inert_m23 hc hs hu hx hhold
  obtain ⟨hH', hA'⟩ := Value.headEq_of_inert_m23 (fun e => (hc e).symm) (fun e => (hs e).symm)
    hx hu hhold.symm
  exact h.envWrite_same_m333B hr hw hH hA hH' hA' hL hK
    fun _ ℓ α₀ α τ_p_0 τ_p w he _ => absurd he (hxM ℓ α₀ α τ_p_0 τ_p w)

/-- **Across the ending of the hard shared borrows**: leaf writes. -/
theorem Env.DyingPromSafe_m333B.shrEnvEnd_m333B {L Φ : Nat → Finset Lifetime} {G Γ : BC.LftCtx}
    {Ω Ω' : Env} (h : Env.DyingPromSafe_m333B D L Φ G Ω) (hs : ShrEnvEnd Γ Ω Ω') :
    Env.DyingPromSafe_m333B D L Φ G Ω' := by
  induction hs with
  | refl => exact h
  | tail _ hs ih =>
      cases hs with
      | kill _ _ hw =>
          exact ih.leafWrite_m333B hw (fun e Y hs => by
            cases e with
            | var | deref | loan | cycle | bot | field | ifThenElse =>
              simp [Value.FoldedSpineAlong] at hs) (fun _ _ _ _ _ _ he => by cases he)
            (fun h => h)

/-- **Across `ReorgEnd-EnlargeCyclicSets`** (twin of
    `Env.DyingOuterSafe_m328B.enlargeCyclicSets_m328B`). -/
theorem Env.DyingPromSafe_m333B.enlargeCyclicSets_m333B {L Φ : Nat → Finset Lifetime}
    {G Γ : BC.LftCtx} {Ω Ω' : Env} (h : Env.DyingPromSafe_m333B D L Φ G Ω)
    (he : EnlargeCyclicSets Γ Ω Ω') : Env.DyingPromSafe_m333B D L Φ G Ω' := by
  induction he with
  | refl => exact h
  | tail _ hs ih =>
      cases hs with
      | mutable hb hl _ _ hw₁ hw₂ =>
          have hl₁ := EnvWrite.enlargeMut_loan_read hb hl hw₁
          refine (ih.leafWrite_m333B hw₁ (fun e Y hs => by
            cases e with
            | var | deref | loan | cycle | bot | field | ifThenElse =>
              simp [Value.FoldedSpineAlong] at hs) (fun _ _ _ _ _ _ he => by cases he)
            (fun h => h)).envWrite_inert_m333B hl₁ hw₂
            (PathElem.forall_tu rfl rfl rfl rfl rfl (fun _ => rfl) rfl) (fun e => ?_)
            (Value.SoftSlotC_m210C.inert_m284A (.inl ⟨_, _, _, _, _, _, rfl⟩))
            (Value.SoftSlotC_m210C.inert_m284A (.inl ⟨_, _, _, _, _, _, rfl⟩)) Iff.rfl Iff.rfl
            (fun h => h) (fun _ _ _ _ _ _ he => by cases he)
          cases e with
          | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.FoldedSpineAlong]
      | reserved hl hb _ _ hw₁ hw₂ =>
          refine (ih.envWrite_inert_m333B hl hw₁
            (PathElem.forall_tu rfl rfl rfl rfl rfl (fun _ => rfl) rfl) (fun e => ?_)
            Value.inert_cyclicResLoan_m328B Value.inert_cyclicResLoan_m328B Iff.rfl Iff.rfl
            (fun h => h) (fun _ _ _ _ _ _ he => by cases he)).leafWrite_m333B hw₂ (fun e Y hs => by
              cases e with
              | var | deref | loan | cycle | bot | field | ifThenElse =>
                simp [Value.FoldedSpineAlong] at hs) (fun _ _ _ _ _ _ he => by cases he)
              (fun h => h)
          cases e with
          | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.FoldedSpineAlong]

/-- **The promise-slot fact across one End-phase step** (twin of `DirectReorgEnd.dyingSafe_m328B`),
    given it across the step when it is a give-back (`hgb`). -/
theorem DirectReorgEnd.dyingPromSafe_m333B {Δ : TyVarCtx} {G : BC.LftCtx}
    {L Φ : Nat → Finset Lifetime} {Ω Ω' : Env} (h : DirectReorgEnd D Δ G Ω Ω')
    (hgb : DirectReorgEnd.GiveBack D Δ G Ω Ω' →
      Env.DyingPromSafe_m333B D L Φ G Ω → Env.DyingPromSafe_m333B D L Φ G Ω')
    (hs : Env.DyingPromSafe_m333B D L Φ G Ω) : Env.DyingPromSafe_m333B D L Φ G Ω' := by
  cases h with
  | deadMutBorrow _ hw => exact hs.leafWrite_m333B hw (fun e Y h => by
        cases e with
        | deref | loan | bot | var | cycle | field _ | ifThenElse =>
            simp [Value.FoldedSpineAlong] at h) (fun _ _ _ _ _ _ he => by cases he) (fun h => h)
  | pinnedMutBorrowReset _ _ hw => exact hs.leafWrite_m333B hw (fun e Y h => by
        cases e with
        | deref | loan | bot | var | cycle | field _ | ifThenElse =>
            simp [Value.FoldedSpineAlong] at h) (fun _ _ _ _ _ _ he => by cases he) (fun h => h)
  | deadShrBorrow _ hw => exact hs.leafWrite_m333B hw (fun e Y h => by
        cases e with
        | deref | loan | bot | var | cycle | field _ | ifThenElse =>
            simp [Value.FoldedSpineAlong] at h) (fun _ _ _ _ _ _ he => by cases he) (fun h => h)
  | shrBorrowKeep _ _ _ hw => exact hs.leafWrite_m333B hw (fun e Y h => by
        cases e with
        | deref | loan | bot | var | cycle | field _ | ifThenElse =>
            simp [Value.FoldedSpineAlong] at h) (fun _ _ _ _ _ _ he => by cases he) (fun h => h)
  | shrBorrowKill _ _ hw => exact hs.leafWrite_m333B hw (fun e Y h => by
        cases e with
        | deref | loan | bot | var | cycle | field _ | ifThenElse =>
            simp [Value.FoldedSpineAlong] at h) (fun _ _ _ _ _ _ he => by cases he) (fun h => h)
  | shrLoan hr _ hw =>
      exact hs.envWrite_inert_m333B hr hw
        (PathElem.forall_tu rfl rfl rfl rfl rfl (fun _ => rfl) rfl) (fun e => by
            cases e with
            | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.FoldedSpineAlong])
        Value.inert_shrLoan_tuD Value.inert_shrLoan_tuD Iff.rfl Iff.rfl (fun h => h)
        fun _ _ _ _ _ _ he => by cases he
  | mutBorrowKeep hr _ _ hw =>
      refine hs.envWrite_same_m333B hr hw Value.walkHeadEq_mutBorrow_tuD
        Value.anchorHeadEq_mutBorrow_tuD Value.walkHeadEq_mutBorrow_tuD
        Value.anchorHeadEq_mutBorrow_tuD Iff.rfl (fun h => h) ?_
      intro k ℓ α₀ α τ_p_0 τ_p w he htr
      cases he
      refine ⟨_, rfl, ?_⟩
      rcases htr with h₀ | ⟨c, hc, -⟩
      · exact .inl h₀
      · cases hc
  | mutBorrowKill h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 =>
      exact hgb (.mutBorrowKill h1 h2 h3 h4 h5 h6 h7 h8 h9 h10) hs
  | virtualMutLoan h1 h2 h3 h4 h5 h6 h7 =>
      exact hgb (.virtualMutLoan h1 h2 h3 h4 h5 h6 h7) hs
  | fakeMutLoan hr _ hw =>
      exact hs.envWrite_inert_m333B hr hw
        (PathElem.forall_tu rfl rfl rfl rfl rfl (fun _ => rfl) rfl) (fun e => by
            cases e with
            | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.FoldedSpineAlong])
        Value.inert_fakeMutLoan_tuD Value.inert_fakeMutLoan_tuD Iff.rfl Iff.rfl (fun h => h)
        fun _ _ _ _ _ _ he => by cases he
  | cyclicMutBorrowKeep _ hw => exact hs.leafWrite_m333B hw (fun e Y h => by
        cases e with
        | deref | loan | bot | var | cycle | field _ | ifThenElse =>
            simp [Value.FoldedSpineAlong] at h) (fun _ _ _ _ _ _ he => by cases he) (fun h => h)
  | cyclicMutLoan hr _ hw =>
      exact hs.envWrite_inert_m333B hr hw
        (PathElem.forall_tu rfl rfl rfl rfl rfl (fun _ => rfl) rfl) (fun e => by
            cases e with
            | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.FoldedSpineAlong])
        (Value.SoftSlotC_m210C.inert_m284A (.inl ⟨_, _, _, _, _, _, rfl⟩))
        (Value.SoftSlotC_m210C.inert_m284A (.inl ⟨_, _, _, _, _, _, rfl⟩)) Iff.rfl Iff.rfl
        (fun h => h) fun _ _ _ _ _ _ he => by cases he
  | mutBorrowCyclic _ _ _ _ _ hw => exact hs.leafWrite_m333B hw (fun e Y h => by
        cases e with
        | deref | loan | bot | var | cycle | field _ | ifThenElse =>
            simp [Value.FoldedSpineAlong] at h) (fun _ _ _ _ _ _ he => by cases he) (fun h => h)
  | pinnedMutBorrowKill h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 =>
      exact hgb (.pinnedMutBorrowKill h1 h2 h3 h4 h5 h6 h7 h8 h9 h10) hs
  | pinnedMutBorrowCyclic _ _ _ _ _ hw => exact hs.leafWrite_m333B hw (fun e Y h => by
        cases e with
        | deref | loan | bot | var | cycle | field _ | ifThenElse =>
            simp [Value.FoldedSpineAlong] at h) (fun _ _ _ _ _ _ he => by cases he) (fun h => h)
  | cyclicMutBorrow h1 h2 h3 h4 h5 h6 h7 h8 =>
      exact hgb (.cyclicMutBorrow h1 h2 h3 h4 h5 h6 h7 h8) hs
  | resBorrowKeep _ _ _ hw => exact hs.leafWrite_m333B hw (fun e Y h => by
        cases e with
        | deref | loan | bot | var | cycle | field _ | ifThenElse =>
            simp [Value.FoldedSpineAlong] at h) (fun _ _ _ _ _ _ he => by cases he) (fun h => h)
  | resBorrowActivate h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 =>
      exact hgb (.resBorrowActivate h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16) hs
  | resBorrowCyclic h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 =>
      exact hgb (.resBorrowCyclic h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12) hs
  | cyclicResBorrow h1 h2 h3 h4 h5 h6 h7 h8 =>
      exact hgb (.cyclicResBorrow h1 h2 h3 h4 h5 h6 h7 h8) hs
  | cyclicResBorrowMutReturn h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 =>
      exact hgb (.cyclicResBorrowMutReturn h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11) hs
  | cyclicResBorrowKeep _ _ _ hw => exact hs.leafWrite_m333B hw (fun e Y h => by
        cases e with
        | deref | loan | bot | var | cycle | field _ | ifThenElse =>
            simp [Value.FoldedSpineAlong] at h) (fun _ _ _ _ _ _ he => by cases he) (fun h => h)
  | activatedResBorrow _ _ _ hw => exact hs.actWrite_m333B hw (.inl ⟨_, _, _, _, _, rfl⟩)
  | @resLoanKeep _ res _ _ _ _ _ _ _ _ _ _ hr _ _ hw =>
      cases res with
      | false =>
          exact hs.envWrite_same_m333B hr hw Value.headEq_resLoan_tuD.1
            Value.headEq_resLoan_tuD.2.1 Value.headEq_resLoan_tuD.1 Value.headEq_resLoan_tuD.2.1
            Iff.rfl (fun h => h) fun _ _ _ _ _ _ _ he _ => by cases he
      | true =>
          exact hs.envWrite_same_m333B hr hw Value.headEq_resLoan_tuD.1
            Value.headEq_resLoan_tuD.2.1 Value.headEq_resLoan_tuD.1 Value.headEq_resLoan_tuD.2.1
            Iff.rfl (fun h => h) fun _ _ _ _ _ _ _ he _ => by cases he
  | activatedResLoan _ _ _ hw => exact hs.actWrite_m333B hw (.inr ⟨_, _, _, _, _, _, rfl⟩)
  | enlargeCyclicSets he => exact hs.enlargeCyclicSets_m333B he

/-- **TCP-S, the soft-slot promise fact and the promise-slot fact along a checked run, jointly**
    (`ReorgEnd.Checked.tcpSoft_m316A` with its promise-slot input carried alongside instead of
    assumed at every state): each step reads the three at its source only, with the root facts of
    the run (`hR`: the slot fact, the dying outer loans, the soft slots). -/
theorem ReorgEnd.Checked.tcpProm_m333B {Δ : TyVarCtx} {G : BC.LftCtx}
    {L Φ : Nat → Finset Lifetime} {Ω Ω' : Env} (hc : ReorgEnd.Checked D Δ G Ω Ω')
    (hC : ∀ a b, ReorgEnd.Checked D Δ G Ω a → DirectReorgEnd D Δ G a b →
      Env.ChainSubTuD a b)
    (hΦG : ∀ k, Φ k ⊆ G.live)
    (hR : ∀ a, ReorgEnd.Checked D Δ G Ω a → Env.DyingOuterSafe_m328B D G a ∧
      Env.DyingOuterLanded D G a ∧ Env.SoftSlotsC_m210C D a)
    (h : Env.TrackedCrossPromise D L Φ Ω ∧ Env.SoftPromC_m316A D L Φ Ω ∧
      Env.DyingPromSafe_m333B D L Φ G Ω) :
    Env.TrackedCrossPromise D L Φ Ω' ∧ Env.SoftPromC_m316A D L Φ Ω' ∧
      Env.DyingPromSafe_m333B D L Φ G Ω' := by
  induction hc with
  | refl => exact h
  | @tail a b hprefix hlast ih =>
      obtain ⟨hds, hdl, hsc⟩ := hR a hprefix
      obtain ⟨-, -, hs, Γ₀, Alpha, -, hG, -⟩ := hlast
      have hGh : ∀ α₀, α₀ ∉ G.live → α₀ ∉ a.hidden := fun α₀ hα hh => hα (by
        rw [hG, Env.hctx_live_mem_iff]
        exact .inr hh)
      exact ⟨hs.tcp_m55A (fun hg hT => hT.giveBackS_m316A hg ih.2.1 hdl hsc hGh hΦG
          (hC _ _ hprefix hs) hds ih.2.2) (hC _ _ hprefix hs) ih.1,
        hs.softPromC_m316A (fun hg hsp => hsp.giveBack_m316A hg ih.1 hdl hsc hGh hΦG hds
          ih.2.2) ih.2.1,
        hs.dyingPromSafe_m333B (fun hg hdp => hg.dyingPromSafe_m333B hdp ih.1 ih.2.1 hdl hsc hds
          hGh hΦG) ih.2.2⟩

/-- **The promise-slot fact at every state of the End's checked run, from its entry** (round m333B,
    promise twins step 2; twin of `Env.EndRunSafe_m328B.of_entry_m328B`): TCP-S at `(H₀, Γ.frozen)`
    and the soft-slot promise fact at the End's entry from the invariant (as
    `Env.TrackedCrossPromise.walkStart_m316A`), the root facts of the run from the slot fact at the
    entry (`hS0`), then `ReorgEnd.Checked.tcpProm_m333B`. -/
theorem Env.EndRunPromSafe_m333B.of_entry_m333B {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Alpha : Finset Lifetime} {Ω : Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω) (hgroup : BC.NoOutliveFrozen Γ Alpha)
    (hS0 : Env.DyingOuterSafe_m328B D (Env.hctx (Γ.kill Alpha) Ω) Ω)
    (h0 : Env.DyingPromSafe_m333B D (fun _ => Ω.hidden.toFinset) (fun _ => Γ.frozen)
      (Env.hctx (Γ.kill Alpha) Ω) Ω) :
    Env.EndRunPromSafe_m333B D Δ (fun _ => Ω.hidden.toFinset) (fun _ => Γ.frozen) Γ Alpha Ω := by
  intro a ha
  have hC : ∀ a b, ReorgEnd.Checked D Δ (Env.hctx (Γ.kill Alpha) Ω)
      (Ω.endHardShrBorrows (Env.hctx (Γ.kill Alpha) Ω)) a →
      DirectReorgEnd D Δ (Env.hctx (Γ.kill Alpha) Ω) a b →
      Env.ChainSubTuD a b :=
    fun _ _ _ hs => hs.chainSub_zero_m219A
  have hLL : Env.LoansLandedOuter D Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.loansLandedOuter
  have hshr := Env.endHardShrBorrows_shr (Γ := Env.hctx (Γ.kill Alpha) Ω)
    (fun _ hα => BC.LftDead.dead rfl hα) Ω
  have hdl₀ : Env.DyingOuterLanded D (Env.hctx (Γ.kill Alpha) Ω)
      (Ω.endHardShrBorrows (Env.hctx (Γ.kill Alpha) Ω)) :=
    ((Env.P3D.of_landing_tuD (Env.DyingOuterLanded.of_loansLanded hLL hgroup)).shrEnvEnd hshr).2
  have hP : Env.TrackedCrossPromise D (fun _ => Ω.hidden.toFinset) (fun _ => Γ.frozen) Ω :=
    Env.PromiseLandedOuter.toTcpHid_m285I
      (by simpa only [Env.consAnonList_nil] using hinv.promiseLandedOuter)
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  have hsp : Env.SoftPromC_m316A D (fun _ => Ω.hidden.toFinset) (fun _ => Γ.frozen) Ω :=
    Env.SoftPromC_m316A.entry_m316A hinv.closedCycles hwf
  have hR := fun a (ha : ReorgEnd.Checked D Δ (Env.hctx (Γ.kill Alpha) Ω)
      (Ω.endHardShrBorrows (Env.hctx (Γ.kill Alpha) Ω)) a) =>
    ha.dyingSafe_m328B hC ⟨hS0.shrEnvEnd_m328B hshr, hdl₀, Env.SoftSlotsC_m210C.endEntry_m284A hinv⟩
  exact (ha.tcpProm_m333B hC
    (fun _ x hx => Env.hctx_frozen_live_tuD hgroup x (Finset.mem_union_left _ hx)) hR
    ⟨hP.shrEnvEnd_m55A hshr, hsp.shrEnvEnd_m316A hshr, h0.shrEnvEnd_m333B hshr⟩).2.2

end BorrowCheck.LLBCA

end
