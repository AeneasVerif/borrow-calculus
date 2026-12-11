module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.TrackedUncrossableXCore
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.SlShiftDrop
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.SlShiftKit
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.TrackedUncrossableDrop
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.Invariant

/-!
# P3 at exposed borrows: the dead-hidden cleanup (round m24, w1)

The X twin of `Env.TrackedUncrossable.dropDeadHidden` (`reports/bc3-w3-m28.md` §3). The cleanup is
a sequence of removals of single shared loan nodes (`Value.dropDeadHidden_chain_tuD`); across
each, read backwards as the insertion of the node, an exposed crossable borrow of the smaller
value is one of the larger value at the corresponding path (`PathElems.ShiftTuD`): its read
(`Read.slFwd_tuD`), its crossability (`Value.WrapCrossableAt.slFwd_m24`) and its exposure
(`Value.ExposedMB.slFwd_m24`: folded spines forward, the deep-⊥ and activated-content positions
back by the shared-loan shift kit). Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx}

/-- A single box/borrow/conditional step is kept by replacing a child. -/
theorem Value.boxBorrowIteAlong_single_setChildTuD_m24 {v c₀ c : Value} {e₁ e : PathElem}
    (hc : v.childAt e₁ = some c₀) :
    (v.setChildTuD e₁ c).BoxBorrowIteAlong [e] ↔ v.BoxBorrowIteAlong [e] := by
  cases v with
  | tuple vs =>
      cases e₁ with
      | field i =>
          simp only [Value.childAt] at hc
          have hi := (List.getElem?_eq_some_iff.mp hc).1
          cases e with
          | field j =>
              simp only [Value.setChildTuD, Value.BoxBorrowIteAlong, and_true]
              by_cases hij : i = j
              · subst hij
                simp [List.getElem?_set_self hi, hc]
              · simp [List.getElem?_set_ne hij]
          | var | deref | loan | cycle | bot | ifThenElse =>
              simp [Value.setChildTuD, Value.BoxBorrowIteAlong]
      | var | deref | loan | cycle | bot | ifThenElse => simp [Value.childAt] at hc
  | resLoan res =>
      cases res with
      | false | true =>
          cases e₁ with
          | var | deref | loan | cycle | bot | field | ifThenElse =>
              cases e with
              | var | deref | loan | cycle | bot | field | ifThenElse =>
                  simp [Value.setChildTuD, Value.BoxBorrowIteAlong]
  | shrLoan vis =>
      cases vis with
      | false | true =>
          cases e₁ with
          | var | deref | loan | cycle | bot | field | ifThenElse =>
              cases e with
              | var | deref | loan | cycle | bot | field | ifThenElse =>
                  simp [Value.setChildTuD, Value.BoxBorrowIteAlong]
  | bot o τ =>
      cases o with
      | none | some =>
          cases e₁ with
          | var | deref | loan | cycle | bot | field | ifThenElse =>
              cases e with
              | var | deref | loan | cycle | bot | field | ifThenElse =>
                  simp [Value.setChildTuD, Value.BoxBorrowIteAlong]
  | deadMutBorrow _ _ _ _ _ o | deadShrBorrow _ _ _ o =>
      cases o with
      | none | some =>
          cases e₁ with
          | var | deref | loan | cycle | bot | field | ifThenElse =>
              cases e with
              | var | deref | loan | cycle | bot | field | ifThenElse =>
                  simp [Value.setChildTuD, Value.BoxBorrowIteAlong]
  | lit | var | mutLoan | mutBorrow | cyclicMutLoan | cyclicMutBorrow | pinnedMutBorrow
  | virtualMutLoan | fakeMutLoan | shrBorrow | resBorrow | activatedResBorrow | cyclicResBorrow
  | activatedResLoan | cyclicResLoan | box | adt | fnPtr | ifThenElse | variants =>
      cases e₁ with
      | var | deref | loan | cycle | bot | field | ifThenElse =>
          cases e with
          | var | deref | loan | cycle | bot | field | ifThenElse =>
              simp [Value.setChildTuD, Value.BoxBorrowIteAlong]

/-- **Box/borrow/conditional paths correspond forward across an inserted shared loan.** -/
theorem Value.BoxBorrowIteAlong.slFwd_m24 : ∀ (W : PathElems) {x x' m : Value} {vis : Bool}
    {ℓ : LoanId} {α : Option Lifetime} {P P' : PathElems}, Read x W m →
    Write x W (.shrLoan vis ℓ α m) x' → x.BoxBorrowIteAlong P → PathElems.ShiftTuD W P P' →
    x'.BoxBorrowIteAlong P'
  | [], x, x', m, vis, ℓ, α, P, P', hr, hw, h, hP => by
      obtain rfl := Read.det hr (.base rfl rfl)
      have hx' : x' = .shrLoan vis ℓ α m := by
        cases hw with
        | base _ ho => exact ho
        | _ => simp_all
      subst hx'
      cases hP with
      | out hn =>
          cases P with
          | nil => trivial
          | cons e Y => exact absurd rfl (hn e Y)
      | thru Y => simpa [Value.BoxBorrowIteAlong] using h
  | e :: W', x, x', m, vis, ℓ, α, P, P', hr, hw, h, hP => by
      obtain ⟨c, c', hc, hwc, rfl⟩ := Write.cons_tuD hw
      obtain ⟨c₀, hc₀, hr'⟩ := Read.cons_iff.mp hr
      rw [hc] at hc₀
      cases hc₀
      cases P with
      | nil =>
          cases hP with
          | out => trivial
      | cons e' P₁ =>
          obtain ⟨h₁, d, hd, hP₁⟩ := Value.boxBorrowIteAlong_cons_iff.mp h
          by_cases he : e' = e
          · subst he
            have hd' : d = c := by rw [hc] at hd; exact (Option.some.inj hd).symm
            subst hd'
            obtain ⟨P₁', rfl, hS⟩ : ∃ P₁', P' = e' :: P₁' ∧ PathElems.ShiftTuD W' P₁ P₁' := by
              cases hP with
              | out hn =>
                  exact ⟨P₁, rfl, .out fun a Y hY => hn a Y (by rw [hY]; simp)⟩
              | thru Y => exact ⟨_, rfl, .thru Y⟩
            exact Value.boxBorrowIteAlong_cons_iff.mpr
              ⟨(Value.boxBorrowIteAlong_single_setChildTuD_m24 hc).mpr h₁, c',
                Value.childAt_setChildTuD_self hc,
                Value.BoxBorrowIteAlong.slFwd_m24 W' hr' hwc hP₁ hS⟩
          · obtain rfl : P' = e' :: P₁ := by
              cases hP with
              | out => rfl
              | thru Y => exact absurd rfl he
            exact Value.boxBorrowIteAlong_cons_iff.mpr
              ⟨(Value.boxBorrowIteAlong_single_setChildTuD_m24 hc).mpr h₁, d,
                by rw [Value.childAt_setChildTuD_ne hc he]; exact hd, hP₁⟩

/-- The BC path (conditionals and loans transparent) is kept by the path correspondence. -/
theorem PathElems.ShiftTuD.toBCI_m24 {W P P' : PathElems} (h : PathElems.ShiftTuD W P P') :
    PathElems.toBCI P' = PathElems.toBCI P := by
  cases h with
  | out => rfl
  | thru Y => simp [PathElems.toBCI_append, PathElems.toBCI]

/-- **Wrap-crossability corresponds forward across an inserted shared loan**, at the canonical
    corresponding path (through the new node's `.loan` when `W` is a prefix). -/
theorem Value.WrapCrossableAt.slFwd_m24 {x x' m : Value} {W S : PathElems} {vis : Bool}
    {ℓ : LoanId} {α : Option Lifetime} (hr : Read x W m)
    (hw : Write x W (.shrLoan vis ℓ α m) x') (hc : x.WrapCrossableAt D S) :
    ∃ S', PathElems.ShiftTuD W S S' ∧ (W <+: S → ∃ Y, S = W ++ Y ∧ S' = W ++ .loan :: Y) ∧
      x'.WrapCrossableAt D S' := by
  obtain ⟨Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, R, P₂, rfl, hQ, hrK, hB, hT⟩ := hc
  by_cases hWQ : W <+: Q
  · obtain ⟨Y₁, rfl⟩ := hWQ
    refine ⟨W ++ .loan :: (Y₁ ++ .field k :: R), ?_, fun _ => ⟨Y₁ ++ .field k :: R, by simp, rfl⟩,
      ⟨W ++ .loan :: Y₁, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, R, P₂, by simp,
        Value.FoldedSpineAlong.slFwd_tuD hr hw hQ (.thru Y₁),
        (Read.slThru_iff_tuD hr hw).mp hrK, hB, hT⟩⟩
    simpa [List.append_assoc] using PathElems.ShiftTuD.thru (W := W) (Y₁ ++ .field k :: R)
  · have hkc : vs[k]? = some vs[k] := List.getElem?_eq_getElem hk
    by_cases hQW : (Q ++ [.field k]) <+: W
    · obtain ⟨Z, rfl⟩ := hQW
      have hW' : Q ++ [.field k] ++ Z = Q ++ .field k :: Z := by simp
      rw [hW'] at hr hw
      obtain ⟨K₀, hK₀, hrZ⟩ := Read.split hr
      obtain rfl := Read.det hK₀ hrK
      obtain ⟨c₀, hc₀, hrZ'⟩ := Read.cons_iff.mp hrZ
      simp only [Value.childAt, hkc, Option.some.injEq] at hc₀
      subst hc₀
      obtain ⟨n₁, out₁, hr₁, hw₁, hw₂⟩ := Write.split hw
      obtain rfl := Read.det hr₁ hrK
      obtain ⟨c, c', hc, hwc, rfl⟩ := Write.cons_tuD hw₁
      simp only [Value.childAt, hkc, Option.some.injEq] at hc
      subst hc
      obtain ⟨F', hF, hFcan⟩ := PathElems.ShiftTuD.exists_tuD Z (R ++ .deref :: P₂)
      obtain ⟨R', P₂', rfl, hR⟩ := hF.split_deref_tuD
      refine ⟨Q ++ .field k :: R', ?_, ?_, ?_⟩
      · have h₁ := hR.append_left_tuD (Q ++ [.field k])
        simpa only [List.append_assoc, List.singleton_append] using h₁
      · intro hp
        have hp' : Q ++ (.field k :: Z) <+: Q ++ (.field k :: R) := by
          simpa only [List.append_assoc, List.singleton_append] using hp
        obtain ⟨Y', hY'⟩ := (List.cons_prefix_cons.mp ((List.prefix_append_right_inj Q).mp hp')).2
        subst hY'
        refine ⟨Y', by simp, ?_⟩
        rcases hR.eq_or_tuD with ⟨hRR, hn⟩ | ⟨Y₂, hY₂, hR'⟩
        · cases Y' with
          | nil =>
              exfalso
              obtain ⟨Y₃, hY₃, hF'⟩ := hFcan ⟨.deref :: P₂, by simp⟩
              rw [← hRR] at hF'
              simp only [List.append_nil, List.append_cancel_left_eq] at hY₃
              subst hY₃
              simp at hF'
          | cons a Y'' => exact absurd hRR.symm (hn a Y'')
        · obtain rfl := List.append_cancel_left hY₂
          rw [hR']
          simp
      · refine ⟨Q, T, n, αs, θ₀, τs, vs.set k c', ηs, ζ, φ, k, by simpa using hk, R', P₂', rfl,
          Value.FoldedSpineAlong.write_tuD hQ hw fun e Y he => ?_, ?_, ?_, ?_⟩
        · have := congrArg List.length he
          simp at this
        · simpa [Value.setChildTuD] using hw₂.readback
        · simpa using Value.BoxBorrowIteAlong.slFwd_m24 Z hrZ' hwc hB hF
        · intro T_d hT' hk'
          rw [hF.toBCI_m24]
          exact hT T_d hT' hk'
    · have hWS : ¬ W <+: Q ++ .field k :: R := by
        intro hp
        rcases List.prefix_or_prefix_of_prefix hp (List.prefix_append Q (.field k :: R)) with
          h₁ | h₁
        · exact hWQ h₁
        · obtain ⟨Z, rfl⟩ := h₁
          cases Z with
          | nil => exact hWQ (by simp)
          | cons e Z =>
              obtain ⟨U, hU⟩ := hp
              simp only [List.append_assoc, List.cons_append, List.append_cancel_left_eq,
                List.cons.injEq] at hU
              obtain ⟨rfl, -⟩ := hU
              exact hQW ⟨Z, by simp⟩
      refine ⟨Q ++ .field k :: R, .out (PathElems.not_thru_of_not_prefix_tuD hWS),
        fun h => absurd h hWS, ?_⟩
      obtain ⟨n', hn', hcase⟩ := Write.read_not_below_tuD hw hrK hWQ
      have hQs : x'.FoldedSpineAlong Q :=
        Value.FoldedSpineAlong.write_tuD hQ hw (PathElems.not_thru_of_not_prefix_tuD hWQ)
      rcases hcase with rfl | ⟨Z, rfl, hZ, hwZ⟩
      · exact ⟨Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, R, P₂, rfl, hQs, hn', hB, hT⟩
      · cases Z with
        | nil => exact absurd rfl hZ
        | cons e Z =>
            obtain ⟨c, c', hc, -, rfl⟩ := Write.cons_tuD hwZ
            cases e with
            | field j =>
                have hjk : j ≠ k := fun hjk => hQW ⟨Z, by subst hjk; simp⟩
                refine ⟨Q, T, n, αs, θ₀, τs, vs.set j c', ηs, ζ, φ, k, by simpa using hk, R, P₂,
                  rfl, hQs, by simpa [Value.setChildTuD] using hn', ?_, hT⟩
                rw [List.getElem_set_ne hjk]
                exact hB
            | var | deref | loan | cycle | bot | ifThenElse => simp [Value.childAt] at hc

/-- **The exposure corresponds forward across an inserted shared loan**: the folded spines forward
    (`Value.FoldedSpineAlong.slFwd_tuD`), the activated-content positions back
    (`Value.InArlArbContent.slBack_tuD`), and the deep-⊥ positions back: off the new node across
    the reverse write (`Value.BelowBotD.write_tuD`: the removed shared loan holds a live
    reservation exactly when its content does; round m237A, before through
    `Value.BelowBotD.write_res_tuD` and its residue `writeHolder`), through it by
    `Value.BelowBotD.slBack_tuD`, whose edge E2 contradicts the exposure (an activated reserved
    loan above the node puts the borrow in activated content). Its former edge E1 (a conditional
    below the node, the premise `hedge`, the row `Env.SimKitOpen.p3xSlEdge`) is deleted by (R-a′),
    round m237A. -/
theorem Value.ExposedMB.slFwd_m24 {x x' m : Value} {W S S' : PathElems} {vis : Bool}
    {ℓ : LoanId} {α : Option Lifetime} (hr : Read x W m)
    (hw : Write x W (.shrLoan vis ℓ α m) x') (h : x.ExposedMB D S)
    (hS : PathElems.ShiftTuD W S S') (hcan : W <+: S → ∃ Y, S = W ++ Y ∧ S' = W ++ .loan :: Y) :
    x'.ExposedMB D S' := by
  refine ⟨Value.FoldedSpineAlong.slFwd_tuD hr hw h.1 hS, fun hb => ?_,
    fun ha => h.2.2 (ha.slBack_tuD hr hw hS)⟩
  by_cases hWS : W <+: S
  · obtain ⟨Y, rfl, rfl⟩ := hcan hWS
    refine h.2.1 (hb.slBack_tuD hr hw hS (fun e Y' he => ?_) fun Z hZ hA => ?_)
    · simp only [List.append_cancel_left_eq, List.cons.injEq] at he
      exact he.1.symm
    · obtain ⟨α₁, τ_p, τ_c, β, τ_f, c, hrZ⟩ := hA
      subst hZ
      exact h.2.2 ⟨Z, Y, _, by simp, hrZ, .inr ⟨α₁, τ_p, τ_c, β, τ_f, c, rfl⟩⟩
  · obtain rfl : S' = S := by
      rcases hS.eq_or_tuD with ⟨rfl, -⟩ | ⟨Y, rfl, -⟩
      · rfl
      · exact absurd ⟨Y, rfl⟩ hWS
    refine h.2.1 (hb.write_tuD (Write.reverse_tuD hw hr) hWS fun hx n hn => ?_)
    obtain rfl := Read.det hw.readback hn
    simp only [Value.HoldsLiveRes]
    exact hx

/-- **An exposed crossable borrow pulls back across the removal of a shared loan node**: at the
    canonical corresponding path, with the same fields (round m237A: no edge; the former row
    `Env.SimKitOpen.p3xSlEdge`, edge E1 of the deep-⊥ pull-back, is deleted by (R-a′)). -/
theorem Value.SlRemoveTuD.p3xBack_m24 {big small : Value} (h : Value.SlRemoveTuD big small)
    {S : PathElems} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ₁ τ₂ : BC.Ty}
    {w : Value} (hm : Read small S (.mutBorrow ℓ α₀ α τ₁ τ₂ w)) (hx : small.ExposedMB D S)
    (hc : small.WrapCrossableAt D S) :
    ∃ S' w', Read big S' (.mutBorrow ℓ α₀ α τ₁ τ₂ w') ∧ big.ExposedMB D S' ∧
      big.WrapCrossableAt D S' := by
  obtain ⟨W, m, vis, ℓ', α', hr, hw⟩ := h
  obtain ⟨S', hS, hcan, hc'⟩ := Value.WrapCrossableAt.slFwd_m24 hr hw hc
  have hne : S = W → S' ≠ W := by
    rintro rfl he
    obtain ⟨Y, -, hY⟩ := hcan (List.prefix_refl S)
    have := congrArg List.length (hY.symm.trans he)
    simp at this
  obtain ⟨y', hy', hcase⟩ := Read.slFwd_tuD hr hw hm hS hne
  obtain ⟨w', rfl⟩ : ∃ w', y' = .mutBorrow ℓ α₀ α τ₁ τ₂ w' := by
    rcases hcase with rfl | ⟨Z, hZ, hwZ⟩
    · exact ⟨w, rfl⟩
    · exact Write.mutBorrow_fwd_tuD hwZ hZ
  exact ⟨S', w', hy', hx.slFwd_m24 hr hw hS hcan, hc'⟩

/-- **An exposed crossable borrow pulls back across removals of shared loan nodes.** -/
theorem Value.p3xBack_slRemove_rtg_m24 {a b : Value}
    (h : Relation.ReflTransGen Value.SlRemoveTuD a b) :
    ∀ {S : PathElems} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ₁ τ₂ : BC.Ty}
      {w : Value}, Read b S (.mutBorrow ℓ α₀ α τ₁ τ₂ w) → b.ExposedMB D S →
      b.WrapCrossableAt D S →
      ∃ S₀ w₀, Read a S₀ (.mutBorrow ℓ α₀ α τ₁ τ₂ w₀) ∧ a.ExposedMB D S₀ ∧
        a.WrapCrossableAt D S₀ := by
  induction h with
  | refl => exact fun hm hx hc => ⟨_, _, hm, hx, hc⟩
  | tail _ hbc ih =>
      intro S ℓ α₀ α τ₁ τ₂ w hm hx hc
      obtain ⟨S', w', hm', hx', hc'⟩ := hbc.p3xBack_m24 hm hx hc
      exact ih hm' hx' hc'

/-- **P3-X across the dead-hidden cleanup** (twin of `Env.TrackedUncrossable.dropDeadHidden`):
    the cleanup is a sequence of shared-loan removals (`Value.dropDeadHidden_chain_tuD`), across
    each of which an exposed crossable borrow pulls back (`Value.SlRemoveTuD.p3xBack_m24`). -/
theorem Env.TrackedUncrossableX.dropDeadHidden_m24 {L Φ : Nat → Finset Lifetime} {Ω : Env}
    (hP3 : Env.TrackedUncrossableX D L Φ Ω) :
    Env.TrackedUncrossableX D L Φ Ω.dropDeadHidden := by
  have hoff : ∀ d, Call.Env.outOffset d Ω.dropDeadHidden = Call.Env.outOffset d Ω := fun d =>
    Call.Env.outOffset_of_frames d (Env.frames_dropDeadHidden Ω).symm
  intro d π x' root' ℓ α₀ α τ_p_0 τ_p w ho hb hrr htr hx hcr
  have hcur : (Env.outFrames^[d] Ω.dropDeadHidden).curFrame.bindings.length =
      (Env.outFrames^[d] Ω).curFrame.bindings.length := by
    have h₁ := Call.Env.outOffset_succ_iterate d Ω.dropDeadHidden
    have h₂ := Call.Env.outOffset_succ_iterate d Ω
    rw [hoff, hoff] at h₁
    omega
  have ho' : ∀ S, (Env.outFrames^[d] Ω).OutsideCurFrame ⟨π.pos, S⟩ := by
    intro S
    unfold Env.OutsideCurFrame at ho ⊢
    rw [← hcur]
    exact ho
  rw [Call.Env.iterate_outFrames_getElem?, hoff, Env.bindings_dropDeadHidden,
    List.getElem?_map] at hb
  obtain ⟨⟨b, v⟩, hsrc, he⟩ := Option.map_eq_some_iff.mp hb
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  obtain ⟨S, w₀, hr₀, hx₀, hcr₀⟩ :=
    Value.p3xBack_slRemove_rtg_m24 (Value.dropDeadHidden_chain_tuD v) hrr hx hcr
  refine hP3 d ⟨π.pos, S⟩ x' v ℓ α₀ α τ_p_0 τ_p w₀ (ho' S) ?_ hr₀ htr hx₀ hcr₀
  rw [Call.Env.iterate_outFrames_getElem?]
  exact hsrc

end BorrowCheck.LLBCA

end
