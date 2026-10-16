/-
  BorrowCheck.BC.Proofs.HR.TrivEq — trivial function-pointer constraints do
  not matter to subtyping.

  `Value.TrivEquivalent` relates a type to a copy of it whose layout
  annotations may differ at equal shape; such types are subtypes of each other
  in every context (`TrivEquivalent.subtypeRec`). A type all of whose lifetimes
  are valid is `TrivEquivalent` to its `KillRel` images
  (`TrivEquivalent.of_killRel`), and a type without dead lifetimes to its
  endings (`TrivEquivalent.of_endLifetimes_noLifetime`): ending (`end_Γ(C)`)
  keeps the trivial constraints `∅ ≤ β?`, so only the layout annotations
  differ.
-/
module

public import BorrowCheck.BC.Proofs.SymbolsSubtyping
public import BorrowCheck.BC.Proofs.KillLifetimes

@[expose] public section

namespace BorrowCheck.BC

/-- Unfold the recursive well-formedness of a value at its head constructor. -/
local macro "unfold_wfr" hs:(ppSpace colGt ident)+ : tactic =>
  `(tactic| simp only [Value.WellFormedL.tuple_iff, Value.WellFormedL.mutBorrow_iff,
    Value.WellFormedL.shrBorrow_iff, Value.WellFormedL.mutLoan_iff,
    Value.WellFormedL.shrLoan_iff, Value.WellFormedL.box_iff,
    Value.WellFormedL.resLoan_iff, Value.WellFormedL.resBorrow_iff,
    Value.WellFormedL.bot_iff, Value.WellFormedL.ifThenElse_iff,
    Value.WellFormedL.adt_iff, Value.WellFormedL.cons_iff] at $hs*)

/- A proof-only relation: `w` is `v` where bottom payloads and constructor
   layout arguments may differ at equal shape. -/
inductive Value.TrivEquivalent (D : DeclCtx) : Value → Value → Prop where
  | refl {v w} : v = w → TrivEquivalent D v w
  | tuple {v w vs ws} :
      v = .tuple vs → w = .tuple ws →
      (hlen : vs.length = ws.length) →
      (∀ i (hi : i < vs.length), TrivEquivalent D vs[i] ws[i]) →
      TrivEquivalent D v w
  | mutBorrow {v w α p p' c c'} :
      v = .mutBorrow α p c → w = .mutBorrow α p' c' →
      TrivEquivalent D p p' → TrivEquivalent D c c' →
      TrivEquivalent D v w
  | shrBorrow {v w α a b} :
      v = .shrBorrow α a → w = .shrBorrow α b →
      TrivEquivalent D a b → TrivEquivalent D v w
  | mutLoan {v w α a b} :
      v = .mutLoan α a → w = .mutLoan α b →
      TrivEquivalent D a b → TrivEquivalent D v w
  | shrLoan {v w α a b} :
      v = .shrLoan α a → w = .shrLoan α b →
      TrivEquivalent D a b → TrivEquivalent D v w
  | resBorrow {v w α β p p' f f'} :
      v = .resBorrow α p β f → w = .resBorrow α p' β f' →
      TrivEquivalent D p p' → TrivEquivalent D f f' →
      TrivEquivalent D v w
  | resLoan {v w α β p p' c c' f f'} :
      v = .resLoan α p c β f → w = .resLoan α p' c' β f' →
      TrivEquivalent D p p' → TrivEquivalent D c c' →
      TrivEquivalent D f f' →
      TrivEquivalent D v w
  | box {v w a b} :
      v = .box a → w = .box b →
      TrivEquivalent D a b → TrivEquivalent D v w
  | adt {v w T T_d αs vs ws} :
      v = .adt T αs vs → w = .adt T αs ws →
      D.HasTypeDecl T T_d →
      (hlen : vs.length = ws.length) →
      (∀ i (hi : i < vs.length), TrivEquivalent D vs[i] ws[i]) →
      TrivEquivalent D v w
  | cons {v w T n ts us vs ws} :
      v = .cons T n ts vs → w = .cons T n us ws →
      (hlenτ : ts.length = us.length) →
      (∀ i (hi : i < ts.length), Compat D ts[i] us[i]) →
      (hlen : vs.length = ws.length) →
      (∀ i (hi : i < vs.length), TrivEquivalent D vs[i] ws[i]) →
      TrivEquivalent D v w
  | bot {v w a b} :
      v = .bot a → w = .bot b →
      Compat D a b → TrivEquivalent D v w
  | fnPtr {v w n C τs τs' τ τ'} :
      v = .fnPtr n C τs τ → w = .fnPtr n C τs' τ' →
      (hlen : τs.length = τs'.length) →
      (∀ i (hi : i < τs.length), TrivEquivalent D τs[i] τs'[i]) →
      TrivEquivalent D τ τ' → TrivEquivalent D v w
  | ifThenElse {v w s v₀ v₁ w₀ w₁} :
      v = .ifThenElse s v₀ v₁ → w = .ifThenElse s w₀ w₁ →
      TrivEquivalent D v₀ w₀ → TrivEquivalent D v₁ w₁ →
      TrivEquivalent D v w

/-- Compatibility of well-formed values is preserved by opening a binder. -/
private theorem Compat.openLft_of_rec' {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    (βs : List (Option Lifetime)) {a b : Value} (ha : a.WellFormedL D Δ)
    (hb : b.WellFormedL D Δ) (h : Compat D a b) (k : Nat) :
    Compat D (a.openLft k βs) (b.openLft k βs) :=
  (Compat.iff_shape (Value.WellFormedL.openLft_of hD βs a k ha)
    (Value.WellFormedL.openLft_of hD βs b k hb)).mpr
    (by rw [Value.shape_openLft, Value.shape_openLft]; exact h.toShape)

private theorem Value.TrivEquivalent.subtypeRec_aux {D : DeclCtx} {v w : Value}
    (hD : D.WellFormed) (N : Nat)
    (IH : ∀ v w : Value, v.nodes < N → TrivEquivalent D v w →
      ∀ (Δ : TyVarCtx) (Γ : LftCtx) (Α : LftSet),
        v.LCv [] → v.WellFormedL D Δ → w.WellFormedL D Δ →
        Subtype D Δ Γ Α v w ∧ Subtype D Δ Γ Α w v)
    (h : TrivEquivalent D v w) :
    v.nodes ≤ N → ∀ (Δ : TyVarCtx) (Γ : LftCtx) (Α : LftSet),
      v.LCv [] → v.WellFormedL D Δ → w.WellFormedL D Δ →
      Subtype D Δ Γ Α v w ∧ Subtype D Δ Γ Α w v := by
  induction h with
  | refl he =>
      subst he
      intro _ Δ Γ Α _ _ _
      exact ⟨.refl rfl, .refl rfl⟩
  | @tuple v w vs ws he₀ he₁ hlen hs ih =>
      subst he₀; subst he₁
      intro hN Δ Γ Α hlc hw hw'
      simp only [Value.nodes] at hN
      have hb : ∀ i (hi : i < vs.length), vs[i].nodes ≤ N := fun i hi => by
        have := Values.nodes_getElem_le vs i hi
        omega
      simp only [Value.LCv] at hlc
      unfold_wfr hw hw'
      constructor
      · refine .tuple rfl rfl hlen ?_
        intro i hi
        exact (ih i hi (hb i hi) Δ Γ Α (Values.LCv_iff.mp hlc _ (List.getElem_mem hi))
          (hw _ (List.getElem_mem hi)) (hw' _ (List.getElem_mem (by omega)))).1
      · refine .tuple rfl rfl hlen.symm ?_
        intro i hi
        exact (ih i (by omega) (hb i (by omega)) Δ Γ Α
          (Values.LCv_iff.mp hlc _ (List.getElem_mem (by omega)))
          (hw _ (List.getElem_mem (by omega))) (hw' _ (List.getElem_mem hi))).2
  | mutBorrow he₀ he₁ hp hc ihp ihc =>
      subst he₀; subst he₁
      intro hN Δ Γ Α hlc hw hw'
      simp only [Value.nodes] at hN
      simp only [Value.LCv] at hlc
      unfold_wfr hw hw'
      have hp' := ihp (by omega) Δ Γ ∅ hlc.2.1 hw.2.1 hw'.2.1
      exact ⟨.mutBorrow rfl rfl (.refl rfl) hp'.2
          (ihc (by omega) Δ Γ _ hlc.2.2 hw.2.2 hw'.2.2).1,
        .mutBorrow rfl rfl (.refl rfl) hp'.1 (ihc (by omega) Δ Γ _ hlc.2.2 hw.2.2 hw'.2.2).2⟩
  | shrBorrow he₀ he₁ hv ih =>
      subst he₀; subst he₁
      intro hN Δ Γ Α hlc hw hw'
      simp only [Value.nodes] at hN
      simp only [Value.LCv] at hlc
      unfold_wfr hw hw'
      have hh := ih (by omega) Δ Γ ∅ hlc.2 hw hw'
      exact ⟨.shrBorrow rfl rfl (.refl rfl) (hh.1.toSharedRec hD hw),
        .shrBorrow rfl rfl (.refl rfl) (hh.2.toSharedRec hD hw')⟩
  | mutLoan he₀ he₁ hv ih =>
      subst he₀; subst he₁
      intro hN Δ Γ Α hlc hw hw'
      simp only [Value.nodes] at hN
      simp only [Value.LCv] at hlc
      unfold_wfr hw hw'
      exact ⟨.mutLoan rfl rfl (.refl rfl) (ih (by omega) Δ Γ Α hlc.2 hw hw').1,
        .mutLoan rfl rfl (.refl rfl) (ih (by omega) Δ Γ Α hlc.2 hw hw').2⟩
  | shrLoan he₀ he₁ hv ih =>
      subst he₀; subst he₁
      intro hN Δ Γ Α hlc hw hw'
      simp only [Value.nodes] at hN
      simp only [Value.LCv] at hlc
      unfold_wfr hw hw'
      exact ⟨.shrLoan rfl rfl (.refl rfl) (ih (by omega) Δ Γ _ hlc.2 hw hw').1,
        .shrLoan rfl rfl (.refl rfl) (ih (by omega) Δ Γ _ hlc.2 hw hw').2⟩
  | resBorrow he₀ he₁ hp hf ihp ihf =>
      subst he₀; subst he₁
      intro hN Δ Γ Α hlc hw hw'
      simp only [Value.nodes] at hN
      simp only [Value.LCv] at hlc
      unfold_wfr hw hw'
      have hf' := ihf (by omega) Δ Γ ∅ hlc.2.2.2 hw.2.2 hw'.2.2
      exact ⟨.resBorrow rfl rfl (.refl rfl) (.refl rfl)
          (ihp (by omega) Δ Γ _ hlc.2.1 hw.2.1 hw'.2.1).1 hf'.2,
        .resBorrow rfl rfl (.refl rfl) (.refl rfl)
          (ihp (by omega) Δ Γ _ hlc.2.1 hw.2.1 hw'.2.1).2 hf'.1⟩
  | resLoan he₀ he₁ hp hc hf ihp ihc ihf =>
      subst he₀; subst he₁
      intro hN Δ Γ Α hlc hw hw'
      simp only [Value.nodes] at hN
      simp only [Value.LCv] at hlc
      unfold_wfr hw hw'
      have hp' := ihp (by omega) Δ Γ ∅ hlc.2.1 hw.2.2.1 hw'.2.2.1
      have hf' := ihf (by omega) Δ Γ Α hlc.2.2.2.2 hw.2.2.2.2 hw'.2.2.2.2
      exact ⟨.resLoan rfl rfl (.refl rfl) (.refl rfl)
          hp'.2 (ihc (by omega) Δ Γ _ hlc.2.2.1 hw.2.2.2.1 hw'.2.2.2.1).1 hf'.1,
        .resLoan rfl rfl (.refl rfl) (.refl rfl)
          hp'.1 (ihc (by omega) Δ Γ _ hlc.2.2.1 hw.2.2.2.1 hw'.2.2.2.1).2 hf'.2⟩
  | box he₀ he₁ hv ih =>
      subst he₀; subst he₁
      intro hN Δ Γ Α hlc hw hw'
      simp only [Value.nodes] at hN
      simp only [Value.LCv] at hlc
      unfold_wfr hw hw'
      exact ⟨.box rfl rfl (ih (by omega) Δ Γ Α hlc hw hw').1,
        .box rfl rfl (ih (by omega) Δ Γ Α hlc hw hw').2⟩
  | @adt v w T T_d αs vs ws he₀ he₁ hd hlen hs ih =>
      subst he₀; subst he₁
      intro hN Δ Γ Α hlc hw hw'
      simp only [Value.nodes] at hN
      have hb : ∀ i (hi : i < vs.length), vs[i].nodes ≤ N := fun i hi => by
        have := Values.nodes_getElem_le vs i hi
        omega
      simp only [Value.LCv] at hlc
      unfold_wfr hw hw'
      have hv : ∀ i (hi : i < vs.length), ∀ p,
          SubtypeV D Δ Γ p vs[i] ws[i] := by
        intro i hi p
        have hh := ih i hi (hb i hi) Δ Γ ∅ (Values.LCv_iff.mp hlc.2 _ (List.getElem_mem hi))
          (hw.2 _ (List.getElem_mem hi)) (hw'.2 _ (List.getElem_mem (by omega)))
        cases p with
        | covariant => exact .covariant hh.1
        | contravariant => exact .contravariant hh.2
        | invariant => exact .invariant hh.1 hh.2
      have hl : ∀ p α, LftComp Γ p α α := by
        intro p α
        cases p with
        | covariant => exact .refl rfl
        | contravariant => exact .refl rfl
        | invariant => exact ⟨.refl rfl, .refl rfl⟩
      constructor
      · exact .adt rfl rfl hd rfl (fun i hi => hl _ _)
          hlen (fun i hi => hv i hi _)
      · apply Subtype.adt rfl rfl hd rfl (fun i hi => hl _ _) hlen.symm
        intro i hi
        have hh := ih i (by omega) (hb i (by omega)) Δ Γ ∅
          (Values.LCv_iff.mp hlc.2 _ (List.getElem_mem (by omega)))
          (hw.2 _ (List.getElem_mem (by omega))) (hw'.2 _ (List.getElem_mem hi))
        cases T_d.tyVarVariance i with
        | covariant => exact .covariant hh.2
        | contravariant => exact .contravariant hh.1
        | invariant => exact .invariant hh.2 hh.1
  | @cons v w T n ts us vs ws he₀ he₁ hlent ht hlenv hv ih =>
      subst he₀; subst he₁
      intro hN Δ Γ Α hlc hw hw'
      simp only [Value.nodes] at hN
      have hb : ∀ i (hi : i < vs.length), vs[i].nodes ≤ N := fun i hi => by
        have := Values.nodes_getElem_le vs i hi
        omega
      simp only [Value.LCv] at hlc
      unfold_wfr hw hw'
      constructor
      · refine .cons rfl rfl hlent ht
          hlenv ?_
        intro i hi
        exact (ih i hi (hb i hi) Δ Γ Α (Values.LCv_iff.mp hlc _ (List.getElem_mem hi))
          (hw.2.2 _ (List.getElem_mem hi)) (hw'.2.2 _ (List.getElem_mem (by omega)))).1
      · refine .cons rfl rfl hlent.symm
          (fun i hi => (ht i (by omega)).symm) hlenv.symm ?_
        intro i hi
        exact (ih i (by omega) (hb i (by omega)) Δ Γ Α
          (Values.LCv_iff.mp hlc _ (List.getElem_mem (by omega)))
          (hw.2.2 _ (List.getElem_mem (by omega))) (hw'.2.2 _ (List.getElem_mem hi))).2
  | bot he₀ he₁ hc =>
      subst he₀; subst he₁
      intro _ Δ Γ Α _ _ _
      exact ⟨.bot rfl rfl (.bot rfl) (.symm (.bot rfl hc)),
        .bot rfl rfl (.bot rfl) (.symm (.bot rfl hc.symm))⟩
  | @fnPtr v w n C τs τs' τ τ' he₀ he₁ hlen hs hτ =>
    -- TODO(fnptr): function-pointer case not yet ported to the open-binders rules.
    sorry
  | ifThenElse he₀ he₁ h₀ h₁ ih₀ ih₁ =>
      subst he₀; subst he₁
      intro hN Δ Γ Α hlc hw hw'
      simp only [Value.nodes] at hN
      simp only [Value.LCv] at hlc
      unfold_wfr hw hw'
      have hh₀ := ih₀ (by omega) Δ Γ Α hlc.1 hw.2.1 hw'.2.1
      have hh₁ := ih₁ (by omega) Δ Γ Α hlc.2 hw.2.2 hw'.2.2
      exact ⟨.ifThenElse rfl rfl hh₀.1 hh₁.1,
        .ifThenElse rfl rfl hh₀.2 hh₁.2⟩

/-- **Layout annotations do not matter to subtyping.** `TrivEquivalent` types
    are subtypes of each other, in every context. -/
theorem Value.TrivEquivalent.subtypeRec {D : DeclCtx} {v w : Value}
    (hD : D.WellFormed) (h : TrivEquivalent D v w) :
    ∀ (Δ : TyVarCtx) (Γ : LftCtx) (Α : LftSet),
      v.LCv [] → v.WellFormedL D Δ → w.WellFormedL D Δ →
      Subtype D Δ Γ Α v w ∧ Subtype D Δ Γ Α w v := by
  have key : ∀ N (v w : Value), v.nodes < N → TrivEquivalent D v w →
      ∀ (Δ : TyVarCtx) (Γ : LftCtx) (Α : LftSet),
        v.LCv [] → v.WellFormedL D Δ → w.WellFormedL D Δ →
        Subtype D Δ Γ Α v w ∧ Subtype D Δ Γ Α w v := by
    intro N
    induction N with
    | zero => intro v _ hv; omega
    | succ N ih =>
        intro v w hv hvw
        exact Value.TrivEquivalent.subtypeRec_aux hD N ih hvw (by omega)
  exact key _ v w (Nat.lt_succ_self _) h

/-! ### `KillRel` images of valid types -/

/-- `killOpt` is the identity on a valid lifetime. -/
private theorem LftCtx.killOpt_eq_self' {Γ' : LftCtx} {α : Option LftVar}
    (h : LftLiveOpt Γ' α) : Γ'.killOpt α = α :=
  LftCtx.endLft_eq_self h

/-- `killOpt` is the identity on a list of valid lifetimes. -/
private theorem LftCtx.map_killOpt_eq_self' {Γ' : LftCtx} {αs : List (Option LftVar)} (h : ∀ α ∈ αs, LftLiveOpt Γ' α) : αs.map Γ'.killOpt = αs := by
  induction αs with
  | nil => rfl
  | cons α αs ih =>
      rw [List.map_cons, LftCtx.killOpt_eq_self' (h α (by simp)),
        ih (fun a ha => h a (by simp [ha]))]

/-- `Values.AllValidLifetimes`, pointwise. -/
private theorem Values.allValidLifetimes_mem {Γ' : LftCtx} :
    ∀ {τs : List Value}, Values.AllValidLifetimes Γ' τs →
      ∀ τ ∈ τs, τ.AllValidLifetimes Γ'
  | [], _, _, hτ => by simp at hτ
  | _ :: _, h, τ, hτ => by
      simp only [Values.AllValidLifetimes] at h
      rcases List.mem_cons.mp hτ with rfl | hτ
      · exact h.1
      · exact Values.allValidLifetimes_mem h.2 τ hτ

/-- Lists related by `KillRels` have the same length. -/
private theorem KillRels.length_eq {Γ' : LftCtx} :
    ∀ {as bs : List Value}, KillRels Γ' as bs → as.length = bs.length
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => by
      simp only [KillRels] at h
      simp only [List.length_cons, KillRels.length_eq h.2]

/-- `KillRels`, pointwise. -/
private theorem KillRels.getElem {Γ' : LftCtx} :
    ∀ {as bs : List Value}, KillRels Γ' as bs →
      ∀ i (hi : i < as.length) (hi' : i < bs.length), KillRel Γ' as[i] bs[i]
  | [], [], _, _, hi, _ => (Nat.not_lt_zero _ hi).elim
  | _ :: _, _ :: _, h, 0, _, _ => by
      simp only [KillRels] at h
      exact h.1
  | _ :: _, _ :: _, h, i + 1, hi, hi' => by
      simp only [KillRels] at h
      exact KillRels.getElem h.2 i (by simpa using hi) (by simpa using hi')

/-- Lists with equal shapes have pointwise equal shapes. -/
private theorem shape_getElem_of_map_eq {as bs : List Value}
    (h : as.map Value.shape = bs.map Value.shape) :
    as.length = bs.length ∧
      ∀ i (hi : i < as.length) (hi' : i < bs.length), as[i].shape = bs[i].shape := by
  have hlen : as.length = bs.length := by
    simpa only [List.length_map] using congrArg List.length h
  refine ⟨hlen, fun i hi hi' => ?_⟩
  have := List.getElem_of_eq h (by simpa only [List.length_map] using hi)
  simpa only [List.getElem_map] using this

/-- **A valid type is `TrivEquivalent` to its `KillRel` images**: `KillRel`
    leaves its lifetimes in place and only changes layout annotations at equal
    shape. -/
theorem Value.TrivEquivalent.of_killRel {D : DeclCtx} {Δ : TyVarCtx} {Γ' : LftCtx}
    (a : Value) :
    ∀ {b : Value}, KillRel Γ' a b → a.AllValidLifetimes Γ' →
      a.WellFormedL D Δ → b.WellFormedL D Δ → TrivEquivalent D a b := by
  induction a using Value.induct with
  | lit l =>
      intro b h _ _ _
      match b, h with
      | .lit _, h =>
          simp only [KillRel] at h
          exact .refl (congrArg Value.lit h)
  | var x =>
      intro b h _ _ _
      match b, h with
      | .var _, h =>
          simp only [KillRel] at h
          exact .refl (congrArg Value.var h)
  | tuple as ih =>
      intro b h hv hw hw'
      match b, h with
      | .tuple bs, h =>
          simp only [KillRel] at h
          simp only [Value.AllValidLifetimes] at hv
          unfold_wfr hw hw'
          have hlen := KillRels.length_eq h
          refine .tuple rfl rfl hlen (fun i hi => ?_)
          exact ih _ (List.getElem_mem hi) (KillRels.getElem h i hi (by omega))
            (Values.allValidLifetimes_mem hv _ (List.getElem_mem hi))
            (hw _ (List.getElem_mem hi)) (hw' _ (List.getElem_mem (by omega)))
  | mutBorrow α p c ihp ihc =>
      intro b h hv hw hw'
      match b, h with
      | .mutBorrow _ _ _, h =>
          simp only [KillRel] at h
          simp only [Value.AllValidLifetimes] at hv
          unfold_wfr hw hw'
          obtain ⟨hα, hp, hc⟩ := h
          rw [LftCtx.killOpt_eq_self' hv.1] at hα
          subst hα
          exact .mutBorrow rfl rfl (ihp hp hv.2.1 hw.2.1 hw'.2.1)
            (ihc hc hv.2.2 hw.2.2 hw'.2.2)
  | shrBorrow α t ih =>
      intro b h hv hw hw'
      match b, h with
      | .shrBorrow _ _, h =>
          simp only [KillRel] at h
          simp only [Value.AllValidLifetimes] at hv
          unfold_wfr hw hw'
          obtain ⟨hα, ht⟩ := h
          rw [LftCtx.killOpt_eq_self' hv.1] at hα
          subst hα
          exact .shrBorrow rfl rfl (ih ht hv.2 hw hw')
  | mutLoan α t ih =>
      intro b h hv hw hw'
      match b, h with
      | .mutLoan _ _, h =>
          simp only [KillRel] at h
          simp only [Value.AllValidLifetimes] at hv
          unfold_wfr hw hw'
          obtain ⟨hα, ht⟩ := h
          rw [LftCtx.killOpt_eq_self' hv.1] at hα
          subst hα
          exact .mutLoan rfl rfl (ih ht hv.2 hw hw')
  | shrLoan α t ih =>
      intro b h hv hw hw'
      match b, h with
      | .shrLoan _ _, h =>
          simp only [KillRel] at h
          simp only [Value.AllValidLifetimes] at hv
          unfold_wfr hw hw'
          obtain ⟨hα, ht⟩ := h
          rw [LftCtx.killOpt_eq_self' hv.1] at hα
          subst hα
          exact .shrLoan rfl rfl (ih ht hv.2 hw hw')
  | resLoan α p c β f ihp ihc ihf =>
      intro b h hv hw hw'
      match b, h with
      | .resLoan _ _ _ _ _, h =>
          simp only [KillRel] at h
          simp only [Value.AllValidLifetimes] at hv
          unfold_wfr hw hw'
          obtain ⟨hα, hβ, hp, hc, hf⟩ := h
          rw [LftCtx.killOpt_eq_self' hv.1] at hα
          rw [LftCtx.killOpt_eq_self' hv.2.1] at hβ
          subst hα; subst hβ
          exact .resLoan rfl rfl (ihp hp hv.2.2.1 hw.2.2.1 hw'.2.2.1)
            (ihc hc hv.2.2.2.1 hw.2.2.2.1 hw'.2.2.2.1)
            (ihf hf hv.2.2.2.2 hw.2.2.2.2 hw'.2.2.2.2)
  | resBorrow α p β f ihp ihf =>
      intro b h hv hw hw'
      match b, h with
      | .resBorrow _ _ _ _, h =>
          simp only [KillRel] at h
          simp only [Value.AllValidLifetimes] at hv
          unfold_wfr hw hw'
          obtain ⟨hα, hβ, hp, hf⟩ := h
          rw [LftCtx.killOpt_eq_self' hv.1] at hα
          rw [LftCtx.killOpt_eq_self' hv.2.1] at hβ
          subst hα; subst hβ
          exact .resBorrow rfl rfl (ihp hp hv.2.2.1 hw.2.1 hw'.2.1)
            (ihf hf hv.2.2.2 hw.2.2 hw'.2.2)
  | box t ih =>
      intro b h hv hw hw'
      match b, h with
      | .box _, h =>
          simp only [KillRel] at h
          simp only [Value.AllValidLifetimes] at hv
          unfold_wfr hw hw'
          exact .box rfl rfl (ih h hv hw hw')
  | adt T αs as ih =>
      intro b h hv hw hw'
      match b, h with
      | .adt _ _ bs, h =>
          simp only [KillRel] at h
          simp only [Value.AllValidLifetimes] at hv
          unfold_wfr hw hw'
          obtain ⟨hT, hαs, hs⟩ := h
          rw [LftCtx.map_killOpt_eq_self' hv.1] at hαs
          subst hT; subst hαs
          obtain ⟨T_d, hd, _⟩ := hw.1
          have hlen := KillRels.length_eq hs
          refine .adt rfl rfl hd hlen (fun i hi => ?_)
          exact ih _ (List.getElem_mem hi) (KillRels.getElem hs i hi (by omega))
            (Values.allValidLifetimes_mem hv.2 _ (List.getElem_mem hi))
            (hw.2 _ (List.getElem_mem hi)) (hw'.2 _ (List.getElem_mem (by omega)))
  | cons T n ts us iht ihu =>
      intro b h hv hw hw'
      match b, h with
      | .cons _ _ ts' us', h =>
          simp only [KillRel] at h
          simp only [Value.AllValidLifetimes] at hv
          unfold_wfr hw hw'
          obtain ⟨hT, hn, hts, hs⟩ := h
          subst hT; subst hn
          obtain ⟨hlent, hts'⟩ := shape_getElem_of_map_eq hts
          have hlen := KillRels.length_eq hs
          refine .cons rfl rfl hlent (fun i hi => ?_) hlen (fun i hi => ?_)
          · exact Compat.ofShapeRec (hw.1 _ (List.getElem_mem hi))
              (hw'.1 _ (List.getElem_mem (by omega))) (hts' i hi (by omega))
          · exact ihu _ (List.getElem_mem hi) (KillRels.getElem hs i hi (by omega))
              (Values.allValidLifetimes_mem hv _ (List.getElem_mem hi))
              (hw.2.2 _ (List.getElem_mem hi)) (hw'.2.2 _ (List.getElem_mem (by omega)))
  | bot t _ =>
      intro b h _ hw hw'
      match b, h with
      | .bot _, h =>
          simp only [KillRel] at h
          unfold_wfr hw hw'
          exact .bot rfl rfl (Compat.ofShapeRec hw hw' h)
  | fnPtr n C as t ihs ih =>
      intro b h hv hw hw'
      match b, h with
      | .fnPtr _ _ bs _, h =>
        -- TODO(fnptr): function-pointer case not yet ported to the open-binders rules.
        sorry
  | symbolic s l =>
      intro b h _ _ _
      match b, h with
      | .symbolic _ _, h =>
          simp only [KillRel] at h
          obtain ⟨hs, hl⟩ := h
          subst hs; subst hl
          exact .refl rfl
  | ifThenElse s t₀ t₁ ih₀ ih₁ =>
      intro b h hv hw hw'
      match b, h with
      | .ifThenElse _ _ _, h =>
          simp only [KillRel] at h
          simp only [Value.AllValidLifetimes] at hv
          unfold_wfr hw hw'
          obtain ⟨hs, h₀, h₁⟩ := h
          subst hs
          exact .ifThenElse rfl rfl (ih₀ h₀ hv.1 hw.2.1 hw'.2.1) (ih₁ h₁ hv.2 hw.2.2 hw'.2.2)

/-! ### Endings of types without dead lifetimes -/

/-- A valid lifetime that is dead is `∅`. -/
private theorem LftValidOrBound.eq_none_of_dead {Γ : LftCtx} {α : Option LftVar} (h : LftLiveOpt Γ α) (hd : LftDead Γ α) : α = none := by
  rcases α with _ | α
  · rfl
  · exact absurd hd (LftLiveOpt.not_dead h)



/-- **An ending of a type without lifetimes of the ending context is a subtyping
    equivalent of it** (it only changes layout annotations). -/
theorem Value.EndLifetimes.subtype_of_noLifetime {D : DeclCtx} {Δ : TyVarCtx}
    (hD : D.WellFormed) {Ξ : LftCtx} {τ τ' : Value} (hend : τ.EndLifetimes D Ξ τ')
    (hno : τ.noLifetimeFor Ξ) (hw : τ.WellFormedL D Δ) (Γ : LftCtx) (Α : LftSet) :
    Subtype D Δ Γ Α τ τ' ∧ Subtype D Δ Γ Α τ' τ := by
  -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
  sorry

end BorrowCheck.BC

end
