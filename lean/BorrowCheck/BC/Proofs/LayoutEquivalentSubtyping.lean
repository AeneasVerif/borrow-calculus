/-
  BorrowCheck.BC.Proofs.LayoutEquivalentSubtyping — values differing only in
  their layout annotations (`Value.LayoutEquivalent`), and their subtyping in
  both directions when the source is closed outside its layout annotations.
-/
module

public import BorrowCheck.BC.Proofs.Symbols
public import BorrowCheck.BC.Proofs.SymbolsCompat
public import BorrowCheck.BC.Proofs.SubstDecl
public import BorrowCheck.BC.Proofs.ToShared
public import BorrowCheck.BC.Proofs.HR.LCv

@[expose] public section

namespace BorrowCheck.BC

/-- Unfold the recursive well-formedness of a value at its head constructor. -/
local macro "unfold_wfr" hs:(ppSpace colGt ident)+ : tactic =>
  `(tactic| simp only [Value.WellFormedRec.tuple_iff, Value.WellFormedRec.mutBorrow_iff,
    Value.WellFormedRec.shrBorrow_iff, Value.WellFormedRec.mutLoan_iff,
    Value.WellFormedRec.shrLoan_iff, Value.WellFormedRec.box_iff,
    Value.WellFormedRec.resLoan_iff, Value.WellFormedRec.resBorrow_iff,
    Value.WellFormedRec.bot_iff, Value.WellFormedRec.ifThenElse_iff,
    Value.WellFormedRec.adt_iff, Value.WellFormedRec.cons_iff] at $hs*)

/- This proof-only relation changes layout annotations without changing semantic
   symbols, guards, lifetimes, or constructor selections. -/
inductive Value.LayoutEquivalent (D : DeclCtx) : Value → Value → Prop where
  | refl {v w} : v = w → LayoutEquivalent D v w
  | tuple {v w vs ws} :
      v = .tuple vs → w = .tuple ws →
      (hlen : vs.length = ws.length) →
      (∀ i (hi : i < vs.length), LayoutEquivalent D vs[i] ws[i]) →
      LayoutEquivalent D v w
  | mutBorrow {v w α p p' c c'} :
      v = .mutBorrow α p c → w = .mutBorrow α p' c' →
      LayoutEquivalent D p p' → LayoutEquivalent D c c' →
      LayoutEquivalent D v w
  | shrBorrow {v w α a b} :
      v = .shrBorrow α a → w = .shrBorrow α b →
      LayoutEquivalent D a b → LayoutEquivalent D v w
  | mutLoan {v w α a b} :
      v = .mutLoan α a → w = .mutLoan α b →
      LayoutEquivalent D a b → LayoutEquivalent D v w
  | shrLoan {v w α a b} :
      v = .shrLoan α a → w = .shrLoan α b →
      LayoutEquivalent D a b → LayoutEquivalent D v w
  | resBorrow {v w α β p p' f f'} :
      v = .resBorrow α p β f → w = .resBorrow α p' β f' →
      LayoutEquivalent D p p' → LayoutEquivalent D f f' →
      LayoutEquivalent D v w
  | resLoan {v w α β p p' c c' f f'} :
      v = .resLoan α p c β f → w = .resLoan α p' c' β f' →
      LayoutEquivalent D p p' → LayoutEquivalent D c c' →
      LayoutEquivalent D f f' →
      LayoutEquivalent D v w
  | box {v w a b} :
      v = .box a → w = .box b →
      LayoutEquivalent D a b → LayoutEquivalent D v w
  | adt {v w T T_d αs vs ws} :
      v = .adt T αs vs → w = .adt T αs ws →
      D.HasTypeDecl T T_d →
      (hlen : vs.length = ws.length) →
      (∀ i (hi : i < vs.length), LayoutEquivalent D vs[i] ws[i]) →
      LayoutEquivalent D v w
  | cons {v w T n ts us vs ws} :
      v = .cons T n ts vs → w = .cons T n us ws →
      (hlenτ : ts.length = us.length) →
      (∀ i (hi : i < ts.length), Compat D ts[i] us[i]) →
      (hlen : vs.length = ws.length) →
      (∀ i (hi : i < vs.length), LayoutEquivalent D vs[i] ws[i]) →
      LayoutEquivalent D v w
  | bot {v w a b} :
      v = .bot a → w = .bot b →
      Compat D a b → LayoutEquivalent D v w
  | fnPtr {v w n C τs τs' τ τ'} :
      v = .fnPtr n C τs τ → w = .fnPtr n C τs' τ' →
      (hlen : τs.length = τs'.length) →
      (∀ i (hi : i < τs.length), LayoutEquivalent D τs[i] τs'[i]) →
      LayoutEquivalent D τ τ' → LayoutEquivalent D v w
  | ifThenElse {v w s v₀ v₁ w₀ w₁} :
      v = .ifThenElse s v₀ v₁ → w = .ifThenElse s w₀ w₁ →
      LayoutEquivalent D v₀ w₀ → LayoutEquivalent D v₁ w₁ →
      LayoutEquivalent D v w

/-- Compatibility of well-formed values is preserved by opening a binder. -/
private theorem Compat.openLft_of_rec {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    (βs : List (Option Lifetime)) {a b : Value} (ha : a.WellFormedRec D Δ)
    (hb : b.WellFormedRec D Δ) (h : Compat D a b) (k : Nat) :
    Compat D (a.openLft k βs) (b.openLft k βs) :=
  (Compat.iff_shape ((Value.WellFormedRec.openLft_iff hD βs a k).mpr ha)
    ((Value.WellFormedRec.openLft_iff hD βs b k).mpr hb)).mpr
    (by rw [Value.shape_openLft, Value.shape_openLft]; exact h.toShape)

/-- Layout equivalence of well-formed values is preserved by opening a binder. -/
theorem Value.LayoutEquivalent.openLft {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    (βs : List (Option Lifetime)) {v w : Value} (h : LayoutEquivalent D v w) :
    v.WellFormedRec D Δ → w.WellFormedRec D Δ →
      ∀ k, LayoutEquivalent D (v.openLft k βs) (w.openLft k βs) := by
  induction h with
  | refl he =>
      subst he
      intro _ _ k
      exact .refl rfl
  | tuple he₀ he₁ hlen hs ih =>
      subst he₀; subst he₁
      intro hw hw' k
      unfold_wfr hw hw'
      simp only [Value.openLft]
      refine .tuple rfl rfl (by simp [hlen]) (fun i hi => ?_)
      simp only [List.getElem_map]
      rw [List.length_map] at hi
      exact ih i hi (hw _ (List.getElem_mem hi)) (hw' _ (List.getElem_mem (by omega))) k
  | mutBorrow he₀ he₁ _ _ ihp ihc =>
      subst he₀; subst he₁
      intro hw hw' k
      unfold_wfr hw hw'
      simp only [Value.openLft]
      exact .mutBorrow rfl rfl (ihp hw.2.1 hw'.2.1 k) (ihc hw.2.2 hw'.2.2 k)
  | shrBorrow he₀ he₁ _ ih =>
      subst he₀; subst he₁
      intro hw hw' k
      unfold_wfr hw hw'
      simp only [Value.openLft]
      exact .shrBorrow rfl rfl (ih hw hw' k)
  | mutLoan he₀ he₁ _ ih =>
      subst he₀; subst he₁
      intro hw hw' k
      unfold_wfr hw hw'
      simp only [Value.openLft]
      exact .mutLoan rfl rfl (ih hw hw' k)
  | shrLoan he₀ he₁ _ ih =>
      subst he₀; subst he₁
      intro hw hw' k
      unfold_wfr hw hw'
      simp only [Value.openLft]
      exact .shrLoan rfl rfl (ih hw hw' k)
  | resBorrow he₀ he₁ _ _ ihp ihf =>
      subst he₀; subst he₁
      intro hw hw' k
      unfold_wfr hw hw'
      simp only [Value.openLft]
      exact .resBorrow rfl rfl (ihp hw.2.1 hw'.2.1 k) (ihf hw.2.2 hw'.2.2 k)
  | resLoan he₀ he₁ _ _ _ ihp ihc ihf =>
      subst he₀; subst he₁
      intro hw hw' k
      unfold_wfr hw hw'
      simp only [Value.openLft]
      exact .resLoan rfl rfl (ihp hw.2.2.1 hw'.2.2.1 k) (ihc hw.2.2.2.1 hw'.2.2.2.1 k)
        (ihf hw.2.2.2.2 hw'.2.2.2.2 k)
  | box he₀ he₁ _ ih =>
      subst he₀; subst he₁
      intro hw hw' k
      unfold_wfr hw hw'
      simp only [Value.openLft]
      exact .box rfl rfl (ih hw hw' k)
  | adt he₀ he₁ hd hlen hs ih =>
      subst he₀; subst he₁
      intro hw hw' k
      unfold_wfr hw hw'
      simp only [Value.openLft]
      refine .adt rfl rfl hd (by simp [hlen]) (fun i hi => ?_)
      simp only [List.getElem_map]
      rw [List.length_map] at hi
      exact ih i hi (hw.2 _ (List.getElem_mem hi)) (hw'.2 _ (List.getElem_mem (by omega))) k
  | cons he₀ he₁ hlent ht hlenv hv ih =>
      subst he₀; subst he₁
      intro hw hw' k
      unfold_wfr hw hw'
      simp only [Value.openLft]
      refine .cons rfl rfl (by simp [hlent]) (fun i hi => ?_) (by simp [hlenv])
        (fun i hi => ?_)
      · simp only [List.getElem_map]
        rw [List.length_map] at hi
        exact Compat.openLft_of_rec hD βs (hw.1 _ (List.getElem_mem hi))
          (hw'.1 _ (List.getElem_mem (by omega))) (ht i hi) k
      · simp only [List.getElem_map]
        rw [List.length_map] at hi
        exact ih i hi (hw.2.2 _ (List.getElem_mem hi))
          (hw'.2.2 _ (List.getElem_mem (by omega))) k
  | bot he₀ he₁ hc =>
      subst he₀; subst he₁
      intro hw hw' k
      unfold_wfr hw hw'
      simp only [Value.openLft]
      exact .bot rfl rfl (Compat.openLft_of_rec hD βs hw hw' hc k)
  | fnPtr he₀ he₁ hlen hs _ ihs ih =>
      subst he₀; subst he₁
      intro hw hw' k
      simp only [Value.WellFormedRec.fnPtr_iff] at hw hw'
      simp only [Value.openLft]
      refine .fnPtr rfl rfl (by simp [hlen]) (fun i hi => ?_) (ih hw.2 hw'.2 (k + 1))
      simp only [List.getElem_map]
      rw [List.length_map] at hi
      exact ihs i hi (hw.1 _ (List.getElem_mem hi)) (hw'.1 _ (List.getElem_mem (by omega)))
        (k + 1)
  | ifThenElse he₀ he₁ _ _ ih₀ ih₁ =>
      subst he₀; subst he₁
      intro hw hw' k
      unfold_wfr hw hw'
      simp only [Value.openLft]
      exact .ifThenElse rfl rfl (ih₀ hw.2.1 hw'.2.1 k) (ih₁ hw.2.2 hw'.2.2 k)

/- One step of the strong induction on `Value.nodes` behind
   `LayoutEquivalent.subtypeRec`: the structural induction handles every case
   but the opened function-pointer bodies, which use `IH`. -/
private theorem Value.LayoutEquivalent.subtypeRec_aux {D : DeclCtx} {v w : Value}
    (hD : D.WellFormed) (N : Nat)
    (IH : ∀ v w : Value, v.nodes < N → LayoutEquivalent D v w →
      ∀ (Δ : TyVarCtx) (Γ : LftCtx) (Α : LftSet),
        v.LCv [] → v.WellFormedRec D Δ → w.WellFormedRec D Δ →
        Subtype D Δ Γ Α v w ∧ Subtype D Δ Γ Α w v)
    (h : LayoutEquivalent D v w) :
    v.nodes ≤ N → ∀ (Δ : TyVarCtx) (Γ : LftCtx) (Α : LftSet),
      v.LCv [] → v.WellFormedRec D Δ → w.WellFormedRec D Δ →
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
      subst he₀; subst he₁
      intro hN Δ Γ Α hlc hw hw'
      simp only [Value.nodes] at hN
      simp only [Value.LCv] at hlc
      simp only [Value.WellFormedRec.fnPtr_iff] at hw hw'
      have hrec : ∀ βs : List Lifetime, βs.length = n → ∀ a b : Value,
          LayoutEquivalent D a b → a.nodes < N → a.LCv [n] → a.WellFormedRec D Δ →
          b.WellFormedRec D Δ → ∀ (Γ' : LftCtx) (Α' : LftSet),
          Subtype D Δ Γ' Α' (a.openBody (βs.map some)) (b.openBody (βs.map some)) ∧
            Subtype D Δ Γ' Α' (b.openBody (βs.map some)) (a.openBody (βs.map some)) := by
        intro βs hβ a b hab ha hlca hwa hwb Γ' Α'
        have hβ' : (βs.map some).length = n := by rw [List.length_map]; exact hβ
        exact IH _ _ (by rw [Value.nodes_openLft]; exact ha) (hab.openLft hD _ hwa hwb 0)
          Δ Γ' Α' (Value.LCv_openBody hβ' hlca)
          ((Value.WellFormedRec.openLft_iff hD _ a 0).mpr hwa)
          ((Value.WellFormedRec.openLft_iff hD _ b 0).mpr hwb)
      have hb : ∀ i (hi : i < τs.length), τs[i].nodes < N := fun i hi => by
        have := Values.nodes_getElem_le τs i hi
        omega
      have hlcs := Values.LCv_iff.mp hlc.2.1
      constructor
      · refine .fnPtr rfl rfl hlen ∅
          (fun βs hβ _ _ => Γ.extend_satisfiesList_openBody hlc.1 hβ)
          (fun βs hβ _ _ i hi => ?_) (fun βs hβ _ _ => ?_)
        · exact (hrec βs hβ _ _ (hs i hi) (hb i hi) (hlcs _ (List.getElem_mem hi))
            (hw.1 _ (List.getElem_mem hi)) (hw'.1 _ (List.getElem_mem (by omega))) _ _).2
        · exact (hrec βs hβ _ _ hτ (by omega) hlc.2.2 hw.2 hw'.2 _ _).1
      · refine .fnPtr rfl rfl hlen.symm ∅
          (fun βs hβ _ _ => Γ.extend_satisfiesList_openBody hlc.1 hβ)
          (fun βs hβ _ _ i hi => ?_) (fun βs hβ _ _ => ?_)
        · exact (hrec βs hβ _ _ (hs i (by omega)) (hb i (by omega))
            (hlcs _ (List.getElem_mem (by omega))) (hw.1 _ (List.getElem_mem (by omega)))
            (hw'.1 _ (List.getElem_mem hi)) _ _).1
        · exact (hrec βs hβ _ _ hτ (by omega) hlc.2.2 hw.2 hw'.2 _ _).2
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

/-- Layout-equivalent values are subtypes of each other in both directions,
    in any context. Only closedness outside the layout annotations is needed. -/
theorem Value.LayoutEquivalent.subtypeRecV {D : DeclCtx} {v w : Value}
    (hD : D.WellFormed) (h : LayoutEquivalent D v w) :
    ∀ (Δ : TyVarCtx) (Γ : LftCtx) (Α : LftSet),
      v.LCv [] → v.WellFormedRec D Δ → w.WellFormedRec D Δ →
      Subtype D Δ Γ Α v w ∧ Subtype D Δ Γ Α w v := by
  have key : ∀ N (v w : Value), v.nodes < N → LayoutEquivalent D v w →
      ∀ (Δ : TyVarCtx) (Γ : LftCtx) (Α : LftSet),
        v.LCv [] → v.WellFormedRec D Δ → w.WellFormedRec D Δ →
        Subtype D Δ Γ Α v w ∧ Subtype D Δ Γ Α w v := by
    intro N
    induction N with
    | zero => exact fun v _ hv => absurd hv (Nat.not_lt_zero _)
    | succ N ihN =>
        intro v w hv h
        exact subtypeRec_aux hD N ihN h (by omega)
  exact key _ v w (Nat.lt_succ_self _) h

theorem Value.LayoutEquivalent.subtypeRec {D : DeclCtx} {v w : Value}
    (hD : D.WellFormed) (h : LayoutEquivalent D v w) (Δ : TyVarCtx) (Γ : LftCtx)
    (Α : LftSet) (hlc : v.LC []) (hv : v.WellFormedRec D Δ) (hw : w.WellFormedRec D Δ) :
    Subtype D Δ Γ Α v w ∧ Subtype D Δ Γ Α w v :=
  h.subtypeRecV hD Δ Γ Α hlc.toLCv hv hw

theorem Value.LayoutEquivalent.subtype {D : DeclCtx} {v w : Value}
    (hD : D.WellFormed) (h : LayoutEquivalent D v w) (Δ : TyVarCtx) (Γ : LftCtx)
    (Α : LftSet) (hv : v.WellFormed D Δ) (hw : w.WellFormed D Δ) :
    Subtype D Δ Γ Α v w ∧ Subtype D Δ Γ Α w v :=
  h.subtypeRec hD Δ Γ Α hv.toLC hv.toRec hw.toRec

theorem Value.WellFormedRec.openBody {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} (βs : List (Option Lifetime)) {τ : Value}
    (hw : τ.WellFormedRec D Δ) : (τ.openBody βs).WellFormedRec D Δ :=
  (Value.WellFormedRec.openLft_iff hD βs τ 0).mpr hw


end BorrowCheck.BC
