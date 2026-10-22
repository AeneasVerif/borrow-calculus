/-
  BorrowCheck.BC.Proofs.DeepTF.HeightExists — every deep trans-free derivation has
  a height certificate (`hasHeight`), and the consequences for the height-free
  judgements (`SubtypeDTF.mono`, `SubtypeDTF.retarget_alpha`, `SharedDTF.mono`).
  The function-pointer case needs a uniform height over every fresh opening, given
  by the height-preserving renaming of `DeepTF/Rename.lean`.
-/
module

public import BorrowCheck.BC.Proofs.DeepTF.TransportExcept

@[expose] public section

namespace BorrowCheck.BC

/-! ### Every derivation has a height certificate -/

/-- `finiteUniformBound`, with the existence premise first (it fixes `P`). -/
private theorem uniformBound {N : Nat} {P : Fin N → Nat → Prop} (h : ∀ i, ∃ n, P i n)
    (hmono : ∀ i n m, n ≤ m → P i n → P i m) : ∃ n, ∀ i, P i n :=
  finiteUniformBound hmono h

/-- The avoided set of a premise, without the extra cofinite part. -/
theorem Fresh.drop_mid {n : Nat} {βs : List Lifetime} {L L' G A B : Finset Lifetime}
    (h : Fresh n βs (L ∪ L' ∪ G ∪ A ∪ B)) : Fresh n βs (L ∪ G ∪ A ∪ B) :=
  h.mono (fun x hx => by simp only [Finset.mem_union] at hx ⊢; tauto)

/-- The avoided set of a premise, regrouped. -/
theorem Fresh.regroup {n : Nat} {βs : List Lifetime} {L G A B : Finset Lifetime}
    (h : Fresh n βs (L ∪ G ∪ A ∪ B)) : Fresh n βs (G ∪ (A ∪ B)) :=
  h.mono (fun x hx => by simp only [Finset.mem_union] at hx ⊢; tauto)

mutual

theorem SubtypeDTF.hasHeight {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet}
    {v w : Value} : SubtypeDTF D Δ Γ Α v w → ∃ n, SubtypeDTFH D Δ n Γ Α v w
  | .refl he => ⟨1, .refl he⟩
  | .literalValue he₀ he₁ => ⟨1, .literalValue he₀ he₁⟩
  | .symbolicElim he₀ he₁ => ⟨1, .symbolicElim he₀ he₁⟩
  | .symbolicSubtype he₀ he₁ h =>
      have ⟨n, h⟩ := h.hasHeight
      ⟨n + 1, .symbolicSubtype he₀ he₁ h⟩
  | .ifThenElse he₀ he₁ h₀ h₁ =>
      have ⟨n₀, h₀⟩ := h₀.hasHeight
      have ⟨n₁, h₁⟩ := h₁.hasHeight
      ⟨max n₀ n₁ + 1, .ifThenElse he₀ he₁ (h₀.widen (Nat.le_max_left ..))
        (h₁.widen (Nat.le_max_right ..))⟩
  | .symbolicLeft he h =>
      have ⟨n, h⟩ := h.hasHeight
      ⟨n + 1, .symbolicLeft he h⟩
  | .mutBorrow he₀ he₁ hl hp hc hwN =>
      have ⟨n₀, hp⟩ := hp.hasHeight
      have ⟨n₁, hc⟩ := hc.hasHeight
      ⟨max n₀ n₁ + 1, .mutBorrow he₀ he₁ hl (hp.widen (Nat.le_max_left ..))
        (hc.widen (Nat.le_max_right ..)) hwN⟩
  | .shrBorrow he₀ he₁ hl h =>
      have ⟨n, h⟩ := h.hasHeight
      ⟨n + 1, .shrBorrow he₀ he₁ hl h⟩
  | .mutLoan he₀ he₁ hl h =>
      have ⟨n, h⟩ := h.hasHeight
      ⟨n + 1, .mutLoan he₀ he₁ hl h⟩
  | .shrLoan he₀ he₁ hl h =>
      have ⟨n, h⟩ := h.hasHeight
      ⟨n + 1, .shrLoan he₀ he₁ hl h⟩
  | .resLoan he₀ he₁ hα hβ hp hc hf hwN =>
      have ⟨np, hp⟩ := hp.hasHeight
      have ⟨nc, hc⟩ := hc.hasHeight
      have ⟨nf, hf⟩ := hf.hasHeight
      ⟨np + nc + nf + 1, .resLoan he₀ he₁ hα hβ (hp.widen (by omega)) (hc.widen (by omega))
        (hf.widen (by omega)) hwN⟩
  | .resBorrow he₀ he₁ hα hβ hp hf hwN =>
      have ⟨np, hp⟩ := hp.hasHeight
      have ⟨nf, hf⟩ := hf.hasHeight
      ⟨np + nf + 1, .resBorrow he₀ he₁ hα hβ (hp.widen (by omega)) (hf.widen (by omega)) hwN⟩
  | .resLoanLeft he hpc hcf hs hce hguard h hwN =>
      have ⟨n, h⟩ := h.hasHeight
      ⟨n + 1, .resLoanLeft he hpc hcf hs hce hguard h hwN⟩
  | .resBorrowLeft he hd h =>
      have ⟨n, h⟩ := h.hasHeight
      ⟨n + 1, .resBorrowLeft he hd h⟩
  | .resLoanRight he hd hpc hcf h hwN₁ hwN₂ =>
      have ⟨n, h⟩ := h.hasHeight
      ⟨n + 1, .resLoanRight he hd hpc hcf h hwN₁ hwN₂⟩
  | .resBorrowRight he h hwN =>
      have ⟨n, h⟩ := h.hasHeight
      ⟨n + 1, .resBorrowRight he h hwN⟩
  | .shrLoanSubsumed he₀ he₁ hm hl h =>
      have ⟨n, h⟩ := h.hasHeight
      ⟨n + 1, .shrLoanSubsumed he₀ he₁ hm hl h⟩
  | .box he₀ he₁ h =>
      have ⟨n, h⟩ := h.hasHeight
      ⟨n + 1, .box he₀ he₁ h⟩
  | .tuple he₀ he₁ hlen h =>
      have ⟨n, hs⟩ := uniformBound (fun i => (h i.val i.isLt).hasHeight)
        (fun _ _ _ hnm h => SubtypeDTFH.widen h hnm)
      ⟨n + 1, .tuple he₀ he₁ hlen (fun i hi => hs ⟨i, hi⟩)⟩
  | .bot he₀ he₁ hf hc hwN => ⟨1, .bot he₀ he₁ hf hc hwN⟩
  | .mutLoanDeadLeft he₀ he₁ hd h =>
      have ⟨n, h⟩ := h.hasHeight
      ⟨n + 1, .mutLoanDeadLeft he₀ he₁ hd h⟩
  | .shrLoanDeadLeft he₀ he₁ hd h =>
      have ⟨n, h⟩ := h.hasHeight
      ⟨n + 1, .shrLoanDeadLeft he₀ he₁ hd h⟩
  | .mutLoanRight he₀ he₁ h hf =>
      have ⟨n, h⟩ := h.hasHeight
      ⟨n + 1, .mutLoanRight he₀ he₁ h hf⟩
  | .mutLoanSame he₀ he₁ h =>
      have ⟨n, h⟩ := h.hasHeight
      ⟨n + 1, .mutLoanSame he₀ he₁ h⟩
  | .shrLoanRight he₀ he₁ h =>
      have ⟨n, h⟩ := h.hasHeight
      ⟨n + 1, .shrLoanRight he₀ he₁ h⟩
  | .adt he₀ he₁ hd hlenα hα hlenτ h hcall hwN' hwN =>
      have ⟨n, hs⟩ := uniformBound (fun i => (h i.val i.isLt).hasHeight)
        (fun _ _ _ hnm h => SubtypeVDTFH.widen h hnm)
      ⟨n + 1, .adt he₀ he₁ hd hlenα hα hlenτ (fun j hj => hs ⟨j, hj⟩) hcall hwN' hwN⟩
  | .cons he₀ he₁ hlenτ hc hlenυ h hwN' =>
      have ⟨n, hs⟩ := uniformBound (fun i => (h i.val i.isLt).hasHeight)
        (fun _ _ _ hnm h => SubtypeDTFH.widen h hnm)
      ⟨n + 1, .cons he₀ he₁ hlenτ hc hlenυ (fun k hk => hs ⟨k, hk⟩) hwN'⟩
  | .consAdt he₀ he₁ hd hlenα hlenτ hc hcs hwf hi hτf hlenυ h =>
      have ⟨n, hs⟩ := uniformBound (fun i => (h i.val i.isLt).hasHeight)
        (fun _ _ _ hnm h => SubtypeDTFH.widen h hnm)
      ⟨n + 1, .consAdt he₀ he₁ hd hlenα hlenτ hc hcs hwf hi hτf hlenυ (fun k hk => hs ⟨k, hk⟩)⟩
  | .adtStruct he₀ he₁ hd hlenα hone hlenτ hc hτf hlenυ h hcN hwN hwN' =>
      have ⟨n, hs⟩ := uniformBound (fun i => (h i.val i.isLt).hasHeight)
        (fun _ _ _ hnm h => SubtypeDTFH.widen h hnm)
      ⟨n + 1, .adtStruct he₀ he₁ hd hlenα hone hlenτ hc hτf hlenυ (fun k hk => hs ⟨k, hk⟩) hcN hwN hwN'⟩
  | .adtStructAdt he₀ he₁ hd hone hlenα hlenα' hlenτ hc hcs hwf h hcN hwN =>
      have ⟨n, hs⟩ := uniformBound (fun i => (h i.val i.isLt).hasHeight)
        (fun _ _ _ hnm h => SubtypeDTFH.widen h hnm)
      ⟨n + 1, .adtStructAdt he₀ he₁ hd hone hlenα hlenα' hlenτ hc hcs hwf (fun k hk => hs ⟨k, hk⟩) hcN hwN⟩
  | .fnPtr (n := m) (C := C) (C' := C') (τs := τs) (τs' := τs') (τ := τ) (τ' := τ')
      he₀ he₁ hcs hcs' hlen L hc hs h hwN => by
      have hexγ := Lifetime.exists_fresh (L ∪ Γ.lifetimes ∪ v.allLifetimes ∪ w.allLifetimes)
      have hγ₀ := Classical.choose_spec hexγ
      have hex := Fresh.exists (L ∪ (Γ.freshBelow (Classical.choose hexγ)).lifetimes ∪
        v.allLifetimes ∪ w.allLifetimes) m
      have hβ₀ := Classical.choose_spec hex
      have hN₁ := uniformBound (P := fun (i : Fin τs.length) N =>
          SubtypeDTFH D Δ N ((Γ.freshBelow (Classical.choose hexγ)).extend (Classical.choose hex)
            (LftVarConstraint.openFree ((Classical.choose hex).map some)
              (LftVarConstraint.mapFree (Γ.substDead (Classical.choose hexγ)) C'))) ∅
            ((τs'[i.val]'(by omega)).mapOptLifetimes (Γ.substDead (Classical.choose hexγ))
              |>.openBody ((Classical.choose hex).map some))
            ((τs[i.val]).mapOptLifetimes (Γ.substDead (Classical.choose hexγ))
              |>.openBody ((Classical.choose hex).map some)))
        (fun i => (hs _ hγ₀ _ hβ₀ i.val i.isLt).hasHeight)
        (fun _ _ _ hnm h => SubtypeDTFH.widen h hnm)
      have hN₂ := (h _ hγ₀ _ hβ₀).hasHeight
      obtain ⟨N₁, hN₁⟩ := hN₁
      obtain ⟨N₂, hN₂⟩ := hN₂
      generalize Classical.choose hex = β₀ at hβ₀ hN₁ hN₂
      generalize Classical.choose hexγ = γ₀ at hγ₀ hβ₀ hN₁ hN₂
      have hcomp₀ := Value.allLifetimes_fnPtr_components (n := m) (C := C) (τs := τs) (τ := τ)
      have hcomp₁ := Value.allLifetimes_fnPtr_components (n := m) (C := C') (τs := τs') (τ := τ')
      rw [← he₀] at hcomp₀
      rw [← he₁] at hcomp₁
      obtain ⟨-, hτs₀, hτ₀⟩ := hcomp₀
      obtain ⟨hC₁, hτs₁, hτ₁⟩ := hcomp₁
      have hγX : ∀ δ, δ ∉ L ∪ Γ.lifetimes ∪ v.allLifetimes ∪ w.allLifetimes →
          δ ∉ Γ.lifetimes ∪ (v.allLifetimes ∪ w.allLifetimes) := fun δ hδ hm => hδ (by
        simp only [Finset.mem_union] at hm ⊢
        tauto)
      have hγL : ∀ δ, δ ∉ (L ∪ β₀.toFinset) ∪ Γ.lifetimes ∪ v.allLifetimes ∪ w.allLifetimes →
          δ ∉ L ∪ Γ.lifetimes ∪ v.allLifetimes ∪ w.allLifetimes := fun δ hδ hm => hδ (by
        simp only [Finset.mem_union] at hm ⊢
        tauto)
      refine ⟨max N₁ N₂ + 1, .fnPtr he₀ he₁ hcs hcs' hlen (L ∪ β₀.toFinset)
        (fun γ hγ βs hfr => hc γ (hγL γ hγ) βs hfr.drop_mid) (fun γ hγ βs hfr k hk => ?_)
        (fun γ hγ βs hfr => ?_) hwN⟩
      · obtain ⟨ρ, hctx, hopen, -⟩ := fnPtr_rechoose_γ (Γ := Γ) (C' := C')
          (X := v.allLifetimes ∪ w.allLifetimes)
          (fun x hx => Finset.mem_union_right _ (hC₁ x hx)) (hγX _ hγ₀) (hγX _ (hγL _ hγ))
          hβ₀.regroup hfr.drop_mid.regroup
        have ih := (SubtypeDTFH.widen (hN₁ ⟨k, hk⟩) (Nat.le_max_left N₁ N₂)).rename ρ
        rw [hctx, hopen _ (fun y hy => Finset.mem_union_right _
            (hτs₁ _ (List.getElem_mem (by omega)) y hy)),
          hopen _ (fun y hy => Finset.mem_union_left _ (hτs₀ _ (List.getElem_mem hk) y hy)), Finset.image_empty] at ih
        exact ih
      · obtain ⟨ρ, hctx, hopen, -⟩ := fnPtr_rechoose_γ (Γ := Γ) (C' := C')
          (X := v.allLifetimes ∪ w.allLifetimes)
          (fun x hx => Finset.mem_union_right _ (hC₁ x hx)) (hγX _ hγ₀) (hγX _ (hγL _ hγ))
          hβ₀.regroup hfr.drop_mid.regroup
        have ih := (hN₂.widen (Nat.le_max_right N₁ N₂)).rename ρ
        rw [hctx, hopen _ (fun y hy => Finset.mem_union_left _ (hτ₀ y hy)),
          hopen _ (fun y hy => Finset.mem_union_right _ (hτ₁ y hy)), Finset.image_empty] at ih
        exact ih

private theorem SubtypeVDTF.hasHeight {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {q : Variance}
    {v w : Value} : SubtypeVDTF D Δ Γ q v w → ∃ n, SubtypeVDTFH D Δ n Γ q v w
  | .covariant h =>
      have ⟨n, h⟩ := h.hasHeight
      ⟨n + 1, .covariant h⟩
  | .contravariant h =>
      have ⟨n, h⟩ := h.hasHeight
      ⟨n + 1, .contravariant h⟩
  | .invariant h h' =>
      have ⟨n, h⟩ := h.hasHeight
      have ⟨n', h'⟩ := h'.hasHeight
      ⟨max n n' + 1, .invariant (h.widen (Nat.le_max_left ..)) (h'.widen (Nat.le_max_right ..))⟩

theorem SharedDTF.hasHeight {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {v w : Value} : SharedDTF D Δ Γ v w → ∃ n, SharedDTFH D Δ n Γ v w
  | .refl he => ⟨1, .refl he⟩
  | .literalValue he₀ he₁ => ⟨1, .literalValue he₀ he₁⟩
  | .mutBorrow he₀ he₁ hl hp hc hwN =>
      have ⟨n₀, hp⟩ := hp.hasHeight
      have ⟨n₁, hc⟩ := hc.hasHeight
      ⟨max n₀ n₁ + 1, .mutBorrow he₀ he₁ hl (hp.widen (Nat.le_max_left ..))
        (hc.widen (Nat.le_max_right ..)) hwN⟩
  | .shrBorrow he₀ he₁ hl h =>
      have ⟨n, h⟩ := h.hasHeight
      ⟨n + 1, .shrBorrow he₀ he₁ hl h⟩
  | .mutLoan he₀ he₁ hl h =>
      have ⟨n, h⟩ := h.hasHeight
      ⟨n + 1, .mutLoan he₀ he₁ hl h⟩
  | .shrLoan he₀ he₁ h =>
      have ⟨n, h⟩ := h.hasHeight
      ⟨n + 1, .shrLoan he₀ he₁ h⟩
  | .resBorrow he₀ he₁ hα hβ hp hf hwN =>
      have ⟨np, hp⟩ := hp.hasHeight
      have ⟨nf, hf⟩ := hf.hasHeight
      ⟨np + nf + 1, .resBorrow he₀ he₁ hα hβ (hp.widen (by omega)) (hf.widen (by omega)) hwN⟩
  | .resLoan he₀ he₁ hα hβ hp hc hf hwN =>
      have ⟨nc, hc⟩ := hc.hasHeight
      have ⟨nf, hf⟩ := hf.hasHeight
      ⟨nc + nf + 1, .resLoan he₀ he₁ hα hβ hp (hc.widen (by omega)) (hf.widen (by omega)) hwN⟩
  | .symbolicLeft he h =>
      have ⟨n, h⟩ := h.hasHeight
      ⟨n + 1, .symbolicLeft he h⟩
  | .resBorrowLeft he hd h =>
      have ⟨n, h⟩ := h.hasHeight
      ⟨n + 1, .resBorrowLeft he hd h⟩
  | .resBorrowRightF he h =>
      have ⟨n, h⟩ := h.hasHeight
      ⟨n + 1, .resBorrowRightF he h⟩
  | .resLoanLeft he hpc hcf h hwN =>
      have ⟨n, h⟩ := h.hasHeight
      ⟨n + 1, .resLoanLeft he hpc hcf h hwN⟩
  | .resLoanRightF he hd hpc hcf h hwN₁ hwN₂ =>
      have ⟨n, h⟩ := h.hasHeight
      ⟨n + 1, .resLoanRightF he hd hpc hcf h hwN₁ hwN₂⟩
  | .box he₀ he₁ h =>
      have ⟨n, h⟩ := h.hasHeight
      ⟨n + 1, .box he₀ he₁ h⟩
  | .tuple he₀ he₁ hlen h =>
      have ⟨n, hs⟩ := uniformBound (fun i => (h i.val i.isLt).hasHeight)
        (fun _ _ _ hnm h => SharedDTFH.widen h hnm)
      ⟨n + 1, .tuple he₀ he₁ hlen (fun i hi => hs ⟨i, hi⟩)⟩
  | .bot he₀ he₁ hc hwN => ⟨1, .bot he₀ he₁ hc hwN⟩
  | .mutLoanDeadLeft he₀ he₁ hd h =>
      have ⟨n, h⟩ := h.hasHeight
      ⟨n + 1, .mutLoanDeadLeft he₀ he₁ hd h⟩
  | .shrLoanLeft he₀ he₁ h =>
      have ⟨n, h⟩ := h.hasHeight
      ⟨n + 1, .shrLoanLeft he₀ he₁ h⟩
  | .mutLoanRight he₀ he₁ h =>
      have ⟨n, h⟩ := h.hasHeight
      ⟨n + 1, .mutLoanRight he₀ he₁ h⟩
  | .shrLoanRight he₀ he₁ h =>
      have ⟨n, h⟩ := h.hasHeight
      ⟨n + 1, .shrLoanRight he₀ he₁ h⟩
  | .adt he₀ he₁ hd hlenα hα hlenτ h hcall hwN' hwN =>
      have ⟨n, hs⟩ := uniformBound (fun i => (h i.val i.isLt).hasHeight)
        (fun _ _ _ hnm h => SharedVDTFH.widen h hnm)
      ⟨n + 1, .adt he₀ he₁ hd hlenα hα hlenτ (fun j hj => hs ⟨j, hj⟩) hcall hwN' hwN⟩
  | .cons he₀ he₁ hlenτ hc hlenυ h hwN' =>
      have ⟨n, hs⟩ := uniformBound (fun i => (h i.val i.isLt).hasHeight)
        (fun _ _ _ hnm h => SharedDTFH.widen h hnm)
      ⟨n + 1, .cons he₀ he₁ hlenτ hc hlenυ (fun k hk => hs ⟨k, hk⟩) hwN'⟩
  | .consAdt he₀ he₁ hd hlenα hlenτ hc hcs hwf hi hτf hlenυ h =>
      have ⟨n, hs⟩ := uniformBound (fun i => (h i.val i.isLt).hasHeight)
        (fun _ _ _ hnm h => SharedDTFH.widen h hnm)
      ⟨n + 1, .consAdt he₀ he₁ hd hlenα hlenτ hc hcs hwf hi hτf hlenυ (fun k hk => hs ⟨k, hk⟩)⟩
  | .adtStruct he₀ he₁ hd hlenα hone hlenτ hc hτf hlenυ h hcN hwN hwN' =>
      have ⟨n, hs⟩ := uniformBound (fun i => (h i.val i.isLt).hasHeight)
        (fun _ _ _ hnm h => SharedDTFH.widen h hnm)
      ⟨n + 1, .adtStruct he₀ he₁ hd hlenα hone hlenτ hc hτf hlenυ (fun k hk => hs ⟨k, hk⟩) hcN hwN hwN'⟩
  | .adtStructAdt he₀ he₁ hd hone hlenα hlenα' hlenτ hc hcs hwf h hcN hwN =>
      have ⟨n, hs⟩ := uniformBound (fun i => (h i.val i.isLt).hasHeight)
        (fun _ _ _ hnm h => SharedDTFH.widen h hnm)
      ⟨n + 1, .adtStructAdt he₀ he₁ hd hone hlenα hlenα' hlenτ hc hcs hwf (fun k hk => hs ⟨k, hk⟩) hcN hwN⟩
  | .fnPtr (n := m) (C := C) (C' := C') (τs := τs) (τs' := τs') (τ := τ) (τ' := τ')
      he₀ he₁ hcs hcs' hlen L hc hs h hwN => by
      have hexγ := Lifetime.exists_fresh (L ∪ Γ.lifetimes ∪ v.allLifetimes ∪ w.allLifetimes)
      have hγ₀ := Classical.choose_spec hexγ
      have hex := Fresh.exists (L ∪ (Γ.freshBelow (Classical.choose hexγ)).lifetimes ∪
        v.allLifetimes ∪ w.allLifetimes) m
      have hβ₀ := Classical.choose_spec hex
      have hN₁ := uniformBound (P := fun (i : Fin τs.length) N =>
          SharedDTFH D Δ N ((Γ.freshBelow (Classical.choose hexγ)).extend (Classical.choose hex)
            (LftVarConstraint.openFree ((Classical.choose hex).map some)
              (LftVarConstraint.mapFree (Γ.substDead (Classical.choose hexγ)) C')))
            ((τs'[i.val]'(by omega)).mapOptLifetimes (Γ.substDead (Classical.choose hexγ))
              |>.openBody ((Classical.choose hex).map some))
            ((τs[i.val]).mapOptLifetimes (Γ.substDead (Classical.choose hexγ))
              |>.openBody ((Classical.choose hex).map some)))
        (fun i => (hs _ hγ₀ _ hβ₀ i.val i.isLt).hasHeight)
        (fun _ _ _ hnm h => SharedDTFH.widen h hnm)
      have hN₂ := (h _ hγ₀ _ hβ₀).hasHeight
      obtain ⟨N₁, hN₁⟩ := hN₁
      obtain ⟨N₂, hN₂⟩ := hN₂
      generalize Classical.choose hex = β₀ at hβ₀ hN₁ hN₂
      generalize Classical.choose hexγ = γ₀ at hγ₀ hβ₀ hN₁ hN₂
      have hcomp₀ := Value.allLifetimes_fnPtr_components (n := m) (C := C) (τs := τs) (τ := τ)
      have hcomp₁ := Value.allLifetimes_fnPtr_components (n := m) (C := C') (τs := τs') (τ := τ')
      rw [← he₀] at hcomp₀
      rw [← he₁] at hcomp₁
      obtain ⟨-, hτs₀, hτ₀⟩ := hcomp₀
      obtain ⟨hC₁, hτs₁, hτ₁⟩ := hcomp₁
      have hγX : ∀ δ, δ ∉ L ∪ Γ.lifetimes ∪ v.allLifetimes ∪ w.allLifetimes →
          δ ∉ Γ.lifetimes ∪ (v.allLifetimes ∪ w.allLifetimes) := fun δ hδ hm => hδ (by
        simp only [Finset.mem_union] at hm ⊢
        tauto)
      have hγL : ∀ δ, δ ∉ (L ∪ β₀.toFinset) ∪ Γ.lifetimes ∪ v.allLifetimes ∪ w.allLifetimes →
          δ ∉ L ∪ Γ.lifetimes ∪ v.allLifetimes ∪ w.allLifetimes := fun δ hδ hm => hδ (by
        simp only [Finset.mem_union] at hm ⊢
        tauto)
      refine ⟨max N₁ N₂ + 1, .fnPtr he₀ he₁ hcs hcs' hlen (L ∪ β₀.toFinset)
        (fun γ hγ βs hfr => hc γ (hγL γ hγ) βs hfr.drop_mid) (fun γ hγ βs hfr k hk => ?_)
        (fun γ hγ βs hfr => ?_) hwN⟩
      · obtain ⟨ρ, hctx, hopen, -⟩ := fnPtr_rechoose_γ (Γ := Γ) (C' := C')
          (X := v.allLifetimes ∪ w.allLifetimes)
          (fun x hx => Finset.mem_union_right _ (hC₁ x hx)) (hγX _ hγ₀) (hγX _ (hγL _ hγ))
          hβ₀.regroup hfr.drop_mid.regroup
        have ih := (SharedDTFH.widen (hN₁ ⟨k, hk⟩) (Nat.le_max_left N₁ N₂)).rename ρ
        rw [hctx, hopen _ (fun y hy => Finset.mem_union_right _
            (hτs₁ _ (List.getElem_mem (by omega)) y hy)),
          hopen _ (fun y hy => Finset.mem_union_left _ (hτs₀ _ (List.getElem_mem hk) y hy))] at ih
        exact ih
      · obtain ⟨ρ, hctx, hopen, -⟩ := fnPtr_rechoose_γ (Γ := Γ) (C' := C')
          (X := v.allLifetimes ∪ w.allLifetimes)
          (fun x hx => Finset.mem_union_right _ (hC₁ x hx)) (hγX _ hγ₀) (hγX _ (hγL _ hγ))
          hβ₀.regroup hfr.drop_mid.regroup
        have ih := (hN₂.widen (Nat.le_max_right N₁ N₂)).rename ρ
        rw [hctx, hopen _ (fun y hy => Finset.mem_union_left _ (hτ₀ y hy)),
          hopen _ (fun y hy => Finset.mem_union_right _ (hτ₁ y hy))] at ih
        exact ih
  | .symbolicElim he₀ he₁ => ⟨1, .symbolicElim he₀ he₁⟩
  | .symbolicSubtype he₀ he₁ h =>
      have ⟨n, h⟩ := h.hasHeight
      ⟨n + 1, .symbolicSubtype he₀ he₁ h⟩
  | .ifThenElse he₀ he₁ h₀ h₁ =>
      have ⟨n₀, h₀⟩ := h₀.hasHeight
      have ⟨n₁, h₁⟩ := h₁.hasHeight
      ⟨max n₀ n₁ + 1, .ifThenElse he₀ he₁ (h₀.widen (Nat.le_max_left ..))
        (h₁.widen (Nat.le_max_right ..))⟩

private theorem SharedVDTF.hasHeight {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {q : Variance}
    {v w : Value} : SharedVDTF D Δ Γ q v w → ∃ n, SharedVDTFH D Δ n Γ q v w
  | .covariant h =>
      have ⟨n, h⟩ := h.hasHeight
      ⟨n + 1, .covariant h⟩
  | .contravariant h =>
      have ⟨n, h⟩ := h.hasHeight
      ⟨n + 1, .contravariant h⟩
  | .invariant h h' =>
      have ⟨n, h⟩ := h.hasHeight
      have ⟨n', h'⟩ := h'.hasHeight
      ⟨max n n' + 1, .invariant (h.widen (Nat.le_max_left ..)) (h'.widen (Nat.le_max_right ..))⟩

end

/-! ### Consequences for the height-free judgements -/

private theorem SubtypeDTF.transport {D : DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx} {Α Α' : LftSet}
    {v w : Value} (h : SubtypeDTF D Δ Γ Α v w) (hΓ : Ctx.Le Γ Γ')
    (hΑ : AlphaRetarget Γ' Α Α') : SubtypeDTF D Δ Γ' Α' v w :=
  have ⟨_, h⟩ := h.hasHeight
  (h.transport (Nat.le_refl _) hΓ hΑ).erase

theorem SubtypeDTF.mono {D : DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx} {Α : LftSet}
    {v w : Value} (h : SubtypeDTF D Δ Γ Α v w) (hΓ : Ctx.Le Γ Γ') :
    SubtypeDTF D Δ Γ' Α v w :=
  h.transport hΓ AlphaRetarget.same

theorem SubtypeDTF.retarget_alpha {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α Α' : LftSet}
    {v w : Value} (h : SubtypeDTF D Δ Γ Α v w) (hΑ : AlphaRetarget Γ Α Α') :
    SubtypeDTF D Δ Γ Α' v w :=
  h.transport (Ctx.Le.refl Γ) hΑ

theorem SubtypeVDTF.mono {D : DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx} {q : Variance}
    {v w : Value} (h : SubtypeVDTF D Δ Γ q v w) (hΓ : Ctx.Le Γ Γ') :
    SubtypeVDTF D Δ Γ' q v w :=
  have ⟨_, h⟩ := h.hasHeight
  (h.transport (Nat.le_refl _) hΓ).erase

theorem SharedDTF.mono {D : DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx} {v w : Value}
    (h : SharedDTF D Δ Γ v w) (hΓ : Ctx.Le Γ Γ') : SharedDTF D Δ Γ' v w :=
  have ⟨_, h⟩ := h.hasHeight
  (h.transport (Nat.le_refl _) hΓ).erase

theorem SharedVDTF.mono {D : DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx} {q : Variance}
    {v w : Value} (h : SharedVDTF D Δ Γ q v w) (hΓ : Ctx.Le Γ Γ') :
    SharedVDTF D Δ Γ' q v w :=
  have ⟨_, h⟩ := h.hasHeight
  (h.transport (Nat.le_refl _) hΓ).erase

/-! ### Weakening except on fresh lifetimes, for the height-free judgements -/

theorem SubtypeDTF.weakenX {D : DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx} {Α : LftSet}
    {Z : Finset Lifetime} {v w : Value} (h : SubtypeDTF D Δ Γ Α v w)
    (hΓ : Ctx.LeExcept Z Γ Γ') (hΓZ : ∀ z ∈ Z, z ∉ Γ.live)
    (hz₀ : ∀ z ∈ Z, z ∉ v.allLifetimes) (hz₁ : ∀ z ∈ Z, z ∉ w.allLifetimes)
    (hzA : ∀ z ∈ Z, z ∉ Α.lifetimes) : SubtypeDTF D Δ Γ' Α v w :=
  have ⟨_, h⟩ := h.hasHeight
  (h.transportX hΓ hΓZ hz₀ hz₁ hzA).erase

theorem SubtypeVDTF.weakenX {D : DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx} {q : Variance}
    {Z : Finset Lifetime} {v w : Value} (h : SubtypeVDTF D Δ Γ q v w)
    (hΓ : Ctx.LeExcept Z Γ Γ') (hΓZ : ∀ z ∈ Z, z ∉ Γ.live)
    (hz₀ : ∀ z ∈ Z, z ∉ v.allLifetimes) (hz₁ : ∀ z ∈ Z, z ∉ w.allLifetimes) :
    SubtypeVDTF D Δ Γ' q v w :=
  have ⟨_, h⟩ := h.hasHeight
  (h.transportX hΓ hΓZ hz₀ hz₁).erase

theorem SharedDTF.weakenX {D : DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx}
    {Z : Finset Lifetime} {v w : Value} (h : SharedDTF D Δ Γ v w)
    (hΓ : Ctx.LeExcept Z Γ Γ') (hΓZ : ∀ z ∈ Z, z ∉ Γ.live)
    (hz₀ : ∀ z ∈ Z, z ∉ v.allLifetimes) (hz₁ : ∀ z ∈ Z, z ∉ w.allLifetimes) :
    SharedDTF D Δ Γ' v w :=
  have ⟨_, h⟩ := h.hasHeight
  (h.transportX hΓ hΓZ hz₀ hz₁).erase

theorem SharedVDTF.weakenX {D : DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx} {q : Variance}
    {Z : Finset Lifetime} {v w : Value} (h : SharedVDTF D Δ Γ q v w)
    (hΓ : Ctx.LeExcept Z Γ Γ') (hΓZ : ∀ z ∈ Z, z ∉ Γ.live)
    (hz₀ : ∀ z ∈ Z, z ∉ v.allLifetimes) (hz₁ : ∀ z ∈ Z, z ∉ w.allLifetimes) :
    SharedVDTF D Δ Γ' q v w :=
  have ⟨_, h⟩ := h.hasHeight
  (h.transportX hΓ hΓZ hz₀ hz₁).erase

end BorrowCheck.BC

end
