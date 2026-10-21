/-
  BorrowCheck.LLBCA.Proofs.Sim.Reorg.ProtectedSubst — `protected` (RC-5) under a compatible
  renaming of the lifetimes that may merge lifetimes (`LftSubstCompat`, spec § 6 PS-8). An
  output occurrence of the renamed type is pulled back to an output occurrence of the original
  type, opened at binders re-chosen fresh; its safety is then pushed forward.
-/
module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.SubstExtend
public import BorrowCheck.LLBCA.Proofs.Ghost.ProtectedRechoice

@[expose] public section

namespace BorrowCheck.LLBCA

open scoped Classical

private theorem inv_ofOpt {σ : BC.Lifetime → BC.Lifetime} {κ : Option BC.LftVar}
    {α : BC.Lifetime} (h : κ.map (BC.LftVar.rename σ) = BC.LftVar.ofOpt (some α)) :
    ∃ α₀, κ = BC.LftVar.ofOpt (some α₀) ∧ σ α₀ = α := by
  match κ, h with
  | some (.free α₀), h =>
      simp only [Option.map_some, BC.LftVar.rename, BC.LftVar.ofOpt, Option.some.injEq,
        BC.LftVar.free.injEq] at h
      exact ⟨α₀, rfl, h⟩
  | some (.bound _), h => simp [BC.LftVar.rename, BC.LftVar.ofOpt] at h
  | none, h => simp [BC.LftVar.ofOpt] at h

private theorem inv_shrBorrow {σ : BC.Lifetime → BC.Lifetime} {τ τn : BC.Value}
    {κn : Option BC.LftVar} (h : τ.substLifetimes σ = .shrBorrow κn τn) :
    ∃ κ τ₁, τ = .shrBorrow κ τ₁ ∧ κ.map (BC.LftVar.rename σ) = κn ∧
      τ₁.substLifetimes σ = τn := by
  cases τ with
  | shrBorrow κ τ₁ =>
      simp only [BC.Value.substLifetimes, BC.Value.shrBorrow.injEq] at h
      exact ⟨κ, τ₁, rfl, h.1, h.2⟩
  | lit | var | tuple | mutBorrow | mutLoan | shrLoan | resBorrow | resLoan | box | adt | cons
  | bot | fnPtr | symbolic | ifThenElse => simp [BC.Value.substLifetimes] at h

private theorem inv_mutBorrow {σ : BC.Lifetime → BC.Lifetime} {τ τpn τcn : BC.Value}
    {κn : Option BC.LftVar} (h : τ.substLifetimes σ = .mutBorrow κn τpn τcn) :
    ∃ κ τp τc, τ = .mutBorrow κ τp τc ∧ κ.map (BC.LftVar.rename σ) = κn ∧
      τp.substLifetimes σ = τpn ∧ τc.substLifetimes σ = τcn := by
  cases τ with
  | mutBorrow κ τp τc =>
      simp only [BC.Value.substLifetimes, BC.Value.mutBorrow.injEq] at h
      exact ⟨κ, τp, τc, rfl, h.1, h.2.1, h.2.2⟩
  | lit | var | tuple | shrBorrow | mutLoan | shrLoan | resBorrow | resLoan | box | adt | cons
  | bot | fnPtr | symbolic | ifThenElse => simp [BC.Value.substLifetimes] at h

private theorem inv_box {σ : BC.Lifetime → BC.Lifetime} {τ τn : BC.Value}
    (h : τ.substLifetimes σ = .box τn) :
    ∃ τ₁, τ = .box τ₁ ∧ τ₁.substLifetimes σ = τn := by
  cases τ with
  | box τ₁ =>
      simp only [BC.Value.substLifetimes, BC.Value.box.injEq] at h
      exact ⟨τ₁, rfl, h⟩
  | lit | var | tuple | mutBorrow | shrBorrow | mutLoan | shrLoan | resBorrow | resLoan | adt
  | cons | bot | fnPtr | symbolic | ifThenElse => simp [BC.Value.substLifetimes] at h

private theorem inv_tuple {σ : BC.Lifetime → BC.Lifetime} {τ : BC.Value}
    {τsn : List BC.Value} (h : τ.substLifetimes σ = .tuple τsn) :
    ∃ τs, τ = .tuple τs ∧ τs.map (BC.Value.substLifetimes σ) = τsn := by
  cases τ with
  | tuple τs =>
      simp only [BC.Value.substLifetimes, BC.Value.tuple.injEq] at h
      exact ⟨τs, rfl, h⟩
  | lit | var | mutBorrow | shrBorrow | mutLoan | shrLoan | resBorrow | resLoan | box | adt
  | cons | bot | fnPtr | symbolic | ifThenElse => simp [BC.Value.substLifetimes] at h

private theorem inv_adt {σ : BC.Lifetime → BC.Lifetime} {τ : BC.Value} {T : String}
    {κsn : List (Option BC.LftVar)} {τsn : List BC.Value}
    (h : τ.substLifetimes σ = .adt T κsn τsn) :
    ∃ κs τs, τ = .adt T κs τs ∧ κs.map (fun α => α.map (BC.LftVar.rename σ)) = κsn ∧
      τs.map (BC.Value.substLifetimes σ) = τsn := by
  cases τ with
  | adt T' κs τs =>
      simp only [BC.Value.substLifetimes, BC.Value.adt.injEq] at h
      obtain ⟨rfl, h₁, h₂⟩ := h
      exact ⟨κs, τs, rfl, h₁, h₂⟩
  | lit | var | tuple | mutBorrow | shrBorrow | mutLoan | shrLoan | resBorrow | resLoan | box
  | cons | bot | fnPtr | symbolic | ifThenElse => simp [BC.Value.substLifetimes] at h

private theorem inv_cons {σ : BC.Lifetime → BC.Lifetime} {τ : BC.Value} {T : String} {n : Nat}
    {τsn υsn : List BC.Value} (h : τ.substLifetimes σ = .cons T n τsn υsn) :
    ∃ τs υs, τ = .cons T n τs υs ∧ τs.map (BC.Value.substLifetimes σ) = τsn ∧
      υs.map (BC.Value.substLifetimes σ) = υsn := by
  cases τ with
  | cons T' n' τs υs =>
      simp only [BC.Value.substLifetimes, BC.Value.cons.injEq] at h
      obtain ⟨rfl, rfl, h₁, h₂⟩ := h
      exact ⟨τs, υs, rfl, h₁, h₂⟩
  | lit | var | tuple | mutBorrow | shrBorrow | mutLoan | shrLoan | resBorrow | resLoan | box
  | adt | bot | fnPtr | symbolic | ifThenElse => simp [BC.Value.substLifetimes] at h

private theorem inv_fnPtr {σ : BC.Lifetime → BC.Lifetime} {τ : BC.Value} {n : Nat}
    {Cn : List BC.LftVarConstraint} {τsn : List BC.Value} {τon : BC.Value}
    (h : τ.substLifetimes σ = .fnPtr n Cn τsn τon) :
    ∃ C τs τo, τ = .fnPtr n C τs τo ∧ BC.LftVarConstraint.substLifetimes σ C = Cn ∧
      τs.map (BC.Value.substLifetimes σ) = τsn ∧ τo.substLifetimes σ = τon := by
  cases τ with
  | fnPtr n' C τs τo =>
      simp only [BC.Value.substLifetimes, BC.Value.fnPtr.injEq] at h
      obtain ⟨rfl, h₁, h₂, h₃⟩ := h
      exact ⟨C, τs, τo, rfl, h₁, h₂, h₃⟩
  | lit | var | tuple | mutBorrow | shrBorrow | mutLoan | shrLoan | resBorrow | resLoan | box
  | adt | cons | bot | symbolic | ifThenElse => simp [BC.Value.substLifetimes] at h

private theorem inv_ifThenElse {σ : BC.Lifetime → BC.Lifetime} {τ τ₀n τ₁n : BC.Value}
    {s : BC.SymbolId} (h : τ.substLifetimes σ = .ifThenElse s τ₀n τ₁n) :
    ∃ τ₀ τ₁, τ = .ifThenElse s τ₀ τ₁ ∧ τ₀.substLifetimes σ = τ₀n ∧
      τ₁.substLifetimes σ = τ₁n := by
  cases τ with
  | ifThenElse s' τ₀ τ₁ =>
      simp only [BC.Value.substLifetimes, BC.Value.ifThenElse.injEq] at h
      obtain ⟨rfl, h₁, h₂⟩ := h
      exact ⟨τ₀, τ₁, rfl, h₁, h₂⟩
  | lit | var | tuple | mutBorrow | shrBorrow | mutLoan | shrLoan | resBorrow | resLoan | box
  | adt | cons | bot | fnPtr | symbolic => simp [BC.Value.substLifetimes] at h

private theorem mem_lifetimes_subst {σ : BC.Lifetime → BC.Lifetime} {Γ : BC.LftCtx}
    {x : BC.Lifetime} (hx : x ∈ Γ.lifetimes) : σ x ∈ (Γ.substLifetimes σ).lifetimes := by
  simp only [BC.LftCtx.lifetimes, Finset.mem_union] at hx ⊢
  rcases hx with (hx | hx) | hx
  · exact Or.inl (Or.inl (Finset.mem_image_of_mem σ hx))
  · exact Or.inl (Or.inr (Finset.mem_image_of_mem σ hx))
  · right
    show σ x ∈ BC.LftConstraint.lifetimes
      (Γ.constraints.image (BC.LftConstraint.substLifetimes σ))
    rw [lftConstraint_lifetimes_image]
    exact Finset.mem_image_of_mem σ hx

private theorem mem_lifetimes_of_mem {K : Finset BC.LftConstraint} {c : BC.LftConstraint}
    (hc : c ∈ K) : c.shorter ∈ BC.LftConstraint.lifetimes K ∧
      c.longer ∈ BC.LftConstraint.lifetimes K := by
  simp only [BC.LftConstraint.lifetimes, Finset.mem_union, Finset.mem_image]
  exact ⟨Or.inl ⟨c, hc, rfl⟩, Or.inr ⟨c, hc, rfl⟩⟩

/-- The binder invariant of `PosOccurrence.pullback_subst`: every binder `b` of `B` which is
    still read (in `K`, in the lifetimes `A` of the type, or live in `Γ`) is renamed to a binder
    of `Bn`, and no other lifetime read by `K` or `A` is renamed like `b`. Proof-only. -/
def PullInv (σ : BC.Lifetime → BC.Lifetime) (Γ : LftCtx) (K : Finset BC.LftConstraint)
    (B : List BC.Lifetime) (A : Finset BC.Lifetime) (Bn : List BC.Lifetime) : Prop :=
  ∀ b ∈ B, b ∈ BC.LftConstraint.lifetimes K ∪ A ∪ Γ.live →
    σ b ∈ Bn ∧ ∀ x ∈ BC.LftConstraint.lifetimes K ∪ A, σ x = σ b → x = b

theorem PullInv.mono {σ : BC.Lifetime → BC.Lifetime} {Γ : LftCtx} {K : Finset BC.LftConstraint}
    {B : List BC.Lifetime} {A A' : Finset BC.Lifetime} {Bn : List BC.Lifetime}
    (h : PullInv σ Γ K B A Bn) (hA : ∀ x ∈ A', x ∈ A) : PullInv σ Γ K B A' Bn := by
  intro b hb hrel
  have hrel' : b ∈ BC.LftConstraint.lifetimes K ∪ A ∪ Γ.live := by
    simp only [Finset.mem_union] at hrel ⊢
    rcases hrel with (h₁ | h₁) | h₁
    · exact Or.inl (Or.inl h₁)
    · exact Or.inl (Or.inr (hA _ h₁))
    · exact Or.inr h₁
  obtain ⟨hbn, hinj⟩ := h b hb hrel'
  refine ⟨hbn, fun x hx hσ => hinj x ?_ hσ⟩
  simp only [Finset.mem_union] at hx ⊢
  rcases hx with h₁ | h₁
  · exact Or.inl h₁
  · exact Or.inr (hA _ h₁)

/-- **One opening step of `PosOccurrence.pullback_subst`**: for the binders `β⃗n` opened by the
    renamed derivation, binders `β⃗` are chosen fresh for the original one, and `σ` is
    extended to `σ'` sending `β⃗` to `β⃗n` (`LftSubstCompat.fnPtr_renaming_to`). -/
private theorem pull_open {Γ_b Γ_bn : LftCtx} {G Gn : Finset BC.Lifetime}
    {σ : BC.Lifetime → BC.Lifetime} {Γ Γn : LftCtx} [hc : LftSubstCompat σ Γ.toLftCtx]
    {K Kn : Finset BC.LftConstraint} {B Bn : List BC.Lifetime} {variance : BC.Variance}
    {n : Nat} {C : List BC.LftVarConstraint} {τs : List BC.Value} {τo : BC.Value}
    {βn : List BC.Lifetime}
    (hΓ : Γn.toLftCtx = BC.LftCtx.substLifetimesTight σ Γ.toLftCtx)
    (hK : Kn = K.image (BC.LftConstraint.substLifetimes σ))
    (hbl : ∀ x ∈ Γ_b.lifetimes, σ x ∈ Γ_bn.lifetimes) (hG : ∀ x ∈ G, σ x ∈ Gn)
    (hinv : PullInv σ Γ K B (BC.Value.fnPtr n C τs τo).allLifetimes Bn)
    (hfr : BC.Fresh n βn (Γn.lifetimes ∪ BC.LftConstraint.lifetimes Kn ∪ Γ_bn.lifetimes ∪ Gn ∪
        ((BC.Value.fnPtr n C τs τo).substLifetimes σ).allLifetimes)) :
    ∃ (βs : List BC.Lifetime) (σ' : BC.Lifetime → BC.Lifetime),
      BC.Fresh n βs (Γ.lifetimes ∪ BC.LftConstraint.lifetimes K ∪ Γ_b.lifetimes ∪ G ∪
        (BC.Value.fnPtr n C τs τo).allLifetimes) ∧
      βs.map σ' = βn ∧
      (∀ x ∈ (BC.Value.fnPtr n C τs τo).allLifetimes ∪ Γ_b.lifetimes ∪ G, σ' x = σ x) ∧
      ∃ _ : LftSubstCompat σ'
          (Γ.liftExtend βs (BC.LftVarConstraint.openFree (βs.map some) C)).toLftCtx,
        (Γn.liftExtend βn (BC.LftVarConstraint.openFree (βn.map some)
            (BC.LftVarConstraint.substLifetimes σ C))).toLftCtx =
          BC.LftCtx.substLifetimesTight σ'
            (Γ.liftExtend βs (BC.LftVarConstraint.openFree (βs.map some) C)).toLftCtx ∧
        Kn ∪ storedConstraints (BC.LftVarConstraint.openFree (βn.map some)
            (BC.LftVarConstraint.substLifetimes σ C)) =
          (K ∪ storedConstraints (BC.LftVarConstraint.openFree (βs.map some) C)).image
            (BC.LftConstraint.substLifetimes σ') ∧
        (∀ x ∈ Γ_b.lifetimes, σ' x ∈ Γ_bn.lifetimes) ∧ (∀ x ∈ G, σ' x ∈ Gn) ∧
        ∀ τ₁ : BC.Value, (∀ y ∈ τ₁.allLifetimes, y ∈ (BC.Value.fnPtr n C τs τo).allLifetimes) →
          PullInv σ' (Γ.liftExtend βs (BC.LftVarConstraint.openFree (βs.map some) C))
            (K ∪ storedConstraints (BC.LftVarConstraint.openFree (βs.map some) C))
            (if variance = .contravariant then B else B ++ βs)
            (τ₁.openBody (βs.map some)).allLifetimes
            (if variance = .contravariant then Bn else Bn ++ βn) := by
  let v := BC.Value.fnPtr n C τs τo
  let R := BC.LftConstraint.lifetimes K ∪ v.allLifetimes ∪ Γ_b.lifetimes ∪ G
  obtain ⟨βs, hβs⟩ := BC.Fresh.exists (Γ.lifetimes ∪ R ∪ B.toFinset) n
  have hCR : ∀ x ∈ BC.LftVarConstraint.lifetimes C, x ∈ R := fun x hx => by
    simp only [R, v, BC.Value.allLifetimes, Finset.mem_union]
    exact Or.inl (Or.inl (Or.inr (Or.inl (Or.inl hx))))
  have hfrR : BC.Fresh n βs (Γ.toLftCtx.lifetimes ∪ R) :=
    hβs.mono fun x hx => Finset.mem_union_left _ hx
  have hΓs : Γn.toLftCtx = Γ.toLftCtx.substLifetimes σ := hΓ.trans hc.tight_eq
  have hγs : BC.Fresh n βn ((Γ.toLftCtx.substLifetimes σ).lifetimes ∪ R.image σ) := by
    refine hfr.mono fun x hx => ?_
    simp only [Finset.mem_union] at hx ⊢
    rcases hx with hx | hx
    · rw [← hΓs] at hx
      exact Or.inl (Or.inl (Or.inl (Or.inl hx)))
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      simp only [R, Finset.mem_union] at hy
      rcases hy with ((hy | hy) | hy) | hy
      · left; left; left; right
        rw [hK, lftConstraint_lifetimes_image]
        exact Finset.mem_image_of_mem σ hy
      · right
        rw [BC.Value.allLifetimes_substLifetimes]
        exact Finset.mem_image_of_mem σ hy
      · exact Or.inl (Or.inl (Or.inr (hbl y hy)))
      · exact Or.inl (Or.inr (hG y hy))
  obtain ⟨σ', hmap, hR', hΓl, hout, -, hc', heq⟩ := hc.fnPtr_renaming_to βn hCR hfrR hγs
  have hβR : ∀ x ∈ βs, x ∉ R := fun x hx hxR =>
    hβs.not_mem hx (Finset.mem_union_left _ (Finset.mem_union_right _ hxR))
  have hβΓ : ∀ x ∈ βs, x ∉ Γ.toLftCtx.lifetimes := fun x hx hxΓ =>
    hβs.not_mem hx (Finset.mem_union_left _ (Finset.mem_union_left _ hxΓ))
  have hβB : ∀ x ∈ βs, x ∉ B := fun x hx hxB =>
    hβs.not_mem hx (Finset.mem_union_right _ (List.mem_toFinset.mpr hxB))
  have hRv : ∀ x ∈ BC.LftConstraint.lifetimes K ∪ v.allLifetimes, x ∈ R := fun x hx =>
    Finset.mem_union_left _ (Finset.mem_union_left _ hx)
  have hliveL : ∀ x ∈ Γ.live, x ∈ Γ.toLftCtx.lifetimes := fun x hx => by
    simp [BC.LftCtx.lifetimes, hx]
  have hinjβ : ∀ x ∈ βs, ∀ y ∈ βs, σ' x = σ' y → x = y := by
    have hnd : (βs.map σ').Nodup := hmap ▸ hγs.2.1
    exact fun x hx y hy he => List.inj_on_of_nodup_map hnd hx hy he
  have hinβn : ∀ x ∈ βs, σ' x ∈ βn := fun x hx => hmap ▸ List.mem_map_of_mem hx
  refine ⟨βs, σ', hβs.mono fun x hx => ?_, hmap, fun x hx => hR' x ?_, hc', ?_, ?_,
    fun x hx => (hR' x ?_).symm ▸ hbl x hx, fun x hx => (hR' x ?_).symm ▸ hG x hx, ?_⟩
  · simp only [R, v, Finset.mem_union] at hx ⊢
    rcases hx with ((((hx | hx) | hx) | hx) | hx)
    · exact Or.inl (Or.inl hx)
    · exact Or.inl (Or.inr (Or.inl (Or.inl (Or.inl hx))))
    · exact Or.inl (Or.inr (Or.inl (Or.inr hx)))
    · exact Or.inl (Or.inr (Or.inr hx))
    · exact Or.inl (Or.inr (Or.inl (Or.inl (Or.inr hx))))
  · simp only [R, v, Finset.mem_union] at hx ⊢
    rcases hx with (hx | hx) | hx
    · exact Or.inl (Or.inl (Or.inr hx))
    · exact Or.inl (Or.inr hx)
    · exact Or.inr hx
  · show Γn.toLftCtx.extend _ _ = _
    rw [hΓs]
    exact heq.symm
  · have hKc : K.image (BC.LftConstraint.substLifetimes σ') =
        K.image (BC.LftConstraint.substLifetimes σ) := by
      refine Finset.image_congr fun c hcK => ?_
      obtain ⟨h₁, h₂⟩ := mem_lifetimes_of_mem hcK
      simp only [BC.LftConstraint.substLifetimes,
        hR' _ (hRv _ (Finset.mem_union_left _ h₁)), hR' _ (hRv _ (Finset.mem_union_left _ h₂))]
    have hCc : BC.LftVarConstraint.substLifetimes σ' C = BC.LftVarConstraint.substLifetimes σ C := by
      simp only [BC.LftVarConstraint.substLifetimes]
      exact BC.LftVarConstraint.map_rename_congr C fun x hx => hR' x (hCR x hx)
    rw [Finset.image_union, storedConstraints_substLifetimes,
      BC.LftVarConstraint.substLifetimes_openFree, hmap, hKc, hCc, hK]
  · simp only [R, Finset.mem_union]
    exact Or.inl (Or.inr (by simpa using hx))
  · simp only [R, Finset.mem_union]
    exact Or.inr (by simpa using hx)
  · intro τ₁ hτ₁ b hb hrel
    have hsplit : ∀ x, x ∈ BC.LftConstraint.lifetimes
          (K ∪ storedConstraints (BC.LftVarConstraint.openFree (βs.map some) C)) ∪
          (τ₁.openBody (βs.map some)).allLifetimes →
        x ∈ βs ∨ x ∈ BC.LftConstraint.lifetimes K ∪ v.allLifetimes := by
      intro x hx
      rcases Finset.mem_union.mp hx with hx | hx
      · rcases mem_lifetimes_union hx with hx | hx
        · exact Or.inr (Finset.mem_union_left _ hx)
        · rcases mem_lifetimes_stored_open hx with hx | hx
          · have := hCR x hx
            simp only [R, v, BC.Value.allLifetimes, Finset.mem_union] at this ⊢
            exact Or.inr (Or.inr (Or.inl (Or.inl hx)))
          · exact Or.inl hx
      · rcases BC.Value.mem_allLifetimes_openBody hx with hx | hx
        · exact Or.inr (Finset.mem_union_right _ (hτ₁ x hx))
        · exact Or.inl hx
    have hrel' : b ∈ βs ∨ b ∈ BC.LftConstraint.lifetimes K ∪ v.allLifetimes ∪ Γ.live := by
      rcases Finset.mem_union.mp hrel with hx | hx
      · rcases hsplit b hx with hx | hx
        · exact Or.inl hx
        · exact Or.inr (Finset.mem_union_left _ hx)
      · rcases mem_extend_live hx with hx | hx
        · exact Or.inr (Finset.mem_union_right _ hx)
        · exact Or.inl hx
    by_cases hbβ : b ∈ βs
    · refine ⟨?_, fun x hx hσx => ?_⟩
      · by_cases hvar : variance = .contravariant
        · rw [if_pos hvar] at hb
          exact absurd hb (hβB b hbβ)
        · rw [if_neg hvar]
          exact List.mem_append_right _ (hinβn b hbβ)
      · rcases hsplit x hx with hxβ | hxR
        · exact hinjβ x hxβ b hbβ hσx
        · exact absurd (hσx ▸ hinβn b hbβ) (hout x fun h => hβR x h (hRv x hxR))
    · have hbB : b ∈ B := by
        by_cases hvar : variance = .contravariant
        · rwa [if_pos hvar] at hb
        · rw [if_neg hvar] at hb
          rcases List.mem_append.mp hb with h | h
          · exact h
          · exact absurd h hbβ
      have hrelb : b ∈ BC.LftConstraint.lifetimes K ∪ v.allLifetimes ∪ Γ.live :=
        hrel'.resolve_left hbβ
      obtain ⟨hbn, hinj⟩ := hinv b hbB hrelb
      have hσ'b : σ' b = σ b := by
        rcases Finset.mem_union.mp hrelb with h | h
        · exact hR' b (hRv b h)
        · exact hΓl b h
      have hσbn : σ b ∉ βn := by
        intro hm
        apply hγs.not_mem hm
        rcases Finset.mem_union.mp hrelb with h | h
        · exact Finset.mem_union_right _ (Finset.mem_image_of_mem σ (hRv b h))
        · exact Finset.mem_union_left _ (mem_lifetimes_subst (hliveL b h))
      refine ⟨?_, fun x hx hσx => ?_⟩
      · rw [hσ'b]
        by_cases hvar : variance = .contravariant
        · rw [if_pos hvar]
          exact hbn
        · rw [if_neg hvar]
          exact List.mem_append_left _ hbn
      · rcases hsplit x hx with hxβ | hxR
        · exact absurd (hσ'b ▸ hσx ▸ hinβn x hxβ) hσbn
        · exact hinj x hxR (by rw [← hR' x (hRv x hxR), ← hσ'b]; exact hσx)

/-- **`pos_occurrence` pulled back along a compatible renaming** (spec § 6 PS-8): an output
    occurrence of `σ(τ)`, read in `σ(Γ)`, is the image of an output occurrence of `τ` read in
    `Γ`, along an extension `σ'` of `σ` to the binders opened on the way (re-chosen fresh, and
    sent injectively to the binders of the renamed derivation). -/
theorem PosOccurrence.pullback_subst {Γ_bn : LftCtx} {Gn : Finset BC.Lifetime} {D : BC.DeclCtx}
    {Γn : LftCtx} {Kn : Finset BC.LftConstraint} {Bn : List BC.Lifetime}
    {variance : BC.Variance} {τn : BC.Value} {Γn' : LftCtx} {Kn' : Finset BC.LftConstraint}
    {Bn' : List BC.Lifetime} {on : BC.Lifetime}
    (h : PosOccurrence Γ_bn Gn D Γn Kn Bn variance τn Γn' Kn' Bn' on) :
    ∀ (Γ_b : LftCtx) (G : Finset BC.Lifetime) (σ : BC.Lifetime → BC.Lifetime) (Γ : LftCtx)
      (K : Finset BC.LftConstraint) (B : List BC.Lifetime) (τ : BC.Value)
      [LftSubstCompat σ Γ.toLftCtx],
      Γn.toLftCtx = BC.LftCtx.substLifetimesTight σ Γ.toLftCtx →
      Kn = K.image (BC.LftConstraint.substLifetimes σ) →
      τn = τ.substLifetimes σ →
      (∀ x ∈ Γ_b.lifetimes, σ x ∈ Γ_bn.lifetimes) → (∀ x ∈ G, σ x ∈ Gn) →
      PullInv σ Γ K B τ.allLifetimes Bn →
      ∃ (σ' : BC.Lifetime → BC.Lifetime) (Γ' : LftCtx) (K' : Finset BC.LftConstraint)
        (B' : List BC.Lifetime) (o : BC.Lifetime),
        PosOccurrence Γ_b G D Γ K B variance τ Γ' K' B' o ∧
        (∀ x ∈ Γ_b.lifetimes ∪ G, σ' x = σ x) ∧
        (∃ _ : LftSubstCompat σ' Γ'.toLftCtx,
          Γn'.toLftCtx = BC.LftCtx.substLifetimesTight σ' Γ'.toLftCtx) ∧
        Kn' = K'.image (BC.LftConstraint.substLifetimes σ') ∧ on = σ' o ∧
        PullInv σ' Γ' K' B' ∅ Bn' := by
  induction h with
  | shrBorrowLft he hΓ' hK' hB hv =>
      intro Γ_b G σ Γ K B τ hc hΓ hK hτ _ _ hinv
      subst hτ hΓ' hK' hB
      obtain ⟨κ, τ₁, rfl, hκ, -⟩ := inv_shrBorrow he
      obtain ⟨α₀, rfl, rfl⟩ := inv_ofOpt hκ
      exact ⟨σ, Γ, K, B, α₀, .shrBorrowLft rfl rfl rfl rfl hv, fun _ _ => rfl, ⟨hc, hΓ⟩, hK,
        rfl, hinv.mono fun x hx => absurd hx (Finset.notMem_empty x)⟩
  | shrBorrow he _ ih =>
      intro Γ_b G σ Γ K B τ _ hΓ hK hτ hbl hG hinv
      subst hτ
      obtain ⟨κ, τ₁, rfl, -, rfl⟩ := inv_shrBorrow he
      obtain ⟨σ', Γ', K', B', o, hocc, hag, hc', hK', ho, hinv'⟩ :=
        ih Γ_b G σ Γ K B τ₁ hΓ hK rfl hbl hG
          (hinv.mono fun y hy => by simp [BC.Value.allLifetimes, hy])
      exact ⟨σ', Γ', K', B', o, .shrBorrow rfl hocc, hag, hc', hK', ho, hinv'⟩
  | mutBorrowLft he hΓ' hK' hB hv =>
      intro Γ_b G σ Γ K B τ hc hΓ hK hτ _ _ hinv
      subst hτ hΓ' hK' hB
      obtain ⟨κ, τp, τc, rfl, hκ, -, -⟩ := inv_mutBorrow he
      obtain ⟨α₀, rfl, rfl⟩ := inv_ofOpt hκ
      exact ⟨σ, Γ, K, B, α₀, .mutBorrowLft rfl rfl rfl rfl hv, fun _ _ => rfl, ⟨hc, hΓ⟩, hK,
        rfl, hinv.mono fun x hx => absurd hx (Finset.notMem_empty x)⟩
  | mutBorrowPromise he _ ih =>
      intro Γ_b G σ Γ K B τ _ hΓ hK hτ hbl hG hinv
      subst hτ
      obtain ⟨κ, τp, τc, rfl, -, rfl, rfl⟩ := inv_mutBorrow he
      obtain ⟨σ', Γ', K', B', o, hocc, hag, hc', hK', ho, hinv'⟩ :=
        ih Γ_b G σ Γ K B τp hΓ hK rfl hbl hG
          (hinv.mono fun y hy => by simp [BC.Value.allLifetimes, hy])
      exact ⟨σ', Γ', K', B', o, .mutBorrowPromise rfl hocc, hag, hc', hK', ho, hinv'⟩
  | mutBorrowCurrent he _ ih =>
      intro Γ_b G σ Γ K B τ _ hΓ hK hτ hbl hG hinv
      subst hτ
      obtain ⟨κ, τp, τc, rfl, -, rfl, rfl⟩ := inv_mutBorrow he
      obtain ⟨σ', Γ', K', B', o, hocc, hag, hc', hK', ho, hinv'⟩ :=
        ih Γ_b G σ Γ K B τc hΓ hK rfl hbl hG
          (hinv.mono fun y hy => by simp [BC.Value.allLifetimes, hy])
      exact ⟨σ', Γ', K', B', o, .mutBorrowCurrent rfl hocc, hag, hc', hK', ho, hinv'⟩
  | box he _ ih =>
      intro Γ_b G σ Γ K B τ _ hΓ hK hτ hbl hG hinv
      subst hτ
      obtain ⟨τ₁, rfl, rfl⟩ := inv_box he
      obtain ⟨σ', Γ', K', B', o, hocc, hag, hc', hK', ho, hinv'⟩ :=
        ih Γ_b G σ Γ K B τ₁ hΓ hK rfl hbl hG
          (hinv.mono fun y hy => by simp [BC.Value.allLifetimes, hy])
      exact ⟨σ', Γ', K', B', o, .box rfl hocc, hag, hc', hK', ho, hinv'⟩
  | tuple he i hi _ ih =>
      intro Γ_b G σ Γ K B τ _ hΓ hK hτ hbl hG hinv
      subst hτ
      obtain ⟨τs, rfl, rfl⟩ := inv_tuple he
      have hi' : i < τs.length := by simpa only [List.length_map] using hi
      obtain ⟨σ', Γ', K', B', o, hocc, hag, hc', hK', ho, hinv'⟩ :=
        ih Γ_b G σ Γ K B τs[i] hΓ hK (by simp only [List.getElem_map]) hbl hG
          (hinv.mono fun y hy => by
            simp only [BC.Value.allLifetimes]
            exact BC.Values.mem_foldl_allLifetimes (List.getElem_mem hi') hy)
      exact ⟨σ', Γ', K', B', o, .tuple rfl i hi' hocc, hag, hc', hK', ho, hinv'⟩
  | adtLft he hΓ' hK' hB i hi hd hκ hv =>
      intro Γ_b G σ Γ K B τ hc hΓ hK hτ _ _ hinv
      subst hτ hΓ' hK' hB
      obtain ⟨κs, τs, rfl, rfl, -⟩ := inv_adt he
      have hi' : i < κs.length := by simpa only [List.length_map] using hi
      rw [List.getElem_map] at hκ
      obtain ⟨α₀, hκ₀, rfl⟩ := inv_ofOpt hκ
      exact ⟨σ, Γ, K, B, α₀, .adtLft rfl rfl rfl rfl i hi' hd hκ₀ hv, fun _ _ => rfl,
        ⟨hc, hΓ⟩, hK, rfl, hinv.mono fun x hx => absurd hx (Finset.notMem_empty x)⟩
  | adtArg he j hj hd _ ih =>
      intro Γ_b G σ Γ K B τ _ hΓ hK hτ hbl hG hinv
      subst hτ
      obtain ⟨κs, τs, rfl, -, rfl⟩ := inv_adt he
      have hj' : j < τs.length := by simpa only [List.length_map] using hj
      obtain ⟨σ', Γ', K', B', o, hocc, hag, hc', hK', ho, hinv'⟩ :=
        ih Γ_b G σ Γ K B τs[j] hΓ hK (by simp only [List.getElem_map]) hbl hG
          (hinv.mono fun y hy => by
            simp only [BC.Value.allLifetimes]
            exact Finset.mem_union_right _
              (BC.Values.mem_foldl_allLifetimes (List.getElem_mem hj') hy))
      exact ⟨σ', Γ', K', B', o, .adtArg rfl j hj' hd hocc, hag, hc', hK', ho, hinv'⟩
  | cons he k hk _ ih =>
      intro Γ_b G σ Γ K B τ _ hΓ hK hτ hbl hG hinv
      subst hτ
      obtain ⟨τs, υs, rfl, -, rfl⟩ := inv_cons he
      have hk' : k < υs.length := by simpa only [List.length_map] using hk
      obtain ⟨σ', Γ', K', B', o, hocc, hag, hc', hK', ho, hinv'⟩ :=
        ih Γ_b G σ Γ K B υs[k] hΓ hK (by simp only [List.getElem_map]) hbl hG
          (hinv.mono fun y hy => by
            simp only [BC.Value.allLifetimes]
            exact Finset.mem_union_right _
              (BC.Values.mem_foldl_allLifetimes (List.getElem_mem hk') hy))
      exact ⟨σ', Γ', K', B', o, .cons rfl k hk' hocc, hag, hc', hK', ho, hinv'⟩
  | @fnPtrParam _ _ _ _ _ _ var _ _ n _ _ βn _ _ he k hk hfr hB₁ _ ih =>
      intro Γ_b G σ Γ K B τ _ hΓ hK hτ hbl hG hinv
      subst hτ hB₁
      obtain ⟨C, τs, τo, rfl, rfl, rfl, rfl⟩ := inv_fnPtr he
      have hk' : k < τs.length := by simpa only [List.length_map] using hk
      obtain ⟨βs, σ', hβs, hmap, hag, hc', hΓ₁, hK₁, hbl', hG', hinv₁⟩ :=
        pull_open (variance := var) hΓ hK hbl hG hinv hfr
      have hsub : ∀ y ∈ τs[k].allLifetimes, y ∈ (BC.Value.fnPtr n C τs τo).allLifetimes :=
        fun y hy => by
          simp only [BC.Value.allLifetimes]
          exact Finset.mem_union_left _ (Finset.mem_union_right _
            (BC.Values.mem_foldl_allLifetimes (List.getElem_mem hk') hy))
      have hτ₁ : ((τs.map (BC.Value.substLifetimes σ))[k]).openBody (βn.map some) =
          (τs[k].openBody (βs.map some)).substLifetimes σ' := by
        rw [BC.Value.substLifetimes_openBody, hmap, List.getElem_map,
          BC.Value.substLifetimes_congr _ fun x hx =>
            hag x (Finset.mem_union_left _ (Finset.mem_union_left _ (hsub x hx)))]
      obtain ⟨σ'', Γ', K', B', o, hocc, hag', hc'', hK', ho, hinv'⟩ :=
        ih Γ_b G σ' _ _ _ _ hΓ₁ hK₁ hτ₁ hbl' hG' (hinv₁ _ hsub)
      refine ⟨σ'', Γ', K', B', o, .fnPtrParam rfl k hk' hβs rfl hocc,
        fun x hx => (hag' x hx).trans (hag x ?_), hc'', hK', ho, hinv'⟩
      rcases Finset.mem_union.mp hx with hx | hx
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ hx)
      · exact Finset.mem_union_right _ hx
  | @fnPtrOut _ _ _ _ _ _ var _ _ n _ _ βn _ _ he hfr hB₁ _ ih =>
      intro Γ_b G σ Γ K B τ _ hΓ hK hτ hbl hG hinv
      subst hτ hB₁
      obtain ⟨C, τs, τo, rfl, rfl, rfl, rfl⟩ := inv_fnPtr he
      obtain ⟨βs, σ', hβs, hmap, hag, hc', hΓ₁, hK₁, hbl', hG', hinv₁⟩ :=
        pull_open (variance := var) hΓ hK hbl hG hinv hfr
      have hsub : ∀ y ∈ τo.allLifetimes, y ∈ (BC.Value.fnPtr n C τs τo).allLifetimes :=
        fun y hy => by
          simp only [BC.Value.allLifetimes]
          exact Finset.mem_union_right _ hy
      have hτ₁ : (τo.substLifetimes σ).openBody (βn.map some) =
          (τo.openBody (βs.map some)).substLifetimes σ' := by
        rw [BC.Value.substLifetimes_openBody, hmap,
          BC.Value.substLifetimes_congr _ fun x hx =>
            hag x (Finset.mem_union_left _ (Finset.mem_union_left _ (hsub x hx)))]
      obtain ⟨σ'', Γ', K', B', o, hocc, hag', hc'', hK', ho, hinv'⟩ :=
        ih Γ_b G σ' _ _ _ _ hΓ₁ hK₁ hτ₁ hbl' hG' (hinv₁ _ hsub)
      refine ⟨σ'', Γ', K', B', o, .fnPtrOut rfl hβs rfl hocc,
        fun x hx => (hag' x hx).trans (hag x ?_), hc'', hK', ho, hinv'⟩
      rcases Finset.mem_union.mp hx with hx | hx
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ hx)
      · exact Finset.mem_union_right _ hx
  | ifThenElse he hsel _ ih =>
      intro Γ_b G σ Γ K B τ _ hΓ hK hτ hbl hG hinv
      subst hτ
      obtain ⟨τ₀, τ₁, rfl, rfl, rfl⟩ := inv_ifThenElse he
      rcases hsel with rfl | rfl
      · obtain ⟨σ', Γ', K', B', o, hocc, hag, hc', hK', ho, hinv'⟩ :=
          ih Γ_b G σ Γ K B τ₀ hΓ hK rfl hbl hG
            (hinv.mono fun y hy => by simp [BC.Value.allLifetimes, hy])
        exact ⟨σ', Γ', K', B', o, .ifThenElse rfl (Or.inl rfl) hocc, hag, hc', hK', ho, hinv'⟩
      · obtain ⟨σ', Γ', K', B', o, hocc, hag, hc', hK', ho, hinv'⟩ :=
          ih Γ_b G σ Γ K B τ₁ hΓ hK rfl hbl hG
            (hinv.mono fun y hy => by simp [BC.Value.allLifetimes, hy])
        exact ⟨σ', Γ', K', B', o, .ifThenElse rfl (Or.inr rfl) hocc, hag, hc', hK', ho, hinv'⟩

/-- **`safe` pushed forward along a compatible renaming** `σ'` of the reading context, agreeing
    on the protection context with a renaming `σ` compatible with it (spec § 6 PS-8). -/
theorem Safe.pushSubst {Γ_b : LftCtx} {G : Finset BC.Lifetime} {Γ : LftCtx}
    {K : Finset BC.LftConstraint} {B : List BC.Lifetime} {o : BC.Lifetime}
    (h : Safe Γ_b G Γ K B o) (σ σ' : BC.Lifetime → BC.Lifetime) {Γ_bn Γn : LftCtx}
    {Bn : List BC.Lifetime} [hb : LftSubstCompat σ Γ_b.toLftCtx]
    [hc : LftSubstCompat σ' Γ.toLftCtx]
    (hbn : Γ_bn.toLftCtx = BC.LftCtx.substLifetimesTight σ Γ_b.toLftCtx)
    (hanc : ∀ g r, r ∈ Γ_b.frozen → (g, r) ∈ Γ_b.anchors → (σ g, σ r) ∈ Γ_bn.anchors)
    (hΓn : Γn.toLftCtx = BC.LftCtx.substLifetimesTight σ' Γ.toLftCtx)
    (hag : ∀ x ∈ Γ_b.lifetimes, σ' x = σ x) (hinv : PullInv σ' Γ K B ∅ Bn) :
    o ∈ BC.LftConstraint.lifetimes K ∪ Γ.live →
    Safe Γ_bn (G.image σ) Γn (K.image (BC.LftConstraint.substLifetimes σ')) Bn (σ' o) := by
  have hfrz : ∀ r ∈ Γ_b.frozen, σ r ∈ Γ_bn.frozen := fun r hr => by
    show σ r ∈ Γ_bn.toLftCtx.frozen
    rw [hbn]
    exact Finset.mem_inter.mpr ⟨Finset.mem_image_of_mem σ hr,
      BC.LftLive.substLifetimesTight hb (Γ_b.frozenLive hr)⟩
  have hkill : ∀ r, BC.LftLive (Γ_b.toLftCtx.killSet G) r →
      BC.LftLive (Γ_bn.toLftCtx.killSet (G.image σ)) (σ r) := fun r hr => by
    rw [hbn, hb.tight_eq, ← hb.killSet_subst G, ← (hb.killSet G).tight_eq]
    exact BC.LftLive.substLifetimesTight (hb.killSet G) hr
  have hagr : ∀ r ∈ Γ_b.frozen, σ' r = σ r := fun r hr => hag r (by
    simp [BC.LftCtx.lifetimes, hr])
  have hancG : ∀ r ∈ Γ_b.frozen, (∀ g ∈ G, (g, r) ∈ Γ_b.anchors) →
      ∀ g ∈ G.image σ, (g, σ r) ∈ Γ_bn.anchors := fun r hr ha g hg => by
    obtain ⟨g₀, hg₀, rfl⟩ := Finset.mem_image.mp hg
    exact hanc g₀ r hr (ha g₀ hg₀)
  induction h with
  | @anchor _ r hr ha hkr hpath =>
      intro _
      exact .anchor (r := σ r) (hfrz r hr) (hancG r hr ha) (hkill r hkr)
        (hagr r hr ▸ hpath.substLifetimes σ')
  | @dead _ r d hr ha hkr hpath hdead =>
      intro _
      refine .dead (r := σ r) (d := σ' d) (hfrz r hr) (hancG r hr ha) (hkill r hkr)
        (hagr r hr ▸ hpath.substLifetimes σ') ?_
      rw [hΓn]
      exact BC.LftDead.substLifetimesTight σ' hdead
  | bound hB _ ih =>
      intro hrel
      obtain ⟨hbn, hinj⟩ := hinv _ hB (by simpa using hrel)
      refine .bound hbn fun γn hγn => ?_
      obtain ⟨⟨a, c⟩, hac, hceq⟩ := Finset.mem_image.mp hγn
      simp only [BC.LftConstraint.substLifetimes, BC.LftConstraint.mk.injEq] at hceq
      obtain ⟨h₁, rfl⟩ := hceq
      have hK := mem_lifetimes_of_mem hac
      rw [hinj a (by simpa using hK.1) h₁] at hac
      exact ih c hac (Finset.mem_union_left _ hK.2)

/-- **`protected` is stable under a compatible renaming** of the lifetimes, which may merge
    lifetimes (RC-5, spec § 6 PS-8): the renaming of `-FnPtr-Neg-Kill`'s protection premise. -/
theorem Protected.substLifetimesTight {D : BC.DeclCtx} (σ : BC.Lifetime → BC.Lifetime)
    {Γ_b Γ_bn Γ Γn : LftCtx} {G : Finset BC.Lifetime} {τ : BC.Value}
    [hb : LftSubstCompat σ Γ_b.toLftCtx] [hc : LftSubstCompat σ Γ.toLftCtx]
    (hbn : Γ_bn.toLftCtx = BC.LftCtx.substLifetimesTight σ Γ_b.toLftCtx)
    (hanc : ∀ g r, r ∈ Γ_b.frozen → (g, r) ∈ Γ_b.anchors → (σ g, σ r) ∈ Γ_bn.anchors)
    (hΓn : Γn.toLftCtx = BC.LftCtx.substLifetimesTight σ Γ.toLftCtx)
    (h : Protected Γ_b G D Γ τ) :
    Protected Γ_bn (G.image σ) D Γn (τ.substLifetimes σ) := by
  intro Γ'' K'' B'' o'' ⟨hocc, hlive⟩
  have hK : Γn.constraints = Γ.constraints.image (BC.LftConstraint.substLifetimes σ) := by
    show Γn.toLftCtx.constraints = _
    rw [hΓn]
    rfl
  have hbl : ∀ x ∈ Γ_b.lifetimes, σ x ∈ Γ_bn.lifetimes := fun x hx => by
    show σ x ∈ Γ_bn.toLftCtx.lifetimes
    rw [hbn, hb.tight_eq]
    exact mem_lifetimes_subst hx
  obtain ⟨σ', Γ', K', B', o, hocc', hag, ⟨hc', hΓ''⟩, hK', rfl, hinv⟩ :=
    hocc.pullback_subst Γ_b G σ Γ Γ.constraints [] τ hΓn hK rfl hbl
      (fun x hx => Finset.mem_image_of_mem σ hx) (fun _ hb => absurd hb List.not_mem_nil)
  have hlive' : BC.LftLive Γ'.toLftCtx o := by
    rw [hΓ''] at hlive
    exact BC.LftLive.substLifetimesTight_inv hlive
  have hs := h Γ' K' B' o ⟨hocc', hlive'⟩
  rw [hK']
  exact hs.pushSubst σ σ' hbn hanc hΓ'' (fun x hx => hag x (Finset.mem_union_left _ hx)) hinv
    (Finset.mem_union_right _ hlive')

end BorrowCheck.LLBCA

end
