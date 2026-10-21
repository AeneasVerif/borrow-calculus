/-
  BorrowCheck.LLBCA.Proofs.Ghost.MixedRename — renaming the lifetimes of a mixed derivation
  `⊢_G` along a permutation.

  The mixed analogue of BC's `subtypeBlock_substLifetimes` (`BC/Proofs/SubtypingRename.lean`):
  the lifetime skeleton is renamed in `σ(Γ)`, the ghost set to `σ(G)`, and a
  function-pointer leaf, a BC derivation in `kill(Γ, G)`, is renamed by BC's transport, since
  `σ(kill(Γ, G)) = kill(σ(Γ), σ(G))` (`LftCtx.killSet_substLifetimes`). Forgettability
  premises are BC's, renamed by BC's transport. The target context is any LLBCα context whose
  underlying BC context is `σ(Γ)` (the judgement reads its ghosts only through `G`).
-/
module

public import BorrowCheck.LLBCA.Proofs.Ghost.MixedMeta
public import BorrowCheck.LLBCA.Proofs.Ghost.ProtectedRename
public import BorrowCheck.Tactics.PolarityCirc
public import BorrowCheck.BC.Proofs.SubtypingRename

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftDead LftGe LftLe LftComp LftRenaming)

/-- The leaf context of a renamed derivation. -/
theorem killSet_substLifetimes_of_eq (σ : BC.Lifetime → BC.Lifetime) [LftRenaming σ]
    {Γ Γ' : LftCtx} (hΓ' : Γ'.toLftCtx = BC.LftCtx.substLifetimes σ Γ.toLftCtx)
    (G : Finset BC.Lifetime) :
    BC.LftCtx.substLifetimes σ (Γ.toLftCtx.killSet G) = Γ'.toLftCtx.killSet (G.image σ) := by
  rw [hΓ']
  exact BC.LftCtx.killSet_substLifetimes (ρ := LftRenaming.perm σ) Γ.toLftCtx G

/-- The renaming of a polarity along `σ`: `∘` is kept, and the protection context `Γ_b` of
    `+Γ_b`, `±Γ_b` and `−Γ_b` becomes any LLBCα context whose BC context is `σ(Γ_b)`.
    Proof-only. -/
def Polarity.RenameRel (σ : BC.Lifetime → BC.Lifetime) : Polarity → Polarity → Prop
  | .circ, ε' => ε' = .circ
  | .pos Γ_b, ε' => ∃ Γ_b' : LftCtx, ε' = .pos Γ_b' ∧
      Γ_b'.toLftCtx = BC.LftCtx.substLifetimes σ Γ_b.toLftCtx ∧
      ∀ g r, r ∈ Γ_b.frozen → (g, r) ∈ Γ_b.anchors → (σ g, σ r) ∈ Γ_b'.anchors
  | .pm Γ_b, ε' => ∃ Γ_b' : LftCtx, ε' = .pm Γ_b' ∧
      Γ_b'.toLftCtx = BC.LftCtx.substLifetimes σ Γ_b.toLftCtx ∧
      ∀ g r, r ∈ Γ_b.frozen → (g, r) ∈ Γ_b.anchors → (σ g, σ r) ∈ Γ_b'.anchors
  | .neg Γ_b, ε' => ∃ Γ_b' : LftCtx, ε' = .neg Γ_b' ∧
      Γ_b'.toLftCtx = BC.LftCtx.substLifetimes σ Γ_b.toLftCtx ∧
      ∀ g r, r ∈ Γ_b.frozen → (g, r) ∈ Γ_b.anchors → (σ g, σ r) ∈ Γ_b'.anchors

theorem Polarity.RenameRel.refl_circ (σ : BC.Lifetime → BC.Lifetime) :
    Polarity.RenameRel σ .circ .circ := rfl

theorem Polarity.RenameRel.neg (σ : BC.Lifetime → BC.Lifetime) {Γ_b Γ_b' : LftCtx}
    (h : Γ_b'.toLftCtx = BC.LftCtx.substLifetimes σ Γ_b.toLftCtx)
    (ha : ∀ g r, r ∈ Γ_b.frozen → (g, r) ∈ Γ_b.anchors → (σ g, σ r) ∈ Γ_b'.anchors) :
    Polarity.RenameRel σ (.neg Γ_b) (.neg Γ_b') := ⟨Γ_b', rfl, h, ha⟩

/-- An output lifetime is renamed with its type. -/
theorem PosLifetime.substLifetimes {D : BC.DeclCtx} (σ : BC.Lifetime → BC.Lifetime)
    {variance : BC.Variance} {τ : BC.Value} {α : BC.Lifetime}
    (h : PosLifetime D variance τ α) :
    PosLifetime D variance (τ.substLifetimes σ) (σ α) := by
  induction h with
  | shrBorrowLft he hv =>
      subst he
      simp only [BC.Value.substLifetimes, BC.LftVar.map_rename_ofOpt, Option.map_some]
      exact .shrBorrowLft rfl hv
  | shrBorrow he _ ih =>
      subst he
      simp only [BC.Value.substLifetimes]
      exact .shrBorrow rfl ih
  | mutBorrowLft he hv =>
      subst he
      simp only [BC.Value.substLifetimes, BC.LftVar.map_rename_ofOpt, Option.map_some]
      exact .mutBorrowLft rfl hv
  | mutBorrowPromise he _ ih =>
      subst he
      simp only [BC.Value.substLifetimes]
      exact .mutBorrowPromise rfl ih
  | mutBorrowCurrent he _ ih =>
      subst he
      simp only [BC.Value.substLifetimes]
      exact .mutBorrowCurrent rfl ih
  | box he _ ih =>
      subst he
      simp only [BC.Value.substLifetimes]
      exact .box rfl ih
  | tuple he i hi _ ih =>
      subst he
      simp only [BC.Value.substLifetimes]
      exact .tuple rfl i (by simpa only [List.length_map] using hi)
        (by simpa only [List.getElem_map] using ih)
  | adtLft he i hi hd hκ hv =>
      subst he
      simp only [BC.Value.substLifetimes]
      refine .adtLft rfl i (by simpa only [List.length_map] using hi) hd ?_ hv
      simp only [List.getElem_map, hκ, BC.LftVar.map_rename_ofOpt, Option.map_some]
  | adtArg he j hj hd _ ih =>
      subst he
      simp only [BC.Value.substLifetimes]
      exact .adtArg rfl j (by simpa only [List.length_map] using hj) hd
        (by simpa only [List.getElem_map] using ih)
  | cons he k hk _ ih =>
      subst he
      simp only [BC.Value.substLifetimes]
      exact .cons rfl k (by simpa only [List.length_map] using hk)
        (by simpa only [List.getElem_map] using ih)
  | fnPtrParam he k hk _ ih =>
      subst he
      rw [BC.Value.substLifetimes_fnPtr]
      exact .fnPtrParam rfl k (by simpa only [List.length_map] using hk)
        (by simpa only [List.getElem_map] using ih)
  | fnPtrOut he _ ih =>
      subst he
      rw [BC.Value.substLifetimes_fnPtr]
      exact .fnPtrOut rfl ih
  | ifThenElse he hτ _ ih =>
      subst he
      simp only [BC.Value.substLifetimes]
      rcases hτ with rfl | rfl
      · exact .ifThenElse rfl (.inl rfl) ih
      · exact .ifThenElse rfl (.inr rfl) ih

/-- The output lifetimes of a type renamed along a permutation come from the original type. -/
theorem PosLifetime.of_substLifetimesR {D : BC.DeclCtx} (σ : BC.Lifetime → BC.Lifetime)
    [LftRenaming σ] {variance : BC.Variance} {τ : BC.Value} {α : BC.Lifetime}
    (h : PosLifetime D variance (τ.substLifetimes σ) α) :
    PosLifetime D variance τ ((LftRenaming.perm σ).symm α) := by
  have h' := PosLifetime.substLifetimes (LftRenaming.perm σ).symm h
  have hid : (τ.substLifetimes σ).substLifetimes (LftRenaming.perm σ).symm = τ := by
    rw [BC.Value.substLifetimes_comp]
    have hc : ((LftRenaming.perm σ).symm ∘ σ) = id := by
      funext x
      exact (LftRenaming.perm σ).symm_apply_apply x
    rw [hc, BC.Value.substLifetimes_id]
  rwa [hid] at h'

/-- Freshness of renamed binders, with the ghost set. -/
theorem Fresh.substLifetimesRG (σ : BC.Lifetime → BC.Lifetime) [LftRenaming σ] {n : Nat}
    {βs : List BC.Lifetime} {Γ : BC.LftCtx} {G : Finset BC.Lifetime} {a b : BC.Value}
    (h : BC.Fresh n βs (Γ.lifetimes ∪ G ∪ a.allLifetimes ∪ b.allLifetimes)) :
    BC.Fresh n (βs.map σ) ((BC.LftCtx.substLifetimes σ Γ).lifetimes ∪ G.image σ ∪
      (a.substLifetimes σ).allLifetimes ∪ (b.substLifetimes σ).allLifetimes) := by
  have := BC.Fresh.substLifetimes (LftRenaming.perm σ) h
  rw [Finset.image_union, Finset.image_union, Finset.image_union] at this
  rw [BC.Value.allLifetimes_substLifetimes, BC.Value.allLifetimes_substLifetimes,
    show BC.LftCtx.substLifetimes σ Γ = BC.LftCtx.substLifetimes (LftRenaming.perm σ) Γ from rfl,
    BC.LftCtx.lifetimes_substLifetimes]
  exact this

/-- Freshness of renamed binders, with the protection context and the ghost set (RC-5). -/
theorem Fresh.substLifetimesRGB (σ : BC.Lifetime → BC.Lifetime) [LftRenaming σ] {n : Nat}
    {βs : List BC.Lifetime} {Γ Γ_b : BC.LftCtx} {G : Finset BC.Lifetime} {a b : BC.Value}
    (h : BC.Fresh n βs (Γ.lifetimes ∪ Γ_b.lifetimes ∪ G ∪ a.allLifetimes ∪ b.allLifetimes)) :
    BC.Fresh n (βs.map σ) ((BC.LftCtx.substLifetimes σ Γ).lifetimes ∪
      (BC.LftCtx.substLifetimes σ Γ_b).lifetimes ∪ G.image σ ∪
      (a.substLifetimes σ).allLifetimes ∪ (b.substLifetimes σ).allLifetimes) := by
  have := BC.Fresh.substLifetimes (LftRenaming.perm σ) h
  rw [Finset.image_union, Finset.image_union, Finset.image_union, Finset.image_union] at this
  rw [BC.Value.allLifetimes_substLifetimes, BC.Value.allLifetimes_substLifetimes,
    show BC.LftCtx.substLifetimes σ Γ = BC.LftCtx.substLifetimes (LftRenaming.perm σ) Γ from rfl,
    show BC.LftCtx.substLifetimes σ Γ_b =
      BC.LftCtx.substLifetimes (LftRenaming.perm σ) Γ_b from rfl,
    BC.LftCtx.lifetimes_substLifetimes, BC.LftCtx.lifetimes_substLifetimes]
  exact this

/-- `protected` (RC-5) is equivariant under a renaming of the lifetimes
    (`Protected.rename`). -/
theorem Protected.substLifetimes {D : BC.DeclCtx} (σ : BC.Lifetime → BC.Lifetime)
    [LftRenaming σ] {Γ_b Γ_b' Γ Γn : LftCtx} {G : Finset BC.Lifetime} {τ' : BC.Value}
    (hb : Γ_b'.toLftCtx = BC.LftCtx.substLifetimes σ Γ_b.toLftCtx)
    (ha : ∀ g r, r ∈ Γ_b.frozen → (g, r) ∈ Γ_b.anchors → (σ g, σ r) ∈ Γ_b'.anchors)
    (hΓ : Γn.toLftCtx = BC.LftCtx.substLifetimes σ Γ.toLftCtx)
    (h : Protected Γ_b G D Γ τ') :
    Protected Γ_b' (G.image σ) D Γn (τ'.substLifetimes σ) :=
  Protected.rename (LftRenaming.perm σ) hb ha hΓ h

/-- The protection premises of `-FnPtr-Neg-Kill`, renamed along a permutation. -/
theorem protection_substLifetimes {D : BC.DeclCtx} (σ : BC.Lifetime → BC.Lifetime)
    [LftRenaming σ] {Γ_b Γ_b' : LftCtx} {G : Finset BC.Lifetime} {τ' : BC.Value}
    (hb : Γ_b'.toLftCtx = BC.LftCtx.substLifetimes σ Γ_b.toLftCtx)
    (hlive : ∀ r ∈ posLifetimes D τ', BC.LftLive Γ_b.toLftCtx r →
      BC.LftLive (Γ_b.toLftCtx.killSet G) r)
    (hfrz : ∀ r ∈ posLifetimes D τ', BC.LftLive Γ_b.toLftCtx r → r ∈ Γ_b.frozen) :
    (∀ r ∈ posLifetimes D (τ'.substLifetimes σ), BC.LftLive Γ_b'.toLftCtx r →
      BC.LftLive (Γ_b'.toLftCtx.killSet (G.image σ)) r) ∧
    (∀ r ∈ posLifetimes D (τ'.substLifetimes σ), BC.LftLive Γ_b'.toLftCtx r →
      r ∈ Γ_b'.frozen) := by
  have key : ∀ r ∈ posLifetimes D (τ'.substLifetimes σ), BC.LftLive Γ_b'.toLftCtx r →
      ∃ r₀, r = σ r₀ ∧ r₀ ∈ posLifetimes D τ' ∧ BC.LftLive Γ_b.toLftCtx r₀ := by
    intro r hr hl
    refine ⟨(LftRenaming.perm σ).symm r, ((LftRenaming.perm σ).apply_symm_apply r).symm,
      PosLifetime.of_substLifetimesR σ hr, ?_⟩
    have hl' : BC.LftLive (BC.LftCtx.substLifetimes (LftRenaming.perm σ) Γ_b.toLftCtx)
        ((LftRenaming.perm σ) ((LftRenaming.perm σ).symm r)) := by
      rw [Equiv.apply_symm_apply]
      rw [hb] at hl
      exact hl
    exact (BC.LftLive.substLifetimes_iff (LftRenaming.perm σ)).mp hl'
  refine ⟨fun r hr hl => ?_, fun r hr hl => ?_⟩
  · obtain ⟨r₀, rfl, hr₀, hl₀⟩ := key r hr hl
    have h := BC.LftLive.substLifetimesR σ (hlive r₀ hr₀ hl₀)
    rwa [killSet_substLifetimes_of_eq σ hb G] at h
  · obtain ⟨r₀, rfl, hr₀, hl₀⟩ := key r hr hl
    have h : (Γ_b'.toLftCtx).frozen = Γ_b.frozen.image σ := by rw [hb]; rfl
    show σ r₀ ∈ Γ_b'.toLftCtx.frozen
    rw [h]
    exact Finset.mem_image_of_mem σ (hfrz r₀ hr₀ hl₀)

/-- **Renaming `⊢_G^ε ≤&`** along a permutation, at every polarity (the protection context of
    `−Γ_b` is renamed too). -/
theorem SharedSubtypeMixed.substLifetimes_pol {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {G : Finset BC.Lifetime} {ε : Polarity} {τ τ' : BC.Value}
    (h : SharedSubtypeMixed D Δ Γ G ε τ τ')
    (σ : BC.Lifetime → BC.Lifetime) [LftRenaming σ] {Γ' : LftCtx} {ε' : Polarity}
    (hΓ' : Γ'.toLftCtx = BC.LftCtx.substLifetimes σ Γ.toLftCtx)
    (hε : Polarity.RenameRel σ ε ε') :
    SharedSubtypeMixed D Δ Γ' (G.image σ) ε' (τ.substLifetimes σ) (τ'.substLifetimes σ) := by
  refine @SharedSubtypeMixed.rec D Δ
    (motive_1 := fun Γ G ε τ τ' _ => ∀ (σ : BC.Lifetime → BC.Lifetime) [LftRenaming σ]
      (Γ' : LftCtx) (ε' : Polarity), Γ'.toLftCtx = BC.LftCtx.substLifetimes σ Γ.toLftCtx →
      Polarity.RenameRel σ ε ε' →
      SharedSubtypeMixed D Δ Γ' (G.image σ) ε' (τ.substLifetimes σ) (τ'.substLifetimes σ))
    (motive_2 := fun Γ G ε p τ τ' _ => ∀ (σ : BC.Lifetime → BC.Lifetime) [LftRenaming σ]
      (Γ' : LftCtx) (ε' : Polarity), Γ'.toLftCtx = BC.LftCtx.substLifetimes σ Γ.toLftCtx →
      Polarity.RenameRel σ ε ε' →
      SharedSubtypeMixedV D Δ Γ' (G.image σ) ε' p (τ.substLifetimes σ) (τ'.substLifetimes σ))
    ?refl ?transRule ?literalValue ?mutBorrow ?shrBorrow ?mutLoan ?shrLoan ?resBorrow
    ?resBorrowActivate ?resBorrowRight ?resLoan ?resLoanActivate ?resLoanDeadRight ?box ?bot
    ?mutLoanDeadLeft ?shrLoanLeft ?mutLoanRight ?shrLoanRight ?tuple ?adt ?cons ?consAdt
    ?adtStruct ?fnPtr ?fnPtrPos ?fnPtrLink ?fnPtrNegKill ?fnPtrNegLocal ?symbolicElim ?symbolicSubtype ?ifThenElse ?covariant ?contravariant
    ?invariant _ _ _ _ _ h σ inferInstance Γ' ε' hΓ' hε
  case refl => intros; rename_i heq σ _ Γ' ε' hΓ' hε; subst heq; exact .refl rfl
  case transRule =>
    intros; rename_i ih₀ ih₁ σ _ Γ' ε' hΓ' hε
    exact .transRule (ih₀ σ Γ' ε' hΓ' hε) (ih₁ σ Γ' ε' hΓ' hε)
  case literalValue =>
    intros; rename_i hs ht σ _ Γ' ε' hΓ' hε
    subst hs; subst ht
    simpa [BC.Value.substLifetimes, BC.Literal.Val.toType] using
      (SharedSubtypeMixed.literalValue (ε := ε') (D := D) (Δ := Δ) (Γ := Γ') (G := _) rfl rfl)
  case mutBorrow =>
    intros; rename_i he0 he1 hle _ _ ihp ihc σ _ Γ' ε' hΓ' hε
    subst he0 he1
    simp only [BC.Value.substLifetimes, BC.LftVar.map_rename_bind]
    exact .mutBorrow rfl rfl (hΓ' ▸ LftLe.substLifetimesR σ hle) (ihp σ Γ' ε' hΓ' hε) (ihc σ Γ' ε' hΓ' hε)
  case shrBorrow =>
    intros; rename_i he0 he1 hle _ ih σ _ Γ' ε' hΓ' hε
    subst he0 he1
    simp only [BC.Value.substLifetimes, BC.LftVar.map_rename_bind]
    exact .shrBorrow rfl rfl (hΓ' ▸ LftLe.substLifetimesR σ hle) (ih σ Γ' ε' hΓ' hε)
  case mutLoan =>
    intros; rename_i he0 he1 hle _ ih σ _ Γ' ε' hΓ' hε
    subst he0 he1
    simp only [BC.Value.substLifetimes, BC.LftVar.map_rename_bind]
    exact .mutLoan rfl rfl (hΓ' ▸ LftLe.substLifetimesR σ hle) (ih σ Γ' ε' hΓ' hε)
  case shrLoan =>
    intros; rename_i he0 he1 _ ih σ _ Γ' ε' hΓ' hε
    subst he0 he1
    simp only [BC.Value.substLifetimes, BC.LftVar.map_rename_bind]
    exact .shrLoan rfl rfl (ih σ Γ' ε' hΓ' hε)
  case resBorrow =>
    intros; rename_i he0 he1 hα hβ _ _ ihp ihf σ _ Γ' ε' hΓ' hε
    subst he0 he1
    simp only [BC.Value.substLifetimes, BC.LftVar.map_rename_bind]
    exact .resBorrow rfl rfl (hΓ' ▸ LftLe.substLifetimesR σ hα)
      (hΓ' ▸ LftLe.substLifetimesR σ hβ) (ihp σ Γ' ε' hΓ' hε) (ihf σ Γ' ε' hΓ' hε)
  case resBorrowActivate =>
    intros; rename_i he0 he1 hd σ _ Γ' ε' hΓ' hε
    subst he0 he1
    simp only [BC.Value.substLifetimes, BC.LftVar.map_rename_bind]
    exact .resBorrowActivate rfl rfl (hΓ' ▸ LftDead.substLifetimesR σ hd)
  case resBorrowRight =>
    intros; rename_i he0 he1 σ _ Γ' ε' hΓ' hε
    subst he0 he1
    simp only [BC.Value.substLifetimes, BC.LftVar.map_rename_bind]
    exact .resBorrowRight rfl rfl
  case resLoan =>
    intros; rename_i he0 he1 hα hβ hp _ _ ihc ihf σ _ Γ' ε' hΓ' hε
    subst he0 he1
    simp only [BC.Value.substLifetimes, BC.LftVar.map_rename_bind]
    exact .resLoan rfl rfl (hΓ' ▸ LftLe.substLifetimesR σ hα)
      (hΓ' ▸ LftLe.substLifetimesR σ hβ) (BC.Compat.substLifetimes σ hp)
      (ihc σ Γ' ε' hΓ' hε) (ihf σ Γ' ε' hΓ' hε)
  case resLoanActivate =>
    intros; rename_i he0 he1 hd hpc hcf σ _ Γ' ε' hΓ' hε
    subst he0 he1
    simp only [BC.Value.substLifetimes, BC.LftVar.map_rename_bind]
    exact .resLoanActivate rfl rfl (hΓ' ▸ LftDead.substLifetimesR σ hd)
      (BC.Compat.substLifetimes σ hpc) (BC.Compat.substLifetimes σ hcf)
  case resLoanDeadRight =>
    intros; rename_i he0 he1 hd hpc hcf σ _ Γ' ε' hΓ' hε
    subst he0 he1
    simp only [BC.Value.substLifetimes, BC.LftVar.map_rename_bind]
    exact .resLoanDeadRight rfl rfl (hΓ' ▸ LftDead.substLifetimesR σ hd)
      (BC.Compat.substLifetimes σ hpc) (BC.Compat.substLifetimes σ hcf)
  case box =>
    intros; rename_i he0 he1 _ ih σ _ Γ' ε' hΓ' hε
    subst he0 he1
    simp only [BC.Value.substLifetimes]
    exact .box rfl rfl (ih σ Γ' ε' hΓ' hε)
  case bot =>
    intros; rename_i he0 he1 hc σ _ Γ' ε' hΓ' hε
    subst he0 he1
    simp only [BC.Value.substLifetimes]
    exact .bot rfl rfl (BC.Compat.substLifetimes σ hc)
  case mutLoanDeadLeft =>
    intros; rename_i he0 he1 hd _ ih σ _ Γ' ε' hΓ' hε
    subst he0 he1
    simp only [BC.Value.substLifetimes, BC.LftVar.map_rename_bind]
    exact .mutLoanDeadLeft rfl rfl (hΓ' ▸ LftDead.substLifetimesR σ hd) (ih σ Γ' ε' hΓ' hε)
  case shrLoanLeft =>
    intros; rename_i he0 he1 _ ih σ _ Γ' ε' hΓ' hε
    subst he0 he1
    simp only [BC.Value.substLifetimes, BC.LftVar.map_rename_bind]
    exact .shrLoanLeft rfl rfl (ih σ Γ' ε' hΓ' hε)
  case mutLoanRight =>
    intros; rename_i Γ G _ _ _ α _ _ he0 he1 _ ih σ _ Γ' ε' hΓ' hε
    subst he0 he1
    simp only [BC.Value.substLifetimes, BC.LftVar.map_rename_bind]
    refine .mutLoanRight rfl rfl (ih σ (Γ'.kill (α.map σ)) ε' ?_ hε)
    change (Γ'.toLftCtx).kill (α.map σ) = BC.LftCtx.substLifetimes σ (Γ.toLftCtx.kill α)
    rw [hΓ', BC.LftCtx.kill_substLifetimesR σ]
  case shrLoanRight =>
    intros; rename_i he0 he1 _ ih σ _ Γ' ε' hΓ' hε
    subst he0 he1
    simp only [BC.Value.substLifetimes, BC.LftVar.map_rename_bind]
    exact .shrLoanRight rfl rfl (ih σ Γ' ε' hΓ' hε)
  case tuple =>
    intros; rename_i he0 he1 hlen _ ih σ _ Γ' ε' hΓ' hε
    subst he0 he1
    simp only [BC.Value.substLifetimes]
    exact .tuple rfl rfl (by simpa) (fun i hi => by
      have hcomponent := ih i (by simpa using hi) σ Γ' ε' hΓ' hε
      simpa only [List.getElem_map] using hcomponent)
  case adt =>
    intros; rename_i he0 he1 hd hlenα hlenτ hlfts _ hbc ih σ _ Γ' ε' hΓ' hε
    subst he0 he1
    simp only [BC.Value.substLifetimes, BC.LftVar.map_map_ofOpt_rename]
    refine .adt rfl rfl hd (by simpa) (by simpa) (fun i hi => ?_) (fun j hj => ?_)
      (fun j hj hne hg => ?_)
    · have hlft := hlfts i (by simpa using hi)
      simpa only [List.getElem_map, hΓ'] using LftComp.substLifetimesR σ hlft
    · have harg := ih j (by simpa using hj) σ Γ' ε' hΓ' hε
      simpa only [List.getElem_map] using harg
    · have harg := (hbc j (by simpa using hj) (fun h => hne (by subst h; exact hε)) hg).map
        (f := fun τ => τ.substLifetimes σ) (fun hxy => by
          simpa [hΓ'] using (BC.subtypeBlock_substLifetimes (D := D) (Δ := Δ.toBC)).1 hxy (σ := σ))
      rw [hΓ']; simpa only [List.getElem_map] using harg
  case cons =>
    intros; rename_i he0 he1 hlenτ hargs hlenυ _ ihυ σ _ Γ' ε' hΓ' hε
    subst he0 he1
    simp only [BC.Value.substLifetimes]
    refine .cons rfl rfl (by simpa using hlenτ) (fun j hj => ?_)
      (by simpa) (fun k hk => ?_)
    · simpa only [List.getElem_map] using
        BC.Compat.substLifetimes σ (hargs j (by simpa using hj))
    · have hfield := ihυ k (by simpa using hk) σ Γ' ε' hΓ' hε
      simpa only [List.getElem_map] using hfield
  case consAdt =>
    intros; rename_i he0 he1 hd hα hlenτ hargs hn hfields hlenυ _ ihυ σ _ Γ' ε' hΓ' hε
    subst he0 he1
    simp only [BC.Value.substLifetimes, BC.LftVar.map_map_ofOpt_rename]
    refine .consAdt rfl rfl hd (by simpa using hα) (by simpa using hlenτ) ?_ hn
      (BC.TypeDecl.fieldTypes_substLifetimes (σ := σ) hfields)
      (by simpa) (fun k hk => ?_)
    · intro j hj
      simpa only [List.getElem_map] using
        BC.Compat.substLifetimes σ (hargs j (by simpa using hj))
    · have hfield := ihυ k (by simpa using hk) σ Γ' ε' hΓ' hε
      simpa only [List.getElem_map] using hfield
  case adtStruct =>
    intros; rename_i he0 he1 hd hα hone hlenτ hargs hfields hlenυ _ ihυ σ _ Γ' ε' hΓ' hε
    subst he0 he1
    simp only [BC.Value.substLifetimes, BC.LftVar.map_map_ofOpt_rename]
    refine .adtStruct rfl rfl hd (by simpa using hα) hone (by simpa using hlenτ) ?_
      (BC.TypeDecl.fieldTypes_substLifetimes (σ := σ) hfields)
      (by simpa) (fun k hk => ?_)
    · intro j hj
      simpa only [List.getElem_map] using
        BC.Compat.substLifetimes σ (hargs j (by simpa using hj))
    · have hfield := ihυ k (by simpa using hk) σ Γ' ε' hΓ' hε
      simpa only [List.getElem_map] using hfield
  case fnPtr =>
    intros; rename_i Γ G _ _ _ _ _ _ _ _ _ _ hεc he0 he1 hfn σ _ Γ' ε' hΓ' hε
    subst hεc he0 he1
    have hK := (BC.subtypeBlock_substLifetimes (D := D) (Δ := Δ.toBC)).1 hfn (σ := σ)
    rw [killSet_substLifetimes_of_eq σ hΓ' G] at hK
    simp only [BC.Value.substLifetimes] at hK ⊢
    exact .fnPtr hε rfl rfl hK
  case fnPtrPos =>
    intros; rename_i Γ Γ₁ Γ_b G ε _ _ n C C' τs τs' τ τ' βs hεm hv₀ hv₁ hlen hfr hC' hΓ₁ hC hsat _ _
      ihargs ihret σ _ Γn εn hΓn hεn
    subst hv₀ hv₁ hΓ₁
    obtain ⟨Γ_b', hεn', hb⟩ : ∃ Γ_b' : LftCtx, εn ∈ ({.pos Γ_b', .pm Γ_b'} : Set Polarity) ∧
        Γ_b'.toLftCtx = BC.LftCtx.substLifetimes σ Γ_b.toLftCtx ∧
        ∀ g r, r ∈ Γ_b.frozen → (g, r) ∈ Γ_b.anchors → (σ g, σ r) ∈ Γ_b'.anchors := by
      have hεm' : ε = .pos Γ_b ∨ ε = .pm Γ_b := by simpa using hεm
      rcases hεm' with rfl | rfl
      · obtain ⟨Γ_b', rfl, hb⟩ := hεn
        exact ⟨Γ_b', by simp, hb⟩
      · obtain ⟨Γ_b', rfl, hb⟩ := hεn
        exact ⟨Γ_b', by simp, hb⟩
    have hfr' := Fresh.substLifetimesRGB σ hfr
    rw [← hΓn, ← hb.1, BC.Value.substLifetimes_fnPtr, BC.Value.substLifetimes_fnPtr] at hfr'
    have hext := BC.LftCtx.extend_substLifetimesR σ Γ.toLftCtx βs
      (BC.LftVarConstraint.openFree (βs.map some) C')
    rw [BC.LftVarConstraint.substLifetimes_openFree] at hext
    have hΓnew : (Γn.liftExtend (βs.map σ) (BC.LftVarConstraint.openFree
        ((βs.map σ).map some) (BC.LftVarConstraint.substLifetimes σ C'))).toLftCtx =
        BC.LftCtx.substLifetimes σ (Γ.liftExtend βs
          (BC.LftVarConstraint.openFree (βs.map some) C')).toLftCtx := by
      show Γn.toLftCtx.extend _ _ = BC.LftCtx.substLifetimes σ (Γ.toLftCtx.extend _ _)
      rw [hΓn, hext]
    rw [BC.Value.substLifetimes_fnPtr, BC.Value.substLifetimes_fnPtr]
    refine .fnPtrPos hεn' rfl rfl (by simpa only [List.length_map] using hlen) hfr' ?_ rfl ?_ ?_
      ?_ ?_
    · rw [← BC.LftVarConstraint.substLifetimes_openBody,
        BC.LftVarConstraint.closed_substLifetimes_iff]
      exact hC'
    · rw [← BC.LftVarConstraint.substLifetimes_openBody,
        BC.LftVarConstraint.closed_substLifetimes_iff]
      exact hC
    · intro c hc
      rw [← BC.LftVarConstraint.substLifetimes_openFree] at hc
      obtain ⟨c₀, hc₀, rfl⟩ := BC.LftOptConstraint.mem_substLifetimes.mp hc
      rw [hΓnew]
      exact LftLe.substLifetimesR σ (hsat c₀ hc₀)
    · intro k hk
      have hk' : k < τs.length := by simpa only [List.length_map] using hk
      have ih := ihargs k hk' σ _ (.neg Γ_b') hΓnew (Polarity.RenameRel.neg σ hb.1 hb.2)
      rw [BC.Value.substLifetimes_openBody, BC.Value.substLifetimes_openBody] at ih
      simpa only [List.getElem_map] using ih
    · have ih := ihret σ _ (.pos Γ_b') hΓnew ⟨Γ_b', rfl, hb⟩
      rw [BC.Value.substLifetimes_openBody, BC.Value.substLifetimes_openBody] at ih
      exact ih
  case fnPtrLink =>
    intros; rename_i he0 he1 _ ih σ _ Γn εn hΓn hεn
    obtain ⟨Γ_b', rfl, hb⟩ := hεn
    exact .fnPtrLink (by rw [he0, BC.Value.substLifetimes_fnPtr])
      (by rw [he1, BC.Value.substLifetimes_fnPtr])
      (ih σ Γn (.neg Γ_b') hΓn (Polarity.RenameRel.neg σ hb.1 hb.2))
  case fnPtrNegKill =>
    intros; rename_i Γ _ G G₀ _ _ _ _ _ _ _ _ _ he0 he1 hG₀ hfn hpure hprot σ _ Γn εn hΓn hεn
    obtain ⟨Γ_b', rfl, hb⟩ := hεn
    have hK := (BC.subtypeBlock_substLifetimes (D := D) (Δ := Δ.toBC)).1 hfn (σ := σ)
    rw [killSet_substLifetimes_of_eq σ hΓn G₀] at hK
    exact .fnPtrNegKill (by rw [he0, BC.Value.substLifetimes_fnPtr])
      (by rw [he1, BC.Value.substLifetimes_fnPtr]) (Finset.image_subset_image hG₀) hK
      (hpure.substLifetimes σ)
      (hprot.substLifetimes σ hb.1 hb.2 hΓn)
  case fnPtrNegLocal =>
    intros; rename_i he0 he1 hfn σ _ Γn εn hΓn hεn
    obtain ⟨Γ_b', rfl, _⟩ := hεn
    have hK := (BC.subtypeBlock_substLifetimes (D := D) (Δ := Δ.toBC)).1 hfn (σ := σ)
    rw [← hΓn] at hK
    exact .fnPtrNegLocal (by rw [he0, BC.Value.substLifetimes_fnPtr])
      (by rw [he1, BC.Value.substLifetimes_fnPtr]) hK
  case symbolicElim =>
    intros; rename_i hs ht σ _ Γ' ε' hΓ' hε
    subst hs ht
    simp only [BC.Value.substLifetimes]
    exact .symbolicElim rfl rfl
  case symbolicSubtype =>
    intros; rename_i hs ht _ ih σ _ Γ' ε' hΓ' hε
    subst hs ht
    have ih := ih σ Γ' ε' hΓ' hε
    simp only [BC.Value.substLifetimes] at ih ⊢
    exact .symbolicSubtype rfl rfl ih
  case ifThenElse =>
    intros; rename_i hs ht _ _ ih₀ ih₁ σ _ Γ' ε' hΓ' hε
    subst hs ht
    simp only [BC.Value.substLifetimes]
    exact .ifThenElse rfl rfl (ih₀ σ Γ' ε' hΓ' hε) (ih₁ σ Γ' ε' hΓ' hε)
  case covariant => intros; rename_i _ ih σ _ Γ' ε' hΓ' hε; exact .covariant (ih σ Γ' ε' hΓ' hε)
  case contravariant => intros; rename_i _ ih σ _ Γ' ε' hΓ' hε; exact .contravariant (ih σ Γ' ε' hΓ' hε)
  case invariant =>
    intros; rename_i _ _ ih ih' σ _ Γ' ε' hΓ' hε
    exact .invariant (ih σ Γ' ε' hΓ' hε) (ih' σ Γ' ε' hΓ' hε)

/-- **Renaming `⊢_G ≤&`** along a permutation. -/
theorem SharedSubtypeMixed.substLifetimes {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {G : Finset BC.Lifetime} {τ τ' : BC.Value} (h : SharedSubtypeMixed D Δ Γ G .circ τ τ')
    (σ : BC.Lifetime → BC.Lifetime) [LftRenaming σ] {Γ' : LftCtx}
    (hΓ' : Γ'.toLftCtx = BC.LftCtx.substLifetimes σ Γ.toLftCtx) :
    SharedSubtypeMixed D Δ Γ' (G.image σ) .circ (τ.substLifetimes σ) (τ'.substLifetimes σ) :=
  h.substLifetimes_pol σ hΓ' rfl

/-- `SubtypeMixed.change_alpha` at every polarity. -/
theorem SubtypeMixed.change_alpha_pol {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {G : Finset BC.Lifetime} {ε : Polarity} {Α Α' : BC.LftSet} {τ τ' : BC.Value}
    (h : SubtypeMixed D Δ Γ G ε Α τ τ')
    (hΑ : ∀ β ∈ Α, β ∈ Α' ∨ LftDead Γ.toLftCtx β) :
    SubtypeMixed D Δ Γ G ε Α' τ τ' :=
  h.retarget_alpha_pol fun β hβ =>
    (hΑ β hβ).elim (fun hm => Or.inr ⟨β, hm, LftLe.refl rfl⟩) Or.inl

/-- Proven together: renaming mixed subtyping and mixed forgettability along a permutation. -/
private theorem renameBlock {D : BC.DeclCtx} {Δ : TyVarCtx} :
    (∀ {Γ : LftCtx} {G : Finset BC.Lifetime} {ε : Polarity} {Α : BC.LftSet} {τ τ' : BC.Value},
      SubtypeMixed D Δ Γ G ε Α τ τ' →
      ∀ (σ : BC.Lifetime → BC.Lifetime) [LftRenaming σ] (Γ' : LftCtx) (ε' : Polarity),
        Γ'.toLftCtx = BC.LftCtx.substLifetimes σ Γ.toLftCtx → Polarity.RenameRel σ ε ε' →
        SubtypeMixed D Δ Γ' (G.image σ) ε' (Α.image (Option.map σ)) (τ.substLifetimes σ)
          (τ'.substLifetimes σ)) ∧
    (∀ {Γ : LftCtx} {G : Finset BC.Lifetime} {ε : Polarity} {Α : BC.LftSet} {inside : Bool} {τ : BC.Value},
      ForgettableMixed D Δ Γ G ε Α inside τ →
      ∀ (σ : BC.Lifetime → BC.Lifetime) [LftRenaming σ] (Γ' : LftCtx) (ε' : Polarity),
        Γ'.toLftCtx = BC.LftCtx.substLifetimes σ Γ.toLftCtx → Polarity.RenameRel σ ε ε' →
        ForgettableMixed D Δ Γ' (G.image σ) ε' (Α.image (Option.map σ)) inside
          (τ.substLifetimes σ)) := by
  have hfilter : ∀ {Γ : LftCtx} (σ : BC.Lifetime → BC.Lifetime) [LftRenaming σ]
      {Γ' : LftCtx}, Γ'.toLftCtx = BC.LftCtx.substLifetimes σ Γ.toLftCtx →
      ∀ (μ : Option BC.Lifetime) (Α : BC.LftSet),
      ∀ β ∈ (BC.LftSet.filterLe Γ.toLftCtx μ Α).image (Option.map σ),
        β ∈ BC.LftSet.filterLe Γ'.toLftCtx (μ.map σ) (Α.image (Option.map σ)) ∨
        LftDead Γ'.toLftCtx β := by
    intro Γ σ _ Γ' hΓ' μ Α
    rw [hΓ']
    exact BC.LftSet.filterLe_image_subst σ
  refine ⟨@SubtypeMixed.rec D Δ
    (motive_1 := fun Γ G ε Α τ τ' _ => ∀ (σ : BC.Lifetime → BC.Lifetime) [LftRenaming σ]
      (Γ' : LftCtx) (ε' : Polarity), Γ'.toLftCtx = BC.LftCtx.substLifetimes σ Γ.toLftCtx →
      Polarity.RenameRel σ ε ε' →
      SubtypeMixed D Δ Γ' (G.image σ) ε' (Α.image (Option.map σ)) (τ.substLifetimes σ)
        (τ'.substLifetimes σ))
    (motive_2 := fun Γ G ε p τ τ' _ => ∀ (σ : BC.Lifetime → BC.Lifetime) [LftRenaming σ]
      (Γ' : LftCtx) (ε' : Polarity), Γ'.toLftCtx = BC.LftCtx.substLifetimes σ Γ.toLftCtx →
      Polarity.RenameRel σ ε ε' →
      SubtypeMixedV D Δ Γ' (G.image σ) ε' p (τ.substLifetimes σ) (τ'.substLifetimes σ))
    (motive_3 := fun Γ G ε Α inside τ _ => ∀ (σ : BC.Lifetime → BC.Lifetime) [LftRenaming σ]
      (Γ' : LftCtx) (ε' : Polarity), Γ'.toLftCtx = BC.LftCtx.substLifetimes σ Γ.toLftCtx →
      Polarity.RenameRel σ ε ε' →
      ForgettableMixed D Δ Γ' (G.image σ) ε' (Α.image (Option.map σ)) inside
        (τ.substLifetimes σ))
    ?refl ?transRule ?literalValue ?mutBorrow ?shrBorrow ?mutLoan ?resBorrow ?resBorrowActivate
    ?resBorrowRight ?resLoan ?resLoanActivate ?resLoanDeadRight ?shrLoan ?shrLoanSubsumed ?box
    ?bot ?mutLoanDeadLeft ?shrLoanDeadLeft ?mutLoanRight ?mutLoanSame ?shrLoanRight ?tuple ?adt
    ?cons ?consAdt ?adtStruct ?fnPtr ?fnPtrPos ?fnPtrLink ?fnPtrNegKill ?fnPtrNegLocal ?symbolicElim ?symbolicSubtype ?ifThenElse ?covariant
    ?contravariant ?invariant ?fVar ?fBox ?fLit ?fShrBorrow ?fBot ?fFnPtr ?fTuple ?fMutLoan
    ?fShrLoan ?fMutBorrow ?fResBorrow ?fResLoan ?fAdt ?fCons ?fStruct ?fSymbolic ?fIfThenElse,
    @ForgettableMixed.rec D Δ
    (motive_1 := fun Γ G ε Α τ τ' _ => ∀ (σ : BC.Lifetime → BC.Lifetime) [LftRenaming σ]
      (Γ' : LftCtx) (ε' : Polarity), Γ'.toLftCtx = BC.LftCtx.substLifetimes σ Γ.toLftCtx →
      Polarity.RenameRel σ ε ε' →
      SubtypeMixed D Δ Γ' (G.image σ) ε' (Α.image (Option.map σ)) (τ.substLifetimes σ)
        (τ'.substLifetimes σ))
    (motive_2 := fun Γ G ε p τ τ' _ => ∀ (σ : BC.Lifetime → BC.Lifetime) [LftRenaming σ]
      (Γ' : LftCtx) (ε' : Polarity), Γ'.toLftCtx = BC.LftCtx.substLifetimes σ Γ.toLftCtx →
      Polarity.RenameRel σ ε ε' →
      SubtypeMixedV D Δ Γ' (G.image σ) ε' p (τ.substLifetimes σ) (τ'.substLifetimes σ))
    (motive_3 := fun Γ G ε Α inside τ _ => ∀ (σ : BC.Lifetime → BC.Lifetime) [LftRenaming σ]
      (Γ' : LftCtx) (ε' : Polarity), Γ'.toLftCtx = BC.LftCtx.substLifetimes σ Γ.toLftCtx →
      Polarity.RenameRel σ ε ε' →
      ForgettableMixed D Δ Γ' (G.image σ) ε' (Α.image (Option.map σ)) inside
        (τ.substLifetimes σ))
    ?refl ?transRule ?literalValue ?mutBorrow ?shrBorrow ?mutLoan ?resBorrow ?resBorrowActivate
    ?resBorrowRight ?resLoan ?resLoanActivate ?resLoanDeadRight ?shrLoan ?shrLoanSubsumed ?box
    ?bot ?mutLoanDeadLeft ?shrLoanDeadLeft ?mutLoanRight ?mutLoanSame ?shrLoanRight ?tuple ?adt
    ?cons ?consAdt ?adtStruct ?fnPtr ?fnPtrPos ?fnPtrLink ?fnPtrNegKill ?fnPtrNegLocal ?symbolicElim ?symbolicSubtype ?ifThenElse ?covariant
    ?contravariant ?invariant ?fVar ?fBox ?fLit ?fShrBorrow ?fBot ?fFnPtr ?fTuple ?fMutLoan
    ?fShrLoan ?fMutBorrow ?fResBorrow ?fResLoan ?fAdt ?fCons ?fStruct ?fSymbolic ?fIfThenElse⟩
  case refl => intros; rename_i heq σ _ Γ' ε' hΓ' hε; subst heq; exact .refl rfl
  case transRule =>
    intros; rename_i ih₀ ih₁ σ _ Γ' ε' hΓ' hε
    exact .transRule (ih₀ σ Γ' ε' hΓ' hε) (ih₁ σ Γ' ε' hΓ' hε)
  case literalValue =>
    intros; rename_i hs ht σ _ Γ' ε' hΓ' hε
    subst hs; subst ht
    simpa [BC.Value.substLifetimes, BC.Literal.Val.toType] using
      (SubtypeMixed.literalValue (D := D) (Δ := Δ) (Γ := Γ') (G := _) (Α := _) rfl rfl)
  case mutBorrow =>
    intros; rename_i Γ _ _ _ _ _ α _ _ _ _ _ he0 he1 hle _ _ ihp ihc σ _ Γ' ε' hΓ' hε
    subst he0 he1
    have ihp := ihp σ Γ' ε' hΓ' hε
    simp only [Finset.image_empty] at ihp
    simp only [BC.Value.substLifetimes, BC.LftVar.map_rename_bind]
    exact .mutBorrow rfl rfl (hΓ' ▸ LftLe.substLifetimesR σ hle) ihp
      ((ihc σ Γ' ε' hΓ' hε).change_alpha_pol (hfilter σ hΓ' α _))
  case shrBorrow =>
    intros; rename_i he0 he1 hle hs σ _ Γ' ε' hΓ' hε
    subst he0 he1
    simp only [BC.Value.substLifetimes, BC.LftVar.map_rename_bind]
    exact .shrBorrow rfl rfl (hΓ' ▸ LftLe.substLifetimesR σ hle) (hs.substLifetimes_pol σ hΓ' hε)
  case mutLoan =>
    intros; rename_i he0 he1 hle _ ih σ _ Γ' ε' hΓ' hε
    subst he0 he1
    simp only [BC.Value.substLifetimes, BC.LftVar.map_rename_bind]
    exact .mutLoan rfl rfl (hΓ' ▸ LftLe.substLifetimesR σ hle) (ih σ Γ' ε' hΓ' hε)
  case resBorrow =>
    intros; rename_i Γ _ _ _ _ _ _ _ β _ _ _ _ _ he0 he1 hα hβ _ _ ihp ihf σ _ Γ' ε' hΓ' hε
    subst he0 he1
    have ihf := ihf σ Γ' ε' hΓ' hε
    simp only [Finset.image_empty] at ihf
    simp only [BC.Value.substLifetimes, BC.LftVar.map_rename_bind]
    exact .resBorrow rfl rfl (hΓ' ▸ LftLe.substLifetimesR σ hα)
      (hΓ' ▸ LftLe.substLifetimesR σ hβ)
      ((ihp σ Γ' ε' hΓ' hε).change_alpha_pol (hfilter σ hΓ' β _)) ihf
  case resBorrowActivate =>
    intros; rename_i he0 he1 hd σ _ Γ' ε' hΓ' hε
    subst he0 he1
    simp only [BC.Value.substLifetimes, BC.LftVar.map_rename_bind]
    exact .resBorrowActivate rfl rfl (hΓ' ▸ LftDead.substLifetimesR σ hd)
  case resBorrowRight =>
    intros; rename_i he0 he1 σ _ Γ' ε' hΓ' hε
    subst he0 he1
    simp only [BC.Value.substLifetimes, BC.LftVar.map_rename_bind]
    exact .resBorrowRight rfl rfl
  case resLoan =>
    intros; rename_i Γ _ _ _ _ _ α _ _ _ _ _ _ _ _ _ he0 he1 hα hβ _ _ _ ihp ihc ihf σ _ Γ' ε' hΓ' hε
    subst he0 he1
    have ihp := ihp σ Γ' ε' hΓ' hε
    simp only [Finset.image_empty] at ihp
    simp only [BC.Value.substLifetimes, BC.LftVar.map_rename_bind]
    exact .resLoan rfl rfl (hΓ' ▸ LftLe.substLifetimesR σ hα)
      (hΓ' ▸ LftLe.substLifetimesR σ hβ) ihp
      ((ihc σ Γ' ε' hΓ' hε).change_alpha_pol (hfilter σ hΓ' α _)) (ihf σ Γ' ε' hΓ' hε)
  case resLoanActivate =>
    intros; rename_i he0 he1 hd hcf _ hfg σ _ Γ' ε' hΓ' hε
    subst he0 he1
    have hfg := hfg σ Γ' ε' hΓ' hε
    simp only [BC.Value.substLifetimes, BC.LftVar.map_rename_bind, Finset.image_empty] at hfg ⊢
    exact .resLoanActivate rfl rfl (hΓ' ▸ LftDead.substLifetimesR σ hd)
      (BC.Compat.substLifetimes σ hcf) hfg
  case resLoanDeadRight =>
    intros; rename_i he0 he1 hd hpc hcf σ _ Γ' ε' hΓ' hε
    subst he0 he1
    simp only [BC.Value.substLifetimes, BC.LftVar.map_rename_bind]
    exact .resLoanDeadRight rfl rfl (hΓ' ▸ LftDead.substLifetimesR σ hd)
      (BC.Compat.substLifetimes σ hpc) (BC.Compat.substLifetimes σ hcf)
  case shrLoan =>
    intros; rename_i he0 he1 hle _ ih σ _ Γ' ε' hΓ' hε
    subst he0 he1
    have ih := ih σ Γ' ε' hΓ' hε
    simp only [Finset.image_insert] at ih
    simp only [BC.Value.substLifetimes, BC.LftVar.map_rename_bind]
    exact .shrLoan rfl rfl (hΓ' ▸ LftLe.substLifetimesR σ hle) ih
  case shrLoanSubsumed =>
    intros; rename_i he0 he1 hmem hle _ ih σ _ Γ' ε' hΓ' hε
    subst he0 he1
    simp only [BC.Value.substLifetimes, BC.LftVar.map_rename_bind]
    exact .shrLoanSubsumed rfl rfl (Finset.mem_image_of_mem (Option.map σ) hmem)
      (hΓ' ▸ LftLe.substLifetimesR σ hle) (ih σ Γ' ε' hΓ' hε)
  case box =>
    intros; rename_i he0 he1 _ ih σ _ Γ' ε' hΓ' hε
    subst he0 he1
    simp only [BC.Value.substLifetimes]
    exact .box rfl rfl (ih σ Γ' ε' hΓ' hε)
  case bot =>
    intros; rename_i he0 he1 _ hc hfg σ _ Γ' ε' hΓ' hε
    subst he0 he1
    simp only [BC.Value.substLifetimes]
    exact .bot rfl rfl (hfg σ Γ' ε' hΓ' hε) (BC.Compat.substLifetimes σ hc)
  case mutLoanDeadLeft =>
    intros; rename_i he0 he1 hd _ ih σ _ Γ' ε' hΓ' hε
    subst he0 he1
    simp only [BC.Value.substLifetimes, BC.LftVar.map_rename_bind]
    exact .mutLoanDeadLeft rfl rfl (hΓ' ▸ LftDead.substLifetimesR σ hd) (ih σ Γ' ε' hΓ' hε)
  case shrLoanDeadLeft =>
    intros; rename_i he0 he1 hd _ ih σ _ Γ' ε' hΓ' hε
    subst he0 he1
    simp only [BC.Value.substLifetimes, BC.LftVar.map_rename_bind]
    exact .shrLoanDeadLeft rfl rfl (hΓ' ▸ LftDead.substLifetimesR σ hd) (ih σ Γ' ε' hΓ' hε)
  case mutLoanRight =>
    intros; rename_i Γ _ _ _ _ _ α _ _ he0 he1 _ _ ih hfg σ _ Γ' ε' hΓ' hε
    subst he0 he1
    simp only [BC.Value.substLifetimes, BC.LftVar.map_rename_bind]
    refine .mutLoanRight rfl rfl (ih σ (Γ'.kill (α.map σ)) ε' ?_ hε) (hfg σ Γ' ε' hΓ' hε)
    change (Γ'.toLftCtx).kill (α.map σ) = BC.LftCtx.substLifetimes σ (Γ.toLftCtx.kill α)
    rw [hΓ', BC.LftCtx.kill_substLifetimesR σ]
  case mutLoanSame =>
    intros; rename_i he0 he1 _ ih σ _ Γ' ε' hΓ' hε
    subst he0 he1
    simp only [BC.Value.substLifetimes, BC.LftVar.map_rename_bind]
    exact .mutLoanSame rfl rfl (ih σ Γ' ε' hΓ' hε)
  case shrLoanRight =>
    intros; rename_i he0 he1 _ ih σ _ Γ' ε' hΓ' hε
    subst he0 he1
    have ih := ih σ Γ' ε' hΓ' hε
    simp only [Finset.image_insert] at ih
    simp only [BC.Value.substLifetimes, BC.LftVar.map_rename_bind]
    exact .shrLoanRight rfl rfl ih
  case tuple =>
    intros; rename_i he0 he1 hlen _ ih σ _ Γ' ε' hΓ' hε
    subst he0 he1
    simp only [BC.Value.substLifetimes]
    exact .tuple rfl rfl (by simpa) (fun i hi => by
      have hcomponent := ih i (by simpa using hi) σ Γ' ε' hΓ' hε
      simpa only [List.getElem_map] using hcomponent)
  case adt =>
    intros; rename_i he0 he1 hd hlenα hlenτ hlfts _ hbc ih σ _ Γ' ε' hΓ' hε
    subst he0 he1
    simp only [BC.Value.substLifetimes, BC.LftVar.map_map_ofOpt_rename]
    refine .adt rfl rfl hd (by simpa) (by simpa) (fun i hi => ?_) (fun j hj => ?_)
      (fun j hj hne hg => ?_)
    · have hlft := hlfts i (by simpa using hi)
      simpa only [List.getElem_map, hΓ'] using LftComp.substLifetimesR σ hlft
    · have harg := ih j (by simpa using hj) σ Γ' ε' hΓ' hε
      simpa only [List.getElem_map] using harg
    · have harg := (hbc j (by simpa using hj) (fun h => hne (by subst h; exact hε)) hg).map
        (f := fun τ => τ.substLifetimes σ) (fun hxy => by
          simpa [hΓ'] using (BC.subtypeBlock_substLifetimes (D := D) (Δ := Δ.toBC)).2.1 hxy (σ := σ))
      rw [hΓ']; simpa only [List.getElem_map] using harg
  case cons =>
    intros; rename_i he0 he1 hlenτ hargs hlenυ _ ihυ σ _ Γ' ε' hΓ' hε
    subst he0 he1
    simp only [BC.Value.substLifetimes]
    refine .cons rfl rfl (by simpa using hlenτ) (fun j hj => ?_)
      (by simpa) (fun k hk => ?_)
    · simpa only [List.getElem_map] using
        BC.Compat.substLifetimes σ (hargs j (by simpa using hj))
    · have hfield := ihυ k (by simpa using hk) σ Γ' ε' hΓ' hε
      simpa only [List.getElem_map] using hfield
  case consAdt =>
    intros; rename_i he0 he1 hd hα hlenτ hargs hn hfields hlenυ _ ihυ σ _ Γ' ε' hΓ' hε
    subst he0 he1
    simp only [BC.Value.substLifetimes, BC.LftVar.map_map_ofOpt_rename]
    refine .consAdt rfl rfl hd (by simpa using hα) (by simpa using hlenτ) ?_ hn
      (BC.TypeDecl.fieldTypes_substLifetimes (σ := σ) hfields)
      (by simpa) (fun k hk => ?_)
    · intro j hj
      simpa only [List.getElem_map] using
        BC.Compat.substLifetimes σ (hargs j (by simpa using hj))
    · have hfield := ihυ k (by simpa using hk) σ Γ' ε' hΓ' hε
      simpa only [List.getElem_map] using hfield
  case adtStruct =>
    intros; rename_i he0 he1 hd hα hone hlenτ hargs hfields hlenυ _ ihυ σ _ Γ' ε' hΓ' hε
    subst he0 he1
    simp only [BC.Value.substLifetimes, BC.LftVar.map_map_ofOpt_rename]
    refine .adtStruct rfl rfl hd (by simpa using hα) hone (by simpa using hlenτ) ?_
      (BC.TypeDecl.fieldTypes_substLifetimes (σ := σ) hfields)
      (by simpa) (fun k hk => ?_)
    · intro j hj
      simpa only [List.getElem_map] using
        BC.Compat.substLifetimes σ (hargs j (by simpa using hj))
    · have hfield := ihυ k (by simpa using hk) σ Γ' ε' hΓ' hε
      simpa only [List.getElem_map] using hfield
  case fnPtr =>
    intros; rename_i Γ G _ _ _ _ _ _ _ _ _ _ _ hεc he0 he1 hfn σ _ Γ' ε' hΓ' hε
    subst hεc he0 he1
    have hK := (BC.subtypeBlock_substLifetimes (D := D) (Δ := Δ.toBC)).2.1 hfn (σ := σ)
    rw [killSet_substLifetimes_of_eq σ hΓ' G] at hK
    simp only [BC.Value.substLifetimes] at hK ⊢
    exact .fnPtr hε rfl rfl hK
  case fnPtrPos =>
    intros; rename_i Γ Γ₁ Γ_b G ε _ _ _ n C C' τs τs' τ τ' βs hεm hv₀ hv₁ hlen hfr hC' hΓ₁ hC hsat _ _
      ihargs ihret σ _ Γn εn hΓn hεn
    subst hv₀ hv₁ hΓ₁
    obtain ⟨Γ_b', hεn', hb⟩ : ∃ Γ_b' : LftCtx, εn ∈ ({.pos Γ_b', .pm Γ_b'} : Set Polarity) ∧
        Γ_b'.toLftCtx = BC.LftCtx.substLifetimes σ Γ_b.toLftCtx ∧
        ∀ g r, r ∈ Γ_b.frozen → (g, r) ∈ Γ_b.anchors → (σ g, σ r) ∈ Γ_b'.anchors := by
      have hεm' : ε = .pos Γ_b ∨ ε = .pm Γ_b := by simpa using hεm
      rcases hεm' with rfl | rfl
      · obtain ⟨Γ_b', rfl, hb⟩ := hεn
        exact ⟨Γ_b', by simp, hb⟩
      · obtain ⟨Γ_b', rfl, hb⟩ := hεn
        exact ⟨Γ_b', by simp, hb⟩
    have hfr' := Fresh.substLifetimesRGB σ hfr
    rw [← hΓn, ← hb.1, BC.Value.substLifetimes_fnPtr, BC.Value.substLifetimes_fnPtr] at hfr'
    have hext := BC.LftCtx.extend_substLifetimesR σ Γ.toLftCtx βs
      (BC.LftVarConstraint.openFree (βs.map some) C')
    rw [BC.LftVarConstraint.substLifetimes_openFree] at hext
    have hΓnew : (Γn.liftExtend (βs.map σ) (BC.LftVarConstraint.openFree
        ((βs.map σ).map some) (BC.LftVarConstraint.substLifetimes σ C'))).toLftCtx =
        BC.LftCtx.substLifetimes σ (Γ.liftExtend βs
          (BC.LftVarConstraint.openFree (βs.map some) C')).toLftCtx := by
      show Γn.toLftCtx.extend _ _ = BC.LftCtx.substLifetimes σ (Γ.toLftCtx.extend _ _)
      rw [hΓn, hext]
    rw [BC.Value.substLifetimes_fnPtr, BC.Value.substLifetimes_fnPtr]
    refine .fnPtrPos hεn' rfl rfl (by simpa only [List.length_map] using hlen) hfr' ?_ rfl ?_ ?_
      ?_ ?_
    · rw [← BC.LftVarConstraint.substLifetimes_openBody,
        BC.LftVarConstraint.closed_substLifetimes_iff]
      exact hC'
    · rw [← BC.LftVarConstraint.substLifetimes_openBody,
        BC.LftVarConstraint.closed_substLifetimes_iff]
      exact hC
    · intro c hc
      rw [← BC.LftVarConstraint.substLifetimes_openFree] at hc
      obtain ⟨c₀, hc₀, rfl⟩ := BC.LftOptConstraint.mem_substLifetimes.mp hc
      rw [hΓnew]
      exact LftLe.substLifetimesR σ (hsat c₀ hc₀)
    · intro k hk
      have hk' : k < τs.length := by simpa only [List.length_map] using hk
      have ih := ihargs k hk' σ _ (.neg Γ_b') hΓnew (Polarity.RenameRel.neg σ hb.1 hb.2)
      rw [BC.Value.substLifetimes_openBody, BC.Value.substLifetimes_openBody,
        Finset.image_empty] at ih
      simpa only [List.getElem_map] using ih
    · have ih := ihret σ _ (.pos Γ_b') hΓnew ⟨Γ_b', rfl, hb⟩
      rw [BC.Value.substLifetimes_openBody, BC.Value.substLifetimes_openBody,
        Finset.image_empty] at ih
      exact ih
  case fnPtrLink =>
    intros; rename_i he0 he1 _ ih σ _ Γn εn hΓn hεn
    obtain ⟨Γ_b', rfl, hb⟩ := hεn
    exact .fnPtrLink (by rw [he0, BC.Value.substLifetimes_fnPtr])
      (by rw [he1, BC.Value.substLifetimes_fnPtr])
      (ih σ Γn (.neg Γ_b') hΓn (Polarity.RenameRel.neg σ hb.1 hb.2))
  case fnPtrNegKill =>
    intros; rename_i G G₀ _ _ _ _ _ _ _ _ _ _ he0 he1 hG₀ hfn hpure hprot σ _ Γn εn hΓn hεn
    obtain ⟨Γ_b', rfl, hb⟩ := hεn
    have hK := (BC.subtypeBlock_substLifetimes (D := D) (Δ := Δ.toBC)).2.1 hfn (σ := σ)
    rw [killSet_substLifetimes_of_eq σ hΓn G₀] at hK
    exact .fnPtrNegKill (by rw [he0, BC.Value.substLifetimes_fnPtr])
      (by rw [he1, BC.Value.substLifetimes_fnPtr]) (Finset.image_subset_image hG₀) hK
      (hpure.substLifetimes σ)
      (hprot.substLifetimes σ hb.1 hb.2 hΓn)
  case fnPtrNegLocal =>
    intros; rename_i he0 he1 hfn σ _ Γn εn hΓn hεn
    obtain ⟨Γ_b', rfl, _⟩ := hεn
    have hK := (BC.subtypeBlock_substLifetimes (D := D) (Δ := Δ.toBC)).2.1 hfn (σ := σ)
    rw [← hΓn] at hK
    exact .fnPtrNegLocal (by rw [he0, BC.Value.substLifetimes_fnPtr])
      (by rw [he1, BC.Value.substLifetimes_fnPtr]) hK
  case symbolicElim =>
    intros; rename_i hs ht σ _ Γ' ε' hΓ' hε
    subst hs ht
    simp only [BC.Value.substLifetimes]
    exact .symbolicElim rfl rfl
  case symbolicSubtype =>
    intros; rename_i hs ht _ ih σ _ Γ' ε' hΓ' hε
    subst hs ht
    have ih := ih σ Γ' ε' hΓ' hε
    simp only [BC.Value.substLifetimes] at ih ⊢
    exact .symbolicSubtype rfl rfl ih
  case ifThenElse =>
    intros; rename_i hs ht _ _ ih₀ ih₁ σ _ Γ' ε' hΓ' hε
    subst hs ht
    simp only [BC.Value.substLifetimes]
    exact .ifThenElse rfl rfl (ih₀ σ Γ' ε' hΓ' hε) (ih₁ σ Γ' ε' hΓ' hε)
  case covariant =>
    intros; rename_i _ ih σ _ Γ' ε' hΓ' hε
    have ih := ih σ Γ' ε' hΓ' hε
    simp only [Finset.image_empty] at ih
    exact .covariant ih
  case contravariant =>
    intros; rename_i _ ih σ _ Γ' ε' hΓ' hε
    have ih := ih σ Γ' ε' hΓ' hε
    simp only [Finset.image_empty] at ih
    exact .contravariant ih
  case invariant =>
    intros; rename_i _ _ ih ih' σ _ Γ' ε' hΓ' hε
    have ih := ih σ Γ' ε' hΓ' hε
    have ih' := ih' σ Γ' ε' hΓ' hε
    simp only [Finset.image_empty] at ih ih'
    exact .invariant ih ih'
  case fVar =>
    intros; rename_i hτ hc σ _ Γ' ε' hΓ' hε
    subst hτ
    simp only [BC.Value.substLifetimes]
    exact .var rfl hc
  case fBox =>
    intros; rename_i hτ _ ih σ _ Γ' ε' hΓ' hε
    subst hτ
    simp only [BC.Value.substLifetimes]
    exact .box rfl (ih σ Γ' ε' hΓ' hε)
  case fLit =>
    intros; rename_i hτ σ _ Γ' ε' hΓ' hε
    subst hτ
    simp only [BC.Value.substLifetimes]
    exact .lit rfl
  case fShrBorrow =>
    intros; rename_i hτ σ _ Γ' ε' hΓ' hε
    subst hτ
    simp only [BC.Value.substLifetimes, BC.LftVar.map_rename_bind]
    exact .shrBorrow rfl
  case fBot =>
    intros; rename_i hτ σ _ Γ' ε' hΓ' hε
    subst hτ
    simp only [BC.Value.substLifetimes]
    exact .bot rfl
  case fFnPtr =>
    intros; rename_i hτ σ _ Γ' ε' hΓ' hε
    subst hτ
    rw [BC.Value.substLifetimes_fnPtr]
    exact .fnPtr rfl
  case fTuple =>
    intros; rename_i hτ _ ih σ _ Γ' ε' hΓ' hε
    subst hτ
    simp only [BC.Value.substLifetimes]
    exact .tuple rfl (fun i hi => by
      have hcomponent := ih i (by simpa using hi) σ Γ' ε' hΓ' hε
      simpa only [List.getElem_map] using hcomponent)
  case fMutLoan =>
    intros; rename_i hτ _ hallow ih σ _ Γ' ε' hΓ' hε
    subst hτ
    simp only [BC.Value.substLifetimes, BC.LftVar.map_rename_bind]
    exact .mutLoan rfl (ih σ Γ' ε' hΓ' hε)
      (hallow.imp_right fun hd => hΓ' ▸ LftDead.substLifetimesR σ hd)
  case fShrLoan =>
    intros; rename_i hτ _ hallow ih σ _ Γ' ε' hΓ' hε
    subst hτ
    simp only [BC.Value.substLifetimes, BC.LftVar.map_rename_bind]
    refine .shrLoan rfl (ih σ Γ' ε' hΓ' hε) ?_
    rcases hallow with hin | hdead | ⟨γ, hγ, hle⟩
    · exact Or.inl hin
    · exact Or.inr (Or.inl (hΓ' ▸ LftDead.substLifetimesR σ hdead))
    · exact Or.inr (Or.inr ⟨γ.map σ, Finset.mem_image_of_mem (Option.map σ) hγ,
        hΓ' ▸ LftLe.substLifetimesR σ hle⟩)
  case fMutBorrow =>
    intros; rename_i Γ _ _ _ _ _ β _ _ hτ _ _ ihsub ihinner σ _ Γ' ε' hΓ' hε
    subst hτ
    have ihsub := ihsub σ (Γ'.kill (β.map σ)) ε' (by
      change (Γ'.toLftCtx).kill (β.map σ) = BC.LftCtx.substLifetimes σ (Γ.toLftCtx.kill β)
      rw [hΓ', BC.LftCtx.kill_substLifetimesR σ]) hε
    have ihinner := ihinner σ Γ' ε' hΓ' hε
    simp only [Finset.image_empty] at ihsub ihinner
    simp only [BC.Value.substLifetimes, BC.LftVar.map_rename_bind]
    exact .mutBorrow rfl ihsub ihinner
  case fResBorrow =>
    intros; rename_i hτ _ ih σ _ Γ' ε' hΓ' hε
    subst hτ
    have ih := ih σ Γ' ε' hΓ' hε
    simp only [BC.Value.substLifetimes, BC.LftVar.map_rename_bind] at ih ⊢
    exact .resBorrow rfl ih
  case fResLoan =>
    intros; rename_i hτ _ _ ihc ihf σ _ Γ' ε' hΓ' hε
    subst hτ
    have ihc := ihc σ Γ' ε' hΓ' hε
    have ihf := ihf σ Γ' ε' hΓ' hε
    simp only [BC.Value.substLifetimes, BC.LftVar.map_rename_bind] at ihc ihf ⊢
    exact .resLoan rfl ihc ihf
  case fAdt =>
    intros; rename_i hτ hd hlenα hlenτ hlft _ hbc ih σ _ Γ' ε' hΓ' hε
    subst hτ
    simp only [BC.Value.substLifetimes, BC.LftVar.map_map_ofOpt_rename]
    refine .adt rfl hd (by simpa only [List.length_map] using hlenα)
      (by simpa only [List.length_map] using hlenτ)
      (hΓ' ▸ BC.AdtLftForgettable.substLifetimes σ hlft) (fun j hj hC => ?_)
      (fun j hj hne hC hg => ?_)
    · have harg := ih j (by simpa using hj) hC σ Γ' ε' hΓ' hε
      simp only [Finset.image_empty] at harg
      simpa only [List.getElem_map] using harg
    · have harg := (hbc j (by simpa using hj) (fun h => hne (by subst h; exact hε)) hC hg).substLifetimesR σ
      rw [hΓ']; simpa only [List.getElem_map, Finset.image_empty] using harg
  case fCons =>
    intros; rename_i hτ hd hlenτ hn hlenυ _ ih σ _ Γ' ε' hΓ' hε
    subst hτ
    simp only [BC.Value.substLifetimes]
    refine .cons rfl hd (by simpa only [List.length_map] using hlenτ) hn
      (by simpa only [List.length_map] using hlenυ) (fun k hk => ?_)
    have hfield := ih k (by simpa using hk) σ Γ' ε' hΓ' hε
    simpa only [List.getElem_map] using hfield
  case fStruct =>
    intros; rename_i hτ hd hlenα hlenτ hone hτf _ ih σ _ Γ' ε' hΓ' hε
    subst hτ
    simp only [BC.Value.substLifetimes, BC.LftVar.map_map_ofOpt_rename]
    refine .struct rfl hd (by simpa only [List.length_map] using hlenα)
      (by simpa only [List.length_map] using hlenτ) hone
      (BC.TypeDecl.fieldTypes_substLifetimes (σ := σ) hτf) (fun k hk => ?_)
    have hfield := ih k (by simpa using hk) σ Γ' ε' hΓ' hε
    simpa only [List.getElem_map] using hfield
  case fSymbolic =>
    intros; rename_i hτ σ _ Γ' ε' hΓ' hε
    subst hτ
    simp only [BC.Value.substLifetimes]
    exact .symbolic rfl
  case fIfThenElse =>
    intros; rename_i hτ _ _ ih₀ ih₁ σ _ Γ' ε' hΓ' hε
    subst hτ
    simp only [BC.Value.substLifetimes]
    exact .ifThenElse rfl (ih₀ σ Γ' ε' hΓ' hε) (ih₁ σ Γ' ε' hΓ' hε)

/-- **Renaming `⊢_G^ε ≤`** along a permutation, at every polarity (the protection context of
    `−Γ_b` and the enclosing shared-loan set are renamed too). -/
theorem SubtypeMixed.substLifetimes_pol {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {G : Finset BC.Lifetime} {ε : Polarity} {Α : BC.LftSet} {τ τ' : BC.Value}
    (h : SubtypeMixed D Δ Γ G ε Α τ τ')
    (σ : BC.Lifetime → BC.Lifetime) [LftRenaming σ] {Γ' : LftCtx} {ε' : Polarity}
    (hΓ' : Γ'.toLftCtx = BC.LftCtx.substLifetimes σ Γ.toLftCtx)
    (hε : Polarity.RenameRel σ ε ε') :
    SubtypeMixed D Δ Γ' (G.image σ) ε' (Α.image (Option.map σ)) (τ.substLifetimes σ)
      (τ'.substLifetimes σ) :=
  renameBlock.1 h σ Γ' ε' hΓ' hε

/-- **Renaming `⊢_G^ε,inside ≤ ⊥`** along a permutation, at every polarity. -/
theorem ForgettableMixed.substLifetimes_pol {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {G : Finset BC.Lifetime} {ε : Polarity} {Α : BC.LftSet} {inside : Bool} {τ : BC.Value}
    (h : ForgettableMixed D Δ Γ G ε Α inside τ)
    (σ : BC.Lifetime → BC.Lifetime) [LftRenaming σ] {Γ' : LftCtx} {ε' : Polarity}
    (hΓ' : Γ'.toLftCtx = BC.LftCtx.substLifetimes σ Γ.toLftCtx)
    (hε : Polarity.RenameRel σ ε ε') :
    ForgettableMixed D Δ Γ' (G.image σ) ε' (Α.image (Option.map σ)) inside
      (τ.substLifetimes σ) :=
  renameBlock.2 h σ Γ' ε' hΓ' hε

/-- **Renaming `⊢_G ≤`** along a permutation (the enclosing shared-loan set is renamed
    too). -/
theorem SubtypeMixed.substLifetimes {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {G : Finset BC.Lifetime} {Α : BC.LftSet} {τ τ' : BC.Value}
    (h : SubtypeMixed D Δ Γ G .circ Α τ τ')
    (σ : BC.Lifetime → BC.Lifetime) [LftRenaming σ] {Γ' : LftCtx}
    (hΓ' : Γ'.toLftCtx = BC.LftCtx.substLifetimes σ Γ.toLftCtx) :
    SubtypeMixed D Δ Γ' (G.image σ) .circ (Α.image (Option.map σ)) (τ.substLifetimes σ)
      (τ'.substLifetimes σ) :=
  renameBlock.1 h σ Γ' .circ hΓ' rfl

/-- **Renaming `⊢_G^inside ≤ ⊥`** along a permutation. -/
theorem ForgettableMixed.substLifetimes {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {G : Finset BC.Lifetime} {Α : BC.LftSet} {inside : Bool} {τ : BC.Value}
    (h : ForgettableMixed D Δ Γ G .circ Α inside τ)
    (σ : BC.Lifetime → BC.Lifetime) [LftRenaming σ] {Γ' : LftCtx}
    (hΓ' : Γ'.toLftCtx = BC.LftCtx.substLifetimes σ Γ.toLftCtx) :
    ForgettableMixed D Δ Γ' (G.image σ) .circ (Α.image (Option.map σ)) inside
      (τ.substLifetimes σ) :=
  renameBlock.2 h σ Γ' .circ hΓ' rfl

end BorrowCheck.LLBCA

end
