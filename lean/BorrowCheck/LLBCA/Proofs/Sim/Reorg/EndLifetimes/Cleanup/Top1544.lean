module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.Shield540
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldPassFF509b
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.DeadGoodPath256
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.LandingSiteAbs
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.WalkDesc404

/-!
# TOP-1: the first absorber of the innermost fold's own typing, with its index (round m544B)

`reports/bc3-wB-m544.md`; T3 of `reports/bc3-wI-m535.md` at one level. The loan-aware descent of a
fold field's own trans-free typing along the trigger's path (`BC.SubtypeTF.coreDesc_m509B`) records the
congruent descent as a certificate (`BC.CDC_m521B`) with its INDEX. Here:

* `BC.CDC_m521B.gpath_m544`: the certificate's target node is reached from the field type by a
  transparent path (`BC.Ty.GPath_m256A`), so a dead-good field type is dead-good there;
* `BC.Ty.HUC_m544`: every hidden lifetime of a type is SHIELDED for the trigger's initial lifetime
  (`Env.Shielded_m536C`); `BC.CDC_m521B.good_m544`: along the certificate a GOOD index
  (`BC.LftSet.Good_m536C`) stays good and the target stays `HUC` (the shared-loan regions the descent
  inserts are lifetimes of the target);
* `BC.SubtypeTF.nodeMB_m544`: the node judgement at a mutable borrow, its target-side loan layers
  peeled (Subtype-MutableLoan-Right, -SharedLoan-Right, -ReservedLoan-Right, -ReservedBorrow-Right),
  is Subtype-Refl, the congruence, a forgetting rule (Subtype-Bot, a Dead-Right rule) or
  Subtype-MutableLoan-RightForget.

Proof-only; no rule, invariant or definition of the simulation is changed.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx}

/-! ### The certificate's target is a transparent image of the field type -/

/-- **The target node of a congruent descent certificate is a transparent image of the target**
    (round m544B): every congruence step of `BC.CDC_m521B` is a `BC.Ty.GPath_m256A` step of the
    target (a loan congruence and a target peel consume no path element of the image; Cons-Adt has
    no existentials). -/
theorem BC.CDC_m521B.gpath_m544 {Δ : BC.TyVarCtx} {ok : Option Lifetime → Prop} {Γ : BC.LftCtx}
    {Α Α' : BC.LftSet} {σ τ N t : BC.Ty} {P : BC.PathElems}
    (h : BC.CDC_m521B D Δ Γ Α σ τ P N t Α') : ∃ P', BC.Ty.GPath_m256A D ok τ P' t := by
  induction h with
  | nil => exact ⟨[], .nil⟩
  | mlr _ ih =>
      obtain ⟨P', h⟩ := ih
      exact ⟨P', .mutLoan h⟩
  | slr _ ih =>
      obtain ⟨P', h⟩ := ih
      exact ⟨P', .shrLoan h⟩
  | resLoanR _ _ _ _ _ _ ih =>
      obtain ⟨P', h⟩ := ih
      exact ⟨P', .resLoan h⟩
  | resBorrowR _ _ ih =>
      obtain ⟨P', h⟩ := ih
      exact ⟨P', .resBorrow h⟩
  | box _ ih =>
      obtain ⟨P', h⟩ := ih
      exact ⟨.deref :: P', .box h⟩
  | mutBorrow _ _ _ _ ih =>
      obtain ⟨P', h⟩ := ih
      exact ⟨.deref :: P', .mutBorrow h⟩
  | tuple _ hτ _ _ _ ih =>
      obtain ⟨P', h⟩ := ih
      exact ⟨.field _ :: P', .tuple hτ h⟩
  | cons _ hτ _ _ _ _ _ _ ih =>
      obtain ⟨P', h⟩ := ih
      exact ⟨.field _ :: P', .cons hτ h⟩
  | consVariants _ _ _ hlk _ _ _ hτ _ ih =>
      obtain ⟨P', h⟩ := ih
      exact ⟨.field _ :: P', .variants hlk hτ h⟩
  | consAdt _ hT _ _ _ _ _ hex hf _ _ _ hτ _ ih =>
      obtain ⟨P', h⟩ := ih
      rw [← hf, ← BC.TypeDecl.fieldTypes_of_ctorExists_nil hex _ _ []] at hτ
      exact ⟨_, .adt (γs := []) hT (by rw [hex]; rfl) (by simp) hτ h⟩
  | variants _ _ _ _ hst _ _ ih =>
      obtain ⟨P', h⟩ := ih
      rcases hst with ⟨τs', V', υs', rfl, hl, hk⟩ | ⟨T_d, αs', τs', rfl, hT, hex, hF⟩ |
        ⟨τs', υs', rfl, hk⟩
      · exact ⟨.field _ :: P', .variants hl hk h⟩
      · rw [← BC.TypeDecl.fieldTypes_of_ctorExists_nil hex _ _ []] at hF
        exact ⟨_, .adt (γs := []) hT (by rw [hex]; rfl) (by simp) hF h⟩
      · exact ⟨.field _ :: P', .cons hk h⟩
  | ite0 _ _ ih =>
      obtain ⟨P', h⟩ := ih
      exact ⟨P', .ite0 h⟩
  | ite1 _ _ ih =>
      obtain ⟨P', h⟩ := ih
      exact ⟨P', .ite1 h⟩
  | mutLoan _ _ ih =>
      obtain ⟨P', h⟩ := ih
      exact ⟨P', .mutLoan h⟩
  | shrLoan _ _ ih =>
      obtain ⟨P', h⟩ := ih
      exact ⟨P', .shrLoan h⟩
  | subsumed _ _ _ ih => exact ih
  | mutDeadLeft _ _ ih => exact ih
  | shrDeadLeft _ _ ih => exact ih

/-! ### Shielded types and good indices along the certificate -/

/-- Proof-only (round m544B): **every hidden lifetime of `τ` is shielded** for `α₀`
    (`Env.Shielded_m536C`: no anchor pair ends in it, it is neither `α₀` nor in `α₀`'s chain). -/
def BC.Ty.HUC_m544 (Ω : Env) (α₀ : Lifetime) (τ : BC.Ty) : Prop :=
  ∀ x ∈ τ.lifetimes, x ∈ Ω.hidden → Env.Shielded_m536C Ω α₀ x

/-- `HUC` goes to a type with fewer lifetimes. -/
theorem BC.Ty.HUC_m544.sub {Ω : Env} {α₀ : Lifetime} {τ σ : BC.Ty}
    (h : BC.Ty.HUC_m544 Ω α₀ τ) (hs : ∀ x ∈ σ.lifetimes, x ∈ τ.lifetimes) :
    BC.Ty.HUC_m544 Ω α₀ σ :=
  fun x hx hh => h x (hs x hx) hh

/-- A good index stays good when a lifetime of a `HUC` type is inserted. -/
theorem BC.LftSet.Good_m536C.insert_m544 {Ω : Env} {α₀ : Lifetime} {Α : BC.LftSet}
    {β : Option Lifetime} (h : BC.LftSet.Good_m536C Ω α₀ Α)
    (hβ : ∀ x, β = some x → x ∈ Ω.hidden → Env.Shielded_m536C Ω α₀ x) :
    BC.LftSet.Good_m536C Ω α₀ (insert β Α) := by
  intro x hx hh
  rcases Finset.mem_insert.mp hx with he | hx
  · exact hβ x he.symm hh
  · exact h x hx hh

/-- The free lifetimes of a coerced optional lifetime. -/
theorem BC.LftVar.mem_freeLifetimes_coe_m544 {β : Option Lifetime} {x : Lifetime} (h : β = some x) :
    x ∈ BC.LftVar.freeLifetimes (β : Option BC.LftVar) := by
  subst h
  simp

/-- **Along a congruent descent certificate a good index stays good and the target stays `HUC`**
    (round m544B): the index is changed only by a source borrow's filter (`BC.LftSet.filterLe_good_m536C`)
    and by inserting the region of a TARGET shared loan, a lifetime of the target. -/
theorem BC.CDC_m521B.good_m544 {Δ : BC.TyVarCtx} {Γ₀ : BC.LftCtx} {Ω : Env}
    (hnl : ∀ x ∈ Ω.hidden, x ∉ Γ₀.live) (hhw : Ω.hidden.toFinset ∩ Γ₀.lifetimes = ∅)
    {α₀ : Lifetime} {Γ : BC.LftCtx} (hΓ : Γ = Env.hctx Γ₀ Ω)
    {Α Α' : BC.LftSet} {σ τ N t : BC.Ty} {P : BC.PathElems}
    (h : BC.CDC_m521B D Δ Γ Α σ τ P N t Α') :
    BC.Ty.HUC_m544 Ω α₀ τ → BC.LftSet.Good_m536C Ω α₀ Α →
      BC.LftSet.Good_m536C Ω α₀ Α' ∧ BC.Ty.HUC_m544 Ω α₀ t := by
  induction h with
  | nil => exact fun hu hg => ⟨hg, hu⟩
  | mlr _ ih =>
      intro hu hg
      exact ih (hu.sub fun x hx => by simp only [BC.Ty.lifetimes]; exact Finset.mem_union_right _ hx)
        hg
  | slr _ ih =>
      intro hu hg
      refine ih (hu.sub fun x hx => by simp only [BC.Ty.lifetimes]; exact Finset.mem_union_right _ hx)
        (hg.insert_m544 fun x hx hh => hu x ?_ hh)
      simp only [BC.Ty.lifetimes]
      exact Finset.mem_union_left _ (BC.LftVar.mem_freeLifetimes_coe_m544 hx)
  | resLoanR _ _ _ _ _ _ ih =>
      intro hu hg
      refine ih (hu.sub fun x hx => ?_) hg
      simp only [BC.Ty.lifetimes, Finset.mem_union] at hx ⊢
      tauto
  | resBorrowR _ _ ih =>
      intro hu hg
      refine ih (hu.sub fun x hx => ?_) hg
      simp only [BC.Ty.lifetimes, Finset.mem_union] at hx ⊢
      tauto
  | box _ ih =>
      intro hu hg
      exact ih (hu.sub fun x hx => by simpa only [BC.Ty.lifetimes] using hx) hg
  | mutBorrow _ _ _ _ ih =>
      intro hu hg
      subst hΓ
      refine ih (hu.sub fun x hx => ?_) (BC.LftSet.filterLe_good_m536C hnl hhw _ hg)
      simp only [BC.Ty.lifetimes, Finset.mem_union]
      exact .inr hx
  | tuple _ hτ _ _ _ ih =>
      intro hu hg
      refine ih (hu.sub fun x hx => ?_) hg
      simp only [BC.Ty.lifetimes]
      exact mem_foldl_union_lifetimes.mpr (.inr ⟨_, List.mem_of_getElem? hτ, hx⟩)
  | cons _ hτ _ _ _ _ _ _ ih =>
      intro hu hg
      refine ih (hu.sub fun x hx => ?_) hg
      simp only [BC.Ty.lifetimes]
      exact mem_foldl_union_lifetimes.mpr (.inr ⟨_, List.mem_of_getElem? hτ, hx⟩)
  | consVariants _ _ _ hlk _ _ _ hτ _ ih =>
      intro hu hg
      refine ih (hu.sub fun x hx => ?_) hg
      exact BC.Ty.mem_lifetimes_variants.mpr
        ⟨_, BC.Variants.lookup_mem hlk, _, List.mem_of_getElem? hτ, hx⟩
  | consAdt _ _ _ _ _ _ _ hex hf _ _ _ hτ _ ih =>
      intro hu hg
      refine ih (hu.sub fun x hx => ?_) hg
      rw [← hf, ← BC.TypeDecl.fieldTypes_of_ctorExists_nil hex _ _ []] at hτ
      rcases ABS.mem_fieldTypes_lifetimes hτ hx with h | h
      · exact h
      · simp at h
  | variants _ _ _ _ hst _ _ ih =>
      intro hu hg
      exact ih (hu.sub fun x hx => hst.lifetimes_subset hx) hg
  | ite0 _ _ ih =>
      intro hu hg
      refine ih (hu.sub fun x hx => ?_) hg
      simp only [BC.Ty.lifetimes, Finset.mem_union]
      exact .inl hx
  | ite1 _ _ ih =>
      intro hu hg
      refine ih (hu.sub fun x hx => ?_) hg
      simp only [BC.Ty.lifetimes, Finset.mem_union]
      exact .inr hx
  | mutLoan _ _ ih =>
      intro hu hg
      exact ih (hu.sub fun x hx => by simp only [BC.Ty.lifetimes]; exact Finset.mem_union_right _ hx)
        hg
  | shrLoan _ _ ih =>
      intro hu hg
      refine ih (hu.sub fun x hx => by simp only [BC.Ty.lifetimes]; exact Finset.mem_union_right _ hx)
        (hg.insert_m544 fun x hx hh => hu x ?_ hh)
      simp only [BC.Ty.lifetimes]
      exact Finset.mem_union_left _ (BC.LftVar.mem_freeLifetimes_coe_m544 hx)
  | subsumed _ _ _ ih => exact ih
  | mutDeadLeft _ _ ih => exact ih
  | shrDeadLeft _ _ ih => exact ih

/-! ### The node judgement at a mutable borrow, its target layers peeled -/

/-- Proof-only (round m544B): **the core rule of a node judgement at a mutable-borrow source**
    `&a mut (p | c) ≤ t₁` (its target-side loan layers already peeled): a forgetting rule (Subtype-Bot,
    Subtype-MutableBorrow-Dead-Right, Subtype-SharedBorrow-Dead-Right: the source forgettable outside,
    compatible with the target); Subtype-MutableLoan-RightForget; Subtype-Refl; or the congruence
    Subtype-MutableBorrow. -/
def BC.SubtypeTF.NodeMBCore_m544 (D : BC.DeclCtx) (Δ : BC.TyVarCtx) (Γ : BC.LftCtx)
    (Α₁ : BC.LftSet) (a : Option Lifetime) (p c t₁ : BC.Ty) : Prop :=
  (BC.Forgettable D Δ Γ Α₁ false (.mutBorrow a p c) ∧
    ((∃ A, t₁ = .bot A ∧ BC.Compat D A (.mutBorrow a p c) ∧ A.WellFormed D Δ) ∨
      (∃ (β : Option Lifetime) (p' c' : BC.Ty), t₁ = .mutBorrow β p' c' ∧ BC.LftDead Γ β ∧
        BC.Compat D p' c' ∧ BC.Compat D (.mutBorrow a p c) t₁) ∨
      (∃ (β : Option Lifetime) (τ' : BC.Ty), t₁ = .shrBorrow β τ' ∧ BC.LftDead Γ β ∧
        BC.Compat D (.mutBorrow a p c) t₁))) ∨
  (∃ (ρ : Option Lifetime) (τ' : BC.Ty), t₁ = .mutLoan ρ τ' ∧ ¬ BC.LftDead Γ ρ ∧
    BC.SubtypeTF D Δ (Γ.killOpt ρ) Α₁ (.mutBorrow a p c) τ' ∧
    BC.Forgettable D Δ Γ Α₁ true (.mutBorrow a p c)) ∨
  t₁ = .mutBorrow a p c ∨
  (∃ (β : Option Lifetime) (P C : BC.Ty), t₁ = .mutBorrow β P C ∧ BC.LftGe Γ a β ∧
    BC.SubtypeTF D Δ Γ ∅ P p ∧ BC.SubtypeTF D Δ Γ (BC.LftSet.filterLe Γ a Α₁) c C)

/-- **The node judgement at a mutable borrow** (round m544B): a trans-free `&a mut (p | c) ≤ t`, its
    target-side loan layers peeled (Subtype-MutableLoan-Right, -SharedLoan-Right, -ReservedLoan-Right,
    -ReservedBorrow-Right; `BC.Ty.GPath_m256A` steps consuming no path element, the index extended by
    the shared loans' regions), ends at a core rule (`BC.SubtypeTF.NodeMBCore_m544`); every judgement
    below the peeled target rebuilds `≤ t`. Induction on the target's size. -/
theorem BC.SubtypeTF.nodeMB_m544 {Δ : BC.TyVarCtx} {Γ : BC.LftCtx} (Ω : Env) (α₀ : Lifetime)
    (ok : Option Lifetime → Prop) {a : Option Lifetime} {p c : BC.Ty} :
    ∀ (n : Nat) {t : BC.Ty} {Α : BC.LftSet}, t.size < n →
      BC.SubtypeTF D Δ Γ Α (.mutBorrow a p c) t →
      ∃ (t₁ : BC.Ty) (Α₁ : BC.LftSet),
        (∀ s, BC.SubtypeTF D Δ Γ Α₁ s t₁ → BC.SubtypeTF D Δ Γ Α s t) ∧
        BC.Ty.GPath_m256A D ok t [] t₁ ∧ BC.Ty.TPeel_m404B t t₁ ∧
        (BC.LftSet.Good_m536C Ω α₀ Α → BC.Ty.HUC_m544 Ω α₀ t →
          BC.LftSet.Good_m536C Ω α₀ Α₁ ∧ BC.Ty.HUC_m544 Ω α₀ t₁) ∧
        BC.SubtypeTF.NodeMBCore_m544 D Δ Γ Α₁ a p c t₁
  | 0, _, _, hn, _ => absurd hn (Nat.not_lt_zero _)
  | n + 1, t, Α, hn, h => by
      have here : BC.SubtypeTF.NodeMBCore_m544 D Δ Γ Α a p c t →
          ∃ (t₁ : BC.Ty) (Α₁ : BC.LftSet),
            (∀ s, BC.SubtypeTF D Δ Γ Α₁ s t₁ → BC.SubtypeTF D Δ Γ Α s t) ∧
            BC.Ty.GPath_m256A D ok t [] t₁ ∧ BC.Ty.TPeel_m404B t t₁ ∧
            (BC.LftSet.Good_m536C Ω α₀ Α → BC.Ty.HUC_m544 Ω α₀ t →
              BC.LftSet.Good_m536C Ω α₀ Α₁ ∧ BC.Ty.HUC_m544 Ω α₀ t₁) ∧
            BC.SubtypeTF.NodeMBCore_m544 D Δ Γ Α₁ a p c t₁ :=
        fun hc => ⟨t, Α, fun _ hs => hs, .nil, .refl, fun hg hu => ⟨hg, hu⟩, hc⟩
      cases h with
      | refl he => exact here (.inr (.inr (.inl he.symm)))
      | mutBorrow h0 h1 hge hp hc _ =>
          subst h1
          injection h0 with e0 e1 e2
          simp only [BC.LftVar.monadLift_inj] at e0
          subst e0 e1 e2
          exact here (.inr (.inr (.inr ⟨_, _, _, rfl, hge, hp, hc⟩)))
      | bot h0 h1 hf hcb hwb =>
          subst h0 h1
          exact here (.inl ⟨hf, .inl ⟨_, rfl, hcb, hwb⟩⟩)
      | mutBorrowDeadRight h1 hd hf hpc hcm =>
          subst h1
          exact here (.inl ⟨hf, .inr (.inl ⟨_, _, _, rfl, hd, hpc, hcm⟩)⟩)
      | shrBorrowDeadRight h1 hd hf hcm =>
          subst h1
          exact here (.inl ⟨hf, .inr (.inr ⟨_, _, rfl, hd, hcm⟩)⟩)
      | mutLoanRightForget h0 h1 hk hf =>
          subst h0 h1
          rename_i ρ τ'
          by_cases hd : BC.LftDead Γ ρ
          · /- at a dead region RightForget is the peel Subtype-MutableLoan-Right -/
            rw [BC.LftCtx.kill_eq_of_dead hd] at hk
            obtain ⟨t₁, Α₁, hreb, hgp, htp, hgood, hcore⟩ :=
              BC.SubtypeTF.nodeMB_m544 Ω α₀ ok n (by simp only [BC.Ty.size] at hn; omega) hk
            refine ⟨t₁, Α₁, fun s hs => .mutLoanRight rfl rfl (hreb s hs), .mutLoan hgp, .mutLoan htp,
              fun hg hu => hgood hg (hu.sub fun x hx => ?_), hcore⟩
            simp only [BC.Ty.lifetimes]
            exact Finset.mem_union_right _ hx
          · exact here (.inr (.inl ⟨_, _, rfl, hd, hk, hf⟩))
      | mutLoanRight h0 h1 h' =>
          subst h0 h1
          obtain ⟨t₁, Α₁, hreb, hgp, htp, hgood, hcore⟩ :=
            BC.SubtypeTF.nodeMB_m544 Ω α₀ ok n (by simp only [BC.Ty.size] at hn; omega) h'
          refine ⟨t₁, Α₁, fun s hs => .mutLoanRight rfl rfl (hreb s hs), .mutLoan hgp, .mutLoan htp,
            fun hg hu => hgood hg (hu.sub fun x hx => ?_), hcore⟩
          simp only [BC.Ty.lifetimes]
          exact Finset.mem_union_right _ hx
      | shrLoanRight h0 h1 h' =>
          subst h0 h1
          obtain ⟨t₁, Α₁, hreb, hgp, htp, hgood, hcore⟩ :=
            BC.SubtypeTF.nodeMB_m544 Ω α₀ ok n (by simp only [BC.Ty.size] at hn; omega) h'
          refine ⟨t₁, Α₁, fun s hs => .shrLoanRight rfl rfl (hreb s hs), .shrLoan hgp, .shrLoan htp,
            fun hg hu => hgood (hg.insert_m544 fun x hx hh => hu x ?_ hh)
              (hu.sub fun x hx => ?_), hcore⟩
          · simp only [BC.Ty.lifetimes]
            exact Finset.mem_union_left _ (BC.LftVar.mem_freeLifetimes_coe_m544 hx)
          · simp only [BC.Ty.lifetimes]
            exact Finset.mem_union_right _ hx
      | resLoanRight h1 hd hc₁ hc₂ h' hw₁ hw₂ =>
          subst h1
          obtain ⟨t₁, Α₁, hreb, hgp, htp, hgood, hcore⟩ :=
            BC.SubtypeTF.nodeMB_m544 Ω α₀ ok n (by simp only [BC.Ty.size] at hn ⊢; omega) h'
          refine ⟨t₁, Α₁, fun s hs => .resLoanRight rfl hd hc₁ hc₂ (hreb s hs) hw₁ hw₂, .resLoan hgp,
            .resLoan htp, fun hg hu => hgood hg (hu.sub fun x hx => ?_), hcore⟩
          simp only [BC.Ty.lifetimes, Finset.mem_union] at hx ⊢
          tauto
      | resBorrowRight h1 h' hw =>
          subst h1
          obtain ⟨t₁, Α₁, hreb, hgp, htp, hgood, hcore⟩ :=
            BC.SubtypeTF.nodeMB_m544 Ω α₀ ok n (by simp only [BC.Ty.size] at hn ⊢; omega) h'
          refine ⟨t₁, Α₁, fun s hs => .resBorrowRight rfl (hreb s hs) hw, .resBorrow hgp,
            .resBorrow htp, fun hg hu => hgood hg (hu.sub fun x hx => ?_), hcore⟩
          simp only [BC.Ty.lifetimes, Finset.mem_union] at hx ⊢
          tauto
      | _ => subst_vars; contradiction

/-- **A live lifetime below a hidden unprotected one is hidden and unshielded** (round m544B): were
    it shielded (or not hidden), the singleton index it forms would be good, so its own filter would
    be empty (`BC.LftSet.filterLe_shield_m536C`); but a live lifetime is in its own filter. -/
theorem BC.LftLe.live_unshielded_m544 {Γ : BC.LftCtx} {Ω : Env}
    (hnl : ∀ x ∈ Ω.hidden, x ∉ Γ.live) (hhw : Ω.hidden.toFinset ∩ Γ.lifetimes = ∅)
    {α₀ : Lifetime} (hα₀ : α₀ ∈ Ω.hidden) (hap : α₀ ∉ Env.prot Γ Ω) {b : Option Lifetime}
    (hle : BC.LftLe (Env.hctx Γ Ω) b (some α₀)) (hnd : ¬ BC.LftDead (Env.hctx Γ Ω) b)
    (hsh : ∀ x, b = some x → x ∈ Ω.hidden → Env.Shielded_m536C Ω α₀ x) : False := by
  have hgood : BC.LftSet.Good_m536C Ω α₀ ({b} : BC.LftSet) := fun x hx hh =>
    hsh x (Finset.mem_singleton.mp hx).symm hh
  have hemp := BC.LftSet.filterLe_shield_m536C hnl hhw hα₀ hap hle hgood
  obtain ⟨x, rfl⟩ : ∃ x, b = some x := by
    cases b with
    | none => exact absurd (.emptyDead rfl) hnd
    | some x => exact ⟨x, rfl⟩
  have hxl : x ∈ (Env.hctx Γ Ω).live := by
    by_contra hn
    exact hnd (.dead rfl hn)
  have hmem : some x ∈ BC.LftSet.filterLe (Env.hctx Γ Ω) (some x) ({some x} : BC.LftSet) := by
    unfold BC.LftSet.filterLe
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_singleton, Option.some.injEq]
    exact ⟨x, ⟨hxl, .refl, x, rfl, .refl⟩, rfl⟩
  rw [hemp] at hmem
  exact Finset.notMem_empty _ hmem

/-- **A path through loans crosses no live reservation** (round m544B): a `.loan` step of a
    `Value.SLPathFP` path enters a fake mutable loan or a shared loan. -/
theorem Value.SLPathFP.not_liveRes_m544 {v : Value} {R : PathElems} {R' : BC.PathElems}
    (h : v.SLPathFP R R') :
    ∀ {R₁ R₂ : PathElems} {u : Value}, R = R₁ ++ .loan :: R₂ → Read v R₁ u → ¬ u.IsLiveRes := by
  induction h with
  | nil =>
      intro R₁ R₂ u hR
      simp at hR
  | box _ ih =>
      intro R₁ R₂ u hR hr
      cases R₁ with
      | nil => cases hR
      | cons e R₁ =>
          simp only [List.cons_append, List.cons.injEq] at hR
          obtain ⟨rfl, hR⟩ := hR
          obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hr
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          exact ih hR hcr
  | mutBorrow _ ih =>
      intro R₁ R₂ u hR hr
      cases R₁ with
      | nil => cases hR
      | cons e R₁ =>
          simp only [List.cons_append, List.cons.injEq] at hR
          obtain ⟨rfl, hR⟩ := hR
          obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hr
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          exact ih hR hcr
  | tuple hget _ ih =>
      intro R₁ R₂ u hR hr
      cases R₁ with
      | nil => cases hR
      | cons e R₁ =>
          simp only [List.cons_append, List.cons.injEq] at hR
          obtain ⟨rfl, hR⟩ := hR
          obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hr
          simp only [Value.childAt, hget, Option.some.injEq] at hc
          subst hc
          exact ih hR hcr
  | adt hget _ ih =>
      intro R₁ R₂ u hR hr
      cases R₁ with
      | nil => cases hR
      | cons e R₁ =>
          simp only [List.cons_append, List.cons.injEq] at hR
          obtain ⟨rfl, hR⟩ := hR
          obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hr
          simp only [Value.childAt, hget, Option.some.injEq] at hc
          subst hc
          exact ih hR hcr
  | variants _ hget _ ih =>
      intro R₁ R₂ u hR hr
      cases R₁ with
      | nil => cases hR
      | cons e R₁ =>
          simp only [List.cons_append, List.cons.injEq] at hR
          obtain ⟨rfl, hR⟩ := hR
          obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hr
          simp only [Value.childAt, hget, Option.some.injEq] at hc
          subst hc
          exact ih hR hcr
  | fakeMutLoan _ ih =>
      intro R₁ R₂ u hR hr
      cases R₁ with
      | nil =>
          cases Read.det hr (.base rfl rfl)
          simp [Value.IsLiveRes]
      | cons e R₁ =>
          simp only [List.cons_append, List.cons.injEq] at hR
          obtain ⟨rfl, hR⟩ := hR
          obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hr
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          exact ih hR hcr
  | shrLoanVis _ ih =>
      intro R₁ R₂ u hR hr
      cases R₁ with
      | nil =>
          cases Read.det hr (.base rfl rfl)
          simp [Value.IsLiveRes]
      | cons e R₁ =>
          simp only [List.cons_append, List.cons.injEq] at hR
          obtain ⟨rfl, hR⟩ := hR
          obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hr
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          exact ih hR hcr
  | shrLoanHid _ ih =>
      intro R₁ R₂ u hR hr
      cases R₁ with
      | nil =>
          cases Read.det hr (.base rfl rfl)
          simp [Value.IsLiveRes]
      | cons e R₁ =>
          simp only [List.cons_append, List.cons.injEq] at hR
          obtain ⟨rfl, hR⟩ := hR
          obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hr
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          exact ih hR hcr
  | iteT _ ih =>
      intro R₁ R₂ u hR hr
      cases R₁ with
      | nil => cases hR
      | cons e R₁ =>
          simp only [List.cons_append, List.cons.injEq] at hR
          obtain ⟨rfl, hR⟩ := hR
          obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hr
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          exact ih hR hcr
  | iteF _ ih =>
      intro R₁ R₂ u hR hr
      cases R₁ with
      | nil => cases hR
      | cons e R₁ =>
          simp only [List.cons_append, List.cons.injEq] at hR
          obtain ⟨rfl, hR⟩ := hR
          obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hr
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          exact ih hR hcr

/-! ### The certificate's target is the landing walk's image (up to target peels) -/

/-- Proof-only (round m544B): **the image of a target `t` reached at the value path `Pv` from the
    type `τ` of `v`** (`WDImg_m404B` without its lost-image disjunct): at the node itself `t` is a
    peel of `τ`; below it some `Value.StructAtD D true` image of `τ` at `Pv` peels to `t`. -/
def Value.WImg_m544 (D : BC.DeclCtx) (v : Value) (τ : BC.Ty) (Pv : PathElems) (t : BC.Ty) : Prop :=
  (Pv = [] → BC.Ty.TPeel_m404B τ t) ∧
    (Pv ≠ [] → ∃ X, Value.StructAtD D true v τ Pv X ∧ BC.Ty.TPeel_m404B X t)

namespace Value.WImg_m544

variable {v : Value} {Pv : PathElems} {t : BC.Ty}

theorem toWDImg {τ : BC.Ty} (h : Value.WImg_m544 D v τ Pv t) : WDImg_m404B D v τ Pv t := .inl h

theorem mutLoan {ρ : Option BC.LftVar} {τ' : BC.Ty} (h : Value.WImg_m544 D v τ' Pv t) :
    Value.WImg_m544 D v (.mutLoan ρ τ') Pv t :=
  ⟨fun hP => .mutLoan (h.1 hP), fun hP => (h.2 hP).imp fun _ ⟨hs, hp⟩ => ⟨.tyMutLoan rfl hs, hp⟩⟩

theorem shrLoan {ρ : Option BC.LftVar} {τ' : BC.Ty} (h : Value.WImg_m544 D v τ' Pv t) :
    Value.WImg_m544 D v (.shrLoan ρ τ') Pv t :=
  ⟨fun hP => .shrLoan (h.1 hP), fun hP => (h.2 hP).imp fun _ ⟨hs, hp⟩ => ⟨.tyShrLoan rfl hs, hp⟩⟩

theorem resLoan {a b : Option BC.LftVar} {p c f : BC.Ty} (hL : v.LoanSpineAlong false Pv)
    (hn : ¬ v.HoldsLiveRes) (h : Value.WImg_m544 D v (.mutLoan b f) Pv t) :
    Value.WImg_m544 D v (.resLoan a p c b f) Pv t := by
  refine ⟨fun hP => .resLoan (h.1 hP), fun hP => ?_⟩
  obtain ⟨X, hs, hp⟩ := h.2 hP
  obtain ⟨X', hs', ht⟩ := Value.StructAtD.toResLoan_m404B (a := a) (p := p) (c := c) hL hn hs
  exact ⟨X', hs', ht _ hp⟩

theorem resBorrow {a b : Option BC.LftVar} {p f : BC.Ty}
    (h : Value.WImg_m544 D v (.mutBorrow b f p) Pv t) :
    Value.WImg_m544 D v (.resBorrow a p b f) Pv t := by
  refine ⟨fun hP => .resBorrow (h.1 hP), fun hP => ?_⟩
  obtain ⟨X, hs, hp⟩ := h.2 hP
  obtain ⟨X', hs', ht⟩ := Value.StructAtD.toResBorrow_m404B (a := a) hs
  exact ⟨X', hs', ht _ hp⟩

/-- A step of the landing walk from the node `v` into its child. -/
theorem child {c : Value} {e : PathElem} {Pw : PathElems} {τ₀ τ : BC.Ty}
    (step : ∀ X, Value.StructAtD D true c τ₀ Pw X → Value.StructAtD D true v τ (e :: Pw) X)
    (h : Value.WImg_m544 D c τ₀ Pw t) : Value.WImg_m544 D v τ (e :: Pw) t := by
  refine ⟨fun hP => absurd hP (List.cons_ne_nil _ _), fun _ => ?_⟩
  by_cases hPw : Pw = []
  · subst hPw
    exact ⟨τ₀, step _ .nil, h.1 rfl⟩
  · obtain ⟨X, hs, hp⟩ := h.2 hPw
    exact ⟨X, step _ hs, hp⟩

end Value.WImg_m544

/-- **No node of a path through loans ending at a node holding no live reservation holds one**
    (round m544B): each loan node's content is the next node of the path. -/
theorem Value.SLPathFP.noHLR_m544 {v : Value} {R : PathElems} {R' : BC.PathElems}
    (h : v.SLPathFP R R') (hend : ∀ u, Read v R u → ¬ u.HoldsLiveRes) :
    ∀ P₁ P₂ u, R = P₁ ++ P₂ → Read v P₁ u → ¬ u.HoldsLiveRes := by
  induction h with
  | nil =>
      intro P₁ P₂ u hR hr
      obtain ⟨rfl, -⟩ := List.append_eq_nil_iff.mp hR.symm
      exact hend u hr
  | box _ ih =>
      intro P₁ P₂ u hR hr
      cases P₁ with
      | nil =>
          cases Read.det hr (.base rfl rfl)
          simp [Value.HoldsLiveRes]
      | cons e P₁ =>
          simp only [List.cons_append, List.cons.injEq] at hR
          obtain ⟨rfl, hR⟩ := hR
          obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hr
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          exact ih (fun u hu => hend u (Read.cons_iff.mpr ⟨_, rfl, hu⟩)) P₁ P₂ u hR hcr
  | mutBorrow _ ih =>
      intro P₁ P₂ u hR hr
      cases P₁ with
      | nil =>
          cases Read.det hr (.base rfl rfl)
          simp [Value.HoldsLiveRes]
      | cons e P₁ =>
          simp only [List.cons_append, List.cons.injEq] at hR
          obtain ⟨rfl, hR⟩ := hR
          obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hr
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          exact ih (fun u hu => hend u (Read.cons_iff.mpr ⟨_, rfl, hu⟩)) P₁ P₂ u hR hcr
  | tuple hget _ ih =>
      intro P₁ P₂ u hR hr
      cases P₁ with
      | nil =>
          cases Read.det hr (.base rfl rfl)
          simp [Value.HoldsLiveRes]
      | cons e P₁ =>
          simp only [List.cons_append, List.cons.injEq] at hR
          obtain ⟨rfl, hR⟩ := hR
          obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hr
          simp only [Value.childAt, hget, Option.some.injEq] at hc
          subst hc
          exact ih (fun u hu => hend u (Read.cons_iff.mpr ⟨_, by simp [Value.childAt, hget], hu⟩))
            P₁ P₂ u hR hcr
  | adt hget _ ih =>
      intro P₁ P₂ u hR hr
      cases P₁ with
      | nil =>
          cases Read.det hr (.base rfl rfl)
          simp [Value.HoldsLiveRes]
      | cons e P₁ =>
          simp only [List.cons_append, List.cons.injEq] at hR
          obtain ⟨rfl, hR⟩ := hR
          obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hr
          simp only [Value.childAt, hget, Option.some.injEq] at hc
          subst hc
          exact ih (fun u hu => hend u (Read.cons_iff.mpr ⟨_, by simp [Value.childAt, hget], hu⟩))
            P₁ P₂ u hR hcr
  | variants _ hget _ ih =>
      intro P₁ P₂ u hR hr
      cases P₁ with
      | nil =>
          cases Read.det hr (.base rfl rfl)
          simp [Value.HoldsLiveRes]
      | cons e P₁ =>
          simp only [List.cons_append, List.cons.injEq] at hR
          obtain ⟨rfl, hR⟩ := hR
          obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hr
          simp only [Value.childAt, hget, Option.some.injEq] at hc
          subst hc
          exact ih (fun u hu => hend u (Read.cons_iff.mpr ⟨_, by simp [Value.childAt, hget], hu⟩))
            P₁ P₂ u hR hcr
  | fakeMutLoan _ ih =>
      intro P₁ P₂ u hR hr
      have ih' := ih (fun u hu => hend u (Read.cons_iff.mpr ⟨_, rfl, hu⟩))
      cases P₁ with
      | nil =>
          cases Read.det hr (.base rfl rfl)
          simp only [Value.HoldsLiveRes]
          exact ih' [] _ _ rfl (.base rfl rfl)
      | cons e P₁ =>
          simp only [List.cons_append, List.cons.injEq] at hR
          obtain ⟨rfl, hR⟩ := hR
          obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hr
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          exact ih' P₁ P₂ u hR hcr
  | shrLoanVis _ ih =>
      intro P₁ P₂ u hR hr
      have ih' := ih (fun u hu => hend u (Read.cons_iff.mpr ⟨_, rfl, hu⟩))
      cases P₁ with
      | nil =>
          cases Read.det hr (.base rfl rfl)
          simp only [Value.HoldsLiveRes]
          exact ih' [] _ _ rfl (.base rfl rfl)
      | cons e P₁ =>
          simp only [List.cons_append, List.cons.injEq] at hR
          obtain ⟨rfl, hR⟩ := hR
          obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hr
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          exact ih' P₁ P₂ u hR hcr
  | shrLoanHid _ ih =>
      intro P₁ P₂ u hR hr
      have ih' := ih (fun u hu => hend u (Read.cons_iff.mpr ⟨_, rfl, hu⟩))
      cases P₁ with
      | nil =>
          cases Read.det hr (.base rfl rfl)
          simp only [Value.HoldsLiveRes]
          exact ih' [] _ _ rfl (.base rfl rfl)
      | cons e P₁ =>
          simp only [List.cons_append, List.cons.injEq] at hR
          obtain ⟨rfl, hR⟩ := hR
          obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hr
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          exact ih' P₁ P₂ u hR hcr
  | iteT _ ih =>
      intro P₁ P₂ u hR hr
      have ih' := ih (fun u hu => hend u (Read.cons_iff.mpr ⟨_, rfl, hu⟩))
      cases P₁ with
      | nil =>
          cases Read.det hr (.base rfl rfl)
          simp only [Value.HoldsLiveRes]
          exact ih' [] _ _ rfl (.base rfl rfl)
      | cons e P₁ =>
          simp only [List.cons_append, List.cons.injEq] at hR
          obtain ⟨rfl, hR⟩ := hR
          obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hr
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          exact ih' P₁ P₂ u hR hcr
  | iteF _ ih =>
      intro P₁ P₂ u hR hr
      have ih' := ih (fun u hu => hend u (Read.cons_iff.mpr ⟨_, rfl, hu⟩))
      cases P₁ with
      | nil =>
          cases Read.det hr (.base rfl rfl)
          simp only [Value.HoldsLiveRes]
          exact ih' [] _ _ rfl (.base rfl rfl)
      | cons e P₁ =>
          simp only [List.cons_append, List.cons.injEq] at hR
          obtain ⟨rfl, hR⟩ := hR
          obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hr
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          exact ih' P₁ P₂ u hR hcr

/-- Proof-only (round m639A): the target node of a variant's field in a structural target is the
    field type `Value.VFieldTy` of the landing walk's `vField` step. -/
theorem BC.Ty.VariantsFieldStep_m638.vFieldTy_m639 {T : String} {n k : Nat} {τ τ₀ : BC.Ty}
    (h : BC.Ty.VariantsFieldStep_m638 D T n k τ τ₀) : Value.VFieldTy D T n k τ τ₀ := by
  rcases h with ⟨τs', V', υs', rfl, hl, hk⟩ | ⟨T_d, αs', τs', rfl, hT, -, hF⟩ | ⟨τs', υs', rfl, hk⟩
  · exact .variants hl hk
  · exact .adt hT hF
  · exact .cons hk

/-- **The congruent descent certificate's target is the landing walk's image** (round m544B): along a
    path through loans of `v` (BC image `P`) holding no live reservation, the target `t` that a
    certificate of `v.toBC ≤ τ` reaches is, up to target peels, a `Value.StructAtD D true` image of
    `τ` at the value path (`Value.WImg_m544`): each target peel of the certificate is a type-level
    step of the landing walk (`tyMutLoan`, `tyShrLoan`, `tyResLoan` / `resBorrow` via
    `Value.StructAtD.toResLoan_m404B` / `toResBorrow_m404B`), each congruence or source peel a
    value step (a value-level loan step `vLoan` for a loan, a hidden shared loan included).
    Outer induction on the path, inner on the target's size. -/
theorem Value.SLPathFP.cdcImg_m544 {Δ : BC.TyVarCtx} {Γ : BC.LftCtx} {v : Value} {Pv : PathElems}
    {P : BC.PathElems} (hs : v.SLPathFP Pv P) :
    (∀ P₁ P₂ u, Pv = P₁ ++ P₂ → Read v P₁ u → ¬ u.HoldsLiveRes) →
    ∀ (n : Nat) {Α Α' : BC.LftSet} {σ τ N t : BC.Ty}, τ.size < n → v.toBC = σ →
      BC.CDC_m521B D Δ Γ Α σ τ P N t Α' → Value.WImg_m544 D v τ Pv t := by
  induction hs with
  | @nil v =>
      intro hnl n
      induction n with
      | zero => exact fun hn => absurd hn (Nat.not_lt_zero _)
      | succ n ihn =>
          intro Α Α' σ τ N t hn hσ hc
          have hnv : ¬ v.HoldsLiveRes := hnl [] [] v rfl (.base rfl rfl)
          cases hc with
          | nil => exact ⟨fun _ => .refl, fun h => absurd rfl h⟩
          | mlr hc' => exact (ihn (by simp only [BC.Ty.size] at hn; omega) hσ hc').mutLoan
          | slr hc' => exact (ihn (by simp only [BC.Ty.size] at hn; omega) hσ hc').shrLoan
          | resLoanR _ _ _ _ _ hc' =>
              exact (ihn (by simp only [BC.Ty.size] at hn ⊢; omega) hσ hc').resLoan trivial hnv
          | resBorrowR hc' _ =>
              exact (ihn (by simp only [BC.Ty.size] at hn ⊢; omega) hσ hc').resBorrow
  | @box w Pw P' hw ih =>
      intro hnl n
      have hnl' : ∀ P₁ P₂ u, Pw = P₁ ++ P₂ → Read w P₁ u → ¬ u.HoldsLiveRes :=
        fun P₁ P₂ u hP hr => hnl (.deref :: P₁) P₂ u (by simp [hP]) (Read.cons_iff.mpr ⟨w, rfl, hr⟩)
      have hL : (Value.box w).LoanSpineAlong false (.deref :: Pw) := (Value.SLPathFP.box hw).loanSpine
      have hnv : ¬ (Value.box w).HoldsLiveRes := by simp [Value.HoldsLiveRes]
      induction n with
      | zero => exact fun hn => absurd hn (Nat.not_lt_zero _)
      | succ n ihn =>
          intro Α Α' σ τ N t hn hσ hc
          have hσ' : σ = .box w.toBC := by rw [← hσ]; simp [Value.toBC]
          subst hσ'
          cases hc with
          | mlr hc' => exact (ihn (by simp only [BC.Ty.size] at hn; omega) hσ hc').mutLoan
          | slr hc' => exact (ihn (by simp only [BC.Ty.size] at hn; omega) hσ hc').shrLoan
          | resLoanR _ _ _ _ _ hc' =>
              exact (ihn (by simp only [BC.Ty.size] at hn ⊢; omega) hσ hc').resLoan hL hnv
          | resBorrowR hc' _ =>
              exact (ihn (by simp only [BC.Ty.size] at hn ⊢; omega) hσ hc').resBorrow
          | box hc' =>
              exact (ih hnl' _ (Nat.lt_succ_self _) rfl hc').child fun _ h => .box h
  | @mutBorrow ℓ α₀ α τ_p_0 τ_p w Pw P' hw ih =>
      intro hnl n
      have hnl' : ∀ P₁ P₂ u, Pw = P₁ ++ P₂ → Read w P₁ u → ¬ u.HoldsLiveRes :=
        fun P₁ P₂ u hP hr => hnl (.deref :: P₁) P₂ u (by simp [hP]) (Read.cons_iff.mpr ⟨w, rfl, hr⟩)
      have hL : (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p w).LoanSpineAlong false (.deref :: Pw) :=
        (Value.SLPathFP.mutBorrow hw).loanSpine
      have hnv : ¬ (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p w).HoldsLiveRes := by simp [Value.HoldsLiveRes]
      induction n with
      | zero => exact fun hn => absurd hn (Nat.not_lt_zero _)
      | succ n ihn =>
          intro Α Α' σ τ N t hn hσ hc
          cases hc with
          | mlr hc' => exact (ihn (by simp only [BC.Ty.size] at hn; omega) hσ hc').mutLoan
          | slr hc' => exact (ihn (by simp only [BC.Ty.size] at hn; omega) hσ hc').shrLoan
          | resLoanR _ _ _ _ _ hc' =>
              exact (ihn (by simp only [BC.Ty.size] at hn ⊢; omega) hσ hc').resLoan hL hnv
          | resBorrowR hc' _ =>
              exact (ihn (by simp only [BC.Ty.size] at hn ⊢; omega) hσ hc').resBorrow
          | mutBorrow _ _ _ hc' =>
              simp only [Value.toBC, BC.Ty.mutBorrow.injEq] at hσ
              exact (ih hnl' _ (Nat.lt_succ_self _) hσ.2.2 hc').child fun _ h => .mutBorrow h
          | _ => simp [Value.toBC] at hσ
  | @tuple ws i w Pw P' hget hw ih =>
      intro hnl n
      have hnl' : ∀ P₁ P₂ u, Pw = P₁ ++ P₂ → Read w P₁ u → ¬ u.HoldsLiveRes :=
        fun P₁ P₂ u hP hr => hnl (.field i :: P₁) P₂ u (by simp [hP])
          (Read.cons_iff.mpr ⟨w, by simp [Value.childAt, hget], hr⟩)
      have hL : (Value.tuple ws).LoanSpineAlong false (.field i :: Pw) :=
        (Value.SLPathFP.tuple hget hw).loanSpine
      have hnv : ¬ (Value.tuple ws).HoldsLiveRes := by simp [Value.HoldsLiveRes]
      induction n with
      | zero => exact fun hn => absurd hn (Nat.not_lt_zero _)
      | succ n ihn =>
          intro Α Α' σ τ N t hn hσ hc
          have hσ' : σ = .tuple (ws.map Value.toBC) := by rw [← hσ]; simp [Value.toBC]
          subst hσ'
          cases hc with
          | mlr hc' => exact (ihn (by simp only [BC.Ty.size] at hn; omega) hσ hc').mutLoan
          | slr hc' => exact (ihn (by simp only [BC.Ty.size] at hn; omega) hσ hc').shrLoan
          | resLoanR _ _ _ _ _ hc' =>
              exact (ihn (by simp only [BC.Ty.size] at hn ⊢; omega) hσ hc').resLoan hL hnv
          | resBorrowR hc' _ =>
              exact (ihn (by simp only [BC.Ty.size] at hn ⊢; omega) hσ hc').resBorrow
          | tuple hσ₀ hτ _ _ hc' =>
              rw [List.getElem?_map, hget] at hσ₀
              have hw₀ := Option.some.inj hσ₀
              exact (ih hnl' _ (Nat.lt_succ_self _) hw₀ hc').child fun _ h => .tuple hget hτ h
  | @adt T n₀ hdr τs vs ηs ζ φ i w Pw P' hget hw ih =>
      intro hnl n
      have hnl' : ∀ P₁ P₂ u, Pw = P₁ ++ P₂ → Read w P₁ u → ¬ u.HoldsLiveRes :=
        fun P₁ P₂ u hP hr => hnl (.field i :: P₁) P₂ u (by simp [hP])
          (Read.cons_iff.mpr ⟨w, by simp [Value.childAt, hget], hr⟩)
      have hL : (Value.adt T n₀ true hdr τs vs ηs ζ φ).LoanSpineAlong false (.field i :: Pw) :=
        (Value.SLPathFP.adt hget hw).loanSpine
      have hnv : ¬ (Value.adt T n₀ true hdr τs vs ηs ζ φ).HoldsLiveRes := by
        simp [Value.HoldsLiveRes]
      induction n with
      | zero => exact fun hn => absurd hn (Nat.not_lt_zero _)
      | succ n ihn =>
          intro Α Α' σ τ N t hn hσ hc
          have hσ' : σ = .cons T n₀ τs (vs.map Value.toBC) := by rw [← hσ]; simp [Value.toBC]
          subst hσ'
          cases hc with
          | mlr hc' => exact (ihn (by simp only [BC.Ty.size] at hn; omega) hσ hc').mutLoan
          | slr hc' => exact (ihn (by simp only [BC.Ty.size] at hn; omega) hσ hc').shrLoan
          | resLoanR _ _ _ _ _ hc' =>
              exact (ihn (by simp only [BC.Ty.size] at hn ⊢; omega) hσ hc').resLoan hL hnv
          | resBorrowR hc' _ =>
              exact (ihn (by simp only [BC.Ty.size] at hn ⊢; omega) hσ hc').resBorrow
          | cons hσ₀ hτ _ _ _ _ _ hc' =>
              rw [List.getElem?_map, hget] at hσ₀
              have hw₀ := Option.some.inj hσ₀
              exact (ih hnl' _ (Nat.lt_succ_self _) hw₀ hc').child fun _ h => .cons hget hτ h
          | consVariants _ _ _ hlk _ _ hσ₀ hτ hc' =>
              rw [List.getElem?_map, hget] at hσ₀
              have hw₀ := Option.some.inj hσ₀
              exact (ih hnl' _ (Nat.lt_succ_self _) hw₀ hc').child fun _ h =>
                .variants rfl hlk hget hτ h
          | consAdt _ hT _ _ _ _ _ hex hf _ _ hσ₀ hτ hc' =>
              rw [List.getElem?_map, hget] at hσ₀
              have hw₀ := Option.some.inj hσ₀
              rw [← hf, ← BC.TypeDecl.fieldTypes_of_ctorExists_nil hex _ _ []] at hτ
              exact (ih hnl' _ (Nat.lt_succ_self _) hw₀ hc').child fun _ h =>
                .adt hT hget (by simpa using hτ) h
  | @variants T n₀ τs vs V i w Pw P' hnV hget hw ih =>
      intro hnl n
      have hnl' : ∀ P₁ P₂ u, Pw = P₁ ++ P₂ → Read w P₁ u → ¬ u.HoldsLiveRes :=
        fun P₁ P₂ u hP hr => hnl (.field i :: P₁) P₂ u (by simp [hP])
          (Read.cons_iff.mpr ⟨w, by simp [Value.childAt, hget], hr⟩)
      have hL : (Value.variants T n₀ τs vs V).LoanSpineAlong false (.field i :: Pw) :=
        (Value.SLPathFP.variants hnV hget hw).loanSpine
      have hnv : ¬ (Value.variants T n₀ τs vs V).HoldsLiveRes := by
        simp [Value.HoldsLiveRes]
      induction n with
      | zero => exact fun hn => absurd hn (Nat.not_lt_zero _)
      | succ n ihn =>
          intro Α Α' σ τ N t hn hσ hc
          have hσ' : σ = .variants T τs (V.set n₀ (some (vs.map Value.toBC))) := by
            rw [← hσ]
            simp [Value.toBC]
          subst hσ'
          cases hc with
          | mlr hc' => exact (ihn (by simp only [BC.Ty.size] at hn; omega) hσ hc').mutLoan
          | slr hc' => exact (ihn (by simp only [BC.Ty.size] at hn; omega) hσ hc').shrLoan
          | resLoanR _ _ _ _ _ hc' =>
              exact (ihn (by simp only [BC.Ty.size] at hn ⊢; omega) hσ hc').resLoan hL hnv
          | resBorrowR hc' _ =>
              exact (ihn (by simp only [BC.Ty.size] at hn ⊢; omega) hσ hc').resBorrow
          | variants _ _ hl hk hst _ hc' =>
              rw [BC.Variants.lookup_set_self hnV, Option.some.injEq] at hl
              subst hl
              rw [List.getElem?_map, hget] at hk
              have hw₀ := Option.some.inj hk
              exact (ih hnl' _ (Nat.lt_succ_self _) hw₀ hc').child fun _ h =>
                .vField rfl hget (BC.Ty.VariantsFieldStep_m638.vFieldTy_m639 hst) h
  | @fakeMutLoan α w Pw P' hw ih =>
      intro hnl n
      have hnl' : ∀ P₁ P₂ u, Pw = P₁ ++ P₂ → Read w P₁ u → ¬ u.HoldsLiveRes :=
        fun P₁ P₂ u hP hr => hnl (.loan :: P₁) P₂ u (by simp [hP]) (Read.cons_iff.mpr ⟨w, rfl, hr⟩)
      have hL : (Value.fakeMutLoan α w).LoanSpineAlong false (.loan :: Pw) :=
        (Value.SLPathFP.fakeMutLoan hw).loanSpine
      have hnv : ¬ (Value.fakeMutLoan α w).HoldsLiveRes := hnl [] _ _ rfl (.base rfl rfl)
      have hvl : ∀ {τ₀ : BC.Ty} X, Value.StructAtD D true w τ₀ Pw X →
          Value.StructAtD D true (.fakeMutLoan α w) τ₀ (.loan :: Pw) X :=
        fun _ h => .vLoan rfl (fun h' => nomatch h') (by simp [Value.IsLiveRes]) h
      induction n with
      | zero => exact fun hn => absurd hn (Nat.not_lt_zero _)
      | succ n ihn =>
          intro Α Α' σ τ N t hn hσ hc
          cases hc with
          | mlr hc' => exact (ihn (by simp only [BC.Ty.size] at hn; omega) hσ hc').mutLoan
          | slr hc' => exact (ihn (by simp only [BC.Ty.size] at hn; omega) hσ hc').shrLoan
          | resLoanR _ _ _ _ _ hc' =>
              exact (ihn (by simp only [BC.Ty.size] at hn ⊢; omega) hσ hc').resLoan hL hnv
          | resBorrowR hc' _ =>
              exact (ihn (by simp only [BC.Ty.size] at hn ⊢; omega) hσ hc').resBorrow
          | mutLoan _ hc' =>
              simp only [Value.toBC, BC.Ty.mutLoan.injEq] at hσ
              exact (ih hnl' _ (Nat.lt_succ_self _) hσ.2 hc').child fun X h =>
                .tyMutLoan rfl (hvl X h)
          | mutDeadLeft _ hc' =>
              simp only [Value.toBC, BC.Ty.mutLoan.injEq] at hσ
              exact (ih hnl' _ (Nat.lt_succ_self _) hσ.2 hc').child hvl
          | _ => simp [Value.toBC] at hσ
  | @shrLoanVis ℓ α w Pw P' hw ih =>
      intro hnl n
      have hnl' : ∀ P₁ P₂ u, Pw = P₁ ++ P₂ → Read w P₁ u → ¬ u.HoldsLiveRes :=
        fun P₁ P₂ u hP hr => hnl (.loan :: P₁) P₂ u (by simp [hP]) (Read.cons_iff.mpr ⟨w, rfl, hr⟩)
      have hL : (Value.shrLoan true ℓ α w).LoanSpineAlong false (.loan :: Pw) :=
        (Value.SLPathFP.shrLoanVis hw).loanSpine
      have hnv : ¬ (Value.shrLoan true ℓ α w).HoldsLiveRes := hnl [] _ _ rfl (.base rfl rfl)
      have hvl : ∀ {τ₀ : BC.Ty} X, Value.StructAtD D true w τ₀ Pw X →
          Value.StructAtD D true (.shrLoan true ℓ α w) τ₀ (.loan :: Pw) X :=
        fun _ h => .vLoan rfl (fun h' => nomatch h') (by simp [Value.IsLiveRes]) h
      induction n with
      | zero => exact fun hn => absurd hn (Nat.not_lt_zero _)
      | succ n ihn =>
          intro Α Α' σ τ N t hn hσ hc
          cases hc with
          | mlr hc' => exact (ihn (by simp only [BC.Ty.size] at hn; omega) hσ hc').mutLoan
          | slr hc' => exact (ihn (by simp only [BC.Ty.size] at hn; omega) hσ hc').shrLoan
          | resLoanR _ _ _ _ _ hc' =>
              exact (ihn (by simp only [BC.Ty.size] at hn ⊢; omega) hσ hc').resLoan hL hnv
          | resBorrowR hc' _ =>
              exact (ihn (by simp only [BC.Ty.size] at hn ⊢; omega) hσ hc').resBorrow
          | shrLoan _ hc' =>
              simp only [Value.toBC, BC.Ty.shrLoan.injEq] at hσ
              exact (ih hnl' _ (Nat.lt_succ_self _) hσ.2 hc').child fun X h =>
                .tyShrLoan rfl (hvl X h)
          | subsumed _ _ hc' =>
              simp only [Value.toBC, BC.Ty.shrLoan.injEq] at hσ
              exact (ih hnl' _ (Nat.lt_succ_self _) hσ.2 hc').child hvl
          | shrDeadLeft _ hc' =>
              simp only [Value.toBC, BC.Ty.shrLoan.injEq] at hσ
              exact (ih hnl' _ (Nat.lt_succ_self _) hσ.2 hc').child hvl
          | _ => simp [Value.toBC] at hσ
  | @shrLoanHid ℓ α w Pw P' hw ih =>
      intro hnl n Α Α' σ τ N t hn hσ hc
      have hnl' : ∀ P₁ P₂ u, Pw = P₁ ++ P₂ → Read w P₁ u → ¬ u.HoldsLiveRes :=
        fun P₁ P₂ u hP hr => hnl (.loan :: P₁) P₂ u (by simp [hP]) (Read.cons_iff.mpr ⟨w, rfl, hr⟩)
      have hσw : w.toBC = σ := by rw [← hσ]; simp [Value.toBC]
      exact (ih hnl' n hn hσw hc).child fun _ h =>
        .vLoan rfl (fun h' => nomatch h') (by simp [Value.IsLiveRes]) h
  | @iteT s w τ_i_0 τ' Pw P' hw ih =>
      intro hnl n
      have hnl' : ∀ P₁ P₂ u, Pw = P₁ ++ P₂ → Read w P₁ u → ¬ u.HoldsLiveRes :=
        fun P₁ P₂ u hP hr => hnl (.ifThenElse :: P₁) P₂ u (by simp [hP])
          (Read.cons_iff.mpr ⟨w, rfl, hr⟩)
      have hL : (Value.ifThenElse s true w τ_i_0 τ').LoanSpineAlong false (.ifThenElse :: Pw) :=
        (Value.SLPathFP.iteT hw).loanSpine
      have hnv : ¬ (Value.ifThenElse s true w τ_i_0 τ').HoldsLiveRes :=
        hnl [] _ _ rfl (.base rfl rfl)
      induction n with
      | zero => exact fun hn => absurd hn (Nat.not_lt_zero _)
      | succ n ihn =>
          intro Α Α' σ τ N t hn hσ hc
          have hσ' : σ = .ifThenElse s w.toBC τ' := by rw [← hσ]; simp [Value.toBC]
          subst hσ'
          cases hc with
          | mlr hc' => exact (ihn (by simp only [BC.Ty.size] at hn; omega) hσ hc').mutLoan
          | slr hc' => exact (ihn (by simp only [BC.Ty.size] at hn; omega) hσ hc').shrLoan
          | resLoanR _ _ _ _ _ hc' =>
              exact (ihn (by simp only [BC.Ty.size] at hn ⊢; omega) hσ hc').resLoan hL hnv
          | resBorrowR hc' _ =>
              exact (ihn (by simp only [BC.Ty.size] at hn ⊢; omega) hσ hc').resBorrow
          | ite0 _ hc' =>
              exact (ih hnl' _ (Nat.lt_succ_self _) rfl hc').child fun _ h => .ite (by simpa using h)
  | @iteF s w τ_i_0 τ' Pw P' hw ih =>
      intro hnl n
      have hnl' : ∀ P₁ P₂ u, Pw = P₁ ++ P₂ → Read w P₁ u → ¬ u.HoldsLiveRes :=
        fun P₁ P₂ u hP hr => hnl (.ifThenElse :: P₁) P₂ u (by simp [hP])
          (Read.cons_iff.mpr ⟨w, rfl, hr⟩)
      have hL : (Value.ifThenElse s false w τ_i_0 τ').LoanSpineAlong false (.ifThenElse :: Pw) :=
        (Value.SLPathFP.iteF hw).loanSpine
      have hnv : ¬ (Value.ifThenElse s false w τ_i_0 τ').HoldsLiveRes :=
        hnl [] _ _ rfl (.base rfl rfl)
      induction n with
      | zero => exact fun hn => absurd hn (Nat.not_lt_zero _)
      | succ n ihn =>
          intro Α Α' σ τ N t hn hσ hc
          have hσ' : σ = .ifThenElse s τ' w.toBC := by rw [← hσ]; simp [Value.toBC]
          subst hσ'
          cases hc with
          | mlr hc' => exact (ihn (by simp only [BC.Ty.size] at hn; omega) hσ hc').mutLoan
          | slr hc' => exact (ihn (by simp only [BC.Ty.size] at hn; omega) hσ hc').shrLoan
          | resLoanR _ _ _ _ _ hc' =>
              exact (ihn (by simp only [BC.Ty.size] at hn ⊢; omega) hσ hc').resLoan hL hnv
          | resBorrowR hc' _ =>
              exact (ihn (by simp only [BC.Ty.size] at hn ⊢; omega) hσ hc').resBorrow
          | ite1 _ hc' =>
              exact (ih hnl' _ (Nat.lt_succ_self _) rfl hc').child fun _ h => .ite (by simpa using h)

end BorrowCheck.LLBCA

end
