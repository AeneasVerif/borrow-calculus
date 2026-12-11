module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.Top1544
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.VarNode559

/-!
# TOP-1 without `HUC`: low-good field types and shielded loan regions (round m559B)

`reports/bc3-wB-m559.md` cp. 1. TOP-1 (`Env.top1_m544`) refutes a failing trigger reached by congruence in the
field of its innermost fold `K` using two consequences of `HUC` + DEAD-GOOD of `K`'s field type `F`:

* `BC.Ty.LowGood_m559B`: every transparent node `&β mut (p | c)` of `F` with `β ≤ α₀` has `c ≤ p` at `∅` (a dead node
  by DEAD-GOOD; a live one is impossible under `HUC`, `BC.LftLe.live_unshielded_m544`);
* `BC.Ty.SLHUC_m559B`: the regions of `F`'s transparent shared-loan layers are shielded for `α₀` (the index stays good
  along the field's typing, `BC.CDC_m521B.goodS_m559B`, `BC.SubtypeTF.nodeMBS_m559B`).

Both are stated along the transparent paths whose existentials are not dead and shielded (`BC.OkS_m559B`), along which
`HUC` propagates (`BC.Ty.HUC_m544.gpath_m559B`). At a RAISED fold (a header naming a hidden unshielded lifetime) `F` is
not `HUC`, but it is node-related (T1, `BC.Ty.NPN_m559B`) to a `HUC`, DEAD-GOOD instantiation, and LowGood transfers
(`BC.Ty.LowGood_m559B.of_np_m559B`).

Proof-only; no rule, invariant or definition of the simulation is changed.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx}

/-- Proof-only (round m559B): **an existential lifetime that is neither dead nor an unshielded hidden lifetime**
    (the side condition of the transparent paths below). -/
def BC.OkS_m559B (G : BC.LftCtx) (Ω : Env) (α₀ : Lifetime) (g : Option Lifetime) : Prop :=
  ¬ BC.LftDead G g ∧ ∀ x, g = some x → x ∈ Ω.hidden → Env.Shielded_m536C Ω α₀ x

/-- Proof-only (round m559B): **low-good** — every transparent node `&β mut (p | c)` of `F` with `β ≤ α₀` has its
    content below its promise at `∅`. -/
def BC.Ty.LowGood_m559B (D : BC.DeclCtx) (Δ : BC.TyVarCtx) (G : BC.LftCtx)
    (ok : Option Lifetime → Prop) (α₀ : Lifetime) (F : BC.Ty) : Prop :=
  ∀ (P : BC.PathElems) (β : Option Lifetime) (p c : BC.Ty),
    BC.Ty.GPath_m256A D ok F P (.mutBorrow (BC.LftVar.ofOpt β) p c) →
    BC.LftLe G β (some α₀) → BC.Subtype D Δ G ∅ c p

/-- Proof-only (round m559B): **the regions of the transparent shared-loan layers of `F` are shielded for `α₀`**. -/
def BC.Ty.SLHUC_m559B (D : BC.DeclCtx) (ok : Option Lifetime → Prop) (Ω : Env) (α₀ : Lifetime)
    (F : BC.Ty) : Prop :=
  ∀ (P : BC.PathElems) (β : Option Lifetime) (τ : BC.Ty),
    BC.Ty.GPath_m256A D ok F P (.shrLoan (BC.LftVar.ofOpt β) τ) →
    ∀ x, β = some x → x ∈ Ω.hidden → Env.Shielded_m536C Ω α₀ x

/-- LowGood is inherited along a transparent path. -/
theorem BC.Ty.LowGood_m559B.along {Δ : BC.TyVarCtx} {G : BC.LftCtx} {ok : Option Lifetime → Prop}
    {α₀ : Lifetime} {F m : BC.Ty} {Q : BC.PathElems} (h : BC.Ty.LowGood_m559B D Δ G ok α₀ F)
    (hq : BC.Ty.GPath_m256A D ok F Q m) : BC.Ty.LowGood_m559B D Δ G ok α₀ m :=
  fun P β p c hP hle => h (Q ++ P) β p c (hq.append hP) hle

/-- SLHUC is inherited along a transparent path. -/
theorem BC.Ty.SLHUC_m559B.along {ok : Option Lifetime → Prop} {Ω : Env} {α₀ : Lifetime}
    {F m : BC.Ty} {Q : BC.PathElems} (h : BC.Ty.SLHUC_m559B D ok Ω α₀ F)
    (hq : BC.Ty.GPath_m256A D ok F Q m) : BC.Ty.SLHUC_m559B D ok Ω α₀ m :=
  fun P β τ hP => h (Q ++ P) β τ (hq.append hP)

/-- SLHUC at a head shared loan (the elaborated coercion of the certificates). -/
theorem BC.Ty.SLHUC_m559B.head_m559B {ok : Option Lifetime → Prop} {Ω : Env} {α₀ : Lifetime}
    {β : Option Lifetime} {τ : BC.Ty}
    (h : BC.Ty.SLHUC_m559B D ok Ω α₀ (.shrLoan (β >>= fun a => pure (BC.LftVar.free a)) τ)) :
    ∀ x, β = some x → x ∈ Ω.hidden → Env.Shielded_m536C Ω α₀ x :=
  fun x hx hh => h [] β τ (by rw [BC.LftVar.monadLift_eq_ofOpt]; exact .nil) x hx hh

/-- **`HUC` propagates along the transparent paths with shielded existentials.** -/
theorem BC.Ty.HUC_m544.gpath_m559B {G : BC.LftCtx} {Ω : Env} {α₀ : Lifetime} {τ u : BC.Ty}
    {P : BC.PathElems} (h : BC.Ty.GPath_m256A D (BC.OkS_m559B G Ω α₀) τ P u) :
    BC.Ty.HUC_m544 Ω α₀ τ → BC.Ty.HUC_m544 Ω α₀ u := by
  induction h with
  | nil => exact id
  | box _ ih =>
      intro hu
      exact ih (hu.sub fun x hx => by simpa only [BC.Ty.lifetimes] using hx)
  | tuple hget _ ih =>
      intro hu
      refine ih (hu.sub fun x hx => ?_)
      simp only [BC.Ty.lifetimes]
      exact mem_foldl_union_lifetimes.mpr (.inr ⟨_, List.mem_of_getElem? hget, hx⟩)
  | cons hget _ ih =>
      intro hu
      refine ih (hu.sub fun x hx => ?_)
      simp only [BC.Ty.lifetimes]
      exact mem_foldl_union_lifetimes.mpr (.inr ⟨_, List.mem_of_getElem? hget, hx⟩)
  | variants hl hk _ ih =>
      intro hu
      exact ih (hu.sub fun x hx => BC.Ty.mem_lifetimes_variants.mpr
        ⟨_, BC.Variants.lookup_mem hl, _, List.mem_of_getElem? hk, hx⟩)
  | mutBorrow _ ih =>
      intro hu
      refine ih (hu.sub fun x hx => ?_)
      simp only [BC.Ty.lifetimes, Finset.mem_union]
      exact .inr hx
  | mutLoan _ ih =>
      intro hu
      exact ih (hu.sub fun x hx => by simp only [BC.Ty.lifetimes]; exact Finset.mem_union_right _ hx)
  | shrLoan _ ih =>
      intro hu
      exact ih (hu.sub fun x hx => by simp only [BC.Ty.lifetimes]; exact Finset.mem_union_right _ hx)
  | resLoan _ ih =>
      intro hu
      refine ih (hu.sub fun x hx => ?_)
      simp only [BC.Ty.lifetimes, Finset.mem_union] at hx ⊢
      tauto
  | resLoanCur _ ih =>
      intro hu
      refine ih (hu.sub fun x hx => ?_)
      simp only [BC.Ty.lifetimes, Finset.mem_union] at hx ⊢
      tauto
  | resBorrow _ ih =>
      intro hu
      refine ih (hu.sub fun x hx => ?_)
      simp only [BC.Ty.lifetimes, Finset.mem_union] at hx ⊢
      tauto
  | ite0 _ ih =>
      intro hu
      refine ih (hu.sub fun x hx => ?_)
      simp only [BC.Ty.lifetimes, Finset.mem_union]
      exact .inl hx
  | ite1 _ ih =>
      intro hu
      refine ih (hu.sub fun x hx => ?_)
      simp only [BC.Ty.lifetimes, Finset.mem_union]
      exact .inr hx
  | adt _ _ hok hF _ ih =>
      intro hu
      refine ih fun x hx hh => ?_
      rcases ABS.mem_fieldTypes_lifetimes hF hx with h | h
      · exact hu x h hh
      · exact (hok _ h).2 x rfl hh

/-- **`HUC` + DEAD-GOOD give LowGood** (round m559B): a live node `β ≤ α₀` is hidden and unshielded
    (`BC.LftLe.live_unshielded_m544`), against `HUC`; a dead one has its dead clause. -/
theorem BC.Ty.lowGood_of_huc_m559B {Δ : BC.TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hnl : ∀ x ∈ Ω.hidden, x ∉ Γ.live) (hhw : Ω.hidden.toFinset ∩ Γ.lifetimes = ∅)
    {α₀ : Lifetime} (hα₀ : α₀ ∈ Ω.hidden) (hap : α₀ ∉ Env.prot Γ Ω) {F : BC.Ty}
    (hu : BC.Ty.HUC_m544 Ω α₀ F) (hg : BC.Ty.DeadGood_m256A D Δ (Env.hctx Γ Ω) F) :
    BC.Ty.LowGood_m559B D Δ (Env.hctx Γ Ω) (BC.OkS_m559B (Env.hctx Γ Ω) Ω α₀) α₀ F := by
  intro P β p c hP hle
  have hun := hu.gpath_m559B hP
  by_cases hd : BC.LftDead (Env.hctx Γ Ω) β
  · exact hg.apply (BC.Ty.GPath_m256A.mono (fun _ hg' => hg'.1) hP) hd
  · exact (BC.LftLe.live_unshielded_m544 hnl hhw hα₀ hap hle hd fun y hy hh => hun y (by
      simp only [BC.Ty.lifetimes]
      exact Finset.mem_union_left _ (Finset.mem_union_left _ (by subst hy; simp))) hh).elim

/-- **`HUC` gives SLHUC.** -/
theorem BC.Ty.slhuc_of_huc_m559B {G : BC.LftCtx} {Ω : Env} {α₀ : Lifetime} {F : BC.Ty}
    (hu : BC.Ty.HUC_m544 Ω α₀ F) : BC.Ty.SLHUC_m559B D (BC.OkS_m559B G Ω α₀) Ω α₀ F := by
  intro P β τ hP x hx hh
  refine hu.gpath_m559B hP x ?_ hh
  subst hx
  simp [BC.Ty.lifetimes]

/-- **LowGood transfers along a node relation** (round m559B; the composition `c ≤ c' ≤ p' ≤ p` of
    `reports/bc3-wI-m535.md` cp. 2): the twin `&β' mut (p' | c')` has `β' ≤ β ≤ α₀`. -/
theorem BC.Ty.LowGood_m559B.of_np_m559B {Δ : BC.TyVarCtx} {G : BC.LftCtx}
    {ok : Option Lifetime → Prop} {α₀ : Lifetime} {F F' : BC.Ty}
    (hnp : ∀ k, BC.Ty.NPN_m559B D Δ G ok k F F') (hl : BC.Ty.LowGood_m559B D Δ G ok α₀ F') :
    BC.Ty.LowGood_m559B D Δ G ok α₀ F := by
  intro P β p c hP hle
  obtain ⟨β', p', c', hP', hge, hc, hp⟩ := hnp P.length P β p c le_rfl hP
  exact BC.Subtype.trans (BC.Subtype.trans hc (hl P β' p' c' hP' (BC.LftLe.trans hge hle))) hp

/-- **Along a congruent descent certificate a good index stays good under SLHUC** (round m559B;
    `BC.CDC_m521B.good_m544` with `HUC` replaced by `SLHUC`: only a target shared loan's region is inserted). -/
theorem BC.CDC_m521B.goodS_m559B {Δ : BC.TyVarCtx} {Γ₀ : BC.LftCtx} {Ω : Env}
    (hnl : ∀ x ∈ Ω.hidden, x ∉ Γ₀.live) (hhw : Ω.hidden.toFinset ∩ Γ₀.lifetimes = ∅)
    {α₀ : Lifetime} {Γ : BC.LftCtx} (hΓ : Γ = Env.hctx Γ₀ Ω) {ok : Option Lifetime → Prop}
    {Α Α' : BC.LftSet} {σ τ N t : BC.Ty} {P : BC.PathElems}
    (h : BC.CDC_m521B D Δ Γ Α σ τ P N t Α') :
    BC.Ty.SLHUC_m559B D ok Ω α₀ τ → BC.LftSet.Good_m536C Ω α₀ Α →
      BC.LftSet.Good_m536C Ω α₀ Α' ∧ BC.Ty.SLHUC_m559B D ok Ω α₀ t := by
  induction h with
  | nil => exact fun hs hg => ⟨hg, hs⟩
  | mlr _ ih => exact fun hs hg => ih (hs.along (.mutLoan .nil)) hg
  | slr _ ih =>
      intro hs hg
      exact ih (hs.along (.shrLoan .nil)) (hg.insert_m544 fun x hx hh => hs.head_m559B x hx hh)
  | resLoanR _ _ _ _ _ _ ih => exact fun hs hg => ih (hs.along (.resLoan .nil)) hg
  | resBorrowR _ _ ih => exact fun hs hg => ih (hs.along (.resBorrow .nil)) hg
  | box _ ih => exact fun hs hg => ih (hs.along (.box .nil)) hg
  | mutBorrow _ _ _ _ ih =>
      intro hs hg
      subst hΓ
      exact ih (hs.along (.mutBorrow .nil)) (BC.LftSet.filterLe_good_m536C hnl hhw _ hg)
  | tuple _ hτ _ _ _ ih => exact fun hs hg => ih (hs.along (.tuple hτ .nil)) hg
  | cons _ hτ _ _ _ _ _ _ ih => exact fun hs hg => ih (hs.along (.cons hτ .nil)) hg
  | consVariants _ _ _ hlk _ _ _ hτ _ ih => exact fun hs hg => ih (hs.along (.variants hlk hτ .nil)) hg
  | consAdt _ hT _ _ _ _ _ hex hf _ _ _ hτ _ ih =>
      intro hs hg
      rw [← hf, ← BC.TypeDecl.fieldTypes_of_ctorExists_nil hex _ _ []] at hτ
      exact ih (hs.along (.adt (γs := []) hT (by rw [hex]; rfl) (by simp) hτ .nil)) hg
  | variants _ _ _ _ hst _ _ ih =>
      intro hs hg
      rcases hst with ⟨τs', V', υs', rfl, hl, hk⟩ | ⟨T_d, αs', τs', rfl, hT, hex, hF⟩ |
        ⟨τs', υs', rfl, hk⟩
      · exact ih (hs.along (.variants hl hk .nil)) hg
      · rw [← BC.TypeDecl.fieldTypes_of_ctorExists_nil hex _ _ []] at hF
        exact ih (hs.along (.adt (γs := []) hT (by rw [hex]; rfl) (by simp) hF .nil)) hg
      · exact ih (hs.along (.cons hk .nil)) hg
  | ite0 _ _ ih => exact fun hs hg => ih (hs.along (.ite0 .nil)) hg
  | ite1 _ _ ih => exact fun hs hg => ih (hs.along (.ite1 .nil)) hg
  | mutLoan _ _ ih => exact fun hs hg => ih (hs.along (.mutLoan .nil)) hg
  | shrLoan _ _ ih =>
      intro hs hg
      exact ih (hs.along (.shrLoan .nil)) (hg.insert_m544 fun x hx hh => hs.head_m559B x hx hh)
  | subsumed _ _ _ ih => exact ih
  | mutDeadLeft _ _ ih => exact ih
  | shrDeadLeft _ _ ih => exact ih

/-- **The node judgement at a mutable borrow, under SLHUC** (round m559B; `BC.SubtypeTF.nodeMB_m544` with its
    index clause stated with `SLHUC` instead of `HUC`). -/
theorem BC.SubtypeTF.nodeMBS_m559B {Δ : BC.TyVarCtx} {Γ : BC.LftCtx} (Ω : Env) (α₀ : Lifetime)
    (ok : Option Lifetime → Prop) {a : Option Lifetime} {p c : BC.Ty} :
    ∀ (n : Nat) {t : BC.Ty} {Α : BC.LftSet}, t.size < n →
      BC.SubtypeTF D Δ Γ Α (.mutBorrow a p c) t →
      ∃ (t₁ : BC.Ty) (Α₁ : BC.LftSet),
        (∀ s, BC.SubtypeTF D Δ Γ Α₁ s t₁ → BC.SubtypeTF D Δ Γ Α s t) ∧
        BC.Ty.GPath_m256A D ok t [] t₁ ∧ BC.Ty.TPeel_m404B t t₁ ∧
        (BC.LftSet.Good_m536C Ω α₀ Α → BC.Ty.SLHUC_m559B D ok Ω α₀ t →
          BC.LftSet.Good_m536C Ω α₀ Α₁) ∧
        BC.SubtypeTF.NodeMBCore_m544 D Δ Γ Α₁ a p c t₁
  | 0, _, _, hn, _ => absurd hn (Nat.not_lt_zero _)
  | n + 1, t, Α, hn, h => by
      have here : BC.SubtypeTF.NodeMBCore_m544 D Δ Γ Α a p c t →
          ∃ (t₁ : BC.Ty) (Α₁ : BC.LftSet),
            (∀ s, BC.SubtypeTF D Δ Γ Α₁ s t₁ → BC.SubtypeTF D Δ Γ Α s t) ∧
            BC.Ty.GPath_m256A D ok t [] t₁ ∧ BC.Ty.TPeel_m404B t t₁ ∧
            (BC.LftSet.Good_m536C Ω α₀ Α → BC.Ty.SLHUC_m559B D ok Ω α₀ t →
              BC.LftSet.Good_m536C Ω α₀ Α₁) ∧
            BC.SubtypeTF.NodeMBCore_m544 D Δ Γ Α₁ a p c t₁ :=
        fun hc => ⟨t, Α, fun _ hs => hs, .nil, .refl, fun hg _ => hg, hc⟩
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
          · rw [BC.LftCtx.kill_eq_of_dead hd] at hk
            obtain ⟨t₁, Α₁, hreb, hgp, htp, hgood, hcore⟩ :=
              BC.SubtypeTF.nodeMBS_m559B Ω α₀ ok n (by simp only [BC.Ty.size] at hn; omega) hk
            exact ⟨t₁, Α₁, fun s hs => .mutLoanRight rfl rfl (hreb s hs), .mutLoan hgp, .mutLoan htp,
              fun hg hs => hgood hg (hs.along (.mutLoan .nil)), hcore⟩
          · exact here (.inr (.inl ⟨_, _, rfl, hd, hk, hf⟩))
      | mutLoanRight h0 h1 h' =>
          subst h0 h1
          obtain ⟨t₁, Α₁, hreb, hgp, htp, hgood, hcore⟩ :=
            BC.SubtypeTF.nodeMBS_m559B Ω α₀ ok n (by simp only [BC.Ty.size] at hn; omega) h'
          exact ⟨t₁, Α₁, fun s hs => .mutLoanRight rfl rfl (hreb s hs), .mutLoan hgp, .mutLoan htp,
            fun hg hs => hgood hg (hs.along (.mutLoan .nil)), hcore⟩
      | shrLoanRight h0 h1 h' =>
          subst h0 h1
          obtain ⟨t₁, Α₁, hreb, hgp, htp, hgood, hcore⟩ :=
            BC.SubtypeTF.nodeMBS_m559B Ω α₀ ok n (by simp only [BC.Ty.size] at hn; omega) h'
          exact ⟨t₁, Α₁, fun s hs => .shrLoanRight rfl rfl (hreb s hs), .shrLoan hgp, .shrLoan htp,
            fun hg hs => hgood (hg.insert_m544 fun x hx hh => hs.head_m559B x hx hh)
              (hs.along (.shrLoan .nil)), hcore⟩
      | resLoanRight h1 hd hc₁ hc₂ h' hw₁ hw₂ =>
          subst h1
          obtain ⟨t₁, Α₁, hreb, hgp, htp, hgood, hcore⟩ :=
            BC.SubtypeTF.nodeMBS_m559B Ω α₀ ok n (by simp only [BC.Ty.size] at hn ⊢; omega) h'
          exact ⟨t₁, Α₁, fun s hs => .resLoanRight rfl hd hc₁ hc₂ (hreb s hs) hw₁ hw₂, .resLoan hgp,
            .resLoan htp, fun hg hs => hgood hg (hs.along (.resLoan .nil)), hcore⟩
      | resBorrowRight h1 h' hw =>
          subst h1
          obtain ⟨t₁, Α₁, hreb, hgp, htp, hgood, hcore⟩ :=
            BC.SubtypeTF.nodeMBS_m559B Ω α₀ ok n (by simp only [BC.Ty.size] at hn ⊢; omega) h'
          exact ⟨t₁, Α₁, fun s hs => .resBorrowRight rfl (hreb s hs) hw, .resBorrow hgp,
            .resBorrow htp, fun hg hs => hgood hg (hs.along (.resBorrow .nil)), hcore⟩
      | _ => subst_vars; contradiction

/-- **The folded-spine step classification** (round m559B): a single folded-spine step is a visible step, a field of
    a folded ADT value, the content of an activated reserved loan or borrow, or a field of a set of
    variants (merge with sets of variants: not visible when the actual variant is out of range). -/
theorem Value.foldedStep_cases_m559B {v c : Value} {e : PathElem} (h : v.FoldedSpineAlong [e])
    (hc : v.childAt e = some c) :
    v.visibleChildAt e = some c ∨
      (∃ (T : String) (n : Nat) (hd : Option AdtHeader) (τs : List BC.Ty) (vs : List Value)
        (ηs : List Lifetime) (ζ : Option Lifetime) (φ : Bool) (k : Nat),
        v = .adt T n false hd τs vs ηs ζ φ ∧ e = .field k ∧ vs[k]? = some c) ∨
      (∃ (α : Option Lifetime) (τ_p τ_c : BC.Ty) (β : Option Lifetime) (τ_f : BC.Ty),
        v = .activatedResLoan α τ_p τ_c β τ_f c ∧ e = .loan) ∨
      (∃ (α : Option Lifetime) (τ_p : BC.Ty) (β : Option Lifetime) (τ_f : BC.Ty),
        v = .activatedResBorrow α τ_p β τ_f c ∧ e = .loan) ∨
      (∃ (T : String) (n : Nat) (τs : List BC.Ty) (vs : List Value) (V : List (Option (List BC.Ty)))
        (k : Nat), v = .variants T n τs vs V ∧ e = .field k ∧ vs[k]? = some c) := by
  cases v with
  | adt T n cn hd τs vs ηs ζ φ =>
      cases e with
      | field i =>
          cases cn with
          | true => exact .inl (by simpa [Value.childAt, Value.visibleChildAt] using hc)
          | false =>
              exact .inr (.inl ⟨T, n, hd, τs, vs, ηs, ζ, φ, i, rfl, rfl, by
                simpa [Value.childAt] using hc⟩)
      | deref | loan | bot | var | cycle | ifThenElse => simp [Value.FoldedSpineAlong] at h
  | activatedResLoan α τ_p τ_c β τ_f u =>
      cases e with
      | loan =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          exact .inr (.inr (.inl ⟨α, τ_p, τ_c, β, τ_f, rfl, rfl⟩))
      | deref | field | bot | var | cycle | ifThenElse => simp [Value.FoldedSpineAlong] at h
  | activatedResBorrow α τ_p β τ_f u =>
      cases e with
      | loan =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          exact .inr (.inr (.inr (.inl ⟨α, τ_p, β, τ_f, rfl, rfl⟩)))
      | deref | field | bot | var | cycle | ifThenElse => simp [Value.FoldedSpineAlong] at h
  | resLoan res =>
      cases res with
      | true =>
          cases e with
          | loan => exact .inl (by simpa [Value.childAt, Value.visibleChildAt] using hc)
          | deref | field | bot | var | cycle | ifThenElse => simp [Value.FoldedSpineAlong] at h
      | false =>
          cases e with
          | loan | deref | field | bot | var | cycle | ifThenElse => simp [Value.FoldedSpineAlong] at h
  | tuple vs =>
      cases e with
      | field i => exact .inl (by simpa [Value.childAt, Value.visibleChildAt] using hc)
      | deref | loan | bot | var | cycle | ifThenElse => simp [Value.FoldedSpineAlong] at h
  | variants T n τs vs V =>
      cases e with
      | field i =>
          exact .inr (.inr (.inr (.inr ⟨T, n, τs, vs, V, i, rfl, rfl, by
            simpa [Value.childAt] using hc⟩)))
      | deref | loan | bot | var | cycle | ifThenElse => simp [Value.FoldedSpineAlong] at h
  | box u =>
      cases e with
      | deref => exact .inl (by simpa [Value.childAt, Value.visibleChildAt] using hc)
      | field | loan | bot | var | cycle | ifThenElse => simp [Value.FoldedSpineAlong] at h
  | mutBorrow =>
      cases e with
      | deref => exact .inl (by simpa [Value.childAt, Value.visibleChildAt] using hc)
      | field | loan | bot | var | cycle | ifThenElse => simp [Value.FoldedSpineAlong] at h
  | fakeMutLoan =>
      cases e with
      | loan => exact .inl (by simpa [Value.childAt, Value.visibleChildAt] using hc)
      | field | deref | bot | var | cycle | ifThenElse => simp [Value.FoldedSpineAlong] at h
  | shrLoan =>
      cases e with
      | loan => exact .inl (by simpa [Value.childAt, Value.visibleChildAt] using hc)
      | field | deref | bot | var | cycle | ifThenElse => simp [Value.FoldedSpineAlong] at h
  | ifThenElse =>
      cases e with
      | ifThenElse => exact .inl (by simpa [Value.childAt, Value.visibleChildAt] using hc)
      | field | deref | loan | bot | var | cycle => simp [Value.FoldedSpineAlong] at h
  | lit | var | mutLoan | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow | pinnedMutBorrow
  | virtualMutLoan | shrBorrow | deadShrBorrow | resBorrow | cyclicResBorrow | cyclicResLoan
  | fnPtr | bot =>
      cases e with
      | field | deref | loan | bot | var | cycle | ifThenElse => simp [Value.FoldedSpineAlong] at h

/-- **The last invisible step of a folded spine** (round m559B): a folded-spine path is visible, or it ends,
    after its last invisible step, by a visible path in the field of a folded ADT value or in the content of an
    activated reserved loan or borrow, or in the field of a set of variants (read at a folded-spine
    prefix). -/
theorem Value.FoldedSpineAlong.lastInv_m559B :
    ∀ (Q : PathElems) {v : Value}, v.FoldedSpineAlong Q →
      v.VisibleAlong Q ∨
      (∃ (Q₁ : PathElems) (k : Nat) (R : PathElems) (T : String) (n : Nat)
        (hd : Option AdtHeader) (τs : List BC.Ty) (vs : List Value) (ηs : List Lifetime)
        (ζ : Option Lifetime) (φ : Bool) (c : Value),
        Q = Q₁ ++ .field k :: R ∧ v.FoldedSpineAlong Q₁ ∧
        Read v Q₁ (.adt T n false hd τs vs ηs ζ φ) ∧ vs[k]? = some c ∧ c.VisibleAlong R) ∨
      (∃ (Q₁ R : PathElems) (u c : Value), Q = Q₁ ++ .loan :: R ∧ v.FoldedSpineAlong Q₁ ∧
        Read v Q₁ u ∧ u.childAt .loan = some c ∧ c.VisibleAlong R ∧
        ((∃ (α : Option Lifetime) (τ_p τ_c : BC.Ty) (β : Option Lifetime) (τ_f : BC.Ty),
            u = .activatedResLoan α τ_p τ_c β τ_f c) ∨
          ∃ (α : Option Lifetime) (τ_p : BC.Ty) (β : Option Lifetime) (τ_f : BC.Ty),
            u = .activatedResBorrow α τ_p β τ_f c)) ∨
      (∃ (Q₁ : PathElems) (k : Nat) (R : PathElems) (T : String) (n : Nat) (τs : List BC.Ty)
        (vs : List Value) (V : List (Option (List BC.Ty))) (c : Value),
        Q = Q₁ ++ .field k :: R ∧ v.FoldedSpineAlong Q₁ ∧
        Read v Q₁ (.variants T n τs vs V) ∧ vs[k]? = some c ∧ c.VisibleAlong R)
  | [], v, _ => .inl (Value.visibleAlong_nil v)
  | e :: P, v, h => by
      obtain ⟨h₁, c, hc, hP⟩ := Value.foldedSpineAlong_cons_iff.mp h
      have hrc : ∀ {Q₁ : PathElems} {u : Value}, Read c Q₁ u → Read v (e :: Q₁) u :=
        fun hr => Read.cons_iff.mpr ⟨c, hc, hr⟩
      have hfc : ∀ {Q₁ : PathElems}, c.FoldedSpineAlong Q₁ → v.FoldedSpineAlong (e :: Q₁) :=
        fun hf => Value.foldedSpineAlong_cons_iff.mpr ⟨h₁, c, hc, hf⟩
      rcases Value.foldedStep_cases_m559B h₁ hc with hvis | ⟨T, n, hd, τs, vs, ηs, ζ, φ, k, rfl, rfl, hk⟩ |
        ⟨α, τ_p, τ_c, β, τ_f, rfl, rfl⟩ | ⟨α, τ_p, β, τ_f, rfl, rfl⟩ | ⟨T, n, τs, vs, V, k, rfl, rfl, hk⟩
      · rcases Value.FoldedSpineAlong.lastInv_m559B P hP with hv |
          ⟨Q₁, k', R, T', n', hd', τs', vs', ηs', ζ', φ', c', rfl, hf, hr, hk', hvR⟩ |
          ⟨Q₁, R, u, c', rfl, hf, hr, hcu, hvR, hu⟩ |
          ⟨Q₁, k', R, T', n', τs', vs', V', c', rfl, hf, hr, hk', hvR⟩
        · exact .inl (Value.visibleAlong_cons.mpr ⟨c, hvis, hv⟩)
        · exact .inr (.inl ⟨e :: Q₁, k', R, T', n', hd', τs', vs', ηs', ζ', φ', c', rfl, hfc hf,
            hrc hr, hk', hvR⟩)
        · exact .inr (.inr (.inl ⟨e :: Q₁, R, u, c', rfl, hfc hf, hrc hr, hcu, hvR, hu⟩))
        · exact .inr (.inr (.inr ⟨e :: Q₁, k', R, T', n', τs', vs', V', c', rfl, hfc hf, hrc hr, hk',
            hvR⟩))
      · rcases Value.FoldedSpineAlong.lastInv_m559B P hP with hv |
          ⟨Q₁, k', R, T', n', hd', τs', vs', ηs', ζ', φ', c', rfl, hf, hr, hk', hvR⟩ |
          ⟨Q₁, R, u, c', rfl, hf, hr, hcu, hvR, hu⟩ |
          ⟨Q₁, k', R, T', n', τs', vs', V', c', rfl, hf, hr, hk', hvR⟩
        · exact .inr (.inl ⟨[], k, P, T, n, hd, τs, vs, ηs, ζ, φ, c, rfl, trivial, .base rfl rfl, hk, hv⟩)
        · exact .inr (.inl ⟨.field k :: Q₁, k', R, T', n', hd', τs', vs', ηs', ζ', φ', c', rfl, hfc hf,
            hrc hr, hk', hvR⟩)
        · exact .inr (.inr (.inl ⟨.field k :: Q₁, R, u, c', rfl, hfc hf, hrc hr, hcu, hvR, hu⟩))
        · exact .inr (.inr (.inr ⟨.field k :: Q₁, k', R, T', n', τs', vs', V', c', rfl, hfc hf, hrc hr, hk',
            hvR⟩))
      · rcases Value.FoldedSpineAlong.lastInv_m559B P hP with hv |
          ⟨Q₁, k', R, T', n', hd', τs', vs', ηs', ζ', φ', c', rfl, hf, hr, hk', hvR⟩ |
          ⟨Q₁, R, u, c', rfl, hf, hr, hcu, hvR, hu⟩ |
          ⟨Q₁, k', R, T', n', τs', vs', V', c', rfl, hf, hr, hk', hvR⟩
        · exact .inr (.inr (.inl ⟨[], P, _, c, rfl, trivial, .base rfl rfl, rfl, hv,
            .inl ⟨α, τ_p, τ_c, β, τ_f, rfl⟩⟩))
        · exact .inr (.inl ⟨.loan :: Q₁, k', R, T', n', hd', τs', vs', ηs', ζ', φ', c', rfl, hfc hf,
            hrc hr, hk', hvR⟩)
        · exact .inr (.inr (.inl ⟨.loan :: Q₁, R, u, c', rfl, hfc hf, hrc hr, hcu, hvR, hu⟩))
        · exact .inr (.inr (.inr ⟨.loan :: Q₁, k', R, T', n', τs', vs', V', c', rfl, hfc hf, hrc hr, hk',
            hvR⟩))
      · rcases Value.FoldedSpineAlong.lastInv_m559B P hP with hv |
          ⟨Q₁, k', R, T', n', hd', τs', vs', ηs', ζ', φ', c', rfl, hf, hr, hk', hvR⟩ |
          ⟨Q₁, R, u, c', rfl, hf, hr, hcu, hvR, hu⟩ |
          ⟨Q₁, k', R, T', n', τs', vs', V', c', rfl, hf, hr, hk', hvR⟩
        · exact .inr (.inr (.inl ⟨[], P, _, c, rfl, trivial, .base rfl rfl, rfl, hv,
            .inr ⟨α, τ_p, β, τ_f, rfl⟩⟩))
        · exact .inr (.inl ⟨.loan :: Q₁, k', R, T', n', hd', τs', vs', ηs', ζ', φ', c', rfl, hfc hf,
            hrc hr, hk', hvR⟩)
        · exact .inr (.inr (.inl ⟨.loan :: Q₁, R, u, c', rfl, hfc hf, hrc hr, hcu, hvR, hu⟩))
        · exact .inr (.inr (.inr ⟨.loan :: Q₁, k', R, T', n', τs', vs', V', c', rfl, hfc hf, hrc hr, hk',
            hvR⟩))
      · rcases Value.FoldedSpineAlong.lastInv_m559B P hP with hv |
          ⟨Q₁, k', R, T', n', hd', τs', vs', ηs', ζ', φ', c', rfl, hf, hr, hk', hvR⟩ |
          ⟨Q₁, R, u, c', rfl, hf, hr, hcu, hvR, hu⟩ |
          ⟨Q₁, k', R, T', n', τs', vs', V', c', rfl, hf, hr, hk', hvR⟩
        · exact .inr (.inr (.inr ⟨[], k, P, T, n, τs, vs, V, c, rfl, trivial, .base rfl rfl, hk, hv⟩))
        · exact .inr (.inl ⟨.field k :: Q₁, k', R, T', n', hd', τs', vs', ηs', ζ', φ', c', rfl, hfc hf,
            hrc hr, hk', hvR⟩)
        · exact .inr (.inr (.inl ⟨.field k :: Q₁, R, u, c', rfl, hfc hf, hrc hr, hcu, hvR, hu⟩))
        · exact .inr (.inr (.inr ⟨.field k :: Q₁, k', R, T', n', τs', vs', V', c', rfl, hfc hf, hrc hr, hk',
            hvR⟩))

end BorrowCheck.LLBCA

end
