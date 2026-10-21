/-
  BorrowCheck.LLBCA.Proofs.Ghost.MixedTransportPol — transport of the mixed judgements at every
  polarity (the links of `doc/Proofs/llbca.typ` § 4.2, O1).

  `SubtypeMixed.transport` moves a `∘` derivation along a weakening `Γ ≤ Γ′` (and
  `kill(Γ, G) ≤ kill(Γ′, G′)`). At `+`, `±` and `−Γ_b` two more facts are needed:
  * `-FnPtr-Pos` opens its binders `β⃗` fresh for `lifetimes(Γ) ∪ G` (RC-1); they stay fresh in
    the target when `G′ ⊆ G` (the lifetimes of `Γ′` are live in `Γ`), and the opened contexts
    keep both weakenings (`Ctx.Le.extend`, `killSet_extend_le`);
  * the protection premises of `-FnPtr-Neg-Kill` are read in the protection context `Γ_b`;
    they move to `Γ′_b` when every frozen lifetime live in `Γ′_b` and not killed by `G` in
    `Γ_b` is not killed by `G′` in `Γ′_b`, and stays frozen (`ProtT`). Since RC-4 the
    protection context is never opened (`+Γ_b`/`±Γ_b` pass it down unchanged), so at a top-level
    use (`Γ_b = Γ`) this follows (`ProtT.of_sub`) from `TransSub`: `G′ ⊆ G`, the orderings in
    `Γ′` of frozen lifetimes of `Γ` below `G′` are derivable in `Γ` (2′), and the frozen
    lifetimes of `Γ` live in `Γ′` are frozen in `Γ′` (O1).
-/
module

public import BorrowCheck.LLBCA.Proofs.Ghost.MixedMeta
public import BorrowCheck.LLBCA.Proofs.Ghost.Protected
public import BorrowCheck.LLBCA.Proofs.Ghost.ProtectedRechoice
public import BorrowCheck.BC.Proofs.FnPtrOpen
public import BorrowCheck.BC.Proofs.Ghost.DeadRename
public import BorrowCheck.BC.Proofs.Ghost.GhostCtx
public import BorrowCheck.BC.Proofs.Rename
public import BorrowCheck.BC.Proofs.Equivariance
public import BorrowCheck.BC.Proofs.FreshBelowExtend

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftDead LftLe LftLive LftComp)

open Classical


/-- Opening a binder at lifetimes fresh for `Γ` and for `G` commutes with killing `G`, up to
    weakening: `kill(Γ ∪ {β⃗, C}, G) ≤ kill(Γ, G) ∪ {β⃗, C}`. -/
theorem _root_.BorrowCheck.BC.Ctx.Le.killSet_extend_comm {Γ : BC.LftCtx}
    {G : Finset BC.Lifetime} {βs : List BC.Lifetime} (C : List BC.LftOptConstraint)
    (hβ : ∀ β ∈ βs, β ∉ Γ.live) (hβG : ∀ β ∈ βs, β ∉ G) :
    BC.Ctx.Le ((Γ.extend βs C).killSet G) ((Γ.killSet G).extend βs C) :=
  BC.Ctx.Le.killSet_of_dead ((BC.Ctx.Le.flat Γ G).extend hβ C) fun _ hg =>
    BC.LftDead.extend_of_not_mem (BC.LftDead.killSet_mem Γ hg) fun x hx hxβ =>
      hβG x hxβ (Option.some.inj hx ▸ hg)

/-- The opened lifetimes of `-FnPtr-Pos` are not live in `Γ`, nor in `G`. -/
theorem _root_.BorrowCheck.BC.Fresh.not_live_not_mem {n : Nat} {βs : List BC.Lifetime}
    {Γ : BC.LftCtx} {G X Y : Finset BC.Lifetime} (h : BC.Fresh n βs (Γ.lifetimes ∪ G ∪ X ∪ Y)) :
    (∀ β ∈ βs, β ∉ Γ.live) ∧ (∀ β ∈ βs, β ∉ G) := by
  have hdis := h.2.2
  refine ⟨fun β hβ hl => ?_, fun β hβ hg => ?_⟩
  · have : β ∈ βs.toFinset ∩ (Γ.lifetimes ∪ G ∪ X ∪ Y) := by
      simp only [Finset.mem_inter, List.mem_toFinset, Finset.mem_union, BC.LftCtx.lifetimes]
      exact ⟨hβ, Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hl))))⟩
    rw [hdis] at this; simp at this
  · have : β ∈ βs.toFinset ∩ (Γ.lifetimes ∪ G ∪ X ∪ Y) := by
      simp only [Finset.mem_inter, List.mem_toFinset, Finset.mem_union]
      exact ⟨hβ, Or.inl (Or.inl (Or.inr hg))⟩
    rw [hdis] at this; simp at this


/-- An ordering whose lower end is live is derivable from the constraints alone. -/
private theorem lftLe_lift_live {Γ Γ' : BC.LftCtx}
    (hc : ∀ c ∈ Γ.constraints, LftLe Γ' (some c.shorter) (some c.longer))
    {a b : Option BC.Lifetime} (h : LftLe Γ a b) : BC.LftLiveNonempty Γ a → LftLe Γ' a b := by
  induction h with
  | refl he => intro _; exact .refl he
  | assum hc' => intro _; exact hc _ hc'
  | trans h₁ _ ih₁ ih₂ =>
      intro ha
      exact .trans (ih₁ ha) (ih₂ (BC.LftLiveNonempty.of_le ha h₁))
  | deadLe hd =>
      intro ha
      exact absurd ha (fun hl => by
        rcases hd with ⟨hn⟩ | _
        · exact hn hl
        · exact hl)

/-- Killing commutes with the opening of a binder, up to weakening (the converse of
    `Ctx.Le.killSet_extend_comm`). -/
theorem _root_.BorrowCheck.BC.Ctx.Le.extend_killSet_comm (X : BC.LftCtx) (H : Finset BC.Lifetime)
    (βs : List BC.Lifetime) (C : List BC.LftOptConstraint) :
    BC.Ctx.Le ((X.killSet H).extend βs C) ((X.extend βs C).killSet H) := by
  have hEB : BC.Ctx.Le (X.extend βs C) ((X.extend βs C).killSet H) := BC.Ctx.Le.flat _ _
  have hPB : BC.Ctx.Le (X.extendPre βs C) ((X.extend βs C).killSet H) := by
    refine BC.Ctx.Le.trans ?_ hEB
    rw [BC.LftCtx.extend_eq_killSet]
    exact BC.Ctx.Le.flat _ _
  have hlivePre : ∀ x, x ∈ ((X.killSet H).extendPre βs C).live → x ∈ (X.extendPre βs C).live := by
    intro x hx
    rcases BC.LftCtx.mem_extendPre_live.mp hx with hx | hx
    · exact BC.LftCtx.mem_extendPre_live.mpr (Or.inl (BC.LftLive.of_killSet hx))
    · exact BC.LftCtx.mem_extendPre_live.mpr (Or.inr hx)
  have hpre : BC.Ctx.Le ((X.killSet H).extendPre βs C) ((X.extend βs C).killSet H) := by
    refine ⟨?_, fun x hx => ?_⟩
    · rintro ⟨u, v⟩ hc
      rcases BC.LftCtx.mem_extendPre_constraints hc with hc | ⟨hC, hu, hv⟩
      · exact hPB.lftLe (.assum (BC.LftCtx.mem_extendPre_constraints_iff.mpr
          (Or.inl (Finset.mem_filter.mp hc).1)))
      · exact hPB.lftLe (.assum (BC.LftCtx.mem_extendPre_constraints_iff.mpr
          (Or.inr ⟨hC, hlivePre u hu, hlivePre v hv⟩)))
    · have hxK : x ∉ (X.killSet H).live := fun h =>
        hx (BC.LftCtx.mem_extendPre_live.mpr (Or.inl h))
      have hxβ : x ∉ βs := fun h => hx (BC.LftCtx.mem_extendPre_live.mpr (Or.inr h))
      by_cases hxX : x ∈ X.live
      · have hk : ¬ LftLive (X.killSet H) x := hxK
        rw [BC.LftLive.killSet_iff] at hk
        obtain ⟨h, hh, hle⟩ : ∃ g ∈ H, LftLe X (some x) (some g) := by
          by_contra hn
          exact hk ⟨hxX, hn⟩
        have hleP : LftLe (X.extendPre βs C) (some x) (some h) :=
          lftLe_lift_live (fun c hc => .assum
            (BC.LftCtx.mem_extendPre_constraints_iff.mpr (Or.inl hc))) hle hxX
        exact (BC.LftDead.killSet_mem _ hh).leDead (hPB.lftLe hleP)
      · refine hPB.2 x fun hl => ?_
        rcases BC.LftCtx.mem_extendPre_live.mp hl with hl | hl
        · exact hxX hl
        · exact hxβ hl
  rw [BC.LftCtx.extend_eq_killSet (X.killSet H)]
  refine ⟨fun c hc => hpre.1 c (Finset.mem_filter.mp hc).1, fun x hx => ?_⟩
  by_cases hxl : LftLive ((X.killSet H).extendPre βs C) x
  · have hk : ¬ LftLive (((X.killSet H).extendPre βs C).killSet
        ((X.killSet H).extendKilled βs C)) x := hx
    rw [BC.LftLive.killSet_iff] at hk
    obtain ⟨k, hkK, hle⟩ : ∃ k ∈ (X.killSet H).extendKilled βs C,
        LftLe ((X.killSet H).extendPre βs C) (some x) (some k) := by
      by_contra hn
      exact hk ⟨hxl, hn⟩
    obtain ⟨hkl, c, hcC, hcs, hcd⟩ := BC.LftCtx.mem_extendKilled.mp hkK
    refine LftDead.leDead ?_ (hpre.lftLe hle)
    by_cases hdP : LftDead (X.extendPre βs C) c.longer
    · have hkX : k ∈ X.extendKilled βs C :=
        BC.LftCtx.mem_extendKilled.mpr ⟨hlivePre k hkl, c, hcC, hcs, hdP⟩
      have hd : LftDead (X.extend βs C) (some k) := by
        rw [BC.LftCtx.extend_eq_killSet]
        exact BC.LftDead.killSet_mem _ hkX
      exact hEB.lftDead hd
    · obtain ⟨l, hl⟩ : ∃ l, c.longer = some l := by
        cases hcl : c.longer with
        | none => exact absurd (hcl ▸ LftDead.empty) hdP
        | some l => exact ⟨l, rfl⟩
      have hlP : l ∈ (X.extendPre βs C).live := by
        by_contra hn
        exact hdP (hl ▸ LftDead.mem hn)
      have hkl' : LftLe (X.extendPre βs C) (some k) (some l) :=
        .assum (BC.LftCtx.mem_extendPre_constraints_iff.mpr
          (Or.inr ⟨⟨c, hcC, hcs, hl⟩, hlivePre k hkl, hlP⟩))
      exact (hl ▸ hpre.lftDead hcd).leDead (hPB.lftLe hkl')
  · exact hpre.2 x hxl

/-- The opened contexts of `-FnPtr-Pos` keep a weakening of the typing contexts. -/
theorem killSet_extend_le {Γ Γ' : BC.LftCtx} {G G' : Finset BC.Lifetime}
    {βs : List BC.Lifetime} (C : List BC.LftOptConstraint)
    (hK : BC.Ctx.Le (Γ.killSet G) (Γ'.killSet G')) (hβ : ∀ β ∈ βs, β ∉ Γ.live)
    (hβG : ∀ β ∈ βs, β ∉ G) :
    BC.Ctx.Le ((Γ.extend βs C).killSet G) ((Γ'.extend βs C).killSet G') :=
  ((BC.Ctx.Le.killSet_extend_comm C hβ hβG).trans
    (hK.extend (fun β hb hl => hβ β hb (BC.LftLive.of_killSet hl)) C)).trans
    (BC.Ctx.Le.extend_killSet_comm Γ' G' βs C)

/-- The hypothesis O1 of a transport of a top-level use at `+Γ`/`±Γ` to `+Γ′`/`±Γ′` (proof-only):
    `G′ ⊆ G`, every ordering in `Γ′` of a frozen lifetime of `Γ` live in `Γ′` below a lifetime of
    `G′` is derivable in `Γ` (2′; BC's frozen-order premise and `ghosts_frozen` give it), and the
    frozen lifetimes of `Γ` that are live in `Γ′` are frozen in `Γ′`; and (RC-8, the RC-7 anchor
    obligation stated on protection contexts) the frozen lifetimes of `Γ` stay live in `Γ′`:
    BC never ends a frozen lifetime (`endable_lifetime_ctx`). -/
def TransSub (Γ Γ' : BC.LftCtx) (G G' : Finset BC.Lifetime) : Prop :=
  G' ⊆ G ∧ (∀ x ∈ Γ.frozen, x ∈ Γ'.live → ∀ g ∈ G', LftLe Γ' (some x) (some g) →
    LftLe Γ (some x) (some g)) ∧
    (∀ r ∈ Γ.frozen, r ∈ Γ'.live → r ∈ Γ'.frozen) ∧
    (∀ r ∈ Γ.frozen, LftLive Γ' r)

/-- The anchor obligation of one `-FnPtr-Neg-Kill` leaf moved from `(Γ_b, G)` to `(Γ′_b, G′)`
    (proof-only; RC-7, RC-11, RC-22): a lifetime frozen in `Γ_b`, an anchor of `Γ_b` for every
    ghost of `G` and live in `kill(Γ_b, G)` is frozen in `Γ′_b`, an anchor of `Γ′_b` for every
    ghost of `G′` and live in `kill(Γ′_b, G′)`. -/
def AnchorKeep (Γ_b Γ_b' : LftCtx) (G G' : Finset BC.Lifetime) : Prop :=
  ∀ r ∈ Γ_b.frozen, (∀ g ∈ G, (g, r) ∈ Γ_b.anchors) → LftLive (Γ_b.toLftCtx.killSet G) r →
    r ∈ Γ_b'.frozen ∧ (∀ g ∈ G', (g, r) ∈ Γ_b'.anchors) ∧ LftLive (Γ_b'.toLftCtx.killSet G') r

theorem AnchorKeep.refl (Γ_b : LftCtx) (G : Finset BC.Lifetime) : AnchorKeep Γ_b Γ_b G G :=
  fun _ hr hanc hk => ⟨hr, hanc, hk⟩

/-- The protection premises of `-FnPtr-Neg-Kill` move from `Γ_b` to `Γ′_b` (proof-only): the
    live lifetimes of `Γ′_b` are live in `Γ_b` (RC-5), and a leaf protected against a subset
    `G₀ ⊆ G` (RC-22) is protected against `G₀ ∩ G′` when this subset is not empty (an empty one
    is a `-FnPtr-Neg-Local` leaf, which needs no protection). -/
def ProtT (Γ_b Γ_b' : LftCtx) (G G' : Finset BC.Lifetime) : Prop :=
  (∀ r, LftLive Γ_b'.toLftCtx r → LftLive Γ_b.toLftCtx r) ∧
  ∀ G₀ ⊆ G, (G₀ ∩ G').Nonempty → AnchorKeep Γ_b Γ_b' G₀ (G₀ ∩ G')

/-- The per-subset weakening of the typing contexts read by `-FnPtr-Neg-Kill` (proof-only,
    RC-22): a leaf read in `kill(Γ, G₀)`, `G₀ ⊆ G`, moves to `kill(Γ′, G₀ ∩ G′)`. -/
def KillSub (Γ Γ' : BC.LftCtx) (G G' : Finset BC.Lifetime) : Prop :=
  ∀ G₀ ⊆ G, BC.Ctx.Le (Γ.killSet G₀) (Γ'.killSet (G₀ ∩ G'))

theorem KillSub.le {Γ Γ' : BC.LftCtx} {G G' : Finset BC.Lifetime} (h : KillSub Γ Γ' G G') :
    BC.Ctx.Le (Γ.killSet G) (Γ'.killSet G') :=
  (h G subset_rfl).trans (BC.Ctx.Le.killSet_subset Γ' Finset.inter_subset_right)

/-- A weakening at more ghosts keeps every leaf's subset. -/
theorem KillSub.of_le_sub {Γ Γ' : BC.LftCtx} {G G' : Finset BC.Lifetime}
    (hΓ : BC.Ctx.Le Γ Γ') (hG : G ⊆ G') : KillSub Γ Γ' G G' := fun G₀ h₀ => by
  rw [Finset.inter_eq_left.mpr (h₀.trans hG)]
  exact hΓ.killSet G₀

/-- A weakening dropping ghosts dead in the target. -/
theorem KillSub.of_le_dead {Γ Γ' : BC.LftCtx} {G G' : Finset BC.Lifetime}
    (hΓ : BC.Ctx.Le Γ Γ') (hd : ∀ g ∈ G, g ∉ G' → g ∉ Γ'.live) : KillSub Γ Γ' G G' :=
  fun G₀ h₀ => by
    have he : G₀ ∩ G' = G₀ \ (G₀ \ G') := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_sdiff]
      tauto
    rw [he]
    exact (hΓ.killSet G₀).trans (BC.Ctx.Le.killSet_sdiff_dead fun a ha =>
      hd a (h₀ (Finset.mem_sdiff.mp ha).1) (Finset.mem_sdiff.mp ha).2)

/-- The ghosts dropped by a transport (`G ∖ G′`) are dead in the target (proof-only, RC-22): the
    leaves read in `kill(·, G₀)` keep their reading in `kill(Γ′, G₀ ∩ G′)`. -/
def GhostsDropDead (Γ' : BC.LftCtx) (G G' : Finset BC.Lifetime) : Prop :=
  ∀ g ∈ G, g ∉ G' → g ∉ Γ'.live

theorem GhostsDropDead.of_sub {Γ' : BC.LftCtx} {G G' : Finset BC.Lifetime} (h : G ⊆ G') :
    GhostsDropDead Γ' G G' := fun _ hg hn => absurd (h hg) hn

/-- Discharges `GhostsDropDead` when no ghost is dropped. -/
macro "dropDead_tac" : tactic =>
  `(tactic| first
    | assumption
    | exact GhostsDropDead.of_sub (by assumption)
    | exact GhostsDropDead.of_sub subset_rfl
    | exact GhostsDropDead.of_sub (le_of_eq (by assumption))
    | exact GhostsDropDead.of_sub (ge_of_eq (by assumption)))

theorem KillSub.kill_both {Γ Γ' : BC.LftCtx} {G G' : Finset BC.Lifetime}
    (h : KillSub Γ Γ' G G') (α : Option BC.Lifetime) :
    KillSub (Γ.kill α) (Γ'.kill α) G G' :=
  fun G₀ h₀ => (h G₀ h₀).killSet_kill_both α

/-- The protection-context lifetimes of the target are lifetimes of the source (RC-5: the
    binders of `-FnPtr-Pos` are fresh for `lifetimes(Γ_b)`). -/
theorem ProtT.lifetimes_sub {Γ_b Γ_b' : LftCtx} {G G' : Finset BC.Lifetime}
    (hp : ProtT Γ_b Γ_b' G G') {x : BC.Lifetime} (hx : x ∈ Γ_b'.toLftCtx.lifetimes) :
    x ∈ Γ_b.toLftCtx.lifetimes := by
  have hl : x ∈ Γ_b.live := hp.1 x (Γ_b'.toLftCtx.lifetimes_sub_live x hx)
  unfold BC.LftCtx.lifetimes
  exact Finset.mem_union_left _ (Finset.mem_union_left _ hl)

/-- From a live lifetime, a derivable ordering is a path of stored constraints, through live
    lifetimes (stored constraints relate live lifetimes; _Lft-Dead-Le_ needs a dead source). -/
theorem lftPath_of_lftLe_live {Γ : BC.LftCtx} {a b : Option BC.Lifetime} (h : LftLe Γ a b) :
    ∀ u, a = some u → u ∈ Γ.live →
      ∃ v, b = some v ∧ LftPath Γ.constraints u v ∧ v ∈ Γ.live := by
  induction h with
  | refl heq =>
      intro u hu hl
      subst heq
      exact ⟨u, hu, .refl, hl⟩
  | assum hc =>
      intro u hu hl
      cases hu
      exact ⟨_, rfl, .single hc, (BC.LftCtx.liveValid _ _ hc).2⟩
  | trans _ _ ih₁ ih₂ =>
      intro u hu hl
      obtain ⟨m, rfl, hp₁, hm⟩ := ih₁ u hu hl
      obtain ⟨v, rfl, hp₂, hv⟩ := ih₂ m rfl hm
      exact ⟨v, rfl, hp₁.trans hp₂, hv⟩
  | deadLe hd =>
      intro u hu hl
      subst hu
      exact absurd hl (BC.LftDead.not_live hd)

/-- **First broken edge** (RC-7): along a weakening `Γ ≤ Γ′`, a path of `Γ.constraints ∪ W` from
    `r` is a path of `Γ′.constraints ∪ W`, or a prefix of it, a path of `Γ′.constraints ∪ W`,
    reaches a lifetime live in `Γ` and not in `Γ′`. -/
theorem lftPath_transport {Γ Γ' : BC.LftCtx} (hΓ : BC.Ctx.Le Γ Γ')
    {W : Finset BC.LftConstraint} {r o : BC.Lifetime} (h : LftPath (Γ.constraints ∪ W) r o) :
    LftPath (Γ'.constraints ∪ W) r o ∨
      ∃ u ∈ Γ.live, u ∉ Γ'.live ∧ LftPath (Γ'.constraints ∪ W) r u := by
  unfold LftPath at h
  induction h with
  | refl => exact .inl .refl
  | tail _ hxy ih =>
      rename_i x y _
      rcases ih with hp | hu
      · rcases Finset.mem_union.mp hxy with hc | hw
        · by_cases hx : x ∈ Γ'.live
          · obtain ⟨v, hv, hp', -⟩ := lftPath_of_lftLe_live (hΓ.1 _ hc) x rfl hx
            simp only [Option.some.injEq] at hv
            subst hv
            unfold LftPath at hp'
            exact .inl (Relation.ReflTransGen.trans hp
              (Relation.ReflTransGen.mono (fun _ _ h => Finset.mem_union_left _ h) _ _ hp'))
          · exact .inr ⟨x, (BC.LftCtx.liveValid _ _ hc).1, hx, hp⟩
        · exact .inl (Relation.ReflTransGen.tail hp (Finset.mem_union_right _ hw))
      · exact .inr hu

theorem LftConstraint.mem_lifetimes_longer {K : Finset BC.LftConstraint} {a b : BC.Lifetime}
    (h : (⟨a, b⟩ : BC.LftConstraint) ∈ K) : b ∈ BC.LftConstraint.lifetimes K :=
  Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_, h, rfl⟩)

theorem LftConstraint.mem_lifetimes_shorter {K : Finset BC.LftConstraint} {a b : BC.Lifetime}
    (h : (⟨a, b⟩ : BC.LftConstraint) ∈ K) : a ∈ BC.LftConstraint.lifetimes K :=
  Finset.mem_union_left _ (Finset.mem_image.mpr ⟨_, h, rfl⟩)

/-- RC-11, RC-22: the frozen anchors of a protection context `Γ_b` stay anchors of `Γ_b'` for
    the same ghost (proof-only). -/
def AnchorT (Γ_b Γ_b' : LftCtx) : Prop :=
  ∀ g r, r ∈ Γ_b.frozen → (g, r) ∈ Γ_b.anchors → (g, r) ∈ Γ_b'.anchors

theorem AnchorT.refl (Γ_b : LftCtx) : AnchorT Γ_b Γ_b := fun _ _ _ h => h

theorem AnchorT.of_eq {Γ_b Γ_b' : LftCtx} (h : Γ_b.anchors = Γ_b'.anchors) : AnchorT Γ_b Γ_b' :=
  fun _ _ _ ha => h ▸ ha

/-- `kill(Γ, Α)` keeps the frozen anchors when it ends no frozen lifetime
    (`endable_lifetime_ctx`). -/
theorem AnchorT.killSet {Γ : LftCtx} {A : Finset BC.Lifetime}
    (h : ∀ r ∈ Γ.frozen, LftLive (Γ.toLftCtx.killSet A) r) : AnchorT Γ (Γ.killSet A) :=
  fun g r _ ha => Finset.mem_filter.mpr
    ⟨ha, Finset.mem_filter.mpr ⟨(Γ.anchorsFrozen _ ha).1,
        (Finset.mem_filter.mp (h g (Γ.anchorsFrozen _ ha).1)).2⟩,
      Finset.mem_filter.mpr ⟨(Γ.anchorsFrozen _ ha).2,
        (Finset.mem_filter.mp (h r (Γ.anchorsFrozen _ ha).2)).2⟩⟩

/-- Discharges `AnchorT Γ Γ'` when the anchors of `Γ'` are (definitionally, or by a
    hypothesis) those of `Γ`. -/
macro "anchorT_tac" : tactic =>
  `(tactic| first
    | exact AnchorT.of_eq rfl
    | assumption
    | exact fun _ _ _ ha => Finset.mem_filter.mpr ⟨ha, LftCtx.anchorsFrozen _ _ ha⟩
    | (apply AnchorT.of_eq; assumption)
    | (apply AnchorT.of_eq; exact ‹LftCtx.Le _ _›.2.2)
    | (apply AnchorT.of_eq; exact ‹LftCtx.Le _ _›.2.2.symm)
    | exact AnchorT.killSet (fun _ hr => BC.EndableLifetimeCtx.frozen_live ‹_› hr))

theorem AnchorT.trans {Γ₁ Γ₂ Γ₃ : LftCtx} (h₁ : AnchorT Γ₁ Γ₂) (h₂ : AnchorT Γ₂ Γ₃)
    (hf : ∀ g r, r ∈ Γ₁.frozen → (g, r) ∈ Γ₁.anchors → r ∈ Γ₂.frozen) : AnchorT Γ₁ Γ₃ :=
  fun g r hr ha => h₂ g r (hf g r hr ha) (h₁ g r hr ha)

/-- **`safe` moves along a transport** (RC-7): from the source occurrence (opened context `Γs`,
    stored constraints `Γ.constraints ∪ W`, binders `Bs`) to the target one (`Γt`,
    `Γ′.constraints ∪ W`, `Bt`). A path from an anchor persists or reaches, through a prefix,
    a lifetime ended in `Γ′` (`Safe-Dead`); a binder bound persists (no stored constraint of
    `Γ′` starts at a binder). -/
theorem Safe.transport {Γ_b Γ_b' Γs Γt : LftCtx} {G G' : Finset BC.Lifetime}
    {Γ Γ' : BC.LftCtx} {W : Finset BC.LftConstraint} {Bs Bt : List BC.Lifetime}
    {o : BC.Lifetime} (h : Safe Γ_b G Γs (Γ.constraints ∪ W) Bs o)
    (hΓ : BC.Ctx.Le Γ Γ')
    (hst : ∀ x, ¬ LftLive Γs.toLftCtx x → LftDead Γt.toLftCtx (some x))
    (hdead : ∀ u ∈ Γ.live, u ∉ Γ'.live → LftDead Γt.toLftCtx (some u))
    (hk : AnchorKeep Γ_b Γ_b' G G')
    (hB : ∀ b ∈ Bs, (b ∈ BC.LftConstraint.lifetimes (Γ.constraints ∪ W) ∨
      LftLive Γt.toLftCtx b) → b ∈ Bt ∧ b ∉ BC.LftConstraint.lifetimes Γ'.constraints)
    (ho : o ∈ BC.LftConstraint.lifetimes (Γ.constraints ∪ W) ∨ LftLive Γt.toLftCtx o) :
    Safe Γ_b' G' Γt (Γ'.constraints ∪ W) Bt o := by
  generalize hK : Γ.constraints ∪ W = K at h
  induction h with
  | anchor hr hanc hkl hpath =>
      rename_i r
      subst hK
      obtain ⟨hfrz, hanc', hkill⟩ := hk r hr hanc hkl
      rcases lftPath_transport hΓ hpath with hpath' | ⟨u, hu, hu', hpu⟩
      · exact .anchor hfrz hanc' hkill hpath'
      · exact .dead hfrz hanc' hkill hpu (hdead u hu hu')
  | dead hr hanc hkl hpath hd =>
      rename_i r d
      subst hK
      obtain ⟨hfrz, hanc', hkill⟩ := hk r hr hanc hkl
      rcases lftPath_transport hΓ hpath with hpath' | ⟨u, hu, hu', hpu⟩
      · exact .dead hfrz hanc' hkill hpath' (hst d (BC.LftDead.not_live hd))
      · exact .dead hfrz hanc' hkill hpu (hdead u hu hu')
  | bound hoB hup ih =>
      clear hup
      rename_i o'
      subst hK
      obtain ⟨hoBt, hoK⟩ := hB o' hoB ho
      refine .bound hoBt (fun γ hγ => ?_)
      rcases Finset.mem_union.mp hγ with hc | hw
      · exact absurd (LftConstraint.mem_lifetimes_shorter hc) hoK
      · have hγs : (⟨o', γ⟩ : BC.LftConstraint) ∈ Γ.constraints ∪ W := Finset.mem_union_right _ hw
        exact ih γ hγs (.inl (LftConstraint.mem_lifetimes_longer hγs))

/-- A target output occurrence read from `Γ′` comes from a source one read from `Γ`, up to a
    permutation `π` that fixes `Γ′_b` and `G′`: `PosOccurrence.rechoose` with `ρ = 1`, `Γs = Γ`,
    which re-chooses the binders opened by the target fresh for the source sets. The source
    binders read at the end (stored or live in the renamed target context) are renamed target
    binders. -/
theorem PosOccurrence.transport_back {Γ_b Γ_b' Γ Γ' : LftCtx} {G G' : Finset BC.Lifetime}
    {D : BC.DeclCtx} {τ : BC.Value} (hΓ : BC.Ctx.Le Γ.toLftCtx Γ'.toLftCtx)
    {Γt : LftCtx} {Kt : Finset BC.LftConstraint} {Bt : List BC.Lifetime} {o : BC.Lifetime}
    (h : PosOccurrence Γ_b' G' D Γ' Γ'.constraints [] .covariant τ Γt Kt Bt o) :
    ∃ (π : Equiv.Perm BC.Lifetime) (Γs Γtn : LftCtx) (W : Finset BC.LftConstraint)
      (Bs : List BC.Lifetime),
      (∀ x ∈ Γ_b'.toLftCtx.lifetimes, π x = x) ∧ (∀ x ∈ G', π x = x) ∧
      Γtn.toLftCtx = Γt.toLftCtx.substLifetimes π ∧
      Kt.image (BC.LftConstraint.substLifetimes π) = Γ'.constraints ∪ W ∧
      PosOccurrence Γ_b G D Γ Γ.constraints [] .covariant τ Γs (Γ.constraints ∪ W) Bs (π o) ∧
      (∀ x, ¬ LftLive Γs.toLftCtx x → LftDead Γtn.toLftCtx (some x)) ∧
      (∀ u ∈ Γ.live, u ∉ Γ'.live → LftDead Γtn.toLftCtx (some u)) ∧
      (∀ b ∈ Bs, (b ∈ BC.LftConstraint.lifetimes (Γ.constraints ∪ W) ∨
        LftLive Γtn.toLftCtx b) → b ∈ Bt.map π ∧ b ∉ BC.LftConstraint.lifetimes Γ'.constraints) := by
  obtain ⟨π, Γs, Γtn, W, Bs, hπ, hΓtn, hK, hocc, hle, hDd, hBK, hBr⟩ :=
    h.rechoose (Γ_b := Γ_b) (G := G) (Equiv.refl _) ∅ Γ Γ' Γ.constraints Γ'.constraints ∅ []
      (Γ.live.filter (fun u => u ∉ Γ'.live))
      (BC.LftCtx.substLifetimes_eq_self (Equiv.refl _) fun _ _ => rfl).symm hΓ
      (by
        rw [Finset.union_empty]
        conv_rhs => rw [← Finset.image_id (s := Γ'.constraints)]
        exact Finset.image_congr fun c _ => by cases c; rfl)
      (fun u hu => .mem (Finset.mem_filter.mp hu).2) (by simp) (fun _ _ h => absurd h (by simp))
  rw [Finset.union_empty, Finset.union_empty, Equiv.coe_refl, BC.Value.substLifetimes_id]
    at hocc
  refine ⟨π, Γs, Γtn, W, Bs, fun x hx => hπ x (Finset.mem_union_left _ hx),
    fun x hx => hπ x (Finset.mem_union_right _ hx), hΓtn, hK, hocc, hle.2,
    fun u hu hu' => hDd u (Finset.mem_filter.mpr ⟨hu, hu'⟩), fun b hb hrel => ⟨?_, (hBK b hb).2⟩⟩
  obtain ⟨x, hx, rfl⟩ : ∃ x ∈ Γt.live ∪ BC.LftConstraint.lifetimes Kt, π x = b := by
    rcases hrel with hk | hl
    · rcases mem_lifetimes_union hk with hk | hk
      · exact absurd hk (hBK b hb).1
      · have hk' : b ∈ (BC.LftConstraint.lifetimes Kt).image π := by
          rw [← lftConstraint_lifetimes_image, hK]
          exact lifetimes_mono Finset.subset_union_right hk
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hk'
        exact ⟨x, Finset.mem_union_right _ hx, rfl⟩
    · have hl' : b ∈ Γt.live.image π := by
        have : b ∈ Γtn.toLftCtx.live := hl
        rw [hΓtn] at this
        exact this
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hl'
      exact ⟨x, Finset.mem_union_left _ hx, rfl⟩
  exact List.mem_map_of_mem (hBr x hx hb)

/-- `protected` moves along a transport of the reading context (`Γ ≤ Γ′`) and of the
    protection context (`AnchorKeep`, which keeps the anchors frozen, anchors and live), RC-7:
    a target occurrence comes from a source one (`PosOccurrence.transport_back`), whose `safe`
    moves (`Safe.transport`) and is renamed back. -/
theorem Protected.transport {Γ_b Γ_b' Γ Γ' : LftCtx} {G G' : Finset BC.Lifetime}
    {D : BC.DeclCtx} {τ : BC.Value}
    (hΓ : BC.Ctx.Le Γ.toLftCtx Γ'.toLftCtx)
    (hk : AnchorKeep Γ_b Γ_b' G G')
    (h : Protected Γ_b G D Γ τ) : Protected Γ_b' G' D Γ' τ := by
  rintro Γt Kt Bt o ⟨hocc, hlive⟩
  obtain ⟨π, Γs, Γtn, W, Bs, hfixb, hfixG, hΓtn, hKt, hsrc, hst, hdead, hB⟩ :=
    hocc.transport_back (Γ_b := Γ_b) (G := G) hΓ
  have hlive_n : LftLive Γtn.toLftCtx (π o) := by
    rw [hΓtn]
    exact (BC.LftLive.substLifetimes_iff π).mpr hlive
  have hlive_s : LftLive Γs.toLftCtx (π o) := by
    by_contra hn
    exact (hst _ hn).not_live hlive_n
  have hs := Safe.transport (Γ := Γ.toLftCtx) (Γ' := Γ'.toLftCtx) (h _ _ _ _ ⟨hsrc, hlive_s⟩)
    hΓ hst hdead hk hB (.inr hlive_n)
  have hb : Γ_b'.toLftCtx = Γ_b'.toLftCtx.substLifetimes π.symm :=
    (BC.LftCtx.substLifetimes_eq_self π.symm fun x hx =>
      (Equiv.symm_apply_eq π).mpr (hfixb x hx).symm).symm
  have hΓt : Γt.toLftCtx = Γtn.toLftCtx.substLifetimes π.symm := by
    rw [hΓtn, BC.LftCtx.substLifetimes_symm]
  have hr := hs.rename π.symm Γ_b' Γt hb (fun g hg r hr ha' => by
    rwa [(Equiv.symm_apply_eq π).mpr (hfixb r (by unfold BC.LftCtx.lifetimes; simp [hr])).symm,
      (Equiv.symm_apply_eq π).mpr (hfixG g hg).symm]) hΓt
  have hG : G'.image π.symm = G' := by
    rw [Finset.image_congr (g := id) (fun x hx =>
      (Equiv.symm_apply_eq π).mpr (hfixG x hx).symm), Finset.image_id]
  have hK : (Γ'.constraints ∪ W).image (BC.LftConstraint.substLifetimes π.symm) = Kt := by
    rw [← hKt, Finset.image_image]
    conv_rhs => rw [← Finset.image_id (s := Kt)]
    refine Finset.image_congr (fun c _ => ?_)
    simp [BC.LftConstraint.substLifetimes]
  rw [hG, hK, List.map_map, Equiv.symm_apply_apply] at hr
  simpa [Function.comp_def] using hr

/-- The transport of a polarity (proof-only): `∘` is kept, and the protection context `Γ_b` of
    `+Γ_b`, `±Γ_b` and `−Γ_b` moves within `ProtT` (for `+Γ_b`/`±Γ_b`, also `G′ ⊆ G`, which keeps
    the binders opened by `-FnPtr-Pos` fresh). The reading contexts play no role: the
    protection context is never an opened context (RC-4). -/
def Polarity.TransRel (G G' : Finset BC.Lifetime) : Polarity → Polarity → Prop
  | .circ, ε' => ε' = .circ
  | .pos Γ_b, ε' => ∃ Γ_b' : LftCtx, ε' = .pos Γ_b' ∧ ProtT Γ_b Γ_b' G G' ∧ G' ⊆ G
  | .pm Γ_b, ε' => ∃ Γ_b' : LftCtx, ε' = .pm Γ_b' ∧ ProtT Γ_b Γ_b' G G' ∧ G' ⊆ G
  | .neg Γ_b, ε' => ∃ Γ_b' : LftCtx, ε' = .neg Γ_b' ∧ ProtT Γ_b Γ_b' G G'

theorem Polarity.TransRel.of_posOrPm {G G' : Finset BC.Lifetime} {Γ_b : LftCtx}
    {ε ε' : Polarity} (hεm : ε ∈ ({.pos Γ_b, .pm Γ_b} : Set Polarity))
    (h : Polarity.TransRel G G' ε ε') :
    ∃ Γ_b' : LftCtx, ε' ∈ ({.pos Γ_b', .pm Γ_b'} : Set Polarity) ∧
      ProtT Γ_b Γ_b' G G' ∧ G' ⊆ G := by
  rcases hεm with hε | hε
  · subst hε
    obtain ⟨Γ_b', rfl, hp, hG⟩ := h
    exact ⟨Γ_b', Or.inl rfl, hp, hG⟩
  · have hε' : ε = .pm Γ_b := hε
    subst hε'
    obtain ⟨Γ_b', rfl, hp, hG⟩ := h
    exact ⟨Γ_b', Or.inr rfl, hp, hG⟩

/-- O1 (`TransSub`) and `AnchorT` keep the anchors of a leaf protected against `G₀` and moved
    to a subset `G₀′ ⊆ G₀` of the target ghosts. -/
theorem AnchorKeep.of_transSub {Γ Γ' : LftCtx} {G₁ G₁' G₀ G₀' : Finset BC.Lifetime}
    (hO : TransSub Γ.toLftCtx Γ'.toLftCtx G₁ G₁') (hA : AnchorT Γ Γ') (hG : G₀' ⊆ G₁')
    (hsub : G₀' ⊆ G₀) : AnchorKeep Γ Γ' G₀ G₀' := by
  intro r hr hanc hk
  have hl' := hO.2.2.2 r hr
  refine ⟨hO.2.2.1 r hr hl', fun g hg => hA g r hr (hanc g (hsub hg)), ?_⟩
  rw [BC.LftLive.killSet_iff] at hk ⊢
  exact ⟨hl', fun ⟨g, hg, hle⟩ => hk.2 ⟨g, hsub hg, hO.2.1 r hr hl' g (hG hg) hle⟩⟩

theorem ProtT.live_of_le {Γ Γ' : LftCtx} (hΓ : BC.Ctx.Le Γ.toLftCtx Γ'.toLftCtx) :
    ∀ r, LftLive Γ'.toLftCtx r → LftLive Γ.toLftCtx r := fun r hl => by
  by_contra hn
  exact (hΓ.2 r hn).not_live hl

theorem ProtT.of_sub {Γ Γ' : LftCtx} {G G' : Finset BC.Lifetime}
    (hΓ : BC.Ctx.Le Γ.toLftCtx Γ'.toLftCtx) (h : TransSub Γ.toLftCtx Γ'.toLftCtx G G')
    (hA : AnchorT Γ Γ') : ProtT Γ Γ' G G' :=
  ⟨ProtT.live_of_le hΓ, fun _ _ _ =>
    AnchorKeep.of_transSub h hA Finset.inter_subset_right Finset.inter_subset_left⟩

/-- A fixed protection context protects a reading context with fewer ghosts (RC-10: the
    payload of `SharedSubtype-MutableLoan-Right`, read in `kill(Γ, α^?)`, keeps `Γ_b`); a leaf
    protected against `G₀` is protected against any subset of `G₀` (RC-22). -/
theorem ProtT.refl_sub {Γ_b : LftCtx} {G G' : Finset BC.Lifetime} : ProtT Γ_b Γ_b G G' := by
  refine ⟨fun _ hl => hl, fun G₀ _ _ r hr hanc hk => ⟨hr, fun g hg => hanc g
    (Finset.mem_inter.mp hg).1, ?_⟩⟩
  rw [BC.LftLive.killSet_iff] at hk ⊢
  exact ⟨hk.1, fun ⟨g, hg, hle⟩ => hk.2 ⟨g, (Finset.mem_inter.mp hg).1, hle⟩⟩

/-- Every polarity is related to itself by the transport of polarities at a fixed `G`
    (the protection context is kept). -/
theorem Polarity.TransRel.refl (G : Finset BC.Lifetime)
    (ε : Polarity) : Polarity.TransRel G G ε ε := by
  cases ε with
  | circ => rfl
  | pos Γ_b => exact ⟨Γ_b, rfl, ProtT.refl_sub, subset_refl _⟩
  | pm Γ_b => exact ⟨Γ_b, rfl, ProtT.refl_sub, subset_refl _⟩
  | neg Γ_b => exact ⟨Γ_b, rfl, ProtT.refl_sub⟩

/-- A polarity is related to itself when the ghosts shrink (the protection context is kept). -/
theorem Polarity.TransRel.refl_sub {G G' : Finset BC.Lifetime} (hGG : G' ⊆ G)
    (ε : Polarity) : Polarity.TransRel G G' ε ε := by
  cases ε with
  | circ => rfl
  | pos Γ_b => exact ⟨Γ_b, rfl, ProtT.refl_sub, hGG⟩
  | pm Γ_b => exact ⟨Γ_b, rfl, ProtT.refl_sub, hGG⟩
  | neg Γ_b => exact ⟨Γ_b, rfl, ProtT.refl_sub⟩

/-- O1 between two protection contexts (`TransSub` at their ghosts) protects reading contexts
    whose ghosts `G'` are ghosts of the target (RC-10: killed reading contexts). -/
theorem ProtT.of_transSub_sub {Γ Γ' : LftCtx} {G₀ G₀' G G' : Finset BC.Lifetime}
    (hΓ : BC.Ctx.Le Γ.toLftCtx Γ'.toLftCtx) (h : TransSub Γ.toLftCtx Γ'.toLftCtx G₀ G₀')
    (hG₀ : G' ⊆ G₀') (hA : AnchorT Γ Γ') :
    ProtT Γ Γ' G G' :=
  ⟨ProtT.live_of_le hΓ, fun _ _ _ =>
    AnchorKeep.of_transSub h hA (Finset.inter_subset_right.trans hG₀) Finset.inter_subset_left⟩

theorem TransSub.refl (Γ : BC.LftCtx) (G : Finset BC.Lifetime) : TransSub Γ Γ G G :=
  ⟨subset_rfl, fun _ _ _ _ _ h => h, fun _ hr _ => hr, fun _ hr => Γ.frozenLive hr⟩

/-- The RC-7 anchor obligation (`ProtT`, second conjunct) from `TransSub`. -/
theorem TransSub.anchor {Γ Γ' : BC.LftCtx} {G G' : Finset BC.Lifetime}
    (h : TransSub Γ Γ' G G') : ∀ r ∈ Γ.frozen, LftLive (Γ.killSet G) r → LftLive Γ' r :=
  fun r hr _ => h.2.2.2 r hr

/-- The O1 of WP-C (5) (constraints of `Γ′` derivable in `Γ`) implies the current one. -/
theorem TransSub.of_constraints {Γ Γ' : BC.LftCtx} {G G' : Finset BC.Lifetime}
    (hG : G' ⊆ G) (hc : ∀ c ∈ Γ'.constraints, LftLe Γ (some c.shorter) (some c.longer))
    (hf : ∀ r ∈ Γ.frozen, r ∈ Γ'.live → r ∈ Γ'.frozen) (hl : ∀ r ∈ Γ.frozen, LftLive Γ' r) :
    TransSub Γ Γ' G G' :=
  ⟨hG, fun _ _ hxl _ _ hle => lftLe_lift_live hc hle hxl, hf, hl⟩

/-- O1 holds for ending lifetimes (`kill(Γ, A)`, with its ghosts): no constraint is added, and
    `endable_lifetime_ctx` keeps the frozen lifetimes live. -/
theorem TransSub.killSet (Γ : LftCtx) (A : Finset BC.Lifetime)
    (hA : BC.EndableLifetimeCtx Γ.toLftCtx A) :
    TransSub Γ.toLftCtx (Γ.killSet A).toLftCtx Γ.ghosts (Γ.killSet A).ghosts := by
  refine ⟨fun g hg => (Finset.mem_inter.mp hg).1, fun x _ hxl g _ hle => ?_,
    fun r hr hl => ?_, fun r hr => hA.frozen_live hr⟩
  · exact lftLe_lift_live (fun c hc => .assum (Finset.mem_filter.mp hc).1) hle hxl
  · exact Finset.mem_filter.mpr ⟨hr, (Finset.mem_filter.mp hl).2⟩

/-- RC-8: O1 between the protection contexts `Γ`, `Γ′` of a link read in `kill(Γ, α)`,
    `kill(Γ′, α)` (payload of a virtual mutable loan), with the ghosts of the reading contexts. -/
theorem TransSub.killGhosts {Γ Γ' : LftCtx} (hΓ : BC.Ctx.Le Γ.toLftCtx Γ'.toLftCtx)
    (h : TransSub Γ.toLftCtx Γ'.toLftCtx Γ.ghosts Γ'.ghosts) (α : Option BC.Lifetime) :
    TransSub Γ.toLftCtx Γ'.toLftCtx (Γ.kill α).ghosts (Γ'.kill α).ghosts := by
  cases α with
  | none =>
    show TransSub Γ.toLftCtx Γ'.toLftCtx (Γ.ghosts ∩ Γ.live) (Γ'.ghosts ∩ Γ'.live)
    refine ⟨fun g hg => ?_,
      fun x hx hxl g hg hle => h.2.1 x hx hxl g (Finset.mem_inter.mp hg).1 hle, h.2.2.1,
      h.2.2.2⟩
    obtain ⟨hg', hgl⟩ := Finset.mem_inter.mp hg
    refine Finset.mem_inter.mpr ⟨h.1 hg', ?_⟩
    by_contra hn
    exact (hΓ.2 g hn).not_live hgl
  | some a =>
    have hK := hΓ.kill (some a)
    refine ⟨fun g hg => ?_, fun x hx hxl g hg hle => h.2.1 x hx hxl g
      (Finset.mem_inter.mp hg).1 hle, h.2.2.1, h.2.2.2⟩
    obtain ⟨hg', hgl⟩ := Finset.mem_inter.mp hg
    refine Finset.mem_inter.mpr ⟨h.1 hg', ?_⟩
    by_contra hn
    exact (hK.2 g hn).not_live hgl

/-- The opening of `-FnPtr-Pos`, transported. -/
theorem fnPos_transport {Γ Γ' : LftCtx} {G G' X Y : Finset BC.Lifetime} {n : Nat}
    {βs : List BC.Lifetime} {Co Cs : List BC.LftOptConstraint}
    (hΓ : BC.Ctx.Le Γ.toLftCtx Γ'.toLftCtx)
    (hK : KillSub Γ.toLftCtx Γ'.toLftCtx G G')
    (hG : G' ⊆ G)
    (hfr : BC.Fresh n βs (Γ.lifetimes ∪ G ∪ X ∪ Y))
    (hsat : (Γ.liftExtend βs Co).toLftCtx.SatisfiesList Cs) :
    BC.Fresh n βs (Γ'.lifetimes ∪ G' ∪ X ∪ Y) ∧ (∀ β ∈ βs, β ∉ Γ.live) ∧ (∀ β ∈ βs, β ∉ G) ∧
      (∀ β ∈ βs, β ∉ Γ'.live) ∧
      BC.Ctx.Le (Γ.liftExtend βs Co).toLftCtx (Γ'.liftExtend βs Co).toLftCtx ∧
      KillSub (Γ.liftExtend βs Co).toLftCtx (Γ'.liftExtend βs Co).toLftCtx G G' ∧
      (Γ'.liftExtend βs Co).toLftCtx.SatisfiesList Cs := by
  obtain ⟨hβΓ, hβG⟩ := BC.Fresh.not_live_not_mem hfr
  have hliveΓ : ∀ x, x ∈ Γ'.live → x ∈ Γ.live := fun x hx => by
    by_contra hn
    exact (hΓ.2 x hn).not_live hx
  have hlt : Γ'.toLftCtx.lifetimes ⊆ Γ.toLftCtx.lifetimes := fun x hx => by
    rw [BC.LftCtx.mem_lifetimes_iff_live] at hx ⊢
    exact hliveΓ x hx
  have hfr' : BC.Fresh n βs (Γ'.lifetimes ∪ G' ∪ X ∪ Y) :=
    hfr.mono (Finset.union_subset_union (Finset.union_subset_union
      (Finset.union_subset_union hlt hG) subset_rfl) subset_rfl)
  have hβΓ' : ∀ β ∈ βs, β ∉ Γ'.live := fun β hβ hl => hβΓ β hβ (hliveΓ β hl)
  have hext := hΓ.extend hβΓ Co
  exact ⟨hfr', hβΓ, hβG, hβΓ', hext,
    fun G₀ h₀ => killSet_extend_le Co (hK G₀ h₀) hβΓ (fun β hβ hm => hβG β hβ (h₀ hm)),
    fun c hc => hext.lftLe (hsat c hc)⟩

theorem killSet_empty_bc (Γ : BC.LftCtx) : Γ.killSet ∅ = Γ := by
  apply BC.LftCtx.ext
  · simp [BC.LftCtx.killSet]
  · simp [BC.LftCtx.killSet]
  · simp [BC.LftCtx.killSet]

/-- A target without ghosts: every leaf subset moves to `∅`. -/
theorem KillSub.of_empty {Γ Γ' : BC.LftCtx} {G : Finset BC.Lifetime}
    (hK : BC.Ctx.Le (Γ.killSet G) (Γ'.killSet ∅)) : KillSub Γ Γ' G ∅ := fun G₀ h₀ => by
  rw [Finset.inter_empty]
  exact (BC.Ctx.Le.killSet_subset Γ h₀).trans hK

/-- The weakening of the typing contexts read by a transport at the polarity `ε` (proof-only):
    at `∘` (no negative leaf, `-FnPtr` reads `kill(Γ, G)`), `kill(Γ, G) ≤ kill(Γ′, G′)`; at the
    other polarities, the per-subset `KillSub` of the `-FnPtr-Neg-Kill` leaves (RC-22). -/
def KillSubPol : Polarity → BC.LftCtx → BC.LftCtx → Finset BC.Lifetime → Finset BC.Lifetime →
    Prop
  | .circ, Γ, Γ', G, G' => BC.Ctx.Le (Γ.killSet G) (Γ'.killSet G')
  | _, Γ, Γ', G, G' => KillSub Γ Γ' G G'

theorem KillSubPol.le {ε : Polarity} {Γ Γ' : BC.LftCtx} {G G' : Finset BC.Lifetime}
    (h : KillSubPol ε Γ Γ' G G') : BC.Ctx.Le (Γ.killSet G) (Γ'.killSet G') := by
  cases ε with
  | circ => exact h
  | pos _ => exact KillSub.le h
  | pm _ => exact KillSub.le h
  | neg _ => exact KillSub.le h

theorem KillSubPol.of_killSub {ε : Polarity} {Γ Γ' : BC.LftCtx} {G G' : Finset BC.Lifetime}
    (h : KillSub Γ Γ' G G') : KillSubPol ε Γ Γ' G G' := by
  cases ε with
  | circ => exact h.le
  | pos _ => exact h
  | pm _ => exact h
  | neg _ => exact h

theorem KillSubPol.kill_both {ε : Polarity} {Γ Γ' : BC.LftCtx} {G G' : Finset BC.Lifetime}
    (h : KillSubPol ε Γ Γ' G G') (α : Option BC.Lifetime) :
    KillSubPol ε (Γ.kill α) (Γ'.kill α) G G' := by
  cases ε with
  | circ => exact BC.Ctx.Le.killSet_kill_both h α
  | pos _ => exact KillSub.kill_both h α
  | pm _ => exact KillSub.kill_both h α
  | neg _ => exact KillSub.kill_both h α

theorem KillSubPol.of_posOrPm {ε : Polarity} {Γ_b : LftCtx} {Γ Γ' : BC.LftCtx}
    {G G' : Finset BC.Lifetime} (hε : ε ∈ ({.pos Γ_b, .pm Γ_b} : Set Polarity))
    (h : KillSubPol ε Γ Γ' G G') : KillSub Γ Γ' G G' := by
  rcases hε with rfl | hε
  · exact h
  · have hε' : ε = .pm Γ_b := hε
    subst hε'
    exact h

/-- **A `-FnPtr-Neg-Kill` leaf moves along a transport** (RC-22): its subset `G₀` becomes
    `G₀ ∩ G′`, read in `kill(Γ′, G₀ ∩ G′)`, protected by `ProtT`; an empty subset gives a
    `-FnPtr-Neg-Local` leaf. -/
theorem SharedSubtypeMixed.negKill_transport {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ Γ' Γ_b Γ_b' : LftCtx} {G G' G₀ : Finset BC.Lifetime} {τ_fn τ'_fn : BC.Value}
    {n : Nat} {C C' : List BC.LftVarConstraint} {τs τs' : List BC.Value} {τ τ' : BC.Value}
    (he0 : τ_fn = .fnPtr n C τs τ) (he1 : τ'_fn = .fnPtr n C' τs' τ') (hG₀ : G₀ ⊆ G)
    (hfn : BC.SharedSubtype D Δ.toBC (Γ.toLftCtx.killSet G₀) τ_fn τ'_fn)
    (hpure : PureType τ'_fn) (hprot : Protected Γ_b G₀ D Γ τ'_fn)
    (hΓ : BC.Ctx.Le Γ.toLftCtx Γ'.toLftCtx) (hK : KillSub Γ.toLftCtx Γ'.toLftCtx G G')
    (hp : ProtT Γ_b Γ_b' G G') :
    SharedSubtypeMixed D Δ Γ' G' (.neg Γ_b') τ_fn τ'_fn := by
  by_cases hne : (G₀ ∩ G').Nonempty
  · exact .fnPtrNegKill he0 he1 Finset.inter_subset_right
      (BC.SharedSubtype.mono (hK G₀ hG₀) hfn) hpure (hprot.transport hΓ (hp.2 G₀ hG₀ hne))
  · have h := hK G₀ hG₀
    rw [Finset.not_nonempty_iff_eq_empty.mp hne, killSet_empty_bc] at h
    exact .fnPtrNegLocal he0 he1 (BC.SharedSubtype.mono h hfn)

/-- `SharedSubtypeMixed.negKill_transport` for `⊢_G ≤`, with a retargeting of `Α`. -/
theorem SubtypeMixed.negKill_transport {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ Γ' Γ_b Γ_b' : LftCtx} {G G' G₀ : Finset BC.Lifetime} {Α Α' : BC.LftSet}
    {τ_fn τ'_fn : BC.Value}
    {n : Nat} {C C' : List BC.LftVarConstraint} {τs τs' : List BC.Value} {τ τ' : BC.Value}
    (he0 : τ_fn = .fnPtr n C τs τ) (he1 : τ'_fn = .fnPtr n C' τs' τ') (hG₀ : G₀ ⊆ G)
    (hfn : BC.Subtype D Δ.toBC (Γ.toLftCtx.killSet G₀) Α τ_fn τ'_fn)
    (hpure : PureType τ'_fn) (hprot : Protected Γ_b G₀ D Γ τ'_fn)
    (hΓ : BC.Ctx.Le Γ.toLftCtx Γ'.toLftCtx) (hK : KillSub Γ.toLftCtx Γ'.toLftCtx G G')
    (hΑ : AlphaRetargetIn Γ'.toLftCtx Α Α') (hp : ProtT Γ_b Γ_b' G G') :
    SubtypeMixed D Δ Γ' G' (.neg Γ_b') Α' τ_fn τ'_fn := by
  by_cases hne : (G₀ ∩ G').Nonempty
  · exact .fnPtrNegKill he0 he1 Finset.inter_subset_right
      ((BC.Subtype.mono (hK G₀ hG₀) hfn).retarget_alpha
        (hΑ.mono (BC.Ctx.Le.flat Γ'.toLftCtx (G₀ ∩ G')))) hpure
      (hprot.transport hΓ (hp.2 G₀ hG₀ hne))
  · have h := hK G₀ hG₀
    rw [Finset.not_nonempty_iff_eq_empty.mp hne, killSet_empty_bc] at h
    exact .fnPtrNegLocal he0 he1 ((BC.Subtype.mono h hfn).retarget_alpha hΑ)

/-- **Transport of `⊢_G^ε ≤&` at every polarity** (`transport_pol`, shared part). -/
private theorem sharedTransportPol {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {G : Finset BC.Lifetime} {ε : Polarity} {τ τ' : BC.Value}
    (h : SharedSubtypeMixed D Δ Γ G ε τ τ') (Γ' : LftCtx) (G' : Finset BC.Lifetime) (ε' : Polarity)
    (hΓ : BC.Ctx.Le Γ.toLftCtx Γ'.toLftCtx)
    (hK : KillSubPol ε Γ.toLftCtx Γ'.toLftCtx G G')
    (hε : Polarity.TransRel G G' ε ε') :
    SharedSubtypeMixed D Δ Γ' G' ε' τ τ' := by
  refine @SharedSubtypeMixed.rec D Δ
    (motive_1 := fun Γ G ε τ τ' _ => ∀ (Γ' : LftCtx) (G' : Finset BC.Lifetime) (ε' : Polarity),
      BC.Ctx.Le Γ.toLftCtx Γ'.toLftCtx →
      KillSubPol ε Γ.toLftCtx Γ'.toLftCtx G G' →
      Polarity.TransRel G G' ε ε' →
      SharedSubtypeMixed D Δ Γ' G' ε' τ τ')
    (motive_2 := fun Γ G ε p τ τ' _ => ∀ (Γ' : LftCtx) (G' : Finset BC.Lifetime) (ε' : Polarity),
      BC.Ctx.Le Γ.toLftCtx Γ'.toLftCtx →
      KillSubPol ε Γ.toLftCtx Γ'.toLftCtx G G' →
      Polarity.TransRel G G' ε ε' →
      SharedSubtypeMixedV D Δ Γ' G' ε' p τ τ')
    ?refl ?transRule ?literalValue ?mutBorrow ?shrBorrow ?mutLoan ?shrLoan ?resBorrow
    ?resBorrowActivate ?resBorrowRight ?resLoan ?resLoanActivate ?resLoanDeadRight ?box ?bot
    ?mutLoanDeadLeft ?shrLoanLeft ?mutLoanRight ?shrLoanRight ?tuple ?adt ?cons ?consAdt
    ?adtStruct ?fnPtr ?fnPtrPos ?fnPtrLink ?fnPtrNegKill ?fnPtrNegLocal ?symbolicElim ?symbolicSubtype ?ifThenElse ?covariant ?contravariant
    ?invariant _ _ _ _ _ h Γ' G' ε' hΓ hK hε
  case refl => intros; rename_i heq _ _ _ _ _ _; exact .refl heq
  case transRule =>
    intros; rename_i ih₀ ih₁ Γ' G' ε' hΓ hK hε
    exact .transRule (ih₀ Γ' G' ε' hΓ hK hε) (ih₁ Γ' G' ε' hΓ hK hε)
  case literalValue => intros; exact .literalValue (by assumption) (by assumption)
  case mutBorrow =>
    intros; rename_i he0 he1 hle _ _ ihp ihc Γ' G' ε' hΓ hK hε
    exact .mutBorrow he0 he1 (hΓ.lftLe hle) (ihp Γ' G' ε' hΓ hK hε) (ihc Γ' G' ε' hΓ hK hε)
  case shrBorrow =>
    intros; rename_i he0 he1 hle _ ih Γ' G' ε' hΓ hK hε
    exact .shrBorrow he0 he1 (hΓ.lftLe hle) (ih Γ' G' ε' hΓ hK hε)
  case mutLoan =>
    intros; rename_i he0 he1 hle _ ih Γ' G' ε' hΓ hK hε
    exact .mutLoan he0 he1 (hΓ.lftLe hle) (ih Γ' G' ε' hΓ hK hε)
  case shrLoan =>
    intros; rename_i he0 he1 _ ih Γ' G' ε' hΓ hK hε; exact .shrLoan he0 he1 (ih Γ' G' ε' hΓ hK hε)
  case resBorrow =>
    intros; rename_i he0 he1 hα hβ _ _ ihp ihf Γ' G' ε' hΓ hK hε
    exact .resBorrow he0 he1 (hΓ.lftLe hα) (hΓ.lftLe hβ) (ihp Γ' G' ε' hΓ hK hε) (ihf Γ' G' ε' hΓ hK hε)
  case resBorrowActivate =>
    intros; rename_i he0 he1 hd Γ' G' ε' hΓ hK hε
    exact .resBorrowActivate he0 he1 (hΓ.lftDead hd)
  case resBorrowRight => intros; rename_i he0 he1 _ _ _ _ _ _; exact .resBorrowRight he0 he1
  case resLoan =>
    intros; rename_i he0 he1 hα hβ hp _ _ ihc ihf Γ' G' ε' hΓ hK hε
    exact .resLoan he0 he1 (hΓ.lftLe hα) (hΓ.lftLe hβ) hp (ihc Γ' G' ε' hΓ hK hε)
      (ihf Γ' G' ε' hΓ hK hε)
  case resLoanActivate =>
    intros; rename_i he0 he1 hd hpc hcf Γ' G' ε' hΓ hK hε
    exact .resLoanActivate he0 he1 (hΓ.lftDead hd) hpc hcf
  case resLoanDeadRight =>
    intros; rename_i he0 he1 hd hpc hcf Γ' G' ε' hΓ hK hε
    exact .resLoanDeadRight he0 he1 (hΓ.lftDead hd) hpc hcf
  case box =>
    intros; rename_i he0 he1 _ ih Γ' G' ε' hΓ hK hε; exact .box he0 he1 (ih Γ' G' ε' hΓ hK hε)
  case bot => intros; rename_i he0 he1 hc _ _ _ _ _ _; exact .bot he0 he1 hc
  case mutLoanDeadLeft =>
    intros; rename_i he0 he1 hd _ ih Γ' G' ε' hΓ hK hε
    exact .mutLoanDeadLeft he0 he1 (hΓ.lftDead hd) (ih Γ' G' ε' hΓ hK hε)
  case shrLoanLeft =>
    intros; rename_i he0 he1 _ ih Γ' G' ε' hΓ hK hε; exact .shrLoanLeft he0 he1 (ih Γ' G' ε' hΓ hK hε)
  case mutLoanRight =>
    intros; rename_i α _ _ he0 he1 _ ih Γ' G' ε' hΓ hK hε
    exact .mutLoanRight he0 he1 (ih (Γ'.kill α) G' ε' (hΓ.kill α) (KillSubPol.kill_both hK α) hε)
  case shrLoanRight =>
    intros; rename_i he0 he1 _ ih Γ' G' ε' hΓ hK hε; exact .shrLoanRight he0 he1 (ih Γ' G' ε' hΓ hK hε)
  case tuple =>
    intros; rename_i he0 he1 hlen _ ih Γ' G' ε' hΓ hK hε
    exact .tuple he0 he1 hlen (fun i hi => ih i hi Γ' G' ε' hΓ hK hε)
  case adt =>
    intros; rename_i he0 he1 hd hlenα hlenτ hlft _ hbc ih Γ' G' ε' hΓ hK hε
    exact .adt he0 he1 hd hlenα hlenτ (fun i hi => LftComp.mono hΓ (hlft i hi))
      (fun j hj => ih j hj Γ' G' ε' hΓ hK hε)
      (fun j hj hne hg => (hbc j hj (fun h => hne (by subst h; exact hε)) hg).mono hΓ)
  case cons =>
    intros; rename_i he0 he1 hlenτ hargs hlenυ _ ih Γ' G' ε' hΓ hK hε
    exact .cons he0 he1 hlenτ hargs hlenυ (fun k hk => ih k hk Γ' G' ε' hΓ hK hε)
  case consAdt =>
    intros; rename_i he0 he1 hd hlenα hlenτ hargs hn hfields hlenυ _ ih Γ' G' ε' hΓ hK hε
    exact .consAdt he0 he1 hd hlenα hlenτ hargs hn hfields hlenυ
      (fun k hk => ih k hk Γ' G' ε' hΓ hK hε)
  case adtStruct =>
    intros; rename_i he0 he1 hd hlenα hone hlenτ hargs hfields hlenυ _ ih Γ' G' ε' hΓ hK hε
    exact .adtStruct he0 he1 hd hlenα hone hlenτ hargs hfields hlenυ
      (fun k hk => ih k hk Γ' G' ε' hΓ hK hε)
  case fnPtr =>
    intros; rename_i hεc he0 he1 hfn Γ' G' ε' hΓ hK hε
    subst hεc
    have hε' : ε' = .circ := hε
    subst hε'
    exact .fnPtr rfl he0 he1 (BC.SharedSubtype.mono (KillSubPol.le hK) hfn)
  case fnPtrPos =>
    intros; rename_i hεm he0 he1 hlen hfr hC' hΓo hC hsat _ _ ihargs ihret Γ' G' ε' hΓ hK hε
    subst hΓo
    obtain ⟨Γb', hεm', hp, hG⟩ := Polarity.TransRel.of_posOrPm hεm hε
    obtain ⟨hfr', -, -, -, hext, hKext, hsat'⟩ := fnPos_transport hΓ (KillSubPol.of_posOrPm hεm hK) hG hfr.dropBase hsat
    have hfr'' := hfr'.addBase (fun β hβ hm => hfr.not_mem_base β hβ (hp.lifetimes_sub hm))
    refine .fnPtrPos hεm' he0 he1 hlen hfr'' hC' rfl hC hsat' ?_ ?_
    · exact fun k hk => ihargs k hk _ G' (.neg Γb') hext hKext ⟨Γb', rfl, hp⟩
    · exact ihret _ G' (.pos Γb') hext hKext ⟨Γb', rfl, hp, hG⟩
  case fnPtrLink =>
    intros; rename_i he0 he1 _ ih Γ' G' ε' hΓ hK hε
    obtain ⟨Γb', rfl, hp, -⟩ := hε
    exact .fnPtrLink he0 he1 (ih Γ' G' (.neg Γb') hΓ hK ⟨Γb', rfl, hp⟩)
  case fnPtrNegKill =>
    intros; rename_i he0 he1 hG₀ hfn hpure hprot Γ' G' ε' hΓ hK hε
    obtain ⟨Γb', hε', hp⟩ := hε
    subst hε'
    exact SharedSubtypeMixed.negKill_transport he0 he1 hG₀ hfn hpure hprot hΓ hK hp
  case fnPtrNegLocal =>
    intros; rename_i he0 he1 hfn Γ' G' ε' hΓ hK hε
    obtain ⟨Γb', hε', -⟩ := hε
    subst hε'
    exact .fnPtrNegLocal he0 he1 (BC.SharedSubtype.mono hΓ hfn)
  case symbolicElim => intros; exact .symbolicElim (by assumption) (by assumption)
  case symbolicSubtype =>
    intros; rename_i he0 he1 _ ih Γ' G' ε' hΓ hK hε
    exact .symbolicSubtype he0 he1 (ih Γ' G' ε' hΓ hK hε)
  case ifThenElse =>
    intros; rename_i he0 he1 _ _ ih₀ ih₁ Γ' G' ε' hΓ hK hε
    exact .ifThenElse he0 he1 (ih₀ Γ' G' ε' hΓ hK hε) (ih₁ Γ' G' ε' hΓ hK hε)
  case covariant => intros; rename_i _ ih Γ' G' ε' hΓ hK hε; exact .covariant (ih Γ' G' ε' hΓ hK hε)
  case contravariant =>
    intros; rename_i _ ih Γ' G' ε' hΓ hK hε; exact .contravariant (ih Γ' G' ε' hΓ hK hε)
  case invariant =>
    intros; rename_i _ _ ih ih' Γ' G' ε' hΓ hK hε
    exact .invariant (ih Γ' G' ε' hΓ hK hε) (ih' Γ' G' ε' hΓ hK hε)


private theorem transportPolBlock {D : BC.DeclCtx} {Δ : TyVarCtx} :
    (∀ {Γ : LftCtx} {G : Finset BC.Lifetime} {ε : Polarity} {Α : BC.LftSet} {τ τ' : BC.Value},
      SubtypeMixed D Δ Γ G ε Α τ τ' →
      ∀ (Γ' : LftCtx) (G' : Finset BC.Lifetime) (Α' : BC.LftSet) (ε' : Polarity),
        BC.Ctx.Le Γ.toLftCtx Γ'.toLftCtx →
        KillSubPol ε Γ.toLftCtx Γ'.toLftCtx G G' →
        AlphaRetargetIn Γ'.toLftCtx Α Α' →
        Polarity.TransRel G G' ε ε' →
        SubtypeMixed D Δ Γ' G' ε' Α' τ τ') ∧
    (∀ {Γ : LftCtx} {G : Finset BC.Lifetime} {ε : Polarity} {Α : BC.LftSet} {inside : Bool} {τ : BC.Value},
      ForgettableMixed D Δ Γ G ε Α inside τ →
      ∀ (Γ' : LftCtx) (G' : Finset BC.Lifetime) (Α' : BC.LftSet) (ε' : Polarity),
        BC.Ctx.Le Γ.toLftCtx Γ'.toLftCtx →
        KillSubPol ε Γ.toLftCtx Γ'.toLftCtx G G' →
        AlphaRetargetIn Γ'.toLftCtx Α Α' →
        Polarity.TransRel G G' ε ε' →
        ForgettableMixed D Δ Γ' G' ε' Α' inside τ) := by
  refine ⟨@SubtypeMixed.rec D Δ
    (motive_1 := fun Γ G ε Α τ τ' _ => ∀ (Γ' : LftCtx) (G' : Finset BC.Lifetime) (Α' : BC.LftSet) (ε' : Polarity),
      BC.Ctx.Le Γ.toLftCtx Γ'.toLftCtx →
      KillSubPol ε Γ.toLftCtx Γ'.toLftCtx G G' →
      AlphaRetargetIn Γ'.toLftCtx Α Α' →
      Polarity.TransRel G G' ε ε' →
      SubtypeMixed D Δ Γ' G' ε' Α' τ τ')
    (motive_2 := fun Γ G ε p τ τ' _ => ∀ (Γ' : LftCtx) (G' : Finset BC.Lifetime) (ε' : Polarity),
      BC.Ctx.Le Γ.toLftCtx Γ'.toLftCtx →
      KillSubPol ε Γ.toLftCtx Γ'.toLftCtx G G' →
      Polarity.TransRel G G' ε ε' →
      SubtypeMixedV D Δ Γ' G' ε' p τ τ')
    (motive_3 := fun Γ G ε Α inside τ _ =>
      ∀ (Γ' : LftCtx) (G' : Finset BC.Lifetime) (Α' : BC.LftSet) (ε' : Polarity),
      BC.Ctx.Le Γ.toLftCtx Γ'.toLftCtx →
      KillSubPol ε Γ.toLftCtx Γ'.toLftCtx G G' →
      AlphaRetargetIn Γ'.toLftCtx Α Α' →
      Polarity.TransRel G G' ε ε' →
      ForgettableMixed D Δ Γ' G' ε' Α' inside τ)
    ?refl ?transRule ?literalValue ?mutBorrow ?shrBorrow ?mutLoan ?resBorrow
    ?resBorrowActivate ?resBorrowRight ?resLoan ?resLoanActivate ?resLoanDeadRight ?shrLoan
    ?shrLoanSubsumed ?box ?bot ?mutLoanDeadLeft ?shrLoanDeadLeft ?mutLoanRight ?mutLoanSame
    ?shrLoanRight ?tuple ?adt ?cons ?consAdt ?adtStruct ?fnPtr ?fnPtrPos ?fnPtrLink ?fnPtrNegKill ?fnPtrNegLocal ?symbolicElim ?symbolicSubtype
    ?ifThenElse ?covariant ?contravariant ?invariant
    ?fVar ?fBox ?fLit ?fShrBorrow ?fBot ?fFnPtr ?fTuple ?fMutLoan ?fShrLoan ?fMutBorrow
    ?fResBorrow ?fResLoan ?fAdt ?fCons ?fStruct ?fSymbolic ?fIfThenElse,
    @ForgettableMixed.rec D Δ
    (motive_1 := fun Γ G ε Α τ τ' _ => ∀ (Γ' : LftCtx) (G' : Finset BC.Lifetime) (Α' : BC.LftSet) (ε' : Polarity),
      BC.Ctx.Le Γ.toLftCtx Γ'.toLftCtx →
      KillSubPol ε Γ.toLftCtx Γ'.toLftCtx G G' →
      AlphaRetargetIn Γ'.toLftCtx Α Α' →
      Polarity.TransRel G G' ε ε' →
      SubtypeMixed D Δ Γ' G' ε' Α' τ τ')
    (motive_2 := fun Γ G ε p τ τ' _ => ∀ (Γ' : LftCtx) (G' : Finset BC.Lifetime) (ε' : Polarity),
      BC.Ctx.Le Γ.toLftCtx Γ'.toLftCtx →
      KillSubPol ε Γ.toLftCtx Γ'.toLftCtx G G' →
      Polarity.TransRel G G' ε ε' →
      SubtypeMixedV D Δ Γ' G' ε' p τ τ')
    (motive_3 := fun Γ G ε Α inside τ _ =>
      ∀ (Γ' : LftCtx) (G' : Finset BC.Lifetime) (Α' : BC.LftSet) (ε' : Polarity),
      BC.Ctx.Le Γ.toLftCtx Γ'.toLftCtx →
      KillSubPol ε Γ.toLftCtx Γ'.toLftCtx G G' →
      AlphaRetargetIn Γ'.toLftCtx Α Α' →
      Polarity.TransRel G G' ε ε' →
      ForgettableMixed D Δ Γ' G' ε' Α' inside τ)
    ?refl ?transRule ?literalValue ?mutBorrow ?shrBorrow ?mutLoan ?resBorrow
    ?resBorrowActivate ?resBorrowRight ?resLoan ?resLoanActivate ?resLoanDeadRight ?shrLoan
    ?shrLoanSubsumed ?box ?bot ?mutLoanDeadLeft ?shrLoanDeadLeft ?mutLoanRight ?mutLoanSame
    ?shrLoanRight ?tuple ?adt ?cons ?consAdt ?adtStruct ?fnPtr ?fnPtrPos ?fnPtrLink ?fnPtrNegKill ?fnPtrNegLocal ?symbolicElim ?symbolicSubtype
    ?ifThenElse ?covariant ?contravariant ?invariant
    ?fVar ?fBox ?fLit ?fShrBorrow ?fBot ?fFnPtr ?fTuple ?fMutLoan ?fShrLoan ?fMutBorrow
    ?fResBorrow ?fResLoan ?fAdt ?fCons ?fStruct ?fSymbolic ?fIfThenElse⟩
  case refl => intros; rename_i heq _ _ _ _ _ _ _ _; exact .refl heq
  case transRule =>
    intros; rename_i ih₀ ih₁ Γ' G' Α' ε' hΓ hK hΑ hε
    exact .transRule (ih₀ Γ' G' Α' ε' hΓ hK hΑ hε) (ih₁ Γ' G' Α' ε' hΓ hK hΑ hε)
  case literalValue => intros; exact .literalValue (by assumption) (by assumption)
  case mutBorrow =>
    intros; rename_i α _ _ _ _ _ he0 he1 hle _ _ ihp ihc Γ' G' Α' ε' hΓ hK hΑ hε
    exact .mutBorrow he0 he1 (hΓ.lftLe hle) (ihp Γ' G' ∅ ε' hΓ hK (AlphaRetargetIn.empty _ _) hε)
      (ihc Γ' G' _ ε' hΓ hK (hΑ.filterLe hΓ α) hε)
  case shrBorrow =>
    intros; rename_i he0 he1 hle hs Γ' G' Α' ε' hΓ hK hΑ hε
    exact .shrBorrow he0 he1 (hΓ.lftLe hle) (sharedTransportPol hs Γ' G' ε' hΓ hK hε)
  case mutLoan =>
    intros; rename_i he0 he1 hle _ ih Γ' G' Α' ε' hΓ hK hΑ hε
    exact .mutLoan he0 he1 (hΓ.lftLe hle) (ih Γ' G' Α' ε' hΓ hK hΑ hε)
  case resBorrow =>
    intros; rename_i β _ _ _ _ _ he0 he1 hα hβ _ _ ihp ihf Γ' G' Α' ε' hΓ hK hΑ hε
    exact .resBorrow he0 he1 (hΓ.lftLe hα) (hΓ.lftLe hβ)
      (ihp Γ' G' _ ε' hΓ hK (hΑ.filterLe hΓ β) hε)
      (ihf Γ' G' ∅ ε' hΓ hK (AlphaRetargetIn.empty _ _) hε)
  case resBorrowActivate =>
    intros; rename_i he0 he1 hd Γ' G' Α' ε' hΓ hK hΑ hε
    exact .resBorrowActivate he0 he1 (hΓ.lftDead hd)
  case resBorrowRight =>
    intros; rename_i he0 he1 _ _ _ _ _ _ _ _; exact .resBorrowRight he0 he1
  case resLoan =>
    intros; rename_i α _ _ _ _ _ _ _ _ _ he0 he1 hα hβ _ _ _ ihp ihc ihf Γ' G' Α' ε' hΓ hK hΑ hε
    exact .resLoan he0 he1 (hΓ.lftLe hα) (hΓ.lftLe hβ)
      (ihp Γ' G' ∅ ε' hΓ hK (AlphaRetargetIn.empty _ _) hε)
      (ihc Γ' G' _ ε' hΓ hK (hΑ.filterLe hΓ α) hε) (ihf Γ' G' Α' ε' hΓ hK hΑ hε)
  case resLoanActivate =>
    intros; rename_i he0 he1 hd hcf _ ihf Γ' G' Α' ε' hΓ hK hΑ hε
    exact .resLoanActivate he0 he1 (hΓ.lftDead hd) hcf
      (ihf Γ' G' ∅ ε' hΓ hK (AlphaRetargetIn.empty _ _) hε)
  case resLoanDeadRight =>
    intros; rename_i he0 he1 hd hpc hcf Γ' G' Α' ε' hΓ hK hΑ hε
    exact .resLoanDeadRight he0 he1 (hΓ.lftDead hd) hpc hcf
  case shrLoan =>
    intros; rename_i β _ _ he0 he1 hle _ ih Γ' G' Α' ε' hΓ hK hΑ hε
    exact .shrLoan he0 he1 (hΓ.lftLe hle) (ih Γ' G' _ ε' hΓ hK (hΑ.insert β) hε)
  case shrLoanSubsumed =>
    intros; rename_i he0 he1 hmem hle _ ih Γ' G' Α' ε' hΓ hK hΑ hε
    rcases hΑ _ hmem with hd | ⟨γ, hγ, hβγ⟩
    · exact .shrLoanDeadLeft he0 he1 (hd.leDead (hΓ.lftLe hle)) (ih Γ' G' Α' ε' hΓ hK hΑ hε)
    · exact .shrLoanSubsumed he0 he1 hγ (.trans (hΓ.lftLe hle) hβγ) (ih Γ' G' Α' ε' hΓ hK hΑ hε)
  case box =>
    intros; rename_i he0 he1 _ ih Γ' G' Α' ε' hΓ hK hΑ hε
    exact .box he0 he1 (ih Γ' G' Α' ε' hΓ hK hΑ hε)
  case bot =>
    intros; rename_i he0 he1 _ hc ihf Γ' G' Α' ε' hΓ hK hΑ hε
    exact .bot he0 he1 (ihf Γ' G' Α' ε' hΓ hK hΑ hε) hc
  case mutLoanDeadLeft =>
    intros; rename_i he0 he1 hd _ ih Γ' G' Α' ε' hΓ hK hΑ hε
    exact .mutLoanDeadLeft he0 he1 (hΓ.lftDead hd) (ih Γ' G' Α' ε' hΓ hK hΑ hε)
  case shrLoanDeadLeft =>
    intros; rename_i he0 he1 hd _ ih Γ' G' Α' ε' hΓ hK hΑ hε
    exact .shrLoanDeadLeft he0 he1 (hΓ.lftDead hd) (ih Γ' G' Α' ε' hΓ hK hΑ hε)
  case mutLoanRight =>
    intros; rename_i α _ _ he0 he1 _ _ ih ihf Γ' G' Α' ε' hΓ hK hΑ hε
    exact .mutLoanRight he0 he1
      (ih (Γ'.kill α) G' Α' ε' (hΓ.kill α) (KillSubPol.kill_both hK α)
        (hΑ.mono (BC.Ctx.Le.kill_self _ α)) hε)
      (ihf Γ' G' Α' ε' hΓ hK hΑ hε)
  case mutLoanSame =>
    intros; rename_i he0 he1 _ ih Γ' G' Α' ε' hΓ hK hΑ hε
    exact .mutLoanSame he0 he1 (ih Γ' G' Α' ε' hΓ hK hΑ hε)
  case shrLoanRight =>
    intros; rename_i α _ _ he0 he1 _ ih Γ' G' Α' ε' hΓ hK hΑ hε
    exact .shrLoanRight he0 he1 (ih Γ' G' _ ε' hΓ hK (hΑ.insert α) hε)
  case tuple =>
    intros; rename_i he0 he1 hlen _ ih Γ' G' Α' ε' hΓ hK hΑ hε
    exact .tuple he0 he1 hlen (fun i hi => ih i hi Γ' G' Α' ε' hΓ hK hΑ hε)
  case adt =>
    intros; rename_i he0 he1 hd hlenα hlenτ hlft _ hbc ih Γ' G' Α' ε' hΓ hK hΑ hε
    exact .adt he0 he1 hd hlenα hlenτ (fun i hi => LftComp.mono hΓ (hlft i hi))
      (fun j hj => ih j hj Γ' G' ε' hΓ hK hε)
      (fun j hj hne hg => (hbc j hj (fun h => hne (by subst h; exact hε)) hg).mono hΓ)
  case cons =>
    intros; rename_i he0 he1 hlenτ hargs hlenυ _ ih Γ' G' Α' ε' hΓ hK hΑ hε
    exact .cons he0 he1 hlenτ hargs hlenυ (fun k hk => ih k hk Γ' G' Α' ε' hΓ hK hΑ hε)
  case consAdt =>
    intros; rename_i he0 he1 hd hlenα hlenτ hargs hn hfields hlenυ _ ih Γ' G' Α' ε' hΓ hK hΑ hε
    exact .consAdt he0 he1 hd hlenα hlenτ hargs hn hfields hlenυ
      (fun k hk => ih k hk Γ' G' Α' ε' hΓ hK hΑ hε)
  case adtStruct =>
    intros; rename_i he0 he1 hd hlenα hone hlenτ hargs hfields hlenυ _ ih Γ' G' Α' ε' hΓ hK hΑ hε
    exact .adtStruct he0 he1 hd hlenα hone hlenτ hargs hfields hlenυ
      (fun k hk => ih k hk Γ' G' Α' ε' hΓ hK hΑ hε)
  case fnPtr =>
    intros; rename_i hεc he0 he1 hfn Γ' G' Α' ε' hΓ hK hΑ hε
    subst hεc
    have hε' : ε' = .circ := hε
    subst hε'
    exact .fnPtr rfl he0 he1 ((BC.Subtype.mono (KillSubPol.le hK) hfn).retarget_alpha
      (hΑ.mono (BC.Ctx.Le.flat Γ'.toLftCtx G')))
  case fnPtrPos =>
    intros; rename_i hεm he0 he1 hlen hfr hC' hΓo hC hsat _ _ ihargs ihret Γ' G' Α' ε' hΓ hK hΑ hε
    subst hΓo
    obtain ⟨Γb', hεm', hp, hG⟩ := Polarity.TransRel.of_posOrPm hεm hε
    obtain ⟨hfr', -, -, -, hext, hKext, hsat'⟩ := fnPos_transport hΓ (KillSubPol.of_posOrPm hεm hK) hG hfr.dropBase hsat
    have hfr'' := hfr'.addBase (fun β hβ hm => hfr.not_mem_base β hβ (hp.lifetimes_sub hm))
    refine .fnPtrPos hεm' he0 he1 hlen hfr'' hC' rfl hC hsat' ?_ ?_
    · exact fun k hk =>
        ihargs k hk _ G' ∅ (.neg Γb') hext hKext (AlphaRetargetIn.empty _ _) ⟨Γb', rfl, hp⟩
    · exact ihret _ G' ∅ (.pos Γb') hext hKext (AlphaRetargetIn.empty _ _) ⟨Γb', rfl, hp, hG⟩
  case fnPtrLink =>
    intros; rename_i he0 he1 _ ih Γ' G' Α' ε' hΓ hK hΑ hε
    obtain ⟨Γb', rfl, hp, -⟩ := hε
    exact .fnPtrLink he0 he1 (ih Γ' G' Α' (.neg Γb') hΓ hK hΑ ⟨Γb', rfl, hp⟩)
  case fnPtrNegKill =>
    intros; rename_i he0 he1 hG₀ hfn hpure hprot Γ' G' Α' ε' hΓ hK hΑ hε
    obtain ⟨Γb', hε', hp⟩ := hε
    subst hε'
    exact SubtypeMixed.negKill_transport he0 he1 hG₀ hfn hpure hprot hΓ hK hΑ hp
  case fnPtrNegLocal =>
    intros; rename_i he0 he1 hfn Γ' G' Α' ε' hΓ hK hΑ hε
    obtain ⟨Γb', hε', -⟩ := hε
    subst hε'
    exact .fnPtrNegLocal he0 he1 ((BC.Subtype.mono hΓ hfn).retarget_alpha hΑ)
  case symbolicElim => intros; exact .symbolicElim (by assumption) (by assumption)
  case symbolicSubtype =>
    intros; rename_i he0 he1 _ ih Γ' G' Α' ε' hΓ hK hΑ hε
    exact .symbolicSubtype he0 he1 (ih Γ' G' Α' ε' hΓ hK hΑ hε)
  case ifThenElse =>
    intros; rename_i he0 he1 _ _ ih₀ ih₁ Γ' G' Α' ε' hΓ hK hΑ hε
    exact .ifThenElse he0 he1 (ih₀ Γ' G' Α' ε' hΓ hK hΑ hε) (ih₁ Γ' G' Α' ε' hΓ hK hΑ hε)
  case covariant =>
    intros; rename_i _ ih Γ' G' ε' hΓ hK hε
    exact .covariant (ih Γ' G' ∅ ε' hΓ hK (AlphaRetargetIn.empty _ _) hε)
  case contravariant =>
    intros; rename_i _ ih Γ' G' ε' hΓ hK hε
    exact .contravariant (ih Γ' G' ∅ ε' hΓ hK (AlphaRetargetIn.empty _ _) hε)
  case invariant =>
    intros; rename_i _ _ ih ih' Γ' G' ε' hΓ hK hε
    exact .invariant (ih Γ' G' ∅ ε' hΓ hK (AlphaRetargetIn.empty _ _) hε)
      (ih' Γ' G' ∅ ε' hΓ hK (AlphaRetargetIn.empty _ _) hε)
  case fVar => intros; rename_i hv hc _ _ _ _ _ _ _ _; exact .var hv hc
  case fBox =>
    intros; rename_i hv _ ih Γ' G' Α' ε' hΓ hK hΑ hε
    exact .box hv (ih Γ' G' Α' ε' hΓ hK hΑ hε)
  case fLit => intros; rename_i hv _ _ _ _ _ _ _ _; exact .lit hv
  case fShrBorrow => intros; rename_i hv _ _ _ _ _ _ _ _; exact .shrBorrow hv
  case fBot => intros; rename_i hv _ _ _ _ _ _ _ _; exact .bot hv
  case fFnPtr => intros; rename_i hv _ _ _ _ _ _ _ _; exact .fnPtr hv
  case fTuple =>
    intros; rename_i hv _ ih Γ' G' Α' ε' hΓ hK hΑ hε
    exact .tuple hv (fun i hi => ih i hi Γ' G' Α' ε' hΓ hK hΑ hε)
  case fMutLoan =>
    intros; rename_i hv _ hallow ih Γ' G' Α' ε' hΓ hK hΑ hε
    exact .mutLoan hv (ih Γ' G' Α' ε' hΓ hK hΑ hε) (hallow.imp_right hΓ.lftDead)
  case fShrLoan =>
    intros; rename_i hv _ hallow ih Γ' G' Α' ε' hΓ hK hΑ hε
    refine .shrLoan hv (ih Γ' G' Α' ε' hΓ hK hΑ hε) ?_
    rcases hallow with hins | hdead | ⟨γ, hγ, hle⟩
    · exact Or.inl hins
    · exact Or.inr (Or.inl (hΓ.lftDead hdead))
    · rcases hΑ γ hγ with hd | ⟨δ, hδ, hle'⟩
      · exact Or.inr (Or.inl (hd.leDead (hΓ.lftLe hle)))
      · exact Or.inr (Or.inr ⟨δ, hδ, .trans (hΓ.lftLe hle) hle'⟩)
  case fMutBorrow =>
    intros; rename_i β _ _ hv _ _ ihs ihc Γ' G' Α' ε' hΓ hK hΑ hε
    exact .mutBorrow hv
      (ihs (Γ'.kill β) G' ∅ ε' (hΓ.kill β) (KillSubPol.kill_both hK β) (AlphaRetargetIn.empty _ _)
        hε)
      (ihc Γ' G' ∅ ε' hΓ hK (AlphaRetargetIn.empty _ _) hε)
  case fResBorrow =>
    intros; rename_i hv _ ih Γ' G' Α' ε' hΓ hK hΑ hε
    exact .resBorrow hv (ih Γ' G' Α' ε' hΓ hK hΑ hε)
  case fResLoan =>
    intros; rename_i hv _ _ ihc ihf Γ' G' Α' ε' hΓ hK hΑ hε
    exact .resLoan hv (ihc Γ' G' Α' ε' hΓ hK hΑ hε) (ihf Γ' G' Α' ε' hΓ hK hΑ hε)
  case fAdt =>
    intros; rename_i hv hd hlenα hlenτ hlft _ hbc ih Γ' G' Α' ε' hΓ hK hΑ hε
    exact .adt hv hd hlenα hlenτ (hlft.mono hΓ)
      (fun j hj hf => ih j hj hf Γ' G' ∅ ε' hΓ hK (AlphaRetargetIn.empty _ _) hε)
      (fun j hj hne hf hg => (hbc j hj (fun h => hne (by subst h; exact hε)) hf hg).mono hΓ)
  case fCons =>
    intros; rename_i hv hd hlenτ hn hlenυ _ ih Γ' G' Α' ε' hΓ hK hΑ hε
    exact .cons hv hd hlenτ hn hlenυ (fun k hk => ih k hk Γ' G' Α' ε' hΓ hK hΑ hε)
  case fStruct =>
    intros; rename_i hv hd hlenα hlenτ hone hτf _ ih Γ' G' Α' ε' hΓ hK hΑ hε
    exact .struct hv hd hlenα hlenτ hone hτf (fun k hk => ih k hk Γ' G' Α' ε' hΓ hK hΑ hε)
  case fSymbolic => intros; rename_i hv _ _ _ _ _ _ _ _; exact .symbolic hv
  case fIfThenElse =>
    intros; rename_i hv _ _ ih₀ ih₁ Γ' G' Α' ε' hΓ hK hΑ hε
    exact .ifThenElse hv (ih₀ Γ' G' Α' ε' hΓ hK hΑ hε) (ih₁ Γ' G' Α' ε' hΓ hK hΑ hε)


/-- **Transport of `⊢_G^ε ≤&` at every polarity.** -/
theorem SharedSubtypeMixed.transport_pol {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx}
    {G G' : Finset BC.Lifetime} {ε ε' : Polarity} {τ τ' : BC.Value}
    (h : SharedSubtypeMixed D Δ Γ G ε τ τ') (hΓ : BC.Ctx.Le Γ.toLftCtx Γ'.toLftCtx)
    (hK : KillSubPol ε Γ.toLftCtx Γ'.toLftCtx G G')
    (hε : Polarity.TransRel G G' ε ε') :
    SharedSubtypeMixed D Δ Γ' G' ε' τ τ' :=
  sharedTransportPol h Γ' G' ε' hΓ hK hε

/-- **Transport of `⊢_G^ε ≤` at every polarity**, with a retargeting of the enclosing
    shared-loan set. -/
theorem SubtypeMixed.transport_pol {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx}
    {G G' : Finset BC.Lifetime} {ε ε' : Polarity} {Α Α' : BC.LftSet} {τ τ' : BC.Value}
    (h : SubtypeMixed D Δ Γ G ε Α τ τ') (hΓ : BC.Ctx.Le Γ.toLftCtx Γ'.toLftCtx)
    (hK : KillSubPol ε Γ.toLftCtx Γ'.toLftCtx G G')
    (hΑ : AlphaRetargetIn Γ'.toLftCtx Α Α')
    (hε : Polarity.TransRel G G' ε ε') :
    SubtypeMixed D Δ Γ' G' ε' Α' τ τ' :=
  transportPolBlock.1 h Γ' G' Α' ε' hΓ hK hΑ hε

/-- **Transport of `⊢_G^{ε,inside} ≤ ⊥` at every polarity.** -/
theorem ForgettableMixed.transport_pol {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx}
    {G G' : Finset BC.Lifetime} {ε ε' : Polarity} {Α Α' : BC.LftSet} {inside : Bool}
    {τ : BC.Value} (h : ForgettableMixed D Δ Γ G ε Α inside τ)
    (hΓ : BC.Ctx.Le Γ.toLftCtx Γ'.toLftCtx)
    (hK : KillSubPol ε Γ.toLftCtx Γ'.toLftCtx G G')
    (hΑ : AlphaRetargetIn Γ'.toLftCtx Α Α')
    (hε : Polarity.TransRel G G' ε ε') :
    ForgettableMixed D Δ Γ' G' ε' Α' inside τ :=
  transportPolBlock.2 h Γ' G' Α' ε' hΓ hK hΑ hε

end BorrowCheck.LLBCA

end
