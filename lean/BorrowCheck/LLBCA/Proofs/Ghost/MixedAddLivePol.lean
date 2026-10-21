/-
  BorrowCheck.LLBCA.Proofs.Ghost.MixedAddLivePol — `Reorg-FreshLifetime` for the mixed
  judgements at every polarity (spec § 6 PS-8, fresh-pm).

  The `∘` proof (`SubtypeMixed.leExcept`, `Ghost/MixedLeExcept.lean`) follows a weakening except
  on `Z`. At the polarities `+Γ_b`, `±Γ_b`, `−Γ_b` the leaf `-FnPtr-Neg-Kill` also carries
  `protected_{Γ_b,G}(𝒟, Γ, τ′)`, which does not move along a mere weakening. Here the target
  contexts are exactly the source ones with the fresh lifetimes `Z` added live (`AddCtx`: same
  frozen lifetimes, same constraints), for the reading context and for the protection context.
-/
module

public import BorrowCheck.LLBCA.Proofs.Ghost.MixedLeExcept
public import BorrowCheck.LLBCA.Proofs.Ghost.MixedTransportPol

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftDead LftLe LftLive LftAvoids)

/-- `Γ′` is `Γ` with the lifetimes `Z` added live (proof-only). -/
def AddCtx (Z : Finset BC.Lifetime) (Γ Γ' : BC.LftCtx) : Prop :=
  Γ'.live = Γ.live ∪ Z ∧ Γ'.frozen = Γ.frozen ∧ Γ'.constraints = Γ.constraints

/-- The relation between the polarities of `Reorg-FreshLifetime` (proof-only): `∘` is kept, and
    the protection context `Γ_b` gets the same fresh lifetimes `Z` as the reading context
    (RC-10: `Γ_b ∪ {α}`), `Z` avoiding `Γ_b`. -/
def Polarity.AddLiveRel (Z : Finset BC.Lifetime) : Polarity → Polarity → Prop
  | .circ, ε' => ε' = .circ
  | .pos Γ_b, ε' => ∃ Γ_b' : LftCtx, ε' = .pos Γ_b' ∧
      AddCtx Z Γ_b.toLftCtx Γ_b'.toLftCtx ∧ (∀ z ∈ Z, z ∉ Γ_b.toLftCtx.live) ∧ AnchorT Γ_b Γ_b'
  | .pm Γ_b, ε' => ∃ Γ_b' : LftCtx, ε' = .pm Γ_b' ∧
      AddCtx Z Γ_b.toLftCtx Γ_b'.toLftCtx ∧ (∀ z ∈ Z, z ∉ Γ_b.toLftCtx.live) ∧ AnchorT Γ_b Γ_b'
  | .neg Γ_b, ε' => ∃ Γ_b' : LftCtx, ε' = .neg Γ_b' ∧
      AddCtx Z Γ_b.toLftCtx Γ_b'.toLftCtx ∧ (∀ z ∈ Z, z ∉ Γ_b.toLftCtx.live) ∧ AnchorT Γ_b Γ_b'

/-- The invariant of the `Reorg-FreshLifetime` induction at every polarity (proof-only): the
    reading context gets the fresh lifetimes `Z`, the ghost set is kept and avoids `Z`, and the
    protection context follows `Polarity.AddLiveRel`. -/
def AddLiveInv (Z : Finset BC.Lifetime) (Γ Γ' : LftCtx) (G G' : Finset BC.Lifetime)
    (ε ε' : Polarity) : Prop :=
  AddCtx Z Γ.toLftCtx Γ'.toLftCtx ∧ G' = G ∧ (∀ z ∈ Z, z ∉ G) ∧ Polarity.AddLiveRel Z ε ε'

theorem AddCtx.leExcept {Z : Finset BC.Lifetime} {Γ Γ' : BC.LftCtx} (h : AddCtx Z Γ Γ') :
    BC.Ctx.LeExcept Z Γ Γ' := by
  refine ⟨fun c hc => .assum (h.2.2 ▸ hc), fun x hx hl => .mem ?_⟩
  intro hlive
  have hm : x ∈ Γ.live ∪ Z := h.1 ▸ hlive
  rcases Finset.mem_union.mp hm with hm | hm
  · exact hl hm
  · exact hx hm

/-- Adding live lifetimes is a weakening in the reverse direction. -/
theorem AddCtx.le_rev {Z : Finset BC.Lifetime} {Γ Γ' : BC.LftCtx} (h : AddCtx Z Γ Γ') :
    BC.Ctx.Le Γ' Γ :=
  BC.Ctx.Le.of_subset (fun c hc => h.2.2 ▸ hc) fun x hx => .mem fun hl => hx (by
    show x ∈ Γ'.live
    rw [h.1]
    exact Finset.mem_union_left _ hl)

/-- The orderings from a lifetime outside `Z` agree. -/
theorem AddCtx.lftLe_iff {Z : Finset BC.Lifetime} {Γ Γ' : BC.LftCtx} (h : AddCtx Z Γ Γ')
    {a b : Option BC.Lifetime} (ha : LftAvoids Z a) : LftLe Γ' a b ↔ LftLe Γ a b :=
  ⟨fun hle => h.le_rev.lftLe hle, fun hle => h.leExcept.lftLe hle ha⟩

/-- A lifetime of `Z` is only below itself in `Γ′`. -/
theorem AddCtx.eq_of_lftLe {Z : Finset BC.Lifetime} {Γ Γ' : BC.LftCtx} (h : AddCtx Z Γ Γ')
    (hZ : ∀ z ∈ Z, z ∉ Γ.live) {z : BC.Lifetime} (hz : z ∈ Z) {b : Option BC.Lifetime}
    (hle : LftLe Γ' (some z) b) : b = some z :=
  BC.LftLe.eq_of_no_outgoing (by
      show z ∈ Γ'.live
      rw [h.1]
      exact Finset.mem_union_right _ hz)
    (fun c hc hcz => hZ z hz (by
      have := (Γ.liveValid c (h.2.2 ▸ hc)).1
      rwa [hcz] at this)) hle rfl

theorem AddCtx.killSet {Z : Finset BC.Lifetime} {Γ Γ' : BC.LftCtx} (h : AddCtx Z Γ Γ')
    (hZ : ∀ z ∈ Z, z ∉ Γ.live) (A : Finset BC.Lifetime) (hA : ∀ z ∈ Z, z ∉ A) :
    AddCtx Z (Γ.killSet A) (Γ'.killSet A) := by
  have hP : ∀ x ∈ Γ.live, (∃ a ∈ A, LftLe Γ' (some x) (some a)) ↔
      (∃ a ∈ A, LftLe Γ (some x) (some a)) := by
    intro x hx
    have hxa : LftAvoids Z (some x) := fun z hz he => hZ z hz (Option.some.inj he ▸ hx)
    exact exists_congr fun a => and_congr_right fun _ => h.lftLe_iff hxa
  refine ⟨?_, ?_, ?_⟩
  · ext x
    simp only [BC.LftCtx.killSet, Finset.mem_filter, Finset.mem_union, h.1]
    constructor
    · rintro ⟨hx | hx, hn⟩
      · exact Or.inl ⟨hx, fun he => hn ((hP x hx).mpr he)⟩
      · exact Or.inr hx
    · rintro (⟨hx, hn⟩ | hx)
      · exact ⟨Or.inl hx, fun he => hn ((hP x hx).mp he)⟩
      · refine ⟨Or.inr hx, fun ⟨a, ha, hle⟩ => ?_⟩
        have := h.eq_of_lftLe hZ hx hle
        exact hA x hx (Option.some.inj this ▸ ha)
  · ext x
    simp only [BC.LftCtx.killSet, Finset.mem_filter, h.2.1]
    exact and_congr_right fun hx => not_congr (hP x (Γ.frozenLive hx))
  · ext c
    simp only [BC.LftCtx.killSet, Finset.mem_filter, h.2.2]
    refine and_congr_right fun hc => not_congr (exists_congr fun a => and_congr_right fun _ => ?_)
    have hs : LftAvoids Z (some c.shorter) := fun z hz he =>
      hZ z hz (Option.some.inj he ▸ (Γ.liveValid c hc).1)
    have hl : LftAvoids Z (some c.longer) := fun z hz he =>
      hZ z hz (Option.some.inj he ▸ (Γ.liveValid c hc).2)
    exact or_congr (h.lftLe_iff hs) (h.lftLe_iff hl)

theorem AddCtx.kill {Z : Finset BC.Lifetime} {Γ Γ' : BC.LftCtx} (h : AddCtx Z Γ Γ')
    (hZ : ∀ z ∈ Z, z ∉ Γ.live) (α : Option BC.Lifetime) (hα : LftAvoids Z α) :
    AddCtx Z (Γ.kill α) (Γ'.kill α) := by
  rcases α with _ | a
  · exact h
  · exact h.killSet hZ {a} fun z hz hm => hα z hz (by rw [Finset.mem_singleton.mp hm])

private theorem AddCtx.extend_kill {Z : Finset BC.Lifetime} {Γ₁ Γ₁' : BC.LftCtx}
    (h : AddCtx Z Γ₁ Γ₁') (hZ : ∀ z ∈ Z, z ∉ Γ₁.live) (C : List BC.LftOptConstraint)
    (hC : ∀ c ∈ C, LftAvoids Z c.shorter ∧ LftAvoids Z c.longer) :
    AddCtx Z (Γ₁.killSet (Γ₁.live.filter (fun γ => ∃ c ∈ C, c.shorter = some γ ∧ LftDead Γ₁ c.longer)))
      (Γ₁'.killSet (Γ₁'.live.filter (fun γ => ∃ c ∈ C, c.shorter = some γ ∧
        LftDead Γ₁' c.longer))) := by
  have hA : Γ₁'.live.filter (fun γ => ∃ c ∈ C, c.shorter = some γ ∧ LftDead Γ₁' c.longer) =
      Γ₁.live.filter (fun γ => ∃ c ∈ C, c.shorter = some γ ∧ LftDead Γ₁ c.longer) := by
    ext x
    simp only [Finset.mem_filter, h.1, Finset.mem_union]
    constructor
    · rintro ⟨hx | hx, c, hc, hcs, hd⟩
      · exact ⟨hx, c, hc, hcs, h.le_rev.lftDead hd⟩
      · exact absurd hcs fun he => (hC c hc).1 x hx he
    · rintro ⟨hx, c, hc, hcs, hd⟩
      exact ⟨Or.inl hx, c, hc, hcs, h.leExcept.lftDead hd (hC c hc).2⟩
  rw [hA]
  exact h.killSet hZ _ fun z hz hm => hZ z hz (Finset.mem_filter.mp hm).1

theorem AddCtx.extend {Z : Finset BC.Lifetime} {Γ Γ' : BC.LftCtx} (h : AddCtx Z Γ Γ')
    (hZ : ∀ z ∈ Z, z ∉ Γ.live) (βs : List BC.Lifetime) (C : List BC.LftOptConstraint)
    (hβ : ∀ z ∈ Z, z ∉ βs)
    (hC : ∀ c ∈ C, LftAvoids Z c.shorter ∧ LftAvoids Z c.longer) :
    AddCtx Z (Γ.extend βs C) (Γ'.extend βs C) := by
  unfold BC.LftCtx.extend
  dsimp only
  apply AddCtx.extend_kill _ _ C hC
  · refine ⟨?_, h.2.1, ?_⟩
    · simp only [h.1]
      ext x
      simp only [Finset.mem_union]
      tauto
    · simp only [h.2.2, h.1]
      congr 1
      ext c
      simp only [Finset.mem_filter, Finset.mem_union]
      refine and_congr_right fun hc => ?_
      obtain ⟨c₀, hc₀, hf⟩ := List.mem_filterMap.mp (List.mem_toFinset.mp hc)
      have hsl : c₀.shorter = some c.shorter ∧ c₀.longer = some c.longer := by
        split at hf
        · rename_i γ γ' hs hl
          cases hf
          exact ⟨hs, hl⟩
        · cases hf
      have hs : c.shorter ∉ Z := fun hm => (hC c₀ hc₀).1 _ hm hsl.1
      have hl : c.longer ∉ Z := fun hm => (hC c₀ hc₀).2 _ hm hsl.2
      simp only [hs, hl, or_false]
  · intro z hz hm
    rcases Finset.mem_union.mp hm with hm | hm
    · exact hZ z hz hm
    · exact hβ z hz (List.mem_toFinset.mp hm)

theorem AddLiveInv.kill {Z : Finset BC.Lifetime} {Γ Γ' : LftCtx} {G G' : Finset BC.Lifetime}
    {ε ε' : Polarity} (h : AddLiveInv Z Γ Γ' G G' ε ε') (hZ : ∀ z ∈ Z, z ∉ Γ.toLftCtx.live)
    (α : Option BC.Lifetime) (hα : LftAvoids Z α) :
    AddLiveInv Z (Γ.kill α) (Γ'.kill α) G G' ε ε' :=
  ⟨h.1.kill hZ α hα, h.2⟩

/-- The leaf hypothesis `kill(Γ, G) ≤_Z kill(Γ′, G′)` of the invariant. -/
theorem AddLiveInv.killSet {Z : Finset BC.Lifetime} {Γ Γ' : LftCtx} {G G' : Finset BC.Lifetime}
    {ε ε' : Polarity} (h : AddLiveInv Z Γ Γ' G G' ε ε') (hZ : ∀ z ∈ Z, z ∉ Γ.toLftCtx.live) :
    AddCtx Z (Γ.toLftCtx.killSet G) (Γ'.toLftCtx.killSet G') :=
  h.2.1 ▸ h.1.killSet hZ G h.2.2.1

theorem AddCtx.lifetimes_sub {Z : Finset BC.Lifetime} {Γ Γ' : BC.LftCtx} (h : AddCtx Z Γ Γ') :
    Γ.lifetimes ⊆ Γ'.lifetimes := by
  intro x hx
  simp only [BC.LftCtx.lifetimes, Finset.mem_union, h.1, h.2.1, h.2.2] at hx ⊢
  tauto

/-- One opening step of `PosOccurrence.addLive_back`: the target binders are fresh for the
    source sets, and the opened contexts are `AddCtx Z`-related. -/
private theorem addLive_open {Z : Finset BC.Lifetime} {Γ_b Γ_b' : LftCtx} {G : Finset BC.Lifetime}
    {Γs Γt : LftCtx} {K : Finset BC.LftConstraint} {n : Nat} {C : List BC.LftVarConstraint}
    {τs : List BC.Value} {τ_o τb : BC.Value} {βs : List BC.Lifetime}
    (hb : Γ_b.toLftCtx.lifetimes ⊆ Γ_b'.toLftCtx.lifetimes)
    (hfr : BC.Fresh n βs (Γt.lifetimes ∪ BC.LftConstraint.lifetimes K ∪ Γ_b'.lifetimes ∪ G ∪
      (BC.Value.fnPtr n C τs τ_o).allLifetimes))
    (hτb : ∀ x ∈ τb.allLifetimes, x ∈ (BC.Value.fnPtr n C τs τ_o).allLifetimes)
    (hΓ : AddCtx Z Γs.toLftCtx Γt.toLftCtx) (hZ : ∀ z ∈ Z, z ∉ Γs.toLftCtx.live)
    (hZK : ∀ z ∈ Z, z ∉ BC.LftConstraint.lifetimes K)
    (hZv : ∀ z ∈ Z, z ∉ (BC.Value.fnPtr n C τs τ_o).allLifetimes) :
    BC.Fresh n βs (Γs.lifetimes ∪ BC.LftConstraint.lifetimes K ∪ Γ_b.lifetimes ∪ G ∪
      (BC.Value.fnPtr n C τs τ_o).allLifetimes) ∧
    AddCtx Z (Γs.liftExtend βs (BC.LftVarConstraint.openFree (βs.map some) C)).toLftCtx
      (Γt.liftExtend βs (BC.LftVarConstraint.openFree (βs.map some) C)).toLftCtx ∧
    (∀ z ∈ Z,
      z ∉ (Γs.liftExtend βs (BC.LftVarConstraint.openFree (βs.map some) C)).toLftCtx.live) ∧
    (∀ z ∈ Z, z ∉ BC.LftConstraint.lifetimes
      (K ∪ storedConstraints (BC.LftVarConstraint.openFree (βs.map some) C))) ∧
    (∀ z ∈ Z, z ∉ (τb.openBody (βs.map some)).allLifetimes) := by
  have hcomp := BC.Value.allLifetimes_fnPtr_components (n := n) (C := C) (τs := τs) (τ := τ_o)
  have hZβ : ∀ z ∈ Z, z ∉ βs := fun z hz hβ => hfr.not_mem hβ (by
    have hl : z ∈ Γt.toLftCtx.live := by
      rw [hΓ.1]
      exact Finset.mem_union_right _ hz
    simp only [BC.LftCtx.lifetimes, Finset.mem_union]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hl))))))
  refine ⟨hfr.mono ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    simp only [Finset.mem_union] at hx ⊢
    rcases hx with (((hx | hx) | hx) | hx) | hx
    · exact Or.inl (Or.inl (Or.inl (Or.inl (hΓ.lifetimes_sub hx))))
    · exact Or.inl (Or.inl (Or.inl (Or.inr hx)))
    · exact Or.inl (Or.inl (Or.inr (hb hx)))
    · exact Or.inl (Or.inr hx)
    · exact Or.inr hx
  · show AddCtx Z (Γs.toLftCtx.extend _ _) (Γt.toLftCtx.extend _ _)
    refine hΓ.extend hZ βs _ hZβ fun c hc => ⟨fun z hz he => ?_, fun z hz he => ?_⟩
    · rcases BC.LftVarConstraint.mem_openFree hc (.inl he) with hm | hm
      · exact hZv z hz (hcomp.1 z hm)
      · exact hZβ z hz hm
    · rcases BC.LftVarConstraint.mem_openFree hc (.inr he) with hm | hm
      · exact hZv z hz (hcomp.1 z hm)
      · exact hZβ z hz hm
  · intro z hz hm
    rcases mem_extend_live hm with hm | hm
    · exact hZ z hz hm
    · exact hZβ z hz hm
  · intro z hz hm
    rcases mem_lifetimes_union hm with hm | hm
    · exact hZK z hz hm
    · rcases mem_lifetimes_stored_open hm with hm | hm
      · exact hZv z hz (hcomp.1 z hm)
      · exact hZβ z hz hm
  · intro z hz hm
    rcases BC.Value.mem_allLifetimes_openBody hm with hm | hm
    · exact hZv z hz (hτb z hm)
    · exact hZβ z hz hm

/-- **Descent of an output occurrence along `Reorg-FreshLifetime`** (fresh-pm): an occurrence
    read in a context with the fresh lifetimes `Z` added live is, with the same binders, an
    occurrence read in the source context; the opened contexts stay `AddCtx Z`-related, the
    stored constraints and the occurrence avoid `Z`. -/
theorem PosOccurrence.addLive_back {Z : Finset BC.Lifetime} {Γ_b Γ_b' : LftCtx}
    {G : Finset BC.Lifetime} {D : BC.DeclCtx} {Γt : LftCtx} {K : Finset BC.LftConstraint}
    {B : List BC.Lifetime} {variance : BC.Variance} {v : BC.Value} {Γt' : LftCtx}
    {K' : Finset BC.LftConstraint} {B' : List BC.Lifetime} {o : BC.Lifetime}
    (hb : Γ_b.toLftCtx.lifetimes ⊆ Γ_b'.toLftCtx.lifetimes)
    (h : PosOccurrence Γ_b' G D Γt K B variance v Γt' K' B' o) :
    ∀ Γs : LftCtx, AddCtx Z Γs.toLftCtx Γt.toLftCtx → (∀ z ∈ Z, z ∉ Γs.toLftCtx.live) →
      (∀ z ∈ Z, z ∉ BC.LftConstraint.lifetimes K) → (∀ z ∈ Z, z ∉ v.allLifetimes) →
      ∃ Γs' : LftCtx, PosOccurrence Γ_b G D Γs K B variance v Γs' K' B' o ∧
        AddCtx Z Γs'.toLftCtx Γt'.toLftCtx ∧
        (∀ z ∈ Z, z ∉ BC.LftConstraint.lifetimes K') ∧ o ∉ Z := by
  induction h with
  | shrBorrowLft he hΓ' hK' hB hv =>
      intro Γs hΓ hZ hZK hZv
      subst he hΓ' hK' hB
      refine ⟨Γs, .shrBorrowLft rfl rfl rfl rfl hv, hΓ, hZK, fun hm => hZv _ hm ?_⟩
      simp [BC.Value.allLifetimes, BC.LftVar.ofOpt]
  | shrBorrow he _ ih =>
      intro Γs hΓ hZ hZK hZv
      subst he
      obtain ⟨Γs', hocc, hΓ', hK', ho⟩ := ih Γs hΓ hZ hZK
        (fun z hz hm => hZv z hz (by simp [BC.Value.allLifetimes, hm]))
      exact ⟨Γs', .shrBorrow rfl hocc, hΓ', hK', ho⟩
  | mutBorrowLft he hΓ' hK' hB hv =>
      intro Γs hΓ hZ hZK hZv
      subst he hΓ' hK' hB
      refine ⟨Γs, .mutBorrowLft rfl rfl rfl rfl hv, hΓ, hZK, fun hm => hZv _ hm ?_⟩
      simp [BC.Value.allLifetimes, BC.LftVar.ofOpt]
  | mutBorrowPromise he _ ih =>
      intro Γs hΓ hZ hZK hZv
      subst he
      obtain ⟨Γs', hocc, hΓ', hK', ho⟩ := ih Γs hΓ hZ hZK
        (fun z hz hm => hZv z hz (by simp [BC.Value.allLifetimes, hm]))
      exact ⟨Γs', .mutBorrowPromise rfl hocc, hΓ', hK', ho⟩
  | mutBorrowCurrent he _ ih =>
      intro Γs hΓ hZ hZK hZv
      subst he
      obtain ⟨Γs', hocc, hΓ', hK', ho⟩ := ih Γs hΓ hZ hZK
        (fun z hz hm => hZv z hz (by simp [BC.Value.allLifetimes, hm]))
      exact ⟨Γs', .mutBorrowCurrent rfl hocc, hΓ', hK', ho⟩
  | box he _ ih =>
      intro Γs hΓ hZ hZK hZv
      subst he
      obtain ⟨Γs', hocc, hΓ', hK', ho⟩ := ih Γs hΓ hZ hZK
        (fun z hz hm => hZv z hz (by simp [BC.Value.allLifetimes, hm]))
      exact ⟨Γs', .box rfl hocc, hΓ', hK', ho⟩
  | tuple he i hi _ ih =>
      intro Γs hΓ hZ hZK hZv
      subst he
      obtain ⟨Γs', hocc, hΓ', hK', ho⟩ := ih Γs hΓ hZ hZK
        (fun z hz hm => hZv z hz (by
          simp only [BC.Value.allLifetimes]
          exact BC.Values.mem_foldl_allLifetimes (List.getElem_mem hi) hm))
      exact ⟨Γs', .tuple rfl i hi hocc, hΓ', hK', ho⟩
  | adtLft he hΓ' hK' hB i hi hd hκ hv =>
      intro Γs hΓ hZ hZK hZv
      subst he hΓ' hK' hB
      refine ⟨Γs, .adtLft rfl rfl rfl rfl i hi hd hκ hv, hΓ, hZK, fun hm => hZv _ hm ?_⟩
      have hm := List.getElem_mem hi
      rw [hκ] at hm
      simp [BC.Value.allLifetimes]
      exact .inl ⟨_, hm, rfl⟩
  | adtArg he j hj hd _ ih =>
      intro Γs hΓ hZ hZK hZv
      subst he
      obtain ⟨Γs', hocc, hΓ', hK', ho⟩ := ih Γs hΓ hZ hZK
        (fun z hz hm => hZv z hz (by
          simp only [BC.Value.allLifetimes]
          exact Finset.mem_union_right _
            (BC.Values.mem_foldl_allLifetimes (List.getElem_mem hj) hm)))
      exact ⟨Γs', .adtArg rfl j hj hd hocc, hΓ', hK', ho⟩
  | cons he k hk _ ih =>
      intro Γs hΓ hZ hZK hZv
      subst he
      obtain ⟨Γs', hocc, hΓ', hK', ho⟩ := ih Γs hΓ hZ hZK
        (fun z hz hm => hZv z hz (by
          simp only [BC.Value.allLifetimes]
          exact Finset.mem_union_right _
            (BC.Values.mem_foldl_allLifetimes (List.getElem_mem hk) hm)))
      exact ⟨Γs', .cons rfl k hk hocc, hΓ', hK', ho⟩
  | fnPtrParam he k hk hfr hB₁ _ ih =>
      intro Γs hΓ hZ hZK hZv
      subst he hB₁
      obtain ⟨hfr', hΓo, hZo, hZKo, hZbo⟩ := addLive_open (Γ_b := Γ_b) hb hfr
        (fun x hx => BC.Value.allLifetimes_fnPtr_components.2.1 _ (List.getElem_mem hk) x hx)
        hΓ hZ hZK hZv
      obtain ⟨Γs', hocc, hΓ', hK', ho⟩ := ih _ hΓo hZo hZKo hZbo
      exact ⟨Γs', .fnPtrParam rfl k hk hfr' rfl hocc, hΓ', hK', ho⟩
  | fnPtrOut he hfr hB₁ _ ih =>
      intro Γs hΓ hZ hZK hZv
      subst he hB₁
      obtain ⟨hfr', hΓo, hZo, hZKo, hZbo⟩ := addLive_open (Γ_b := Γ_b) hb hfr
        BC.Value.allLifetimes_fnPtr_components.2.2 hΓ hZ hZK hZv
      obtain ⟨Γs', hocc, hΓ', hK', ho⟩ := ih _ hΓo hZo hZKo hZbo
      exact ⟨Γs', .fnPtrOut rfl hfr' rfl hocc, hΓ', hK', ho⟩
  | ifThenElse he hτ _ ih =>
      intro Γs hΓ hZ hZK hZv
      subst he
      obtain ⟨Γs', hocc, hΓ', hK', ho⟩ := ih Γs hΓ hZ hZK
        (fun z hz hm => hZv z hz (by
          rcases hτ with rfl | rfl
          · simp [BC.Value.allLifetimes, hm]
          · simp [BC.Value.allLifetimes, hm]))
      exact ⟨Γs', .ifThenElse rfl hτ hocc, hΓ', hK', ho⟩

/-- `safe` survives `Reorg-FreshLifetime` (fresh-pm): the anchors stay frozen and live in the
    killed protection context, a dead lifetime reached from an anchor is not fresh. -/
theorem Safe.addLive {Z : Finset BC.Lifetime} {Γ_b Γ_b' Γs Γt : LftCtx}
    {G : Finset BC.Lifetime} {K : Finset BC.LftConstraint} {B : List BC.Lifetime}
    {o : BC.Lifetime} (h : Safe Γ_b G Γs K B o)
    (hb : AddCtx Z Γ_b.toLftCtx Γ_b'.toLftCtx) (hZb : ∀ z ∈ Z, z ∉ Γ_b.toLftCtx.live)
    (ha : AnchorT Γ_b Γ_b')
    (hZG : ∀ z ∈ Z, z ∉ G) (hΓ : AddCtx Z Γs.toLftCtx Γt.toLftCtx)
    (hZK : ∀ z ∈ Z, z ∉ BC.LftConstraint.lifetimes K) :
    Safe Γ_b' G Γt K B o := by
  have hkill := hb.killSet hZb G hZG
  have hfrz : ∀ r, r ∈ Γ_b.frozen → r ∈ Γ_b'.frozen := fun r hr => by
    show r ∈ Γ_b'.toLftCtx.frozen
    rw [hb.2.1]
    exact hr
  have hlive : ∀ r, LftLive (Γ_b.toLftCtx.killSet G) r →
      LftLive (Γ_b'.toLftCtx.killSet G) r := fun r hr => by
    show r ∈ (Γ_b'.toLftCtx.killSet G).live
    rw [hkill.1]
    exact Finset.mem_union_left _ hr
  induction h with
  | anchor hr hanc hk hpath =>
      exact .anchor (hfrz _ hr) (fun g hg => ha g _ hr (hanc g hg)) (hlive _ hk) hpath
  | dead hr hanc hk hpath hd =>
      rename_i r d
      refine .dead (hfrz _ hr) (fun g hg => ha g _ hr (hanc g hg)) (hlive _ hk) hpath
        (.mem fun hm => ?_)
      have hm' : d ∈ Γs.toLftCtx.live ∪ Z := hΓ.1 ▸ hm
      rcases Finset.mem_union.mp hm' with hm' | hm'
      · exact BC.LftDead.not_live hd hm'
      · rcases Relation.ReflTransGen.cases_tail hpath with rfl | ⟨c, _, hc⟩
        · exact hZb d hm' (Γ_b.toLftCtx.frozenLive hr)
        · exact hZK d hm' (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hc))
  | bound hoB _ ih => exact .bound hoB fun γ hγ => ih γ hγ

/-- **`protected` survives `Reorg-FreshLifetime`** (fresh-pm): the reading and protection
    contexts both get the fresh lifetimes `Z`, which occur neither in the protected type nor in
    `G`. -/
theorem Protected.addLive {Z : Finset BC.Lifetime} {Γ_b Γ_b' Γ Γ' : LftCtx}
    {G : Finset BC.Lifetime} {D : BC.DeclCtx} {τ : BC.Value}
    (hΓ : AddCtx Z Γ.toLftCtx Γ'.toLftCtx) (hZ : ∀ z ∈ Z, z ∉ Γ.toLftCtx.live)
    (hb : AddCtx Z Γ_b.toLftCtx Γ_b'.toLftCtx) (hZb : ∀ z ∈ Z, z ∉ Γ_b.toLftCtx.live)
    (ha : AnchorT Γ_b Γ_b')
    (hZG : ∀ z ∈ Z, z ∉ G) (hZτ : ∀ z ∈ Z, z ∉ τ.allLifetimes)
    (h : Protected Γ_b G D Γ τ) : Protected Γ_b' G D Γ' τ := by
  rintro Γt Kt Bt o ⟨hocc, hlive⟩
  have hZK : ∀ z ∈ Z, z ∉ BC.LftConstraint.lifetimes Γ.constraints := fun z hz hm =>
    hZ z hz (Γ.toLftCtx.lifetimes_sub_live z (by
      unfold BC.LftCtx.lifetimes
      exact Finset.mem_union_right _ hm))
  have hK : Γ'.constraints = Γ.constraints := hΓ.2.2
  rw [hK] at hocc
  obtain ⟨Γs, hsrc, hΓs, hZK', ho⟩ :=
    hocc.addLive_back (Γ_b := Γ_b) hb.lifetimes_sub Γ hΓ hZ hZK hZτ
  have hls : LftLive Γs.toLftCtx o := by
    have hm : o ∈ Γs.toLftCtx.live ∪ Z := hΓs.1 ▸ hlive
    rcases Finset.mem_union.mp hm with hm | hm
    · exact hm
    · exact absurd hm ho
  exact (h _ _ _ _ ⟨hsrc, hls⟩).addLive hb hZb ha hZG hΓs hZK'

/-- The lifetimes of the protection context of a polarity (proof-only). -/
def Polarity.baseLifetimes : Polarity → Finset BC.Lifetime
  | .circ => ∅
  | .pos Γ_b => Γ_b.toLftCtx.lifetimes
  | .pm Γ_b => Γ_b.toLftCtx.lifetimes
  | .neg Γ_b => Γ_b.toLftCtx.lifetimes

/-- Renaming the target of `AddCtx` along a permutation fixing the source. -/
theorem AddCtx.rename (ρ : Equiv.Perm BC.Lifetime) {Z : Finset BC.Lifetime} {Γ Γ' : BC.LftCtx}
    (h : AddCtx Z Γ Γ') (hfix : ∀ x ∈ Γ.lifetimes, ρ x = x) :
    AddCtx (Z.image ρ) Γ (Γ'.substLifetimes ρ) := by
  have hΓ := BC.LftCtx.substLifetimes_eq_self ρ hfix
  refine ⟨?_, ?_, ?_⟩
  · rw [BC.LftCtx.substLifetimes_live', h.1, Finset.image_union]
    exact congrArg (· ∪ Z.image ρ) (congrArg BC.LftCtx.live hΓ)
  · rw [BC.LftCtx.substLifetimes_frozen', h.2.1]
    exact congrArg BC.LftCtx.frozen hΓ
  · rw [BC.LftCtx.substLifetimes_constraints', h.2.2]
    exact congrArg BC.LftCtx.constraints hΓ

/-- Renaming the target polarity of `Polarity.AddLiveRel` along a permutation fixing the source
    protection context and sending `Z` outside its live lifetimes. -/
theorem Polarity.AddLiveRel.rename (ρ : Equiv.Perm BC.Lifetime) {Z : Finset BC.Lifetime}
    {ε ε' : Polarity} (h : Polarity.AddLiveRel Z ε ε')
    (hfix : ∀ x ∈ ε.baseLifetimes, ρ x = x) (hout : ∀ z ∈ Z.image ρ, z ∉ ε.baseLifetimes) :
    ∃ ε'' : Polarity, Polarity.AddLiveRel (Z.image ρ) ε ε'' ∧
      Polarity.RenameRel ρ.symm ε'' ε' := by
  have hback : ∀ Γ_b' : LftCtx, Γ_b'.toLftCtx =
      BC.LftCtx.substLifetimes ρ.symm (LftCtx.substLifetimes ρ Γ_b').toLftCtx := fun Γ_b' =>
    (BC.LftCtx.substLifetimes_symm ρ Γ_b'.toLftCtx).symm
  cases ε with
  | circ =>
      refine ⟨.circ, rfl, ?_⟩
      have h' : ε' = .circ := h
      subst h'
      rfl
  | pos Γ_b =>
      obtain ⟨Γ_b', rfl, hb, -, ha⟩ := h
      exact ⟨.pos (LftCtx.substLifetimes ρ Γ_b'), ⟨_, rfl, hb.rename ρ hfix,
        fun z hz hl => hout z hz (BC.LftCtx.live_sub_lifetimes _ z hl),
        fun g r hr hra => Finset.mem_image.mpr ⟨(g, r), ha g r hr hra, by
          have hg := Γ_b.frozenLive (Γ_b.anchorsFrozen _ hra).1
          simp only [Prod.map, Prod.mk.injEq]
          exact ⟨hfix g (by simp [Polarity.baseLifetimes, BC.LftCtx.lifetimes, hg]),
            hfix r (by simp [Polarity.baseLifetimes, BC.LftCtx.lifetimes, hr])⟩⟩⟩,
        Γ_b', rfl, hback Γ_b', fun g r _ hra => by
          obtain ⟨⟨g₀, a₀⟩, ha', he⟩ := Finset.mem_image.mp hra
          simp only [Prod.map, Prod.mk.injEq] at he
          obtain ⟨rfl, rfl⟩ := he
          simpa using ha'⟩
  | pm Γ_b =>
      obtain ⟨Γ_b', rfl, hb, -, ha⟩ := h
      exact ⟨.pm (LftCtx.substLifetimes ρ Γ_b'), ⟨_, rfl, hb.rename ρ hfix,
        fun z hz hl => hout z hz (BC.LftCtx.live_sub_lifetimes _ z hl),
        fun g r hr hra => Finset.mem_image.mpr ⟨(g, r), ha g r hr hra, by
          have hg := Γ_b.frozenLive (Γ_b.anchorsFrozen _ hra).1
          simp only [Prod.map, Prod.mk.injEq]
          exact ⟨hfix g (by simp [Polarity.baseLifetimes, BC.LftCtx.lifetimes, hg]),
            hfix r (by simp [Polarity.baseLifetimes, BC.LftCtx.lifetimes, hr])⟩⟩⟩,
        Γ_b', rfl, hback Γ_b', fun g r _ hra => by
          obtain ⟨⟨g₀, a₀⟩, ha', he⟩ := Finset.mem_image.mp hra
          simp only [Prod.map, Prod.mk.injEq] at he
          obtain ⟨rfl, rfl⟩ := he
          simpa using ha'⟩
  | neg Γ_b =>
      obtain ⟨Γ_b', rfl, hb, -, ha⟩ := h
      exact ⟨.neg (LftCtx.substLifetimes ρ Γ_b'), ⟨_, rfl, hb.rename ρ hfix,
        fun z hz hl => hout z hz (BC.LftCtx.live_sub_lifetimes _ z hl),
        fun g r hr hra => Finset.mem_image.mpr ⟨(g, r), ha g r hr hra, by
          have hg := Γ_b.frozenLive (Γ_b.anchorsFrozen _ hra).1
          simp only [Prod.map, Prod.mk.injEq]
          exact ⟨hfix g (by simp [Polarity.baseLifetimes, BC.LftCtx.lifetimes, hg]),
            hfix r (by simp [Polarity.baseLifetimes, BC.LftCtx.lifetimes, hr])⟩⟩⟩,
        Γ_b', rfl, hback Γ_b', fun g r _ hra => by
          obtain ⟨⟨g₀, a₀⟩, ha', he⟩ := Finset.mem_image.mp hra
          simp only [Prod.map, Prod.mk.injEq] at he
          obtain ⟨rfl, rfl⟩ := he
          simpa using ha'⟩

theorem Polarity.AddLiveRel.not_mem_base {Z : Finset BC.Lifetime} {ε ε' : Polarity}
    (h : Polarity.AddLiveRel Z ε ε') : ∀ z ∈ Z, z ∉ ε.baseLifetimes := by
  cases ε with
  | circ => exact fun _ _ hm => absurd hm (Finset.notMem_empty _)
  | pos Γ_b =>
      obtain ⟨_, -, -, hZb, -⟩ := h
      exact fun z hz hm => hZb z hz (BC.LftCtx.lifetimes_sub_live _ z hm)
  | pm Γ_b =>
      obtain ⟨_, -, -, hZb, -⟩ := h
      exact fun z hz hm => hZb z hz (BC.LftCtx.lifetimes_sub_live _ z hm)
  | neg Γ_b =>
      obtain ⟨_, -, -, hZb, -⟩ := h
      exact fun z hz hm => hZb z hz (BC.LftCtx.lifetimes_sub_live _ z hm)

/-- **The renaming of `Trans` and `-FnPtr-Pos`** (fresh-pm): a permutation `ρ` fixing the source
    context, its protection context, `G`, the outer types and `A` sends `Z` away from `Y`; the
    invariant moves to `ρ(Γ′)`, and the target polarity is renamed back by `ρ⁻¹`. -/
theorem AddLiveInv.swap_away {Z : Finset BC.Lifetime} {Γ Γ' : LftCtx} {G : Finset BC.Lifetime}
    {ε ε' : Polarity} (X Y : Finset BC.Lifetime) (hX : AddLiveInv Z Γ Γ' G G ε ε')
    (hZ : ∀ z ∈ Z, z ∉ Γ.toLftCtx.live) (hZX : ∀ z ∈ Z, z ∉ X) :
    ∃ (ρ : Equiv.Perm BC.Lifetime) (ε'' : Polarity),
      (∀ x ∈ X, ρ.symm x = x) ∧ (∀ x ∈ X, ρ x = x) ∧ (∀ z ∈ Z.image ρ, z ∉ Y) ∧
      (∀ z ∈ Z.image ρ, z ∉ X) ∧
      AddLiveInv (Z.image ρ) Γ (LftCtx.substLifetimes ρ Γ') G G ε ε'' ∧
      Polarity.RenameRel ρ.symm ε'' ε' ∧ (∀ z ∈ Z.image ρ, z ∉ Γ.toLftCtx.live) := by
  set X' := X ∪ Γ.toLftCtx.lifetimes ∪ G ∪ ε.baseLifetimes with hX'
  have hZX' : ∀ z ∈ Z, z ∉ X' := fun z hz hm => by
    simp only [hX', Finset.mem_union] at hm
    rcases hm with ((hm | hm) | hm) | hm
    · exact hZX z hz hm
    · exact hZ z hz (BC.LftCtx.lifetimes_sub_live _ z hm)
    · exact hX.2.2.1 z hz hm
    · exact hX.2.2.2.not_mem_base z hz hm
  obtain ⟨ρ, hfix, hZ'⟩ := BC.exists_swap_away Z X' Y hZX'
  have hfix' : ∀ x ∈ X', ρ.symm x = x := fun x hx => by
    conv_lhs => rw [← hfix x hx]
    simp
  have hout : ∀ z ∈ Z.image ρ, z ∉ X' := fun z hz => by
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
    exact (hZ' y hy).2
  obtain ⟨ε'', hrel, hren⟩ := hX.2.2.2.rename ρ (fun x hx => hfix x (by simp [hX', hx]))
    (fun z hz hm => hout z hz (by simp [hX', hm]))
  refine ⟨ρ, ε'', fun x hx => hfix' x (by simp [hX', hx]), fun x hx => hfix x (by simp [hX', hx]),
    fun z hz => ?_, fun z hz hm => hout z hz (by simp [hX', hm]),
    ⟨hX.1.rename ρ (fun x hx => hfix x (by simp [hX', hx])), rfl,
      fun z hz hm => hout z hz (by simp [hX', hm]), hrel⟩, hren,
    fun z hz hl => hout z hz (by simp [hX', BC.LftCtx.live_sub_lifetimes _ z hl])⟩
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
  exact (hZ' y hy).1

theorem AddCtx.mem_lifetimes {Z : Finset BC.Lifetime} {Γ Γ' : BC.LftCtx} (h : AddCtx Z Γ Γ')
    {x : BC.Lifetime} (hx : x ∈ Γ'.lifetimes) : x ∈ Γ.lifetimes ∨ x ∈ Z := by
  simp only [BC.LftCtx.lifetimes, Finset.mem_union, h.1, h.2.1, h.2.2] at hx ⊢
  tauto

/-- The opened contexts of `-FnPtr-Pos` under `Reorg-FreshLifetime` (fresh-pm): binders and
    opened constraints avoiding `Z`, the binders stay fresh, the opened contexts are
    `AddCtx Z`-related and the opened constraints stay satisfied. -/
theorem fnPos_addLive {Z : Finset BC.Lifetime} {Γ Γ' Γ_b Γ_b' : LftCtx} {G X Y : Finset BC.Lifetime}
    {n : Nat} {βs : List BC.Lifetime} {Co Cs : List BC.LftOptConstraint}
    (hΓ : AddCtx Z Γ.toLftCtx Γ'.toLftCtx) (hZ : ∀ z ∈ Z, z ∉ Γ.toLftCtx.live)
    (hb : AddCtx Z Γ_b.toLftCtx Γ_b'.toLftCtx)
    (hfr : BC.Fresh n βs (Γ.lifetimes ∪ Γ_b.lifetimes ∪ G ∪ X ∪ Y)) (hZβ : ∀ z ∈ Z, z ∉ βs)
    (hCo : ∀ c ∈ Co, LftAvoids Z c.shorter ∧ LftAvoids Z c.longer)
    (hCs : ∀ c ∈ Cs, LftAvoids Z c.shorter)
    (hsat : (Γ.liftExtend βs Co).toLftCtx.SatisfiesList Cs) :
    BC.Fresh n βs (Γ'.lifetimes ∪ Γ_b'.lifetimes ∪ G ∪ X ∪ Y) ∧
      AddCtx Z (Γ.liftExtend βs Co).toLftCtx (Γ'.liftExtend βs Co).toLftCtx ∧
      (∀ z ∈ Z, z ∉ (Γ.liftExtend βs Co).toLftCtx.live) ∧
      (Γ'.liftExtend βs Co).toLftCtx.SatisfiesList Cs := by
  have hext : AddCtx Z (Γ.liftExtend βs Co).toLftCtx (Γ'.liftExtend βs Co).toLftCtx :=
    hΓ.extend hZ βs Co hZβ hCo
  refine ⟨BC.Fresh.of_forall hfr.1 hfr.2.1 (fun β hβ hm => ?_), hext, fun z hz hm => ?_,
    fun c hc => hext.leExcept.lftLe (hsat c hc) (hCs c hc)⟩
  · have h0 := hfr.not_mem hβ
    simp only [Finset.mem_union, not_or] at hm h0
    rcases hm with (((hm | hm) | hm) | hm) | hm
    · rcases hΓ.mem_lifetimes hm with hm | hm
      · exact h0.1.1.1.1 hm
      · exact hZβ β hm hβ
    · rcases hb.mem_lifetimes hm with hm | hm
      · exact h0.1.1.1.2 hm
      · exact hZβ β hm hβ
    · exact h0.1.1.2 hm
    · exact h0.1.2 hm
    · exact h0.2 hm
  · rcases mem_extend_live hm with hm | hm
    · exact hZ z hz hm
    · exact hZβ z hz hm

end BorrowCheck.LLBCA

end
