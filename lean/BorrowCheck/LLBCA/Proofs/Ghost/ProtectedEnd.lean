/-
  BorrowCheck.LLBCA.Proofs.Ghost.ProtectedEnd — `protected` under lifetime ending, and the
  ending of the mixed judgements at `±` used by spec § 7, R2 (`mixed_endLifetimes`).

  The polarity-general ending (`MixedEndPol.lean`) is instantiated at the concrete ending of
  `Reorg-EndLifetimes`: the protection context `Γ₀` is kept (`R Γ_b Γ_b′ := Γ_b = Γ₀ ∧
  Γ_b′ = Γ₀`), and the ending context keeps the lifetimes of `Γ₀` live and does not grow the
  ghosts (`Q Ξ G G′ := Γ₀.live ⊆ Ξ.live ∧ G′ ⊆ G`).
-/
module

public import BorrowCheck.LLBCA.Proofs.Ghost.MixedEndPol
public import BorrowCheck.LLBCA.Proofs.Ghost.MixedTransportPol

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftLive LftDead)

/-- The correspondence between a source and a target occurrence under the ending `Ξf`
    (proof-only): a stored edge of the source starting at a lifetime not ended by `Ξf` is a
    target path, or reaches through a target path a lifetime dead in the target (the first
    edge broken by the ending: an ended where-clause target becomes `∅`, and `extend` kills its
    lower bound); the target upper bounds of a source binder are source ones, not ended; the
    source binders read in the target (stored, or live) are target binders (a target binder
    killed by its opening may be re-chosen later, so not every source binder has a target
    counterpart); and the lifetimes not ended by `Ξf` that are dead in the source are dead in
    the target. -/
structure EndSafeRel (Ξf : BC.LftCtx) (Γs Γt : LftCtx) (Ks Kt : Finset BC.LftConstraint)
    (Bs Bt : List BC.Lifetime) : Prop where
  edge : ∀ a b, (⟨a, b⟩ : BC.LftConstraint) ∈ Ks → ¬ LftDead Ξf (some a) →
    (¬ LftDead Ξf (some b) ∧ LftPath Kt a b) ∨
      ∃ u, LftPath Kt a u ∧ LftDead Γt.toLftCtx (some u)
  up : ∀ o ∈ Bs, ∀ γ, (⟨o, γ⟩ : BC.LftConstraint) ∈ Kt →
    (⟨o, γ⟩ : BC.LftConstraint) ∈ Ks ∧ ¬ LftDead Ξf (some γ)
  binder : ∀ b ∈ Bs, (b ∈ BC.LftConstraint.lifetimes Kt ∨ LftLive Γt.toLftCtx b) → b ∈ Bt
  dead : ∀ d, LftDead Γs.toLftCtx (some d) → ¬ LftDead Ξf (some d) →
    LftDead Γt.toLftCtx (some d)

/-- First broken edge: a source path from a lifetime not ended by `Ξf` is a target path to a
    lifetime not ended, or reaches through a target path a lifetime dead in the target. -/
theorem EndSafeRel.path {Ξf : BC.LftCtx} {Γs Γt : LftCtx} {Ks Kt : Finset BC.LftConstraint}
    {Bs Bt : List BC.Lifetime} (hr : EndSafeRel Ξf Γs Γt Ks Kt Bs Bt) {a b : BC.Lifetime}
    (h : LftPath Ks a b) (ha : ¬ LftDead Ξf (some a)) :
    (¬ LftDead Ξf (some b) ∧ LftPath Kt a b) ∨
      ∃ u, LftPath Kt a u ∧ LftDead Γt.toLftCtx (some u) := by
  induction h with
  | refl => exact .inl ⟨ha, Relation.ReflTransGen.refl⟩
  | tail _ hcb ih =>
      rcases ih with ⟨hc, hac⟩ | ⟨u, hau, hu⟩
      · rcases hr.edge _ _ hcb hc with ⟨hb, hcb'⟩ | ⟨u, hcu, hu⟩
        · exact .inl ⟨hb, hac.trans hcb'⟩
        · exact .inr ⟨u, hac.trans hcu, hu⟩
      · exact .inr ⟨u, hau, hu⟩

/-- **`safe` under lifetime ending**: a source `safe` of a lifetime not ended by `Ξf` gives a
    target one. The anchors are not ended and stay live in `kill(Γ_b, G′)` (`hA`); a path from
    an anchor persists or is broken by the ending, which yields `Safe-Dead`. -/
theorem Safe.endLifetimes {Γ_b Γs Γt : LftCtx} {G G' : Finset BC.Lifetime} {Ξf : BC.LftCtx}
    {Ks Kt : Finset BC.LftConstraint} {Bs Bt : List BC.Lifetime} {o : BC.Lifetime}
    (h : Safe Γ_b G Γs Ks Bs o) (hr : EndSafeRel Ξf Γs Γt Ks Kt Bs Bt) (hGG : G' ⊆ G)
    (hA : ∀ r ∈ Γ_b.frozen, LftLive (Γ_b.toLftCtx.killSet G) r →
      ¬ LftDead Ξf (some r) ∧ LftLive (Γ_b.toLftCtx.killSet G') r)
    (ho : ¬ LftDead Ξf (some o)) (hrd : o ∈ BC.LftConstraint.lifetimes Kt ∨ LftLive Γt.toLftCtx o) :
    Safe Γ_b G' Γt Kt Bt o := by
  induction h with
  | anchor hfr hanc hk hpath =>
      obtain ⟨hr₀, hk'⟩ := hA _ hfr hk
      rcases hr.path hpath hr₀ with ⟨_, hp⟩ | ⟨u, hp, hu⟩
      · exact .anchor hfr (fun g hg => hanc g (hGG hg)) hk' hp
      · exact .dead hfr (fun g hg => hanc g (hGG hg)) hk' hp hu
  | dead hfr hanc hk hpath hd =>
      obtain ⟨hr₀, hk'⟩ := hA _ hfr hk
      rcases hr.path hpath hr₀ with ⟨hdn, hp⟩ | ⟨u, hp, hu⟩
      · exact .dead hfr (fun g hg => hanc g (hGG hg)) hk' hp (hr.dead _ hd hdn)
      · exact .dead hfr (fun g hg => hanc g (hGG hg)) hk' hp hu
  | bound hoB _ ih =>
      refine .bound (hr.binder _ hoB hrd) (fun γ hγ => ?_)
      obtain ⟨hγs, hγd⟩ := hr.up _ hoB _ hγ
      exact ih γ hγs hγd (.inl (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hγ)))

/-! ### Back-translation of the output occurrences under ending -/

theorem mem_storedConstraints {C : List BC.LftOptConstraint} {a b : BC.Lifetime} :
    (⟨a, b⟩ : BC.LftConstraint) ∈ storedConstraints C ↔
      ∃ c ∈ C, c.shorter = some a ∧ c.longer = some b := by
  simp only [storedConstraints, List.mem_toFinset, List.mem_filterMap]
  constructor
  · rintro ⟨⟨s, l⟩, hc, h⟩
    cases s with
    | none => simp at h
    | some x =>
        cases l with
        | none => simp at h
        | some y =>
            simp only [Option.some.injEq, BC.LftConstraint.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            exact ⟨_, hc, rfl, rfl⟩
  · rintro ⟨⟨s, l⟩, hc, hs, hl⟩
    simp only at hs hl
    subst hs hl
    exact ⟨_, hc, rfl⟩

theorem endLft_eq_some {Ξ : BC.LftCtx} {α : Option BC.Lifetime} {a : BC.Lifetime}
    (h : Ξ.endLft α = some a) : α = some a ∧ ¬ LftDead Ξ (some a) := by
  unfold BC.LftCtx.endLft at h
  split_ifs at h with hd
  subst h
  exact ⟨rfl, hd⟩

theorem endLft_of_not_dead {Ξ : BC.LftCtx} {a : BC.Lifetime} (h : ¬ LftDead Ξ (some a)) :
    Ξ.endLft (some a) = some a := by
  simp [BC.LftCtx.endLft, h]

/-- A stored constraint of ended constraints is a stored constraint between non-ended
    lifetimes. -/
theorem mem_stored_endConstraints {Ξ : BC.LftCtx} {C : List BC.LftOptConstraint}
    {a b : BC.Lifetime} (h : (⟨a, b⟩ : BC.LftConstraint) ∈ storedConstraints (BC.endConstraints Ξ C)) :
    (⟨a, b⟩ : BC.LftConstraint) ∈ storedConstraints C ∧ ¬ LftDead Ξ (some a) ∧
      ¬ LftDead Ξ (some b) := by
  obtain ⟨c, hc, hs, hl⟩ := mem_storedConstraints.mp h
  obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
  obtain ⟨hs₀, hsd⟩ := endLft_eq_some hs
  obtain ⟨hl₀, hld⟩ := endLft_eq_some hl
  exact ⟨mem_storedConstraints.mpr ⟨c₀, hc₀, hs₀, hl₀⟩, hsd, hld⟩

/-- A stored constraint between non-ended lifetimes stays stored once ended. -/
theorem mem_stored_endConstraints_of {Ξ : BC.LftCtx} {C : List BC.LftOptConstraint}
    {a b : BC.Lifetime} (h : (⟨a, b⟩ : BC.LftConstraint) ∈ storedConstraints C)
    (ha : ¬ LftDead Ξ (some a)) (hb : ¬ LftDead Ξ (some b)) :
    (⟨a, b⟩ : BC.LftConstraint) ∈ storedConstraints (BC.endConstraints Ξ C) := by
  obtain ⟨c, hc, hs, hl⟩ := mem_storedConstraints.mp h
  refine mem_storedConstraints.mpr ⟨_, List.mem_map_of_mem hc, ?_, ?_⟩
  · simp only [hs, endLft_of_not_dead ha]
  · simp only [hl, endLft_of_not_dead hb]

/-- The end point of a path is its source or a lifetime of the constraints. -/
theorem LftPath.eq_or_mem {K : Finset BC.LftConstraint} {a u : BC.Lifetime}
    (h : LftPath K a u) : u = a ∨ u ∈ BC.LftConstraint.lifetimes K := by
  rcases Relation.ReflTransGen.cases_tail h with rfl | ⟨c, _, hc⟩
  · exact .inl rfl
  · exact .inr (Finset.mem_union_right _ (Finset.mem_image_of_mem BC.LftConstraint.longer hc))

/-- Extending a context keeps dead the dead lifetimes that are not opened. -/
theorem not_live_extend {Γ : BC.LftCtx} {βs : List BC.Lifetime} {C : List BC.LftOptConstraint}
    {u : BC.Lifetime} (hu : ¬ LftLive Γ u) (hβ : u ∉ βs) : ¬ LftLive (Γ.extend βs C) u := by
  intro hl
  simp only [LftLive, BC.LftCtx.extend, BC.LftCtx.killSet, Finset.mem_filter,
    Finset.mem_union, List.mem_toFinset] at hl
  rcases hl.1 with h | h
  · exact hu h
  · exact hβ h

/-- A where-clause `a ≤ ∅` of the opened constraints kills `a`. -/
theorem not_live_extend_of_none {Γ : BC.LftCtx} {βs : List BC.Lifetime}
    {C : List BC.LftOptConstraint} {c : BC.LftOptConstraint} (hc : c ∈ C) {a : BC.Lifetime}
    (hs : c.shorter = some a) (hl : c.longer = none) : ¬ LftLive (Γ.extend βs C) a := by
  intro hlive
  simp only [LftLive, BC.LftCtx.extend, BC.LftCtx.killSet, Finset.mem_filter] at hlive
  refine hlive.2 ⟨a, ?_, BC.LftLe.refl rfl⟩
  refine ⟨hlive.1, c, hc, hs, ?_⟩
  rw [hl]
  exact BC.LftDead.empty

/-- The correspondence at a leaf of the back-translation, from the invariants carried along
    the target occurrence (`EndCtx` of the reading contexts, the edges and upper bounds, and
    the target origin of the source binders read in the target). -/
theorem endSafeRel_of_inv {Ξ : BC.LftCtx} {Γs Γn Γt : LftCtx} {Ks Kt : Finset BC.LftConstraint}
    {Bs Bt : List BC.Lifetime} {ρ : Equiv.Perm BC.Lifetime}
    (hΓn : Γn.toLftCtx = Γt.toLftCtx.substLifetimes ρ)
    (hctx : BC.EndCtx Γs.toLftCtx Γn.toLftCtx Ξ)
    (hedge : ∀ a b, (⟨a, b⟩ : BC.LftConstraint) ∈ Ks → ¬ LftDead Ξ (some a) →
      (¬ LftDead Ξ (some b) ∧ LftPath (Kt.image (BC.LftConstraint.substLifetimes ρ)) a b) ∨
        ∃ u, LftPath (Kt.image (BC.LftConstraint.substLifetimes ρ)) a u ∧
          LftDead Γn.toLftCtx (some u))
    (hup : ∀ o ∈ Bs, ∀ γ, (⟨o, γ⟩ : BC.LftConstraint) ∈
        Kt.image (BC.LftConstraint.substLifetimes ρ) →
      (⟨o, γ⟩ : BC.LftConstraint) ∈ Ks ∧ ¬ LftDead Ξ (some γ))
    (hBr : ∀ x ∈ Γt.live ∪ BC.LftConstraint.lifetimes Kt, ρ x ∈ Bs → x ∈ Bt) :
    EndSafeRel Ξ Γs Γn Ks (Kt.image (BC.LftConstraint.substLifetimes ρ)) Bs (Bt.map ρ) where
  edge := hedge
  up := hup
  binder := by
    intro b hb hr
    have hx : ρ.symm b ∈ Γt.live ∪ BC.LftConstraint.lifetimes Kt := by
      rcases hr with hr | hr
      · rw [lftConstraint_lifetimes_image] at hr
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hr
        simpa using Finset.mem_union_right _ hx
      · rw [hΓn] at hr
        have hr' : LftLive (Γt.toLftCtx.substLifetimes ρ) (ρ (ρ.symm b)) := by simpa using hr
        exact Finset.mem_union_left _ ((BC.LftLive.substLifetimes_iff (ρ := ρ)).mp hr')
    exact List.mem_map.mpr ⟨_, hBr _ hx (by simpa using hb), by simp⟩
  dead := fun d hd hnd => by
    have := hctx.lftDead hd
    rwa [endLft_of_not_dead hnd] at this

/-- A leaf of the back-translation: the renaming is kept, and so is the ending context. -/
theorem endBack_leaf {D : BC.DeclCtx} {Γ_b : LftCtx} {G G' : Finset BC.Lifetime} {Γt : LftCtx}
    {Kt : Finset BC.LftConstraint} {Bt : List BC.Lifetime} {variance : BC.Variance}
    {v : BC.Value} {ot : BC.Lifetime} {ρ : Equiv.Perm BC.Lifetime} {Ξ : BC.LftCtx}
    {Γs Γn : LftCtx} {Ks : Finset BC.LftConstraint} {Bs : List BC.Lifetime}
    {A : Finset BC.Lifetime}
    (hΓn : Γn.toLftCtx = Γt.toLftCtx.substLifetimes ρ)
    (hctx : BC.EndCtx Γs.toLftCtx Γn.toLftCtx Ξ)
    (hedge : ∀ a b, (⟨a, b⟩ : BC.LftConstraint) ∈ Ks → ¬ LftDead Ξ (some a) →
      (¬ LftDead Ξ (some b) ∧ LftPath (Kt.image (BC.LftConstraint.substLifetimes ρ)) a b) ∨
        ∃ u, LftPath (Kt.image (BC.LftConstraint.substLifetimes ρ)) a u ∧
          LftDead Γn.toLftCtx (some u))
    (hup : ∀ o ∈ Bs, ∀ γ, (⟨o, γ⟩ : BC.LftConstraint) ∈
        Kt.image (BC.LftConstraint.substLifetimes ρ) →
      (⟨o, γ⟩ : BC.LftConstraint) ∈ Ks ∧ ¬ LftDead Ξ (some γ))
    (hBr : ∀ x ∈ Γt.live ∪ BC.LftConstraint.lifetimes Kt ∪ A, ρ x ∈ Bs → x ∈ Bt)
    (hocc : PosOccurrence Γ_b G D Γs Ks Bs variance v Γs Ks Bs (ρ ot))
    (hnd : ¬ LftDead Ξ (some (ρ ot))) :
    ∃ (π : Equiv.Perm BC.Lifetime) (Ξf : BC.LftCtx) (Γs' Γn' : LftCtx)
      (Ks' : Finset BC.LftConstraint) (Bs' : List BC.Lifetime),
      (∀ x ∈ Γ_b.toLftCtx.lifetimes ∪ G', π x = ρ x) ∧
      Γn'.toLftCtx = Γt.toLftCtx.substLifetimes π ∧ Ξ.live ⊆ Ξf.live ∧
      PosOccurrence Γ_b G D Γs Ks Bs variance v Γs' Ks' Bs' (π ot) ∧
      ¬ LftDead Ξf (some (π ot)) ∧
      EndSafeRel Ξf Γs' Γn' Ks' (Kt.image (BC.LftConstraint.substLifetimes π)) Bs'
        (Bt.map π) :=
  ⟨ρ, Ξ, Γs, Γn, Ks, Bs, fun _ _ => rfl, hΓn, subset_rfl, hocc, hnd,
    endSafeRel_of_inv hΓn hctx hedge hup (fun x hx => hBr x (Finset.mem_union_left _ hx))⟩

/-- The lifetime argument of an ended ADT read at a lifetime comes from the source, not ended. -/
theorem endBack_adtLft {Ξ : BC.LftCtx} {αs αs' : List (Option BC.Lifetime)}
    {κs : List (Option BC.LftVar)} {i : Nat} (hi : i < κs.length) {α a : BC.Lifetime}
    (hκ : κs[i] = BC.LftVar.ofOpt (some α)) (f : Option BC.LftVar → Option BC.LftVar)
    (hf : f (BC.LftVar.ofOpt (some α)) = BC.LftVar.ofOpt (some a))
    (h₁ : κs.map f = αs'.map BC.LftVar.ofOpt) (hlenα : αs.length = αs'.length)
    (hαs : ∀ i (hi : i < αs.length), αs'[i] = Ξ.endLft αs[i]) :
    ∃ hi₀ : i < (αs.map BC.LftVar.ofOpt).length,
      (αs.map BC.LftVar.ofOpt)[i] = BC.LftVar.ofOpt (some a) ∧ ¬ LftDead Ξ (some a) := by
  have hl := congrArg List.length h₁
  simp only [List.length_map] at hl
  have hi' : i < αs'.length := by omega
  have hiα : i < αs.length := by omega
  have he := congrArg (·[i]?) h₁
  simp only [List.getElem?_map, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hi', hκ,
    Option.map_some, hf, Option.some.injEq, BC.LftVar.ofOpt_inj] at he
  rw [hαs i hiα] at he
  obtain ⟨hα, hnd⟩ := endLft_eq_some he.symm
  exact ⟨by simpa using hiα, by simp [hα], hnd⟩

/-- **Back-translation along the target occurrence** (the induction of
    `PosOccurrence.endLifetimes_back`): a target occurrence read in `Γt`, renamed along `ρ`, of
    a value `ρ(vt) = end_Ξ(v)`, comes from a source occurrence of `v` read in `Γs`; every opened
    binder is re-chosen fresh for the source sets (`PosOccurrence.rechoose`). -/
theorem PosOccurrence.endBack {D : BC.DeclCtx} (hD : D.WellFormed) {Γ_b : LftCtx}
    {G G' : Finset BC.Lifetime} {Γt : LftCtx} {Kt : Finset BC.LftConstraint}
    {Bt : List BC.Lifetime} {variance : BC.Variance} {vt : BC.Value} {Γt' : LftCtx}
    {Kt' : Finset BC.LftConstraint} {Bt' : List BC.Lifetime} {ot : BC.Lifetime}
    (h : PosOccurrence Γ_b G' D Γt Kt Bt variance vt Γt' Kt' Bt' ot) :
    ∀ (ρ : Equiv.Perm BC.Lifetime) (Ξ : BC.LftCtx) (Γs Γn : LftCtx)
      (Ks : Finset BC.LftConstraint) (Bs : List BC.Lifetime) (v : BC.Value),
      Γn.toLftCtx = Γt.toLftCtx.substLifetimes ρ →
      BC.EndCtx Γs.toLftCtx Γn.toLftCtx Ξ →
      (∀ a b, (⟨a, b⟩ : BC.LftConstraint) ∈ Ks → ¬ LftDead Ξ (some a) →
        (¬ LftDead Ξ (some b) ∧ LftPath (Kt.image (BC.LftConstraint.substLifetimes ρ)) a b) ∨
          ∃ u, LftPath (Kt.image (BC.LftConstraint.substLifetimes ρ)) a u ∧
            LftDead Γn.toLftCtx (some u)) →
      (∀ o ∈ Bs, ∀ γ, (⟨o, γ⟩ : BC.LftConstraint) ∈
          Kt.image (BC.LftConstraint.substLifetimes ρ) →
        (⟨o, γ⟩ : BC.LftConstraint) ∈ Ks ∧ ¬ LftDead Ξ (some γ)) →
      (∀ x ∈ Γt.live ∪ BC.LftConstraint.lifetimes Kt ∪ vt.allLifetimes, ρ x ∈ Bs → x ∈ Bt) →
      v.ClosedIn [] → v.EndLifetimes D Ξ (vt.substLifetimes ρ) →
      ∃ (π : Equiv.Perm BC.Lifetime) (Ξf : BC.LftCtx) (Γs' Γn' : LftCtx)
        (Ks' : Finset BC.LftConstraint) (Bs' : List BC.Lifetime),
        (∀ x ∈ Γ_b.toLftCtx.lifetimes ∪ G', π x = ρ x) ∧
        Γn'.toLftCtx = Γt'.toLftCtx.substLifetimes π ∧ Ξ.live ⊆ Ξf.live ∧
        PosOccurrence Γ_b G D Γs Ks Bs variance v Γs' Ks' Bs' (π ot) ∧
        ¬ LftDead Ξf (some (π ot)) ∧
        EndSafeRel Ξf Γs' Γn' Ks' (Kt'.image (BC.LftConstraint.substLifetimes π)) Bs'
          (Bt'.map π) := by
  induction h with
  | shrBorrowLft he hΓ' hK' hB hv =>
      intro ρ Ξ Γs Γn Ks Bs v hΓn hctx hedge hup hBr hcl hend
      subst he hΓ' hK' hB
      simp only [BC.Value.substLifetimes, BC.LftVar.map_rename_ofOpt, Option.map_some] at hend
      cases hend with
      | shrBorrowLive h₀ h₁ hl _ =>
          subst h₀
          have hnd := BC.LftLiveNonempty.not_dead hl
          obtain ⟨a, rfl, -⟩ := BC.LftLiveNonempty.iff_exists.mp hl
          simp at h₁
          obtain ⟨rfl, -⟩ := h₁
          exact endBack_leaf hΓn hctx hedge hup hBr (.shrBorrowLft rfl rfl rfl rfl hv) hnd
      | shrBorrowDead _ h₁ _ _ => simp at h₁
      | _ => simp only [reduceCtorEq] at *
  | shrBorrow he _ ih =>
      intro ρ Ξ Γs Γn Ks Bs v hΓn hctx hedge hup hBr hcl hend
      subst he
      simp only [BC.Value.substLifetimes] at hend
      cases hend with
      | shrBorrowLive h₀ h₁ _ he₀ =>
          subst h₀
          simp only [BC.Value.shrBorrow.injEq] at h₁
          obtain ⟨-, rfl⟩ := h₁
          obtain ⟨π, Ξf, Γs', Γn', Ks', Bs', hπ, hΓn', hΞ, hocc, hod, hrel⟩ :=
            ih ρ Ξ Γs Γn Ks Bs _ hΓn hctx hedge hup (fun x hx hρx => hBr x
              (read_mono (fun y hy => by simp [BC.Value.allLifetimes, hy]) hx) hρx)
              hcl.2 he₀
          exact ⟨π, Ξf, Γs', Γn', Ks', Bs', hπ, hΓn', hΞ, .shrBorrow rfl hocc, hod, hrel⟩
      | shrBorrowDead h₀ h₁ _ he₀ =>
          subst h₀
          simp only [BC.Value.shrBorrow.injEq] at h₁
          obtain ⟨-, rfl⟩ := h₁
          obtain ⟨π, Ξf, Γs', Γn', Ks', Bs', hπ, hΓn', hΞ, hocc, hod, hrel⟩ :=
            ih ρ Ξ Γs Γn Ks Bs _ hΓn hctx hedge hup (fun x hx hρx => hBr x
              (read_mono (fun y hy => by simp [BC.Value.allLifetimes, hy]) hx) hρx)
              hcl.2 he₀
          exact ⟨π, Ξf, Γs', Γn', Ks', Bs', hπ, hΓn', hΞ, .shrBorrow rfl hocc, hod, hrel⟩
      | _ => simp only [reduceCtorEq] at *
  | mutBorrowLft he hΓ' hK' hB hv =>
      intro ρ Ξ Γs Γn Ks Bs v hΓn hctx hedge hup hBr hcl hend
      subst he hΓ' hK' hB
      simp only [BC.Value.substLifetimes, BC.LftVar.map_rename_ofOpt, Option.map_some] at hend
      cases hend with
      | mutBorrowLive h₀ h₁ hl _ _ =>
          subst h₀
          have hnd := BC.LftLiveNonempty.not_dead hl
          obtain ⟨a, rfl, -⟩ := BC.LftLiveNonempty.iff_exists.mp hl
          simp at h₁
          obtain ⟨rfl, -⟩ := h₁
          exact endBack_leaf hΓn hctx hedge hup hBr (.mutBorrowLft rfl rfl rfl rfl hv) hnd
      | mutBorrowDead _ h₁ _ _ _ => simp at h₁
      | _ => simp only [reduceCtorEq] at *
  | mutBorrowPromise he _ ih =>
      intro ρ Ξ Γs Γn Ks Bs v hΓn hctx hedge hup hBr hcl hend
      subst he
      simp only [BC.Value.substLifetimes] at hend
      cases hend with
      | mutBorrowLive h₀ h₁ _ hp hc =>
          subst h₀
          simp only [BC.Value.mutBorrow.injEq] at h₁
          obtain ⟨-, rfl, -⟩ := h₁
          obtain ⟨π, Ξf, Γs', Γn', Ks', Bs', hπ, hΓn', hΞ, hocc, hod, hrel⟩ :=
            ih ρ Ξ Γs Γn Ks Bs _ hΓn hctx hedge hup (fun x hx hρx => hBr x
              (read_mono (fun y hy => by simp [BC.Value.allLifetimes, hy]) hx) hρx)
              hcl.2.1 hp
          exact ⟨π, Ξf, Γs', Γn', Ks', Bs', hπ, hΓn', hΞ, .mutBorrowPromise rfl hocc, hod, hrel⟩
      | mutBorrowDead h₀ h₁ _ hp hc =>
          subst h₀
          simp only [BC.Value.mutBorrow.injEq] at h₁
          obtain ⟨-, rfl, -⟩ := h₁
          obtain ⟨π, Ξf, Γs', Γn', Ks', Bs', hπ, hΓn', hΞ, hocc, hod, hrel⟩ :=
            ih ρ Ξ Γs Γn Ks Bs _ hΓn hctx hedge hup (fun x hx hρx => hBr x
              (read_mono (fun y hy => by simp [BC.Value.allLifetimes, hy]) hx) hρx)
              hcl.2.1 hp
          exact ⟨π, Ξf, Γs', Γn', Ks', Bs', hπ, hΓn', hΞ, .mutBorrowPromise rfl hocc, hod, hrel⟩
      | _ => simp only [reduceCtorEq] at *
  | mutBorrowCurrent he _ ih =>
      intro ρ Ξ Γs Γn Ks Bs v hΓn hctx hedge hup hBr hcl hend
      subst he
      simp only [BC.Value.substLifetimes] at hend
      cases hend with
      | mutBorrowLive h₀ h₁ _ hp hc =>
          subst h₀
          simp only [BC.Value.mutBorrow.injEq] at h₁
          obtain ⟨-, -, rfl⟩ := h₁
          obtain ⟨π, Ξf, Γs', Γn', Ks', Bs', hπ, hΓn', hΞ, hocc, hod, hrel⟩ :=
            ih ρ Ξ Γs Γn Ks Bs _ hΓn hctx hedge hup (fun x hx hρx => hBr x
              (read_mono (fun y hy => by simp [BC.Value.allLifetimes, hy]) hx) hρx)
              hcl.2.2 hc
          exact ⟨π, Ξf, Γs', Γn', Ks', Bs', hπ, hΓn', hΞ, .mutBorrowCurrent rfl hocc, hod, hrel⟩
      | mutBorrowDead h₀ h₁ _ hp hc =>
          subst h₀
          simp only [BC.Value.mutBorrow.injEq] at h₁
          obtain ⟨-, -, rfl⟩ := h₁
          obtain ⟨π, Ξf, Γs', Γn', Ks', Bs', hπ, hΓn', hΞ, hocc, hod, hrel⟩ :=
            ih ρ Ξ Γs Γn Ks Bs _ hΓn hctx hedge hup (fun x hx hρx => hBr x
              (read_mono (fun y hy => by simp [BC.Value.allLifetimes, hy]) hx) hρx)
              hcl.2.2 hc
          exact ⟨π, Ξf, Γs', Γn', Ks', Bs', hπ, hΓn', hΞ, .mutBorrowCurrent rfl hocc, hod, hrel⟩
      | _ => simp only [reduceCtorEq] at *
  | box he _ ih =>
      intro ρ Ξ Γs Γn Ks Bs v hΓn hctx hedge hup hBr hcl hend
      subst he
      simp only [BC.Value.substLifetimes] at hend
      cases hend with
      | box h₀ h₁ he₀ =>
          subst h₀
          simp only [BC.Value.box.injEq] at h₁
          subst h₁
          obtain ⟨π, Ξf, Γs', Γn', Ks', Bs', hπ, hΓn', hΞ, hocc, hod, hrel⟩ :=
            ih ρ Ξ Γs Γn Ks Bs _ hΓn hctx hedge hup (fun x hx hρx => hBr x
              (read_mono (fun y hy => by simp [BC.Value.allLifetimes, hy]) hx) hρx)
              (by exact hcl) he₀
          exact ⟨π, Ξf, Γs', Γn', Ks', Bs', hπ, hΓn', hΞ, .box rfl hocc, hod, hrel⟩
      | _ => simp only [reduceCtorEq] at *
  | tuple he i hi _ ih =>
      intro ρ Ξ Γs Γn Ks Bs v hΓn hctx hedge hup hBr hcl hend
      subst he
      simp only [BC.Value.substLifetimes] at hend
      cases hend with
      | tuple h₀ h₁ hlen hends =>
          obtain ⟨τs₀, rfl⟩ : ∃ l, v = BC.Value.tuple l := ⟨_, h₀⟩
          simp only [BC.Value.tuple.injEq] at h₀ h₁
          subst h₀ h₁
          have hi₀ : i < τs₀.length := by rw [hlen, List.length_map]; exact hi
          have he₀ := hends i hi₀
          simp only [List.getElem_map] at he₀
          obtain ⟨π, Ξf, Γs', Γn', Ks', Bs', hπ, hΓn', hΞ, hocc, hod, hrel⟩ :=
            ih ρ Ξ Γs Γn Ks Bs _ hΓn hctx hedge hup (fun x hx hρx => hBr x
              (read_mono (fun y hy => by
                simp only [BC.Value.allLifetimes]
                exact BC.Values.mem_foldl_allLifetimes (List.getElem_mem hi) hy) hx) hρx)
              (BC.Values.LC_iff.mp hcl _ (List.getElem_mem hi₀)) he₀
          exact ⟨π, Ξf, Γs', Γn', Ks', Bs', hπ, hΓn', hΞ, .tuple rfl i hi₀ hocc, hod, hrel⟩
      | _ => simp only [reduceCtorEq] at *
  | adtLft he hΓ' hK' hB i hi hd hκ hv =>
      intro ρ Ξ Γs Γn Ks Bs v hΓn hctx hedge hup hBr hcl hend
      subst he hΓ' hK' hB
      simp only [BC.Value.substLifetimes] at hend
      cases hend with
      | adt h₀ h₁ hlenα hαs _ _ =>
          subst h₀
          simp only [BC.Value.adt.injEq] at h₁
          obtain ⟨rfl, h₁, -⟩ := h₁
          obtain ⟨hi₀, hκ₀, hnd⟩ := endBack_adtLft hi hκ _ (by simp; rfl) h₁ hlenα hαs
          exact endBack_leaf hΓn hctx hedge hup hBr (.adtLft rfl rfl rfl rfl i hi₀ hd hκ₀ hv) hnd
      | _ => simp only [reduceCtorEq] at *
  | adtArg he j hj hd _ ih =>
      intro ρ Ξ Γs Γn Ks Bs v hΓn hctx hedge hup hBr hcl hend
      subst he
      simp only [BC.Value.substLifetimes] at hend
      cases hend with
      | adt h₀ h₁ _ _ hlen hends =>
          obtain ⟨T₀, αs₀, τs₀, rfl⟩ :
              ∃ (T₀ : String) (a : List (Option BC.Lifetime)) (l : List BC.Value),
                v = BC.Value.adt T₀ (a.map BC.LftVar.ofOpt) l := ⟨_, _, _, h₀⟩
          simp only [BC.Value.adt.injEq] at h₀ h₁
          obtain ⟨rfl, -, rfl⟩ := h₀
          obtain ⟨rfl, -, rfl⟩ := h₁
          have hj₀ : j < τs₀.length := by rw [hlen, List.length_map]; exact hj
          have he₀ := hends j hj₀
          simp only [List.getElem_map] at he₀
          obtain ⟨π, Ξf, Γs', Γn', Ks', Bs', hπ, hΓn', hΞ, hocc, hod, hrel⟩ :=
            ih ρ Ξ Γs Γn Ks Bs _ hΓn hctx hedge hup (fun x hx hρx => hBr x
              (read_mono (fun y hy => by
                simp only [BC.Value.allLifetimes]
                exact Finset.mem_union_right _
                  (BC.Values.mem_foldl_allLifetimes (List.getElem_mem hj) hy)) hx) hρx)
              (BC.Values.LC_iff.mp hcl.2 _ (List.getElem_mem hj₀)) he₀
          exact ⟨π, Ξf, Γs', Γn', Ks', Bs', hπ, hΓn', hΞ, .adtArg rfl j hj₀ hd hocc, hod, hrel⟩
      | _ => simp only [reduceCtorEq] at *
  | cons he k hk _ ih =>
      intro ρ Ξ Γs Γn Ks Bs v hΓn hctx hedge hup hBr hcl hend
      subst he
      simp only [BC.Value.substLifetimes] at hend
      cases hend with
      | cons h₀ h₁ _ _ hlenυ hends =>
          obtain ⟨T₀, n₀, τs₀, υs₀, rfl⟩ :
              ∃ (T₀ : String) (n₀ : Nat) (l l' : List BC.Value),
                v = BC.Value.cons T₀ n₀ l l' := ⟨_, _, _, _, h₀⟩
          simp only [BC.Value.cons.injEq] at h₀ h₁
          obtain ⟨rfl, rfl, rfl, rfl⟩ := h₀
          obtain ⟨rfl, rfl, -, rfl⟩ := h₁
          have hk₀ : k < υs₀.length := by rw [hlenυ, List.length_map]; exact hk
          have he₀ := hends k hk₀
          simp only [List.getElem_map] at he₀
          obtain ⟨π, Ξf, Γs', Γn', Ks', Bs', hπ, hΓn', hΞ, hocc, hod, hrel⟩ :=
            ih ρ Ξ Γs Γn Ks Bs _ hΓn hctx hedge hup (fun x hx hρx => hBr x
              (read_mono (fun y hy => by
                simp only [BC.Value.allLifetimes]
                exact Finset.mem_union_right _
                  (BC.Values.mem_foldl_allLifetimes (List.getElem_mem hk) hy)) hx) hρx)
              (BC.Values.LC_iff.mp hcl.2 _ (List.getElem_mem hk₀)) he₀
          exact ⟨π, Ξf, Γs', Γn', Ks', Bs', hπ, hΓn', hΞ, .cons rfl k hk₀ hocc, hod, hrel⟩
      | _ => simp only [reduceCtorEq] at *
  | @fnPtrParam Γc _ Kc _ Bc _ var _ τ_o n C τs βs _ _ he k hk hfr hB₁ _ ih =>
      intro ρ Ξ Γs Γn Ks Bs v hΓn hctx hedge hup hBr hcl hend
      subst he hB₁
      obtain ⟨ηs, ρ', hηfr, hagb, hbody, hΓi, -, hKi, -, -, hBri⟩ :=
        rechoose_open (Γ_b := Γ_b) (G := G)
          (U := Γs.lifetimes ∪ BC.LftConstraint.lifetimes Ks ∪ v.allLifetimes ∪ Ξ.lifetimes)
          (K₀ := ∅) (K₀' := ∅) (Bs := Bs) (Dd := ∅) (variance := var) ρ hfr
          (fun x hx => BC.Value.allLifetimes_fnPtr_components.2.1 _ (List.getElem_mem hk) x hx)
          hΓn (BC.Ctx.Le.refl _) (Finset.empty_union _).symm
          (fun _ h => absurd h (Finset.notMem_empty _))
          (fun b _ => by simp [BC.LftConstraint.lifetimes]) hBr
      have hηX : ∀ x ∈ ηs, x ∉ Γs.lifetimes ∧ x ∉ BC.LftConstraint.lifetimes Ks ∧
          x ∉ v.allLifetimes ∧ x ∉ Ξ.lifetimes ∧
          x ∉ BC.LftConstraint.lifetimes (Kc.image (BC.LftConstraint.substLifetimes ρ)) ∧
          x ∉ Γ_b.toLftCtx.lifetimes ∧ x ∉ G ∧
          x ∉ ((BC.Value.fnPtr n C τs τ_o).substLifetimes ρ).allLifetimes := by
        intro x hx
        have := hηfr.not_mem hx
        simp only [Finset.mem_union, Finset.empty_union, not_or] at this
        obtain ⟨⟨⟨⟨-, hW⟩, hb⟩, hG, ⟨⟨hΓs, hKs⟩, hv⟩, hΞ⟩, hout⟩ := this
        exact ⟨hΓs, hKs, hv, hΞ, hW, hb, hG, hout⟩
      have hfrs : BC.Fresh n ηs (Γs.lifetimes ∪ BC.LftConstraint.lifetimes Ks ∪
          Γ_b.toLftCtx.lifetimes ∪ G ∪ v.allLifetimes) :=
        BC.Fresh.of_forall hηfr.1 hηfr.2.1 (fun x hx => by
          obtain ⟨hΓs, hKs, hv, -, -, hb, hG, -⟩ := hηX x hx
          simp only [Finset.mem_union, not_or]
          exact ⟨⟨⟨⟨hΓs, hKs⟩, hb⟩, hG⟩, hv⟩)
      have hfrη : BC.Fresh n ηs (Ξ.lifetimes ∪ v.allLifetimes ∪
          ((BC.Value.fnPtr n C τs τ_o).substLifetimes ρ).allLifetimes) :=
        BC.Fresh.of_forall hηfr.1 hηfr.2.1 (fun x hx => by
          obtain ⟨-, -, hv, hΞ, -, -, -, hout⟩ := hηX x hx
          simp only [Finset.mem_union, not_or]
          exact ⟨⟨hΞ, hv⟩, hout⟩)
      obtain ⟨Cs, τss, τso, rfl⟩ : ∃ Cs τss τso, v = BC.Value.fnPtr n Cs τss τso := by
        cases hend with
        | fnPtr h₀ h₁ =>
            rw [BC.Value.substLifetimes_fnPtr] at h₁
            simp only [BC.Value.fnPtr.injEq] at h₁
            obtain ⟨rfl, -⟩ := h₁
            exact ⟨_, _, _, h₀⟩
        | _ => simp only [BC.Value.substLifetimes_fnPtr, reduceCtorEq] at *
      obtain ⟨τs'', τ''₀, hlen, hends, hend₀, -, hout⟩ := hend.fnPtr_at hfrη
      rw [BC.Value.substLifetimes_fnPtr] at hout
      simp only [BC.Value.fnPtr.injEq, true_and] at hout
      obtain ⟨hC, hτs, hτo⟩ := hout
      have hCopen : BC.LftVarConstraint.openFree (ηs.map some)
          (BC.LftVarConstraint.substLifetimes ρ C) = BC.endConstraints (Ξ.addLives ηs)
            (BC.LftVarConstraint.openFree (ηs.map some) Cs) := by
        rw [hC, BC.LftOptConstraint.openFree_closeBody]
      rw [hCopen] at hΓi hKi
      rw [Finset.empty_union] at hKi
      have hlive_iff : ∀ x, x ∉ ηs →
          (LftDead (Ξ.addLives ηs) (some x) ↔ LftDead Ξ (some x)) := by
        intro x hx
        simp only [LftDead.some_iff, LftLive, BC.LftCtx.addLives, BC.LftCtx.extend_nil_live]
        tauto
      have hmono : ∀ x, ¬ LftDead Ξ (some x) → ¬ LftDead (Ξ.addLives ηs) (some x) := by
        intro x hx hd
        apply hx
        simp only [LftDead.some_iff, LftLive, BC.LftCtx.addLives, BC.LftCtx.extend_nil_live]
          at hd ⊢
        tauto
      have hctx' := BC.MixedEndAux.endCtx_extend hctx
        (fun η hη hl => (hηX η hη).2.2.2.1 (by simp [BC.LftCtx.lifetimes, hl]))
        (fun η hη hl => (hηX η hη).1 (by simp [BC.LftCtx.lifetimes, hl]))
        (BC.LftVarConstraint.openFree (ηs.map some) Cs)
      have hedge' : ∀ a b, (⟨a, b⟩ : BC.LftConstraint) ∈
            Ks ∪ storedConstraints (BC.LftVarConstraint.openFree (ηs.map some) Cs) →
          ¬ LftDead (Ξ.addLives ηs) (some a) →
          (¬ LftDead (Ξ.addLives ηs) (some b) ∧
            LftPath ((Kc ∪ storedConstraints (BC.LftVarConstraint.openFree (βs.map some) C)).image
              (BC.LftConstraint.substLifetimes ρ')) a b) ∨
          ∃ u, LftPath ((Kc ∪ storedConstraints
              (BC.LftVarConstraint.openFree (βs.map some) C)).image
                (BC.LftConstraint.substLifetimes ρ')) a u ∧
            LftDead (Γn.liftExtend ηs (BC.endConstraints (Ξ.addLives ηs)
              (BC.LftVarConstraint.openFree (ηs.map some) Cs))).toLftCtx (some u) := by
        rw [hKi]
        intro a b hab ha
        rcases Finset.mem_union.mp hab with hab | hab
        · have haη : a ∉ ηs := fun h => (hηX a h).2.1
            (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hab))
          rcases hedge a b hab (fun hd => ha ((hlive_iff a haη).mpr hd)) with
            ⟨hb, hp⟩ | ⟨u, hp, hu⟩
          · exact .inl ⟨hmono b hb,
              Relation.ReflTransGen.mono (fun x y hxy => Finset.mem_union_left _ hxy) a _ hp⟩
          · have huη : u ∉ ηs := by
              rcases hp.eq_or_mem with rfl | hu'
              · exact haη
              · exact fun h => (hηX u h).2.2.2.2.1 hu'
            exact .inr ⟨u,
              Relation.ReflTransGen.mono (fun x y hxy => Finset.mem_union_left _ hxy) a _ hp,
              LftDead.some_iff.mpr (not_live_extend (LftDead.some_iff.mp hu) huη)⟩
        · by_cases hb : LftDead (Ξ.addLives ηs) (some b)
          · obtain ⟨c, hc, hs, hl⟩ := mem_storedConstraints.mp hab
            refine .inr ⟨a, Relation.ReflTransGen.refl, LftDead.some_iff.mpr
              (not_live_extend_of_none (List.mem_map_of_mem hc) ?_ ?_)⟩
            · simp [hs, endLft_of_not_dead ha]
            · simp [hl, BC.LftCtx.endLft, hb]
          · exact .inl ⟨hb, Relation.ReflTransGen.single
              (Finset.mem_union_right _ (mem_stored_endConstraints_of hab ha hb))⟩
      have hup' : ∀ o ∈ (if var = .contravariant then Bs else Bs ++ ηs), ∀ γ,
          (⟨o, γ⟩ : BC.LftConstraint) ∈
            (Kc ∪ storedConstraints (BC.LftVarConstraint.openFree (βs.map some) C)).image
              (BC.LftConstraint.substLifetimes ρ') →
          (⟨o, γ⟩ : BC.LftConstraint) ∈
              Ks ∪ storedConstraints (BC.LftVarConstraint.openFree (ηs.map some) Cs) ∧
            ¬ LftDead (Ξ.addLives ηs) (some γ) := by
        rw [hKi]
        intro o ho γ hoγ
        rcases Finset.mem_union.mp hoγ with hoγ | hoγ
        · have hoη : o ∉ ηs := fun h => (hηX o h).2.2.2.2.1
            (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hoγ))
          have hoB : o ∈ Bs := by
            split_ifs at ho with hv
            · exact ho
            · rcases List.mem_append.mp ho with h | h
              · exact h
              · exact absurd h hoη
          obtain ⟨h1, h2⟩ := hup o hoB γ hoγ
          exact ⟨Finset.mem_union_left _ h1, hmono γ h2⟩
        · obtain ⟨h1, -, h2⟩ := mem_stored_endConstraints hoγ
          exact ⟨Finset.mem_union_right _ h1, h2⟩
      have hnη : (ηs.map some).length = n := by simp [hηfr.1]
      have hk₀ : k < τss.length := by
        have := congrArg List.length hτs
        simp only [List.length_map] at this
        omega
      have hk' := congrArg (·[k]?) hτs
      simp only [List.getElem?_map, List.getElem?_eq_getElem hk,
        List.getElem?_eq_getElem (show k < τs''.length by omega), Option.map_some,
        Option.some.injEq] at hk'
      have hcl' : (τss[k].openBody (ηs.map some)).ClosedIn [] :=
        BC.Value.LC_openBody hnη (BC.Values.LC_iff.mp hcl.2.1 _ (List.getElem_mem hk₀))
      have hendk : (τss[k].openBody (ηs.map some)).EndLifetimes D (Ξ.addLives ηs)
          ((τs[k].openBody (βs.map some)).substLifetimes ρ') := by
        rw [hbody, hk', BC.Value.openBody_closeBody ηs
          (BC.Value.EndLifetimes.closed hD (hends k hk₀) hcl')]
        exact hends k hk₀
      obtain ⟨π, Ξf, Γs', Γn', Ks', Bs', hπ, hΓn', hΞ, hocc, hod, hrel⟩ :=
        ih ρ' (Ξ.addLives ηs)
          (Γs.liftExtend ηs (BC.LftVarConstraint.openFree (ηs.map some) Cs)) _ _ _ _ hΓi hctx'
          hedge' hup' hBri hcl' hendk
      refine ⟨π, Ξf, Γs', Γn', Ks', Bs', fun x hx => (hπ x hx).trans (hagb x hx), hΓn',
        fun x hx => hΞ ((BC.LftCtx.extend_nil_live Ξ ηs x).mpr (.inl hx)), ?_, hod, hrel⟩
      exact .fnPtrParam rfl k hk₀ hfrs rfl hocc
  | @fnPtrOut Γc _ Kc _ Bc _ var _ τ_o n C τs βs _ _ he hfr hB₁ _ ih =>
      intro ρ Ξ Γs Γn Ks Bs v hΓn hctx hedge hup hBr hcl hend
      subst he hB₁
      obtain ⟨ηs, ρ', hηfr, hagb, hbody, hΓi, -, hKi, -, -, hBri⟩ :=
        rechoose_open (Γ_b := Γ_b) (G := G)
          (U := Γs.lifetimes ∪ BC.LftConstraint.lifetimes Ks ∪ v.allLifetimes ∪ Ξ.lifetimes)
          (K₀ := ∅) (K₀' := ∅) (Bs := Bs) (Dd := ∅) (variance := var) ρ hfr
          BC.Value.allLifetimes_fnPtr_components.2.2
          hΓn (BC.Ctx.Le.refl _) (Finset.empty_union _).symm
          (fun _ h => absurd h (Finset.notMem_empty _))
          (fun b _ => by simp [BC.LftConstraint.lifetimes]) hBr
      have hηX : ∀ x ∈ ηs, x ∉ Γs.lifetimes ∧ x ∉ BC.LftConstraint.lifetimes Ks ∧
          x ∉ v.allLifetimes ∧ x ∉ Ξ.lifetimes ∧
          x ∉ BC.LftConstraint.lifetimes (Kc.image (BC.LftConstraint.substLifetimes ρ)) ∧
          x ∉ Γ_b.toLftCtx.lifetimes ∧ x ∉ G ∧
          x ∉ ((BC.Value.fnPtr n C τs τ_o).substLifetimes ρ).allLifetimes := by
        intro x hx
        have := hηfr.not_mem hx
        simp only [Finset.mem_union, Finset.empty_union, not_or] at this
        obtain ⟨⟨⟨⟨-, hW⟩, hb⟩, hG, ⟨⟨hΓs, hKs⟩, hv⟩, hΞ⟩, hout⟩ := this
        exact ⟨hΓs, hKs, hv, hΞ, hW, hb, hG, hout⟩
      have hfrs : BC.Fresh n ηs (Γs.lifetimes ∪ BC.LftConstraint.lifetimes Ks ∪
          Γ_b.toLftCtx.lifetimes ∪ G ∪ v.allLifetimes) :=
        BC.Fresh.of_forall hηfr.1 hηfr.2.1 (fun x hx => by
          obtain ⟨hΓs, hKs, hv, -, -, hb, hG, -⟩ := hηX x hx
          simp only [Finset.mem_union, not_or]
          exact ⟨⟨⟨⟨hΓs, hKs⟩, hb⟩, hG⟩, hv⟩)
      have hfrη : BC.Fresh n ηs (Ξ.lifetimes ∪ v.allLifetimes ∪
          ((BC.Value.fnPtr n C τs τ_o).substLifetimes ρ).allLifetimes) :=
        BC.Fresh.of_forall hηfr.1 hηfr.2.1 (fun x hx => by
          obtain ⟨-, -, hv, hΞ, -, -, -, hout⟩ := hηX x hx
          simp only [Finset.mem_union, not_or]
          exact ⟨⟨hΞ, hv⟩, hout⟩)
      obtain ⟨Cs, τss, τso, rfl⟩ : ∃ Cs τss τso, v = BC.Value.fnPtr n Cs τss τso := by
        cases hend with
        | fnPtr h₀ h₁ =>
            rw [BC.Value.substLifetimes_fnPtr] at h₁
            simp only [BC.Value.fnPtr.injEq] at h₁
            obtain ⟨rfl, -⟩ := h₁
            exact ⟨_, _, _, h₀⟩
        | _ => simp only [BC.Value.substLifetimes_fnPtr, reduceCtorEq] at *
      obtain ⟨τs'', τ''₀, hlen, hends, hend₀, -, hout⟩ := hend.fnPtr_at hfrη
      rw [BC.Value.substLifetimes_fnPtr] at hout
      simp only [BC.Value.fnPtr.injEq, true_and] at hout
      obtain ⟨hC, hτs, hτo⟩ := hout
      have hCopen : BC.LftVarConstraint.openFree (ηs.map some)
          (BC.LftVarConstraint.substLifetimes ρ C) = BC.endConstraints (Ξ.addLives ηs)
            (BC.LftVarConstraint.openFree (ηs.map some) Cs) := by
        rw [hC, BC.LftOptConstraint.openFree_closeBody]
      rw [hCopen] at hΓi hKi
      rw [Finset.empty_union] at hKi
      have hlive_iff : ∀ x, x ∉ ηs →
          (LftDead (Ξ.addLives ηs) (some x) ↔ LftDead Ξ (some x)) := by
        intro x hx
        simp only [LftDead.some_iff, LftLive, BC.LftCtx.addLives, BC.LftCtx.extend_nil_live]
        tauto
      have hmono : ∀ x, ¬ LftDead Ξ (some x) → ¬ LftDead (Ξ.addLives ηs) (some x) := by
        intro x hx hd
        apply hx
        simp only [LftDead.some_iff, LftLive, BC.LftCtx.addLives, BC.LftCtx.extend_nil_live]
          at hd ⊢
        tauto
      have hctx' := BC.MixedEndAux.endCtx_extend hctx
        (fun η hη hl => (hηX η hη).2.2.2.1 (by simp [BC.LftCtx.lifetimes, hl]))
        (fun η hη hl => (hηX η hη).1 (by simp [BC.LftCtx.lifetimes, hl]))
        (BC.LftVarConstraint.openFree (ηs.map some) Cs)
      have hedge' : ∀ a b, (⟨a, b⟩ : BC.LftConstraint) ∈
            Ks ∪ storedConstraints (BC.LftVarConstraint.openFree (ηs.map some) Cs) →
          ¬ LftDead (Ξ.addLives ηs) (some a) →
          (¬ LftDead (Ξ.addLives ηs) (some b) ∧
            LftPath ((Kc ∪ storedConstraints (BC.LftVarConstraint.openFree (βs.map some) C)).image
              (BC.LftConstraint.substLifetimes ρ')) a b) ∨
          ∃ u, LftPath ((Kc ∪ storedConstraints
              (BC.LftVarConstraint.openFree (βs.map some) C)).image
                (BC.LftConstraint.substLifetimes ρ')) a u ∧
            LftDead (Γn.liftExtend ηs (BC.endConstraints (Ξ.addLives ηs)
              (BC.LftVarConstraint.openFree (ηs.map some) Cs))).toLftCtx (some u) := by
        rw [hKi]
        intro a b hab ha
        rcases Finset.mem_union.mp hab with hab | hab
        · have haη : a ∉ ηs := fun h => (hηX a h).2.1
            (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hab))
          rcases hedge a b hab (fun hd => ha ((hlive_iff a haη).mpr hd)) with
            ⟨hb, hp⟩ | ⟨u, hp, hu⟩
          · exact .inl ⟨hmono b hb,
              Relation.ReflTransGen.mono (fun x y hxy => Finset.mem_union_left _ hxy) a _ hp⟩
          · have huη : u ∉ ηs := by
              rcases hp.eq_or_mem with rfl | hu'
              · exact haη
              · exact fun h => (hηX u h).2.2.2.2.1 hu'
            exact .inr ⟨u,
              Relation.ReflTransGen.mono (fun x y hxy => Finset.mem_union_left _ hxy) a _ hp,
              LftDead.some_iff.mpr (not_live_extend (LftDead.some_iff.mp hu) huη)⟩
        · by_cases hb : LftDead (Ξ.addLives ηs) (some b)
          · obtain ⟨c, hc, hs, hl⟩ := mem_storedConstraints.mp hab
            refine .inr ⟨a, Relation.ReflTransGen.refl, LftDead.some_iff.mpr
              (not_live_extend_of_none (List.mem_map_of_mem hc) ?_ ?_)⟩
            · simp [hs, endLft_of_not_dead ha]
            · simp [hl, BC.LftCtx.endLft, hb]
          · exact .inl ⟨hb, Relation.ReflTransGen.single
              (Finset.mem_union_right _ (mem_stored_endConstraints_of hab ha hb))⟩
      have hup' : ∀ o ∈ (if var = .contravariant then Bs else Bs ++ ηs), ∀ γ,
          (⟨o, γ⟩ : BC.LftConstraint) ∈
            (Kc ∪ storedConstraints (BC.LftVarConstraint.openFree (βs.map some) C)).image
              (BC.LftConstraint.substLifetimes ρ') →
          (⟨o, γ⟩ : BC.LftConstraint) ∈
              Ks ∪ storedConstraints (BC.LftVarConstraint.openFree (ηs.map some) Cs) ∧
            ¬ LftDead (Ξ.addLives ηs) (some γ) := by
        rw [hKi]
        intro o ho γ hoγ
        rcases Finset.mem_union.mp hoγ with hoγ | hoγ
        · have hoη : o ∉ ηs := fun h => (hηX o h).2.2.2.2.1
            (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hoγ))
          have hoB : o ∈ Bs := by
            split_ifs at ho with hv
            · exact ho
            · rcases List.mem_append.mp ho with h | h
              · exact h
              · exact absurd h hoη
          obtain ⟨h1, h2⟩ := hup o hoB γ hoγ
          exact ⟨Finset.mem_union_left _ h1, hmono γ h2⟩
        · obtain ⟨h1, -, h2⟩ := mem_stored_endConstraints hoγ
          exact ⟨Finset.mem_union_right _ h1, h2⟩
      have hnη : (ηs.map some).length = n := by simp [hηfr.1]
      have hcl' : (τso.openBody (ηs.map some)).ClosedIn [] :=
        BC.Value.LC_openBody hnη hcl.2.2
      have hendk : (τso.openBody (ηs.map some)).EndLifetimes D (Ξ.addLives ηs)
          ((τ_o.openBody (βs.map some)).substLifetimes ρ') := by
        rw [hbody, hτo, BC.Value.openBody_closeBody ηs
          (BC.Value.EndLifetimes.closed hD hend₀ hcl')]
        exact hend₀
      obtain ⟨π, Ξf, Γs', Γn', Ks', Bs', hπ, hΓn', hΞ, hocc, hod, hrel⟩ :=
        ih ρ' (Ξ.addLives ηs)
          (Γs.liftExtend ηs (BC.LftVarConstraint.openFree (ηs.map some) Cs)) _ _ _ _ hΓi hctx'
          hedge' hup' hBri hcl' hendk
      refine ⟨π, Ξf, Γs', Γn', Ks', Bs', fun x hx => (hπ x hx).trans (hagb x hx), hΓn',
        fun x hx => hΞ ((BC.LftCtx.extend_nil_live Ξ ηs x).mpr (.inl hx)), ?_, hod, hrel⟩
      exact .fnPtrOut rfl hfrs rfl hocc
  | ifThenElse he hτ _ ih =>
      intro ρ Ξ Γs Γn Ks Bs v hΓn hctx hedge hup hBr hcl hend
      subst he
      simp only [BC.Value.substLifetimes] at hend
      cases hend with
      | ifThenElse h₀ h₁ he₀ he₁ =>
          subst h₀
          simp only [BC.Value.ifThenElse.injEq] at h₁
          obtain ⟨rfl, rfl, rfl⟩ := h₁
          rcases hτ with rfl | rfl
          · obtain ⟨π, Ξf, Γs', Γn', Ks', Bs', hπ, hΓn', hΞ, hocc, hod, hrel⟩ :=
              ih ρ Ξ Γs Γn Ks Bs _ hΓn hctx hedge hup (fun x hx hρx => hBr x
                (read_mono (fun y hy => by simp [BC.Value.allLifetimes, hy]) hx) hρx) hcl.1 he₀
            exact ⟨π, Ξf, Γs', Γn', Ks', Bs', hπ, hΓn', hΞ, .ifThenElse rfl (.inl rfl) hocc, hod,
              hrel⟩
          · obtain ⟨π, Ξf, Γs', Γn', Ks', Bs', hπ, hΓn', hΞ, hocc, hod, hrel⟩ :=
              ih ρ Ξ Γs Γn Ks Bs _ hΓn hctx hedge hup (fun x hx hρx => hBr x
                (read_mono (fun y hy => by simp [BC.Value.allLifetimes, hy]) hx) hρx) hcl.2 he₁
            exact ⟨π, Ξf, Γs', Γn', Ks', Bs', hπ, hΓn', hΞ, .ifThenElse rfl (.inr rfl) hocc, hod,
              hrel⟩
      | _ => simp only [reduceCtorEq] at *

/-- **A target occurrence of an ended type comes from a source one** (the ending analogue of
    `PosOccurrence.transport_back`): an output occurrence of `τ′ = end_Ξ(τ)` read from `Γ′` comes,
    up to a permutation `π` fixing `Γ_b` and `G′` (re-choice of the opened binders), from an
    occurrence of `τ` read from `Γ`, related by `EndSafeRel` at an ending context `Ξf ⊇ Ξ` (`Ξ`
    extended with the source binders), and the source occurrence is not ended by `Ξf`. -/
theorem PosOccurrence.endLifetimes_back {D : BC.DeclCtx} (hD : D.WellFormed) {Γ_b Γ Γ' : LftCtx}
    {G G' : Finset BC.Lifetime} {Ξ : BC.LftCtx} {τ τ' : BC.Value}
    (hctx : BC.EndCtx Γ.toLftCtx Γ'.toLftCtx Ξ) (hτ : τ.ClosedIn []) (hend : τ.EndLifetimes D Ξ τ')
    {Γt : LftCtx} {Kt : Finset BC.LftConstraint} {Bt : List BC.Lifetime} {o : BC.Lifetime}
    (h : PosOccurrence Γ_b G' D Γ' Γ'.constraints [] .covariant τ' Γt Kt Bt o) :
    ∃ (π : Equiv.Perm BC.Lifetime) (Ξf : BC.LftCtx) (Γs Γtn : LftCtx)
      (Ks : Finset BC.LftConstraint) (Bs : List BC.Lifetime),
      (∀ x ∈ Γ_b.toLftCtx.lifetimes, π x = x) ∧ (∀ x ∈ G', π x = x) ∧
      Γtn.toLftCtx = Γt.toLftCtx.substLifetimes π ∧ Ξ.live ⊆ Ξf.live ∧
      PosOccurrence Γ_b G D Γ Γ.constraints [] .covariant τ Γs Ks Bs (π o) ∧
      ¬ LftDead Ξf (some (π o)) ∧
      EndSafeRel Ξf Γs Γtn Ks (Kt.image (BC.LftConstraint.substLifetimes π)) Bs (Bt.map π) := by
  have hK1 : Γ'.constraints.image (BC.LftConstraint.substLifetimes ⇑(Equiv.refl BC.Lifetime)) =
      Γ'.constraints := by
    conv_rhs => rw [← Finset.image_id (s := Γ'.constraints)]
    refine Finset.image_congr (fun c _ => ?_)
    simp [BC.LftConstraint.substLifetimes]
  have hedge : ∀ a b, (⟨a, b⟩ : BC.LftConstraint) ∈ Γ.constraints → ¬ LftDead Ξ (some a) →
      (¬ LftDead Ξ (some b) ∧ LftPath (Γ'.constraints.image
        (BC.LftConstraint.substLifetimes ⇑(Equiv.refl BC.Lifetime))) a b) ∨
        ∃ u, LftPath (Γ'.constraints.image
          (BC.LftConstraint.substLifetimes ⇑(Equiv.refl BC.Lifetime))) a u ∧
          LftDead Γ'.toLftCtx (some u) := by
    rw [hK1]
    intro a b hab ha
    have hle := hctx.lftLe (BC.LftLe.assum hab)
    rw [endLft_of_not_dead ha] at hle
    by_cases hl : LftLive Γ'.toLftCtx a
    · obtain ⟨w, hw, hp, -⟩ := lftPath_of_lftLe_live hle a rfl hl
      obtain ⟨hbw, hbd⟩ := endLft_eq_some hw
      cases hbw
      exact .inl ⟨hbd, hp⟩
    · exact .inr ⟨a, Relation.ReflTransGen.refl, LftDead.some_iff.mpr hl⟩
  have hΓ1 : Γ'.toLftCtx = Γ'.toLftCtx.substLifetimes ⇑(Equiv.refl BC.Lifetime) :=
    (BC.LftCtx.substLifetimes_eq_self _ fun _ _ => rfl).symm
  have hend1 : τ.EndLifetimes D Ξ (τ'.substLifetimes ⇑(Equiv.refl BC.Lifetime)) := by
    rwa [BC.Value.substLifetimes_eq_self (f := ⇑(Equiv.refl BC.Lifetime)) (τ := τ')
      (fun _ _ => rfl)]
  obtain ⟨π, Ξf, Γs, Γtn, Ks, Bs, hπ, hΓtn, hΞf, hocc, hod, hrel⟩ :=
    PosOccurrence.endBack hD h (Equiv.refl _) Ξ Γ Γ' Γ.constraints [] τ hΓ1 hctx hedge
      (fun _ ho => absurd ho List.not_mem_nil) (fun _ _ ho => absurd ho List.not_mem_nil) hτ hend1
  exact ⟨π, Ξf, Γs, Γtn, Ks, Bs, fun x hx => hπ x (Finset.mem_union_left _ hx),
    fun x hx => hπ x (Finset.mem_union_right _ hx), hΓtn, hΞf, hocc, hod, hrel⟩

/-- **`protected` under lifetime ending** (RC-7): read in `Γ′` (`EndCtx Γ Γ′ Ξ`), the output
    occurrences of `end_Ξ(τ)` are safe for `Γ_b, G′` when those of `τ` read in `Γ` are safe for
    `Γ_b, G`, the anchors (frozen in `Γ_b`, live in `kill(Γ_b, G)`) being live in `Ξ` and in
    `kill(Γ_b, G′)`. -/
theorem Protected.endLifetimes {D : BC.DeclCtx} (hD : D.WellFormed) {Γ_b Γ Γ' : LftCtx}
    {G G' : Finset BC.Lifetime} {Ξ : BC.LftCtx} {τ τ' : BC.Value}
    (hctx : BC.EndCtx Γ.toLftCtx Γ'.toLftCtx Ξ) (hτ : τ.ClosedIn []) (hend : τ.EndLifetimes D Ξ τ')
    (hGG : G' ⊆ G) (hA : ∀ r ∈ Γ_b.frozen, LftLive (Γ_b.toLftCtx.killSet G) r →
      r ∈ Ξ.live ∧ LftLive (Γ_b.toLftCtx.killSet G') r)
    (h : Protected Γ_b G D Γ τ) : Protected Γ_b G' D Γ' τ' := by
  rintro Γt Kt Bt o ⟨hocc, hlive⟩
  obtain ⟨π, Ξf, Γs, Γtn, Ks, Bs, hfixb, hfixG, hΓtn, hΞf, hsrc, hod, hrel⟩ :=
    PosOccurrence.endLifetimes_back hD (G := G) hctx hτ hend hocc
  have hlive_n : LftLive Γtn.toLftCtx (π o) := by
    rw [hΓtn]
    exact (BC.LftLive.substLifetimes_iff π).mpr hlive
  have hlive_s : LftLive Γs.toLftCtx (π o) := by
    by_contra hn
    exact (hrel.dead _ (LftDead.some_iff.mpr hn) hod).not_live hlive_n
  have hs := Safe.endLifetimes (h _ _ _ _ ⟨hsrc, hlive_s⟩) hrel hGG
    (fun r hr hk => ⟨fun hd => (LftDead.some_iff.mp hd) (hΞf (hA r hr hk).1), (hA r hr hk).2⟩) hod
    (.inr hlive_n)
  have hb : Γ_b.toLftCtx = Γ_b.toLftCtx.substLifetimes π.symm :=
    (BC.LftCtx.substLifetimes_eq_self π.symm fun x hx =>
      (Equiv.symm_apply_eq π).mpr (hfixb x hx).symm).symm
  have hΓt : Γt.toLftCtx = Γtn.toLftCtx.substLifetimes π.symm := by
    rw [hΓtn, BC.LftCtx.substLifetimes_symm]
  have hr := hs.rename π.symm Γ_b Γt hb (fun g _ r hr ha => by
    have hg := Γ_b.frozenLive (Γ_b.anchorsFrozen _ ha).1
    rwa [(Equiv.symm_apply_eq π).mpr (hfixb r (by unfold BC.LftCtx.lifetimes; simp [hr])).symm,
      (Equiv.symm_apply_eq π).mpr (hfixb g (by unfold BC.LftCtx.lifetimes; simp [hg])).symm]) hΓt
  have hG : G'.image π.symm = G' := by
    rw [Finset.image_congr (g := id) (fun x hx =>
      (Equiv.symm_apply_eq π).mpr (hfixG x hx).symm), Finset.image_id]
  have hK : (Kt.image (BC.LftConstraint.substLifetimes π)).image
      (BC.LftConstraint.substLifetimes π.symm) = Kt := by
    rw [Finset.image_image]
    conv_rhs => rw [← Finset.image_id (s := Kt)]
    refine Finset.image_congr (fun c _ => ?_)
    simp [BC.LftConstraint.substLifetimes]
  rw [hG, hK, List.map_map, Equiv.symm_apply_apply] at hr
  simpa [Function.comp_def] using hr

/-! ### The concrete ending of `Reorg-EndLifetimes` -/

/-- The protection-context relation of the concrete ending (proof-only): `Γ₀` is kept. -/
def Polarity.EndRelFix (Γ₀ : LftCtx) (Γ_b Γ_b' : LftCtx) : Prop := Γ_b = Γ₀ ∧ Γ_b' = Γ₀

/-- The ending-context relation of the concrete ending (proof-only): the lifetimes of `Γ₀`
    are not ended, and the target ghosts are source ghosts. -/
def Polarity.EndQFix (Γ₀ : LftCtx) (Ξ : BC.LftCtx) (G G' : Finset BC.Lifetime) : Prop :=
  Γ₀.live ⊆ Ξ.live ∧ G' ⊆ G

theorem Polarity.endLft_fix (Γ₀ : LftCtx) : Polarity.EndLft (Polarity.EndRelFix Γ₀) := by
  rintro Γ_b Γ_b' ⟨rfl, rfl⟩ x hx
  exact hx

theorem Polarity.endQ_fix (Γ₀ : LftCtx) :
    Polarity.EndQ (Polarity.EndRelFix Γ₀) (Polarity.EndQFix Γ₀) := by
  rintro Γ_b Γ_b' Ξ G Gt βs ηs ρ ⟨h₁, h₂⟩ ⟨hΞ, hG⟩ hfix hβ hη hGf
  refine ⟨fun x hx => ?_, fun y hy => ?_⟩
  · have hxl : x ∈ Γ₀.toLftCtx.lifetimes := by
      simp [BC.LftCtx.lifetimes, hx]
    rw [h₁] at hβ
    rw [h₂] at hη
    have hx' : x ∈ (Ξ.addLives ηs).live :=
      (BC.LftCtx.extend_nil_live Ξ ηs x).mpr (.inl (hΞ hx))
    show x ∈ (Ξ.addLives ηs).live.image ρ.symm
    rw [← hfix x (hβ x hxl) (hη x hxl)]
    exact Finset.mem_image_of_mem _ hx'
  · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy
    have hzG := hG hz
    rw [hfix z (hGf z hzG).1 (hGf z hzG).2]
    exact hzG

theorem Polarity.endProt_fix {D : BC.DeclCtx} (hD : D.WellFormed) (Δ : BC.TyVarCtx) (Γ₀ : LftCtx) :
    Polarity.EndProt D Δ (Polarity.EndRelFix Γ₀) (Polarity.EndQFix Γ₀) := by
  rintro Γ_b Γ_b' G G' G₀ Γ Γ' Ξ τ τ' ⟨h₁, h₂⟩ hctx _ ⟨hΞ, -⟩ - _ hc hend hprot
  rw [h₁] at hprot
  rw [h₂]
  refine Protected.endLifetimes hD hctx hc hend Finset.inter_subset_left
    (fun r hr hk => ⟨hΞ (Γ₀.frozenLive hr), ?_⟩) hprot
  simp only [LftLive, BC.LftCtx.killSet, Finset.mem_filter] at hk ⊢
  exact ⟨hk.1, fun ⟨α, hα, hle⟩ => hk.2 ⟨α, (Finset.mem_inter.mp hα).1, hle⟩⟩

end BorrowCheck.LLBCA


namespace BorrowCheck.BC.MixedEndAux

/-- **`⊢_G ≤` at `±Γ₀` under the ending of `Reorg-EndLifetimes`** (spec § 7, R2): the
    protection context `Γ₀` is kept, its lifetimes are not ended, and the ghosts do not grow;
    the reading context moves along `EndCtx`. -/
theorem subMixed_endPm {D : DeclCtx} (hD : D.WellFormed) {Δ : LLBCA.TyVarCtx}
    {Γ Γ' Γ₀ : LLBCA.LftCtx} {G G' : Finset Lifetime} {Ξ : LftCtx} {Α : LftSet}
    {v w σ₀ σ₁ : Value}
    (h : LLBCA.SubtypeMixed D Δ Γ G (.pm Γ₀) Α v w)
    (hw₀ : v.WellFormedL D Δ.toBC) (hw₁ : w.WellFormedL D Δ.toBC)
    (hc₀ : v.ClosedIn []) (hc₁ : w.ClosedIn [])
    (hctx : EndCtx Γ.toLftCtx Γ'.toLftCtx Ξ)
    (hleaf : EndLeaf Γ.toLftCtx Γ'.toLftCtx Ξ G G')
    (hΞ : Γ₀.live ⊆ Ξ.live) (hG : G' ⊆ G)
    (e₀ : v.EndLifetimes D Ξ σ₀) (e₁ : w.EndLifetimes D Ξ σ₁) :
    LLBCA.SubtypeMixed D Δ Γ' G' (.pm Γ₀) (Α.image (LftCtx.endLft Ξ)) σ₀ σ₁ :=
  subMixed_endTransportPol hD (LLBCA.Polarity.endLft_fix Γ₀) (LLBCA.Polarity.endQ_fix Γ₀)
    (LLBCA.Polarity.endProt_fix hD Δ.toBC Γ₀) h (ε' := .pm Γ₀) ⟨rfl, rfl⟩ hw₀ hw₁ hc₀ hc₁
    hctx hleaf ⟨hΞ, hG⟩ e₀ e₁

/-- **`⊢_G^inside ≤ ⊥` at `±Γ₀` under the ending of `Reorg-EndLifetimes`** (as `subMixed_endPm`;
    RC-16a: the forgettability premises of the invariant). -/
theorem forgetMixed_endPm {D : DeclCtx} (hD : D.WellFormed) {Δ : LLBCA.TyVarCtx}
    {Γ Γ' Γ₀ : LLBCA.LftCtx} {G G' : Finset Lifetime} {Ξ : LftCtx} {Α : LftSet}
    {inside : Bool} {v σ : Value}
    (h : LLBCA.ForgettableMixed D Δ Γ G (.pm Γ₀) Α inside v)
    (hw : v.WellFormedL D Δ.toBC) (hc : v.ClosedIn [])
    (hctx : EndCtx Γ.toLftCtx Γ'.toLftCtx Ξ)
    (hleaf : EndLeaf Γ.toLftCtx Γ'.toLftCtx Ξ G G')
    (hΞ : Γ₀.live ⊆ Ξ.live) (hG : G' ⊆ G)
    (e : v.EndLifetimes D Ξ σ) :
    LLBCA.ForgettableMixed D Δ Γ' G' (.pm Γ₀) (Α.image (LftCtx.endLft Ξ)) inside σ :=
  forgetMixed_endTransportPol hD (LLBCA.Polarity.endLft_fix Γ₀) (LLBCA.Polarity.endQ_fix Γ₀)
    (LLBCA.Polarity.endProt_fix hD Δ.toBC Γ₀) h (ε' := .pm Γ₀) ⟨rfl, rfl⟩ hw hc
    hctx hleaf ⟨hΞ, hG⟩ e

end BorrowCheck.BC.MixedEndAux

end
