/-
  BorrowCheck.LLBCA.Proofs.Ghost.Collapse — the collapse of the rules
  (`LLBCA.Value.collapse`, `Eval-CallPtr-Body-Return` / `-Stop` and the γ-clause of
  the function-pointer invariant) is the collapse map of the BC ghost lemmas
  (`BC.Value.collapse`, `BC/Proofs/Ghost/Collapse.lean`).
-/
module

public import BorrowCheck.LLBCA.TypeVariable
public import BorrowCheck.BC.Proofs.Ghost.Collapse

@[expose] public section

namespace BorrowCheck.BC

/-- `Value.mapOptLifetimesNoLayout_eq_self` for a type whose lifetimes are all live and
    nonempty (`∅` excluded, also at the endpoints of function-pointer constraints): the
    map only has to fix the live lifetimes, not `∅`. -/
theorem Value.mapOptLifetimesNoLayout_eq_self_of_allLive {Γ : LftCtx} {g : Option Lifetime → Option Lifetime}
    (hg : ∀ a : Option Lifetime, LftLiveNonempty Γ a → g a = a) :
    ∀ (τ : Value), τ.AllLiveLifetimes Γ → τ.mapOptLifetimesNoLayout g = τ := by
  suffices h : ∀ (τ : Value) (Γ : LftCtx) (g : Option Lifetime → Option Lifetime),
      (∀ a : Option Lifetime, LftLiveNonempty Γ a → g a = a) →
      τ.AllLiveLifetimes Γ → τ.mapOptLifetimesNoLayout g = τ from fun τ => h τ Γ g hg
  have hfix : ∀ (Γ : LftCtx) (g : Option Lifetime → Option Lifetime),
      (∀ a : Option Lifetime, LftLiveNonempty Γ a → g a = a) →
      ∀ α, LftLiveNonemptyV Γ α → LftVar.mapFree g α = α := by
    rintro Γ g hg α ⟨a, rfl, ha⟩
    rw [LftVar.mapFree_ofOpt, hg a ha]
  have hlist : ∀ (g' : Option Lifetime → Option Lifetime) (τs : List Value),
      (∀ τ ∈ τs, τ.mapOptLifetimesNoLayout g' = τ) →
      τs.map (Value.mapOptLifetimesNoLayout g') = τs := fun _ τs h =>
    (List.map_congr_left h).trans (List.map_id _)
  refine Value.induct_open ?lit ?var ?tuple ?mutBorrow ?shrBorrow ?mutLoan ?shrLoan ?resLoan
    ?resBorrow ?box ?adt ?cons ?bot ?fnPtr ?symbolic ?ifThenElse
  case lit => intros; simp only [Value.mapOptLifetimesNoLayout]
  case var => intros; simp only [Value.mapOptLifetimesNoLayout]
  case symbolic => intros; simp only [Value.mapOptLifetimesNoLayout]
  case bot => intros; simp only [Value.mapOptLifetimesNoLayout]
  case tuple =>
    intro τs ih Γ g hg h
    rw [Value.AllLiveLifetimes_tuple] at h
    simp only [Value.mapOptLifetimesNoLayout]
    rw [hlist g τs fun τ hτ => ih τ hτ Γ g hg (h τ hτ)]
  case mutBorrow =>
    intro α τ_p τ_c ihp ihc Γ g hg h
    rw [Value.AllLiveLifetimes_mutBorrow] at h
    simp only [Value.mapOptLifetimesNoLayout, ihp Γ g hg h.2.1, ihc Γ g hg h.2.2,
      hfix Γ g hg α h.1]
  case shrBorrow =>
    intro α τ ih Γ g hg h
    rw [Value.AllLiveLifetimes_shrBorrow] at h
    simp only [Value.mapOptLifetimesNoLayout, ih Γ g hg h.2, hfix Γ g hg α h.1]
  case mutLoan =>
    intro α τ ih Γ g hg h
    rw [Value.AllLiveLifetimes_mutLoan] at h
    simp only [Value.mapOptLifetimesNoLayout, ih Γ g hg h.2, hfix Γ g hg α h.1]
  case shrLoan =>
    intro α τ ih Γ g hg h
    rw [Value.AllLiveLifetimes_shrLoan] at h
    simp only [Value.mapOptLifetimesNoLayout, ih Γ g hg h.2, hfix Γ g hg α h.1]
  case resLoan =>
    intro α τ_p τ_c β τ_f ihp ihc ihf Γ g hg h
    rw [Value.AllLiveLifetimes_resLoan] at h
    simp only [Value.mapOptLifetimesNoLayout, ihp Γ g hg h.2.2.1, ihc Γ g hg h.2.2.2.1,
      ihf Γ g hg h.2.2.2.2, hfix Γ g hg α h.1, hfix Γ g hg β h.2.1]
  case resBorrow =>
    intro α τ_p β τ_f ihp ihf Γ g hg h
    rw [Value.AllLiveLifetimes_resBorrow] at h
    simp only [Value.mapOptLifetimesNoLayout, ihp Γ g hg h.2.2.1, ihf Γ g hg h.2.2.2,
      hfix Γ g hg α h.1, hfix Γ g hg β h.2.1]
  case box =>
    intro τ ih Γ g hg h
    rw [Value.AllLiveLifetimes_box] at h
    simp only [Value.mapOptLifetimesNoLayout, ih Γ g hg h]
  case ifThenElse =>
    intro s τ₀ τ₁ ih₀ ih₁ Γ g hg h
    rw [Value.AllLiveLifetimes_ifThenElse] at h
    simp only [Value.mapOptLifetimesNoLayout, ih₀ Γ g hg h.1, ih₁ Γ g hg h.2]
  case adt =>
    intro T αs τs ih Γ g hg h
    rw [Value.AllLiveLifetimes_adt] at h
    simp only [Value.mapOptLifetimesNoLayout]
    rw [hlist g τs fun τ hτ => ih τ hτ Γ g hg (h.2 τ hτ),
      (List.map_congr_left fun α hα => hfix Γ g hg α (h.1 α hα)).trans (List.map_id _)]
  case cons =>
    intro T n τs υs _ ihυ Γ g hg h
    rw [Value.AllLiveLifetimes_cons] at h
    simp only [Value.mapOptLifetimesNoLayout]
    rw [hlist g υs fun υ hυ => ihυ υ hυ Γ g hg (h υ hυ)]
  case fnPtr =>
    intro n C τs τ _ _ ihop Γ g hg h
    obtain ⟨βs, hfr⟩ := Fresh.exists (Γ.lifetimes ∪ (Value.fnPtr n C τs τ).allLifetimes ∪
      (Value.fnPtr n (LftVarConstraint.mapFree g C) (τs.map (Value.mapOptLifetimesNoLayout g))
        (τ.mapOptLifetimesNoLayout g)).allLifetimes) n
    obtain ⟨hC, hτs, hτ⟩ := h.fnPtr_forall (hfr.mono Finset.subset_union_left)
    obtain ⟨hlC, hlτs, hlτ⟩ := Value.allLifetimes_fnPtr_components (n := n) (C := C)
      (τs := τs) (τ := τ)
    obtain ⟨-, hmτs, hmτ⟩ := Value.allLifetimes_fnPtr_components (n := n)
      (C := LftVarConstraint.mapFree g C) (τs := τs.map (Value.mapOptLifetimesNoLayout g))
      (τ := τ.mapOptLifetimesNoLayout g)
    have hnot : ∀ x, x ∈ (Value.fnPtr n C τs τ).allLifetimes → ∀ β ∈ βs, β ≠ x :=
      fun x hx β hβ hβx => hfr.not_mem hβ (hβx ▸ Finset.mem_union_left _
        (Finset.mem_union_right _ hx))
    have hnot' : ∀ x, x ∈ (Value.fnPtr n (LftVarConstraint.mapFree g C)
        (τs.map (Value.mapOptLifetimesNoLayout g)) (τ.mapOptLifetimesNoLayout g)).allLifetimes →
        ∀ β ∈ βs, β ≠ x :=
      fun x hx β hβ hβx => hfr.not_mem hβ (hβx ▸ Finset.mem_union_right _ hx)
    have hg' : ∀ a : Option Lifetime, LftLiveNonempty (Γ.addLives βs) a →
        Lifetime.fixOn βs g a = a := by
      intro a ha
      rcases a with _ | b
      · exact ha.elim
      · by_cases hb : b ∈ βs
        · simp [Lifetime.fixOn, hb]
        · rw [Lifetime.fixOn_of_not_mem g hb]
          exact hg (some b) ((LftLive.addLives_iff.mp ha).resolve_right hb)
    have hcomp : ∀ v : Value, (∀ x ∈ v.allLifetimes, x ∈ (Value.fnPtr n C τs τ).allLifetimes) →
        (∀ x ∈ (v.mapOptLifetimesNoLayout g).allLifetimes,
          x ∈ (Value.fnPtr n (LftVarConstraint.mapFree g C)
            (τs.map (Value.mapOptLifetimesNoLayout g)) (τ.mapOptLifetimesNoLayout g)).allLifetimes) →
        (v.openBody (βs.map some)).mapOptLifetimesNoLayout (Lifetime.fixOn βs g) =
          v.openBody (βs.map some) →
        v.mapOptLifetimesNoLayout g = v := by
      intro v hv hv' heq
      rw [Value.openBody, Value.mapOptLifetimesNoLayout_openLft _ _ (Lifetime.fixOn_map βs g),
        Value.mapOptLifetimesNoLayout_fixOn g (τ := v) fun β hβ hx => hnot _ (hv _ hx) β hβ rfl]
        at heq
      have := congrArg (Value.closeLft 0 βs) heq
      rwa [Value.closeLft_openLft hfr.2.1 _ 0 fun β hβ hx => hnot' _ (hv' _ hx) β hβ rfl,
        Value.closeLft_openLft hfr.2.1 _ 0 fun β hβ hx => hnot _ (hv _ hx) β hβ rfl] at this
    have hCeq : LftVarConstraint.mapFree g C = C := by
      refine (List.map_congr_left fun c hc => ?_).trans (List.map_id _)
      obtain ⟨αo, βo, hcv, hαo, hβo⟩ := hC _ (List.mem_map_of_mem hc)
      simp only [LftVarConstraint.mk.injEq, LftVar.monadLift_eq_ofOpt] at hcv
      have hx : ∀ (x : Option LftVar) (y : Option Lifetime), (∀ β ∈ βs, β ∉ LftVar.freeLifetimes x) →
          x.bind (LftVar.openLft 0 (βs.map some)) = LftVar.ofOpt y →
          LftLiveNonempty (Γ.addLives βs) y → LftVar.mapFree g x = x := by
        rintro (_ | (a | b)) y hβ hxy hval
        · rcases y with _ | y'
          · exact hval.elim
          · cases hxy
        · have ha : a ∉ βs := fun haβ => hβ a haβ (by simp [LftVar.freeLifetimes, LftVar.toFree?])
          simp only [Option.bind_some, LftVar.openLft] at hxy
          obtain rfl : y = some a := by
            rcases y with _ | y'
            · cases hxy
            · cases hxy
              rfl
          have hl : LftLive Γ a := (LftLive.addLives_iff.mp hval).resolve_right ha
          simp only [LftVar.mapFree, hg (some a) hl]
          rfl
        · rfl
      have hs := hx c.shorter αo (fun β hβ hm => hnot _ (hlC _
        (LftVarConstraint.mem_lifetimes_iff.mpr ⟨c, hc, Or.inl hm⟩)) β hβ rfl) hcv.1 hαo
      have hl := hx c.longer βo (fun β hβ hm => hnot _ (hlC _
        (LftVarConstraint.mem_lifetimes_iff.mpr ⟨c, hc, Or.inr hm⟩)) β hβ rfl) hcv.2 hβo
      simp only [hs, hl, id]
    simp only [Value.mapOptLifetimesNoLayout]
    rw [hCeq, hcomp τ hlτ hmτ ((ihop 0 (βs.map some)).2 _ _ hg' hτ)]
    congr 1
    refine (List.map_congr_left fun τ' hτ' => ?_).trans (List.map_id _)
    exact hcomp τ' (hlτs τ' hτ') (hmτs _ (List.mem_map_of_mem hτ'))
      ((ihop 0 (βs.map some)).1 τ' hτ' _ _ hg' (hτs τ' hτ'))

end BorrowCheck.BC

namespace BorrowCheck.LLBCA

/-- The collapse of the rules is the BC collapse map. -/
theorem Value.collapse_eq_bc (Γ : BC.LftCtx) (γ : BC.Lifetime) (τ : BC.Value) :
    Value.collapse Γ γ τ = BC.Value.collapse Γ γ τ :=
  (BC.Value.collapse_eq_endDead Γ γ τ).symm

/-- The collapse in `Φ` of a type whose lifetimes are all live and nonempty in `Ξ`, every
    lifetime live in `Ξ` being live in `Φ`, is the type itself. -/
theorem Value.collapse_eq_self_of_allLive {Ξ Φ : BC.LftCtx} {γ : BC.Lifetime} {τ : BC.Value}
    (hΞΦ : ∀ x, BC.LftLive Ξ x → BC.LftLive Φ x) (h : τ.AllLiveLifetimes Ξ) :
    Value.collapse Φ γ τ = τ := by
  rw [Value.collapse_eq_bc]
  refine BC.Value.mapOptLifetimesNoLayout_eq_self_of_allLive (fun a ha => ?_) τ h
  rcases a with _ | a
  · exact ha.elim
  · exact BC.collapseLft_of_not_dead (fun hd => BC.LftDead.not_live hd (hΞΦ a ha))

end BorrowCheck.LLBCA

end
