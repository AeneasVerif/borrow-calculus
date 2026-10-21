module

public import BorrowCheck.LLBCA.Proofs.WellFormed
public import BorrowCheck.LLBCA.Reorganization
public import BorrowCheck.LLBCA.Proofs.Reorganization
public import BorrowCheck.BC.Proofs.Reorganization
public import BorrowCheck.BC.Proofs.StrongEnd.Transport
public import BorrowCheck.LLBCA.Proofs.Typing.HasTypeEndLifetimes
public import BorrowCheck.LLBCA.Proofs.StrongToWeak
public import BorrowCheck.LLBCA.Proofs.Ghost.MixedEnd
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.FnPtrEnd

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

/-- Order/death transport and death of every lifetime selected by the
    target-context normalizer. The checking context may be killed further. -/
structure SharedEndCtx (Γ Γ' Ξ : BC.LftCtx) : Prop where
  endCtx : BC.EndCtx Γ Γ' Ξ
  endedDead : ∀ {α}, BC.LftDead Ξ α → BC.LftDead Γ' α
/-- A normalizer whose live support contains the checking context only
    removes already-dead names. It may therefore normalize intermediate views
    without changing the checking context. -/
theorem SharedEndCtx.of_liveSubset {Γ Ξ : BC.LftCtx} (hlive : Γ.live ⊆ Ξ.live) :
    SharedEndCtx Γ Γ Ξ := by
  classical
  have hdead : ∀ {α}, BC.LftDead Ξ α → BC.LftDead Γ α := by
    intro α hd
    cases hd with
    | empty => exact .empty
    | mem hnot => exact .mem (fun hl => hnot (hlive hl))
  refine ⟨⟨?_, ?_⟩, hdead⟩
  · intro α β hle
    by_cases ha : BC.LftDead Ξ α
    · simpa only [BC.LftCtx.endLft, if_pos ha] using
        (BC.LftLe.deadLe (β := BC.LftCtx.endLft Ξ β) BC.LftDead.empty)
    · by_cases hb : BC.LftDead Ξ β
      · simpa only [BC.LftCtx.endLft, if_neg ha, if_pos hb] using
          (BC.LftLe.deadLe (β := none) (BC.LftDead.leDead (hdead hb) hle))
      · simpa only [BC.LftCtx.endLft, if_neg ha, if_neg hb] using hle
  · intro α hd
    by_cases ha : BC.LftDead Ξ α
    · simpa only [BC.LftCtx.endLft, if_pos ha] using (BC.LftDead.empty (Γ := Γ))
    · simpa only [BC.LftCtx.endLft, if_neg ha] using hd

/-- **A pin survives ending lifetimes already dead in its contexts** (`EndValue-FnPtr`; spec § 6
    PS-6, § 7 `reinst_end`), at an ending context `Ξ` keeping every lifetime live in the reading
    context `Γ` and in the protection context `Γ_b`: `Pin.endDead` (where `Γ = Γ_b = Ξ`) at a
    larger `Ξ`. The binders `β⃗` of the pin are first chosen afresh for `Ξ`
    (`FunDecl.sig_rename_fresh`: the instantiated signature is unchanged); the signature is then
    ended at `Ξ` (`FunDecl.sig_endLifetimes`), the `+Γ_b` derivation transported with a fixed
    protection context (`Polarity.endProt_fix`), the re-instantiation ended along
    (`Value.LftRel.mapNoLayout`), and the callability is unchanged (ending at `Ξ` then at `Γ` is
    ending at `Γ`). -/
theorem PinProt.endDead_live {D : BC.DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ Γ_b : LftCtx} {Ξ : BC.LftCtx} (hlive : Γ.toLftCtx.live ⊆ Ξ.live)
    (hliveb : Γ_b.toLftCtx.live ⊆ Ξ.live)
    {f : String} {f_d : BC.FunDecl} {τs : List BC.Value} {τ τ' : BC.Value}
    (hf : D.HasFunDecl f f_d) (hlτ : τs.length = f_d.typeVars.length)
    (hwfs : ∀ τ ∈ τs, BC.Value.WellFormed D Δ.toBC τ) (hwτ : BC.Value.WellFormed D Δ.toBC τ)
    (h : PinProt D Δ Γ Γ_b f τs τ true) (hτ : BC.Value.EndLifetimes D Ξ τ τ') :
    PinProt D Δ Γ Γ_b f (τs.map (BC.Value.endDeadLifetimes Ξ)) τ' true := by
  obtain ⟨f_d', n, C, τs_k, τ_o, βs, κs, τsθ, hf', rfl, hfr, hlenκ, hlen', hre, hsub, hcall,
    hcl⟩ := h
  obtain rfl : f_d = f_d' := Option.some.inj (hf.symm.trans hf')
  obtain ⟨C', τe, τ'', rfl, -⟩ := hτ.fnPtr_inv
  have hwθ := ReinstDead.wellFormed_list hD hlen' hre hwfs
  have hlτθ : τsθ.length = f_d.typeVars.length := hlen'.trans hlτ
  -- re-choose the binders afresh for `Ξ`
  let K : Finset BC.Lifetime := κs.toFinset.biUnion (fun κ => κ.toList.toFinset)
  obtain ⟨βs', ρ, hfr', hmap, -, -, hfix⟩ := BC.Fresh.exists_swap
    (Y := Γ.lifetimes ∪ Γ_b.lifetimes ∪ BC.Values.allLifetimes τs ∪ Ξ.lifetimes ∪
      BC.Values.allLifetimes τsθ ∪ K) hfr
  have hτβ : ∀ x ∈ βs, ∀ v ∈ τsθ, x ∉ v.allLifetimes := by
    intro x hx v hv hm
    obtain ⟨τ₀, hτ₀, hr⟩ := ReinstDead.mem hlen' hre hv
    rcases BC.Value.LftRel.allLifetimes (P := fun a => a ∈ Γ_b.ghosts) (by
        rintro y y' a (rfl | ⟨-, hy'⟩) rfl
        · exact Or.inl rfl
        · right
          simpa using hy') hr hm with hm | hgh
    · exact hfr.not_mem hx (Finset.mem_union_right _ (BC.Values.mem_foldl_allLifetimes hτ₀ hm))
    · exact hfr.not_mem hx (Finset.mem_union_left _ (Finset.mem_union_right _ (by
        simp [BC.LftCtx.lifetimes, Γ_b.ghostsLive hgh])))
  have hτβ' : ∀ x ∈ βs', ∀ v ∈ τsθ, x ∉ v.allLifetimes := by
    intro x hx v hv hxv
    exact hfr'.not_mem hx (Finset.mem_union_left _ (Finset.mem_union_right _
      (BC.Values.mem_foldl_allLifetimes hv hxv)))
  have hκβ' : ∀ x ∈ βs', some x ∉ κs := by
    intro x hx hκ
    exact hfr'.not_mem hx (Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨some x, List.mem_toFinset.mpr hκ, by simp⟩))
  have hsig := BC.FunDecl.sig_rename_fresh f_d ρ hmap hfix hκβ' hτβ' hτβ
  rw [← hsig] at hsub hcl
  have hlenβ : βs'.length = n := hfr'.1
  have hβ : BC.Fresh βs'.length βs' Ξ.lifetimes := by
    rw [hlenβ]
    exact hfr'.mono fun x hx => Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_union_right _ hx))
  have hwfsE : ∀ v ∈ τsθ.map (BC.Value.endDeadLifetimes Ξ), BC.Value.WellFormed D Δ.toBC v := by
    intro v hv
    obtain ⟨τ, hτ, rfl⟩ := List.mem_map.mp hv
    exact BC.Value.wellFormed_mapOptLifetimesNoLayout hD _ (hwθ τ hτ)
  have hlτ' : f_d.binders.typeVars.length = τsθ.length := by
    simp [BC.FunDecl.binders, hlτθ]
  have hok : BC.SubstWfOk D f_d.binders Δ.toBC τsθ (τsθ.map (BC.Value.endDeadLifetimes Ξ)) := by
    refine ⟨hD, hlτ', by simpa using hlτ', fun v hv => (hwθ v hv).toL,
      fun v hv => (hwfsE v hv).toL, ?_, fun v hv => (hwθ v hv).closed,
      fun v hv => (hwfsE v hv).closed⟩
    rw [List.map_map]
    exact List.map_congr_left fun τ hτ =>
      ((BC.Value.EndLifetimes.endDead hD Ξ (hwθ τ hτ)).shape).symm
  have hends : ∀ j (hj : j < τsθ.length), BC.Value.EndLifetimes D (Ξ.addLives βs') τsθ[j]
      ((τsθ.map (BC.Value.endDeadLifetimes Ξ))[j]'(by simpa using hj)) := by
    intro j hj
    simp only [List.getElem_map]
    rw [← BC.Value.endDead_addLives (Ξ := Ξ) (fun β hb => hτβ' β hb _ (List.getElem_mem hj))]
    exact BC.Value.EndLifetimes.endDead hD _ (hwθ _ (List.getElem_mem hj))
  have hsigEnd := BC.FunDecl.sig_endLifetimes hD hf hβ (κs := κs.map (Option.map ρ)) hok
    (by simp) hends
  have hwsig := BC.FunDecl.sig_wellFormed hD hf (Δ := Δ.toBC) βs' (κs.map (Option.map ρ)) hlτθ
    hwθ
  have hsub' : SharedSubtypeGhostPol D Δ Γ (.pm Γ_b)
      (f_d.sig βs' (BC.endLftArgs (Ξ.addLives βs') (κs.map (Option.map ρ)))
        (τsθ.map (BC.Value.endDeadLifetimes Ξ)))
      (.fnPtr n C' τe τ'') :=
    BC.MixedEndAux.sharedMixed_endTransportPol hD (Polarity.endLft_fix Γ_b)
      (Polarity.endQ_fix Γ_b) (Polarity.endProt_fix hD Δ.toBC Γ_b) (ε := .pm Γ_b)
      (ε' := .pm Γ_b) ⟨rfl, rfl⟩ hsub hwsig.toL hwτ.toL hwsig.closed hwτ.closed
      (SharedEndCtx.of_liveSubset hlive).endCtx
      (fun G₀ h₀ => by
        rw [Finset.inter_eq_left.mpr h₀]
        exact (SharedEndCtx.of_liveSubset fun x hx => hlive (BC.LftLive.of_killSet hx)).endCtx)
      ⟨hliveb, subset_refl _⟩ hsigEnd hτ
  have hgr : ∀ x x' : Option BC.Lifetime,
      (x' = x ∨ (¬ BC.LftLiveNonempty (Γ_b.toLftCtx.killSet Γ_b.ghosts) x ∧
        x' ∈ ({none} : Finset (Option BC.Lifetime)) ∪ Γ_b.ghosts.image some)) →
      (Ξ.endLft x' = Ξ.endLft x ∨
        (¬ BC.LftLiveNonempty (Γ_b.toLftCtx.killSet Γ_b.ghosts) (Ξ.endLft x) ∧
          Ξ.endLft x' ∈ ({none} : Finset (Option BC.Lifetime)) ∪ Γ_b.ghosts.image some)) := by
    rintro x x' (rfl | ⟨hx, hx'⟩)
    · exact Or.inl rfl
    · refine Or.inr ⟨?_, ?_⟩
      · by_cases hd : BC.LftDead Ξ x
        · rw [show Ξ.endLft x = none from if_pos hd]
          exact id
        · rw [show Ξ.endLft x = x from if_neg hd]
          exact hx
      · simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_image] at hx' ⊢
        rcases hx' with rfl | ⟨a, ha, rfl⟩
        · exact Or.inl (BC.LftCtx.endLft_none _)
        · refine Or.inr ⟨a, ha, ?_⟩
          refine (if_neg ?_).symm
          rw [BC.LftDead.some_iff, not_not]
          exact hliveb (Γ_b.ghostsLive ha)
  have hdeadΞ : ∀ x, BC.LftDead Ξ x → BC.LftDead Γ.toLftCtx x := fun x hd => by
    cases hd with
    | empty => exact .empty
    | mem hn => exact .mem fun hl => hn (hlive hl)
  refine ⟨f_d, n, C', τe, τ'', βs', BC.endLftArgs (Ξ.addLives βs') (κs.map (Option.map ρ)),
    τsθ.map (BC.Value.endDeadLifetimes Ξ), hf, rfl, ?_, by simp [BC.endLftArgs, hlenκ],
    by simp [hlen'], ?_, hsub', ?_,
    (PinForgetCl.endDeadArgs (Γ := Γ.toLftCtx) (n := n) hD (fun x h => hdeadΞ _ h) hcl).endConstraints
      (fun x h => hdeadΞ _ h)
      (fun C₀ τs_s τ_s hsig => BC.Value.EndLifetimes.fnPtr_constraints (hsig ▸ hsigEnd))⟩
  · refine hfr'.mono fun x hx => ?_
    simp only [Finset.mem_union] at hx ⊢
    rcases hx with (h | h) | h
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h))))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))
    · exact Or.inl (Or.inl (Or.inl (Or.inr (BC.Values.allLifetimes_map_endDead h))))
  · intro j hj
    simp only [List.getElem_map]
    have hj' : j < τs.length := by simpa using hj
    exact BC.Value.LftRel.mapNoLayout Ξ.endLft hgr (fun _ _ h => h) (hre j hj')
  · simp only [if_true] at hcall ⊢
    have h₁ : (BC.endLftArgs (Ξ.addLives βs') (κs.map (Option.map ρ))).map Γ.endLft =
        (κs.map Γ.endLft).map (Option.map ρ) := by
      simp only [BC.endLftArgs, List.map_map]
      refine List.map_congr_left fun κ hκ => ?_
      simp only [Function.comp_apply]
      have hcases : ∀ (L : BC.LftCtx) (o : Option Lifetime), L.endLft o = none ∨ L.endLft o = o :=
        fun L o => by
          by_cases hd : BC.LftDead L o
          · exact Or.inl (if_pos hd)
          · exact Or.inr (if_neg hd)
      have hdeadΓ : ∀ b, ¬ BC.LftLive Γ.toLftCtx b → ∀ o, o = none ∨ o = some b →
          Γ.endLft o = none := by
        rintro b hb o (rfl | rfl)
        · exact BC.LftCtx.endLft_none _
        · exact if_pos (BC.LftDead.some_iff.mpr hb)
      have hnotΓ : ∀ b, b ∉ Γ.toLftCtx.lifetimes → ¬ BC.LftLive Γ.toLftCtx b :=
        fun b hb hl => hb (BC.LftCtx.live_sub_lifetimes _ _ hl)
      rcases κ with _ | a
      · simp [BC.LftCtx.endLft, BC.LftDead.empty]
      · by_cases haβ : a ∈ βs
        · have hρa : ρ a ∈ βs' := hmap ▸ List.mem_map_of_mem haβ
          have ha : ¬ BC.LftLive Γ.toLftCtx a := hnotΓ a fun hm =>
            hfr.not_mem haβ (Finset.mem_union_left _ (Finset.mem_union_left _ hm))
          have hρ : ¬ BC.LftLive Γ.toLftCtx (ρ a) := hnotΓ (ρ a) fun hm =>
            hfr'.not_mem hρa (Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hm)))))
          rw [hdeadΓ a ha (some a) (Or.inr rfl), Option.map_none, Option.map_some]
          exact hdeadΓ (ρ a) hρ _ (hcases _ _)
        · have haK : a ∈ K := Finset.mem_biUnion.mpr ⟨some a, List.mem_toFinset.mpr hκ, by simp⟩
          have haβ' : a ∉ βs' := fun hm => hfr'.not_mem hm (Finset.mem_union_right _ haK)
          have hρa : ρ a = a := hfix a haβ haβ'
          simp only [Option.map_some, hρa]
          by_cases hl : BC.LftLive Γ.toLftCtx a
          · have hd : ¬ BC.LftDead Γ.toLftCtx (some a) := fun hd => BC.LftDead.some_iff.mp hd hl
            have hd' : ¬ BC.LftDead (Ξ.addLives βs') (some a) := fun hd =>
              BC.LftDead.some_iff.mp hd (BC.LftLive.addLives_iff.mpr (Or.inl (hlive hl)))
            simp only [BC.LftCtx.endLft, if_neg hd, if_neg hd', Option.map_some, hρa]
          · rw [hdeadΓ a hl (some a) (Or.inr rfl), Option.map_none]
            exact hdeadΓ a hl _ (hcases _ _)
    have h₂ : (τsθ.map (BC.Value.endDeadLifetimes Ξ)).map (BC.Value.endDeadLifetimes Γ) =
        τsθ.map (BC.Value.endDeadLifetimes Γ) := by
      simp only [List.map_map]
      exact List.map_congr_left fun v _ => endDead_endDead_of fun x _ hd => hdeadΞ _ hd
    have hsig' := BC.FunDecl.sig_rename_fresh f_d (αs := κs.map Γ.endLft)
      (τs := τsθ.map (BC.Value.endDeadLifetimes Γ)) ρ hmap hfix
      (fun x hx hm => by
        obtain ⟨κ, hκ, he⟩ := List.mem_map.mp hm
        have hκx : κ = some x := by
          by_cases hd : BC.LftDead Γ.toLftCtx κ
          · rw [show Γ.endLft κ = none from if_pos hd] at he
            cases he
          · rw [show Γ.endLft κ = κ from if_neg hd] at he
            exact he
        exact hκβ' x hx (hκx ▸ hκ))
      (fun x hx v hv => by
        obtain ⟨τ, hτ, rfl⟩ := List.mem_map.mp hv
        exact not_mem_allLifetimes_endDead (hτβ' x hx τ hτ))
      (fun x hx v hv => by
        obtain ⟨τ, hτ, rfl⟩ := List.mem_map.mp hv
        exact not_mem_allLifetimes_endDead (hτβ x hx τ hτ))
    rw [h₁, h₂, hsig']
    exact hcall

/-- Killing a lifetime in a context whose live lifetimes all survive the ending `Ξ`: the
    context killed at the ended lifetime is the context killed at the lifetime (a lifetime dead
    in `Ξ` is dead in the context, where killing it changes nothing). -/
private theorem kill_liveSubset {Γ Γ' : LftCtx} {Ξ : BC.LftCtx}
    (hP : Γ' = Γ ∧ Γ.toLftCtx.live ⊆ Ξ.live) (α : Option Lifetime) :
    Γ'.kill (Ξ.endLft α) = Γ.kill α ∧ (Γ.kill α).toLftCtx.live ⊆ Ξ.live := by
  obtain ⟨rfl, hlive⟩ := hP
  have hsub : (Γ'.kill α).toLftCtx.live ⊆ Γ'.toLftCtx.live := by
    intro x hx
    rcases α with _ | a
    · exact hx
    · simp only [LftCtx.kill, BC.LftCtx.kill, BC.LftCtx.killSet, Finset.mem_filter] at hx
      exact hx.1
  refine ⟨?_, hsub.trans hlive⟩
  by_cases hd : BC.LftDead Ξ α
  · have hdΓ : BC.LftDead Γ'.toLftCtx α := by
      cases hd with
      | empty => exact .empty
      | mem hn => exact .mem fun hl => hn (hlive hl)
    rw [show Ξ.endLft α = none from if_pos hd]
    have h₁ : Γ'.toLftCtx.kill α = Γ'.toLftCtx.kill none := BC.LftCtx.kill_eq_of_dead hdΓ
    simp only [LftCtx.kill, h₁]
  · rw [show Ξ.endLft α = α from if_neg hd]

private theorem SharedEndCtx.kill
    {Γ Γ' Ξ : BC.LftCtx}
    (hctx : SharedEndCtx Γ Γ' Ξ) (α : Option Lifetime) :
    SharedEndCtx (Γ.kill α)
      (Γ'.kill (BC.LftCtx.endLft Ξ α)) Ξ where
  endCtx := hctx.endCtx.kill α
  endedDead := by
    intro β hβ
    exact (hctx.endedDead hβ).kill_mono _
private theorem SharedEndCtx.lftLeLeft
    {Γ Γ' Ξ : BC.LftCtx}
    (hctx : SharedEndCtx Γ Γ' Ξ)
    {α β : Option Lifetime} (h : BC.LftLe Γ α β) :
    BC.LftLe Γ' (BC.LftCtx.endLft Ξ α) β := by
  by_cases hβ : BC.LftDead Ξ β
  · have hmapped := hctx.endCtx.lftLe h
    have hdead : BC.LftDead Γ' (BC.LftCtx.endLft Ξ α) := by
      exact BC.LftDead.leDead .empty (by
        simpa [BC.LftCtx.endLft, hβ] using hmapped)
    exact BC.LftLe.deadLe hdead
  · simpa [BC.LftCtx.endLft, hβ] using hctx.endCtx.lftLe h
private theorem SharedEndCtx.lftLeRight
    {Γ Γ' Ξ : BC.LftCtx}
    (hctx : SharedEndCtx Γ Γ' Ξ)
    {α β : Option Lifetime} (h : BC.LftLe Γ α β) :
    BC.LftLe Γ' α (BC.LftCtx.endLft Ξ β) := by
  by_cases hα : BC.LftDead Ξ α
  · exact BC.LftLe.deadLe (hctx.endedDead hα)
  · simpa [BC.LftCtx.endLft, hα] using hctx.endCtx.lftLe h
private theorem List.Forall₂.exists_of_mem_left
    {R : α → β → Prop} {xs : List α} {ys : List β}
    (h : List.Forall₂ R xs ys) {x : α} (hx : x ∈ xs) :
    ∃ y ∈ ys, R x y := by
  induction h with
  | nil => simp at hx
  | cons hxy hrest ih =>
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact ⟨_, by simp, hxy⟩
      · obtain ⟨y, hy, hrel⟩ := ih hx
        exact ⟨y, by simp [hy], hrel⟩

private theorem List.exists_of_mem_left_indexed
    {R : α → β → Prop} {xs : List α} {ys : List β}
    (hlen : xs.length = ys.length)
    (h : ∀ i (hi : i < xs.length), R xs[i] ys[i])
    {x : α} (hx : x ∈ xs) :
    ∃ y ∈ ys, R x y := by
  obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hx
  subst hget
  exact ⟨ys[i], List.getElem_mem (by grind), h i hi⟩

private theorem ended_view {D : BC.DeclCtx} {Ξ : BC.LftCtx}
    {f f' t : BC.Value} {ts ts' : List BC.Value}
    (hf : BC.Value.EndLifetimes D Ξ f f')
    (hlen : ts.length = ts'.length)
    (hs : ∀ i (hi : i < ts.length), BC.Value.EndLifetimes D Ξ ts[i] ts'[i])
    (ht : t ∈ f :: ts) :
    ∃ t' ∈ f' :: ts', BC.Value.EndLifetimes D Ξ t t' := by
  apply List.exists_of_mem_left_indexed (xs := f :: ts) (ys := f' :: ts') (by simp [hlen]) _ ht
  intro i hi
  cases i with
  | zero => exact hf
  | succ i => exact hs i (by simpa using hi)

private theorem mutBorrow_end_normalized {D : BC.DeclCtx} {Ξ : BC.LftCtx}
    {β : Option Lifetime} {p p' c c' : BC.Value}
    (hp : BC.Value.EndLifetimes D Ξ p p') (hc : BC.Value.EndLifetimes D Ξ c c') :
    BC.Value.EndLifetimes D Ξ (.mutBorrow β p c)
      (.mutBorrow (BC.LftCtx.endLft Ξ β) p' c') := by
  by_cases hd : BC.LftDead Ξ β
  · rw [BC.LftCtx.endLft, if_pos hd]
    exact BC.Value.EndLifetimes.mutBorrowDead rfl rfl hd hp hc
  · rw [BC.LftCtx.endLft, if_neg hd]
    exact BC.Value.EndLifetimes.mutBorrowLive rfl rfl (liveNonempty_of_not_dead hd) hp hc

/-- Ending a value keeps it compatible with a type its BC conversion is compatible
    with: both are compatible with the ending of the conversion. -/
private theorem CompatType.endValue {Δ : TyVarCtx}
    (hD : D.WellFormed)
    {Ξ : BC.LftCtx} {v v' : Value} {τ : BC.Value}
    (hcompat : CompatType D v τ)
    (hwfv : v.BCWellFormed D Δ)
    (hendv : v.EndLifetimes D Ξ v') :
    CompatType D v' τ := by
  have hwfsrc := hwfv.toBC_wf
  have hl : v.toBC.LCv [] := BC.Value.ClosedIn.toLCv hwfsrc.closed
  obtain ⟨τ'_v, hbc⟩ := BC.Value.existsEndLifetimes (D := D) Ξ v.toBC hl
  have hsub := hendv.toBCSubtype hD hwfsrc.toL hwfsrc.closed hbc
  have hwfend := hbc.wf_fwd hD hwfsrc
  have hc₁ := hsub.toCompatRec_target hD hwfend.toL
  have hc₂ : BC.Compat D v.toBC τ'_v := (hbc.wellFormedL_compat hD).2 hwfsrc.toL
  exact hc₁.trans (hc₂.symm.trans hcompat)

/-- Ending a value and a type it is compatible with keeps them compatible. -/
theorem CompatType.endLifetimes {Δ : TyVarCtx}
    (hD : D.WellFormed)
    {Ξ : BC.LftCtx} {v v' : Value} {τ τ' : BC.Value}
    (hcompat : CompatType D v τ)
    (hwfv : v.toBC.WellFormed D Δ.toBC)
    (hendv : v.EndLifetimes D Ξ v')
    (hend : τ.EndLifetimes D Ξ τ') :
    CompatType D v' τ' := by
  have hl : v.toBC.LCv [] := BC.Value.ClosedIn.toLCv hwfv.closed
  obtain ⟨τ'_v, hbc⟩ := BC.Value.existsEndLifetimes (D := D) Ξ v.toBC hl
  have hsub := hendv.toBCSubtype hD hwfv.toL hwfv.closed hbc
  have hwfend := hbc.wf_fwd hD hwfv
  have hc₁ := hsub.toCompatRec_target hD hwfend.toL
  exact hc₁.trans (BC.Compat.endLifetimes hD hcompat hwfv hbc hend)

private theorem Value.EndLifetimes.deadMutBorrow_inv
    {Ξ : BC.LftCtx} {α : Option Lifetime}
    {τ_p_0 τ_p τ_c_0 τ_c : BC.Value} {out : Value}
    (h : Value.EndLifetimes D Ξ
      (.deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c) out) :
    ∃ τ'_p_0 τ'_p τ'_c_0 τ'_c,
      out = .deadMutBorrow α τ'_p_0 τ'_p τ'_c_0 τ'_c ∧
      τ_p_0.EndLifetimes D Ξ τ'_p_0 ∧ τ_p.EndLifetimes D Ξ τ'_p ∧
      τ_c_0.EndLifetimes D Ξ τ'_c_0 ∧ τ_c.EndLifetimes D Ξ τ'_c := by
  cases h with
  | deadMutBorrow hsource hout hp₀ hp hc₀ hc =>
      injection hsource
      subst_vars
      exact ⟨_, _, _, _, rfl, hp₀, hp, hc₀, hc⟩
  | _ => simp at *

private theorem Value.EndLifetimes.shrBorrow_inv
    {Ξ : BC.LftCtx} {ℓ : LoanId}
    {α₀ : Lifetime} {τ₀ τ : BC.Value} {α : Option Lifetime}
    {out : Value}
    (h : Value.EndLifetimes D Ξ
      (.shrBorrow ℓ α₀ τ₀ α τ) out) :
    ∃ τ'₀ τ',
      out = .shrBorrow ℓ α₀ τ'₀ α τ' ∧
      τ₀.EndLifetimes D Ξ τ'₀ ∧ τ.EndLifetimes D Ξ τ' := by
  cases h with
  | shrBorrow hsource hout h₀ hb =>
      injection hsource
      subst_vars
      exact ⟨_, _, rfl, h₀, hb⟩
  | _ => simp only [reduceCtorEq] at *

private theorem Value.EndLifetimes.deadShrBorrow_inv
    {Ξ : BC.LftCtx} {α : Option Lifetime}
    {τ₀ τ : BC.Value} {out : Value}
    (h : Value.EndLifetimes D Ξ (.deadShrBorrow α τ₀ τ) out) :
    ∃ τ'₀ τ', out = .deadShrBorrow α τ'₀ τ' ∧
      τ₀.EndLifetimes D Ξ τ'₀ ∧ τ.EndLifetimes D Ξ τ' := by
  cases h with
  | deadShrBorrow hsource hout hb₀ hb =>
      injection hsource
      subst_vars
      exact ⟨_, _, rfl, hb₀, hb⟩
  | _ => simp at *

private theorem Value.EndLifetimes.fakeMutLoan_inv
    {Ξ : BC.LftCtx} {α : Option Lifetime}
    {v out : Value}
    (h : Value.EndLifetimes D Ξ (.fakeMutLoan α v) out) :
    ∃ v', out = .fakeMutLoan α v' ∧ v.EndLifetimes D Ξ v' := by
  cases h with
  | fakeMutLoan hsource hout hv =>
      injection hsource with _ hvalue
      subst hvalue
      subst_vars
      exact ⟨_, rfl, hv⟩
  | _ => simp only [reduceCtorEq] at *

private theorem Value.EndLifetimes.mutLoan_inv
    {Ξ : BC.LftCtx} {vis : Bool} {ℓ : LoanId} {α₀ α : Lifetime}
    {τ_f : BC.Value} {τs : List BC.Value} {out : Value}
    (h : Value.EndLifetimes D Ξ (.mutLoan vis ℓ α₀ α τ_f τs) out) :
    ∃ τ'_f τs', out = .mutLoan vis ℓ α₀ α τ'_f τs' ∧
      τ_f.EndLifetimes D Ξ τ'_f ∧
      ∃ hlen : τs.length = τs'.length,
        ∀ i (hi : i < τs.length),
          BC.Value.EndLifetimes D Ξ τs[i] τs'[i] := by
  cases h with
  | mutLoan hsource hout hf hlen hs =>
      injection hsource
      subst_vars
      exact ⟨_, _, rfl, hf, hlen, hs⟩
  | _ => simp only [reduceCtorEq] at *

private theorem Value.EndLifetimes.cyclicMutLoan_inv
    {Ξ : BC.LftCtx} {vis : Bool} {ℓ : LoanId} {Α_c : BC.LftSet} {α : Option Lifetime}
    {τ_f : BC.Value} {τs : List BC.Value} {out : Value}
    (h : Value.EndLifetimes D Ξ (.cyclicMutLoan vis ℓ Α_c α τ_f τs) out) :
    ∃ τ'_f τs', out = .cyclicMutLoan vis ℓ (BC.LftSet.validIn Ξ Α_c) α τ'_f τs' ∧
      τ_f.EndLifetimes D Ξ τ'_f ∧
      ∃ hlen : τs.length = τs'.length,
        ∀ i (hi : i < τs.length),
          BC.Value.EndLifetimes D Ξ τs[i] τs'[i] := by
  cases h with
  | cyclicMutLoan hsource hout hf hlen hs =>
      injection hsource
      subst_vars
      exact ⟨_, _, rfl, hf, hlen, hs⟩
  | _ => simp only [reduceCtorEq] at *

private theorem Value.EndLifetimes.cyclicMutBorrow_inv
    {Ξ : BC.LftCtx} {ℓ : LoanId} {Α_c : BC.LftSet} {β : Option Lifetime}
    {τ_p_0 τ_p τ_c_0 τ_c : BC.Value} {v out : Value}
    (h : Value.EndLifetimes D Ξ (.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v) out) :
    ∃ τ'_p_0 τ'_p τ'_c_0 τ'_c v',
      out = .cyclicMutBorrow ℓ (BC.LftSet.validIn Ξ Α_c) β τ'_p_0 τ'_p τ'_c_0 τ'_c v' ∧
      τ_p_0.EndLifetimes D Ξ τ'_p_0 ∧ τ_p.EndLifetimes D Ξ τ'_p ∧
      τ_c_0.EndLifetimes D Ξ τ'_c_0 ∧ τ_c.EndLifetimes D Ξ τ'_c ∧
      v.EndLifetimes D Ξ v' := by
  cases h with
  | cyclicMutBorrow hsource hout hp₀ hp hc₀ hc hv =>
      injection hsource
      subst_vars
      exact ⟨_, _, _, _, _, rfl, hp₀, hp, hc₀, hc, hv⟩
  | _ => simp only [reduceCtorEq] at *

private theorem Value.EndLifetimes.virtualMutLoan_inv
    {Ξ : BC.LftCtx} {α₀ α : Lifetime}
    {v : Value} {τ_f : BC.Value} {τs : List BC.Value} {out : Value}
    (h : Value.EndLifetimes D Ξ
      (.virtualMutLoan α₀ α v τ_f τs) out) :
    ∃ v' τ'_f τs',
      out = .virtualMutLoan α₀ α v' τ'_f τs' ∧
      v.EndLifetimes D Ξ v' ∧
      τ_f.EndLifetimes D Ξ τ'_f ∧
      ∃ hlen : τs.length = τs'.length,
        ∀ i (hi : i < τs.length),
          BC.Value.EndLifetimes D Ξ τs[i] τs'[i] := by
  cases h with
  | virtualMutLoan hsource hout hv hf hlen hs =>
      injection hsource
      subst_vars
      exact ⟨_, _, _, rfl, hv, hf, hlen, hs⟩
  | _ => simp only [reduceCtorEq] at *

private theorem Value.EndLifetimes.shrLoan_inv
    {Ξ : BC.LftCtx} {vis : Bool} {ℓ : LoanId} {α : Option Lifetime}
    {v out : Value}
    (h : Value.EndLifetimes D Ξ (.shrLoan vis ℓ α v) out) :
    ∃ v', out = .shrLoan vis ℓ α v' ∧ v.EndLifetimes D Ξ v' := by
  cases h with
  | shrLoan hsource hout hv =>
      injection hsource
      subst_vars
      refine ⟨_, rfl, ?_⟩
      simpa using hv
  | _ => simp only [reduceCtorEq] at *

private theorem Value.EndLifetimes.box_inv
    {Ξ : BC.LftCtx} {v out : Value}
    (h : Value.EndLifetimes D Ξ (.box v) out) :
    ∃ v', out = .box v' ∧ v.EndLifetimes D Ξ v' := by
  cases h with
  | box hsource hout hv =>
      injection hsource
      subst_vars
      exact ⟨_, rfl, hv⟩
  | _ => simp only [reduceCtorEq] at *

private theorem Value.EndLifetimes.botNone_inv
    {Ξ : BC.LftCtx} {τ : BC.Value} {out : Value}
    (h : Value.EndLifetimes D Ξ (.bot none τ) out) :
    ∃ τ', out = .bot none τ' ∧ BC.Compat D τ τ' := by
  cases h with
  | botNone hsource hout hc =>
      injection hsource with _ hτ
      subst hτ
      subst hout
      exact ⟨_, rfl, hc⟩
  | _ => simp at *

private theorem Value.EndLifetimes.botSome_inv
    {Ξ : BC.LftCtx} {v : Value} {τ : BC.Value}
    {out : Value}
    (h : Value.EndLifetimes D Ξ (.bot (some v) τ) out) :
    ∃ v' τ', out = .bot (some v') τ' ∧ v.EndLifetimes D Ξ v' ∧
      BC.Compat D τ τ' := by
  cases h with
  | botSome hsource hout hv hc =>
      injection hsource with hopt hτ
      injection hopt with hvalue
      subst hvalue
      subst hτ
      subst hout
      exact ⟨_, _, rfl, hv, hc⟩
  | _ => simp at *

private theorem BC.Value.EndLifetimes.mutLoan_normalized
    {Ξ : BC.LftCtx} {β : Option Lifetime} {τ τ' : BC.Value}
    (hend : τ.EndLifetimes D Ξ τ') :
    (BC.Value.mutLoan β τ).EndLifetimes D Ξ
      (.mutLoan (BC.LftCtx.endLft Ξ β) τ') := by
  by_cases hβ : BC.LftDead Ξ β
  · rw [BC.LftCtx.endLft, if_pos hβ]
    exact BC.Value.EndLifetimes.mutLoanDead rfl rfl hβ hend
  · rw [BC.LftCtx.endLft, if_neg hβ]
    exact BC.Value.EndLifetimes.mutLoanLive rfl rfl (liveNonempty_of_not_dead hβ) hend

/-- ADT ending preserves the constructor flag and field structure, and
    transports well-formed annotations by compatibility. -/
private theorem Value.EndLifetimes.adt_inv {Δ : TyVarCtx} {Ξ : BC.LftCtx}
    {T : String} {n : Nat} {cons : Bool} {αs? : Option (List (Option Lifetime))}
    {τs : List BC.Value} {vs : List Value} {v' : Value}
    (hD : D.WellFormed) (hargs : ∀ τ ∈ τs, BC.Value.WellFormed D Δ.toBC τ)
    (h : Value.EndLifetimes D Ξ (.adt T n cons αs? τs vs) v') :
    ∃ αs' ρs vs', v' = .adt T n cons αs' ρs vs' ∧
      ∃ hlenτ : τs.length = ρs.length, ∃ hlenvs : vs.length = vs'.length,
        (∀ j (hj : j < τs.length), BC.Compat D τs[j] ρs[j]) ∧
        ∀ k (hk : k < vs.length), Value.EndLifetimes D Ξ vs[k] vs'[k] := by
  cases h with
  | adt hsource hout _ _ hlenτ hendsτ hlenvs hendsvs =>
      injection hsource
      subst_vars
      exact ⟨_, _, _, rfl, hlenτ, hlenvs,
        fun j hj => ((hendsτ j hj).wellFormedL_compat hD
          (hargs _ (List.getElem_mem hj)).closed).2 (hargs _ (List.getElem_mem hj)).toL,
        hendsvs⟩
  | cons hsource hout hlenτ hcompτ hlenvs hendsvs =>
      injection hsource
      subst_vars
      exact ⟨_, _, _, rfl, hlenτ, hlenvs, hcompτ, hendsvs⟩
  | _ => simp only [reduceCtorEq] at *

private theorem Value.EndLifetimes.symbolic_inv {Ξ : BC.LftCtx} {s : SymbolId}
    {vis : Bool} {l : Literal} {out : Value}
    (h : (Value.lit (some (s, vis)) l).EndLifetimes D Ξ out) :
    out = .lit (some (s, vis)) l := by
  cases h with
  | lit he ho => cases he; exact ho
  | var he | tuple he | box he | botNone he | botSome he | adt he | cons he
  | mutLoan he | mutBorrow he | deadMutBorrow he
  | cyclicMutLoan he | cyclicMutBorrow he | virtualMutLoan he | fakeMutLoan he
  | shrLoan he | shrBorrow he | deadShrBorrow he
  | resLoan he | resBorrow he | activatedResLoan he | activatedResBorrow he
  | cyclicResLoan he | cyclicResBorrow he | ifThenElse he | fnPtr he => cases he

private theorem Value.EndLifetimes.ifThenElse_inv {Ξ : BC.LftCtx} {s : SymbolId}
    {b : Bool} {v : Value} {τ_i_0 τ : BC.Value} {out : Value}
    (h : (Value.ifThenElse s b v τ_i_0 τ).EndLifetimes D Ξ out) :
    ∃ v' τ'_i_0 τ', out = .ifThenElse s b v' τ'_i_0 τ' ∧
      v.EndLifetimes D Ξ v' ∧ τ_i_0.EndLifetimes D Ξ τ'_i_0 ∧ τ.EndLifetimes D Ξ τ' := by
  cases h with
  | ifThenElse he ho hv hi ht => cases he; exact ⟨_, _, _, ho, hv, hi, ht⟩
  | lit he | var he | tuple he | box he | botNone he | botSome he | adt he | cons he
  | mutLoan he | mutBorrow he | deadMutBorrow he
  | cyclicMutLoan he | cyclicMutBorrow he | virtualMutLoan he | fakeMutLoan he
  | shrLoan he | shrBorrow he | deadShrBorrow he
  | resLoan he | resBorrow he | activatedResLoan he | activatedResBorrow he
  | cyclicResLoan he | cyclicResBorrow he | fnPtr he => cases he

private theorem bcSymbolicEnd_inv {Ξ : BC.LftCtx} {s : SymbolId}
    {l : BC.Literal.Ty} {out : BC.Value}
    (h : (BC.Value.symbolic s l).EndLifetimes D Ξ out) : out = .symbolic s l := by
  cases h with
  | symbolic he ho => cases he; exact ho
  | lit he | var he | tuple he | box he | bot he | adt he | cons he | ifThenElse he
  | mutBorrowDead he | mutBorrowLive he | shrBorrowDead he | shrBorrowLive he
  | mutLoanDead he | mutLoanLive he | shrLoanDead he | shrLoanLive he
  | resLoan he | resBorrow he | fnPtr he => cases he

private theorem bcConditionalEnd_inv {Ξ : BC.LftCtx} {s : SymbolId}
    {τ₀ τ₁ out : BC.Value} (h : (BC.Value.ifThenElse s τ₀ τ₁).EndLifetimes D Ξ out) :
    ∃ a b, out = .ifThenElse s a b ∧
      τ₀.EndLifetimes D Ξ a ∧ τ₁.EndLifetimes D Ξ b := by
  cases h with
  | ifThenElse he ho h₀ h₁ => cases he; exact ⟨_, _, ho, h₀, h₁⟩
  | lit he | var he | tuple he | box he | bot he | adt he | cons he | symbolic he
  | mutBorrowDead he | mutBorrowLive he | shrBorrowDead he | shrBorrowLive he
  | mutLoanDead he | mutLoanLive he | shrLoanDead he | shrLoanLive he
  | resLoan he | resBorrow he | fnPtr he => cases he

/-- The field values of a valid ADT value are valid. -/
private theorem Value.AllValidLifetimes.adt_vs {Γ : BC.LftCtx} {T : String} {n : Nat}
    {b : Bool} {αs : Option (List (Option Lifetime))} {τs : List BC.Value} {vs : List Value}
    (h : (Value.adt T n b αs τs vs).AllValidLifetimes Γ) : Values.AllValidLifetimes Γ vs := by
  cases αs with
  | none => exact h
  | some αs => exact h.2.2

section SanitizedEnding

variable {Δb : BC.TyVarCtx}

/-- A closed value is its own sanitization. -/
private theorem endSan_of_wf {Ξ : BC.LftCtx} {a a' : BC.Value} (ha : a.WellFormed D Δb)
    (h : a.EndLifetimes D Ξ a') : (a.sanitize []).EndLifetimes D Ξ a' := by
  rw [BC.Value.sanitize_of_LC a [] ha.closed]; exact h

/-- Shared subtyping from a value closed outside its layout annotations to an
    ending of a sanitized target. -/
private theorem shrEndLS (hD : D.WellFormed) {Γ Γ' Ξ : BC.LftCtx} (hctx : BC.EndCtx Γ Γ' Ξ)
    {a b a' b' : BC.Value} (h : BC.SharedSubtype D Δb Γ a b) (ha : a.WellFormed D Δb)
    (h₀ : a.EndLifetimes D Ξ a') (h₁ : (b.sanitize []).EndLifetimes D Ξ b') :
    BC.SharedSubtype D Δb Γ' a' b' :=
  h.endLifetimesSan hD hctx ha.toL (endSan_of_wf ha h₀) h₁

/-- Shared subtyping from an ending of a sanitized source to a value closed
    outside its layout annotations. -/
private theorem shrEndSL (hD : D.WellFormed) {Γ Γ' Ξ : BC.LftCtx} (hctx : BC.EndCtx Γ Γ' Ξ)
    {a b a' b' : BC.Value} (h : BC.SharedSubtype D Δb Γ a b) (ha : a.WellFormed D Δb)
    (h₀ : (a.sanitize []).EndLifetimes D Ξ a') (h₁ : b.EndLifetimes D Ξ b') :
    BC.SharedSubtype D Δb Γ' a' b' :=
  h.endLifetimesSan hD hctx ha.toL h₀ (endSan_of_wf (h.wf_fwd hD ha) h₁)

/-- `⊢_ghost ≤&` from a closed well-formed source to an ending of a sanitized target, the
    skeleton following the machine triple and the leaves the typing triple. -/
private theorem shrEndLSG (hD : D.WellFormed) {Δ : TyVarCtx} {Γ Γ' : LftCtx} {Ξ : BC.LftCtx}
    (hctx : BC.EndCtx Γ.toLftCtx Γ'.toLftCtx Ξ) (hg : BC.EndCtx Γ.killGhosts Γ'.killGhosts Ξ)
    {a b a' b' : BC.Value} (h : SharedSubtypeGhost D Δ Γ a b) (ha : a.WellFormed D Δ.toBC)
    (h₀ : a.EndLifetimes D Ξ a') (h₁ : (b.sanitize []).EndLifetimes D Ξ b') :
    SharedSubtypeGhost D Δ Γ' a' b' :=
  h.endLifetimesSan hD hctx hg ha.toL (endSan_of_wf ha h₀) h₁ ha.closed
    ((h.closed_iff hD).mp ha.closed)

/-- `shrEndLSG` for the core comparison (RC-20): the witness is ended alongside the source
    (`fnErase_endLifetimes_mirror`). -/
theorem SharedSubtypeCore.endLifetimesLS (hD : D.WellFormed) {Δ : TyVarCtx} {Γ Γ' : LftCtx}
    {Ξ : BC.LftCtx}
    (hctx : BC.EndCtx Γ.toLftCtx Γ'.toLftCtx Ξ) (hg : BC.EndCtx Γ.killGhosts Γ'.killGhosts Ξ)
    {a b a' b' : BC.Value} (h : SharedSubtypeCore D Δ Γ a b) (ha : a.WellFormed D Δ.toBC)
    (h₀ : a.EndLifetimes D Ξ a') (h₁ : (b.sanitize []).EndLifetimes D Ξ b') :
    SharedSubtypeCore D Δ Γ' a' b' := by
  obtain ⟨m, he, hc, hm, hs⟩ := h
  obtain ⟨m', hm', he'⟩ :=
    fnErase_endLifetimes_mirror h₀ he (BC.Value.ClosedIn.toLCv (BC.Value.WellFormed.closed _ hm))
  have hca := (h₀.wellFormedL_compat (Δ := Δ.toBC) hD (BC.Value.WellFormed.closed _ ha)).2 ha.toL
  have hcm := (hm'.wellFormedL_compat (Δ := Δ.toBC) hD (BC.Value.WellFormed.closed _ hm)).2 hm.toL
  exact ⟨m', he', hca.symm.trans (hc.trans hcm), hm'.wf_fwd hD hm,
    shrEndLSG hD hctx hg hs hm hm' h₁⟩

/-- `⊢_ghost ≤&` from an ending of a sanitized source to a closed target. -/
private theorem shrEndSLG (hD : D.WellFormed) {Δ : TyVarCtx} {Γ Γ' : LftCtx} {Ξ : BC.LftCtx}
    (hctx : BC.EndCtx Γ.toLftCtx Γ'.toLftCtx Ξ) (hg : BC.EndCtx Γ.killGhosts Γ'.killGhosts Ξ)
    {a b a' b' : BC.Value} (h : SharedSubtypeGhost D Δ Γ a b) (ha : a.WellFormed D Δ.toBC)
    (h₀ : (a.sanitize []).EndLifetimes D Ξ a') (h₁ : b.EndLifetimes D Ξ b') :
    SharedSubtypeGhost D Δ Γ' a' b' :=
  h.endLifetimesSan hD hctx hg ha.toL h₀ (endSan_of_wf (h.wf_fwd hD ha) h₁) ha.closed
    ((h.closed_iff hD).mp ha.closed)

/-- The hypothesis of `SharedSubtypeVTP.endLifetimesSan` moving a view read at `±Γ_b` (RC-18)
    along a non-strong ending (proof-only). -/
private def ViewEnd (D : BC.DeclCtx) (Δ : TyVarCtx) (Ξ : BC.LftCtx) (Γ_b Γ_b' : LftCtx) : Prop :=
  ∀ {Γ₀ Γ₀' : LftCtx} {a b a' b' : BC.Value}, SharedEndCtx Γ₀ Γ₀' Ξ →
    BC.EndCtx Γ₀.killGhosts Γ₀'.killGhosts Ξ →
    SharedSubtypeGhostPol D Δ Γ₀ (.pm Γ_b) a b → a.WellFormedL D Δ.toBC → a.Closed →
    (a.sanitize []).EndLifetimes D Ξ a' → (b.sanitize []).EndLifetimes D Ξ b' →
    SharedSubtypeGhostPol D Δ Γ₀' (.pm Γ_b') a' b'

/-- `SharedSubtypeMixed.endLifetimesSan` for a view read at `±Γ_b` (RC-18): along a strong
    ending (the reading and protection contexts unchanged, their live lifetimes kept by `Ξ`) by
    the polarized ending transport at the fixed protection context, as for the pins
    (`PinProt.endDead_live`); otherwise by the hypothesis `hview`. -/
private theorem shrPmSan (hD : D.WellFormed) {Δ : TyVarCtx} {Γ_b Γ_b' Γ Γ' : LftCtx}
    {Ξ : BC.LftCtx} {strong : Bool} (hctx : SharedEndCtx Γ Γ' Ξ)
    (hg : BC.EndCtx Γ.killGhosts Γ'.killGhosts Ξ)
    (hP : strong = true → Γ' = Γ ∧ Γ.toLftCtx.live ⊆ Ξ.live)
    (hb : strong = true → Γ_b' = Γ_b ∧ Γ_b.toLftCtx.live ⊆ Ξ.live)
    (hview : strong = false → ViewEnd D Δ Ξ Γ_b Γ_b')
    {a b a' b' : BC.Value} (h : SharedSubtypeGhostPol D Δ Γ (.pm Γ_b) a b)
    (hw : a.WellFormedL D Δ.toBC) (h₀ : (a.sanitize []).EndLifetimes D Ξ a')
    (h₁ : (b.sanitize []).EndLifetimes D Ξ b') (hl₀ : a.Closed := by lcv_close) :
    SharedSubtypeGhostPol D Δ Γ' (.pm Γ_b') a' b' := by
  cases strong with
  | false => exact hview rfl hctx hg h hw hl₀ h₀ h₁
  | true =>
      obtain ⟨hΓe, hlive⟩ := hP rfl
      obtain ⟨hbe, hliveb⟩ := hb rfl
      rw [hΓe, hbe]
      rw [hΓe] at hg
      have hl₁ : b.Closed := (h.closed_iff_pol hD).mp hl₀
      have hw₁ : b.WellFormedL D Δ.toBC := (h.wellFormedL_iff_pol hD hl₀).mp hw
      rw [BC.Value.sanitize_of_LC _ [] hl₀] at h₀
      rw [BC.Value.sanitize_of_LC _ [] hl₁] at h₁
      exact BC.MixedEndAux.sharedMixed_endTransportPol hD (Polarity.endLft_fix Γ_b)
        (Polarity.endQ_fix Γ_b) (Polarity.endProt_fix hD Δ.toBC Γ_b) (ε := .pm Γ_b)
        (ε' := .pm Γ_b) ⟨rfl, rfl⟩ h hw hw₁ hl₀ hl₁
        (SharedEndCtx.of_liveSubset hlive).endCtx
        (fun G₀ h₀ => by
          rw [Finset.inter_eq_left.mpr h₀]
          exact (SharedEndCtx.of_liveSubset fun x hx => hlive (BC.LftLive.of_killSet hx)).endCtx)
        ⟨hliveb, subset_refl _⟩ h₀ h₁

/-- Compatibility with a sanitized type. -/
private theorem compat_s0 (hD : D.WellFormed) {a b : BC.Value} (h : BC.Compat D a b)
    (ha : a.WellFormed D Δb) : BC.Compat D a (b.sanitize []) := by
  rw [BC.Value.sanitize_of_LC b [] ((h.closed_iff hD).mp ha.closed)]
  exact h

end SanitizedEnding

/-- An element of a sanitized list. -/
private theorem getElem_map_san {xs : List BC.Value} {i : Nat}
    (hi : i < (xs.map (BC.Value.sanitize [])).length) :
    (xs.map (BC.Value.sanitize []))[i] = (xs[i]'(by simpa using hi)).sanitize [] :=
  List.getElem_map ..

/-- An ending of an element of a list, read in an equal list. -/
private theorem end_getElem_eq {Ξ : BC.LftCtx} {L L' : List BC.Value} (hL : L = L') {k : Nat}
    (hk : k < L.length) {y : BC.Value} (h : BC.Value.EndLifetimes D Ξ (L'[k]'(hL ▸ hk)) y) :
    BC.Value.EndLifetimes D Ξ L[k] y := by
  subst hL
  exact h

/-- The ending of an element of a sanitized list. -/
private theorem endLifetimes_map_getElem {Ξ : BC.LftCtx} {xs : List BC.Value} {y : BC.Value}
    {i : Nat} (hi : i < (xs.map (BC.Value.sanitize [])).length)
    (h : BC.Value.EndLifetimes D Ξ (xs.map (BC.Value.sanitize []))[i] y) :
    BC.Value.EndLifetimes D Ξ ((xs[i]'(by simpa using hi)).sanitize []) y := by
  rwa [List.getElem_map] at h

/-- The normalized ending of a sanitized mutable loan. -/
private theorem mutLoan_sanEnd {Ξ : BC.LftCtx} {β : Option Lifetime} {τ τ' : BC.Value}
    (h : (τ.sanitize []).EndLifetimes D Ξ τ') :
    ((BC.Value.mutLoan β τ).sanitize []).EndLifetimes D Ξ
      (.mutLoan (BC.LftCtx.endLft Ξ β) τ') := by
  simp only [BC.Value.sanitize, BC.LftVar.sanitize_bind_free]
  exact BC.Value.EndLifetimes.mutLoan_normalized h

/-- The normalized ending of a sanitized mutable borrow. -/
private theorem mutBorrow_sanEnd {Ξ : BC.LftCtx} {β : Option Lifetime} {p p' c c' : BC.Value}
    (hp : (p.sanitize []).EndLifetimes D Ξ p') (hc : (c.sanitize []).EndLifetimes D Ξ c') :
    ((BC.Value.mutBorrow β p c).sanitize []).EndLifetimes D Ξ
      (.mutBorrow (BC.LftCtx.endLft Ξ β) p' c') := by
  simp only [BC.Value.sanitize, BC.LftVar.sanitize_bind_free]
  exact mutBorrow_end_normalized hp hc

/-- The ending of a sanitized literal type. -/
private theorem litSanEnd {Ξ : BC.LftCtx} (l : BC.Literal.Ty) :
    ((BC.Value.lit l).sanitize []).EndLifetimes D Ξ (.lit l) := by
  simp only [BC.Value.sanitize]
  exact .lit rfl rfl

/-- `SharedSubtypeVTP.endLifetimesCtxRec` towards the sanitized target: the
    observed BC type is ended through its sanitized form, so that the BC types
    the rules existentially choose (lifetimes of the views, promises and
    currents of reserved loans) need not be closed: every BC premise is
    transported between sanitized endpoints (`BC.SharedSubtype.endLifetimesSan`),
    the components of the value being closed by its validity. -/
private theorem SharedSubtypeVTP.endLifetimesSan {Δ : TyVarCtx}
    (hD : D.WellFormed)
    {Γw : LftCtx} {Αw : BC.LftSet} {allow : Bool}
    {Γ_b Γ_b' Γ Γ' : LftCtx} {Ξ : BC.LftCtx}
    (hctx : SharedEndCtx Γ Γ' Ξ) (hg : BC.EndCtx Γ.killGhosts Γ'.killGhosts Ξ)
    {strong : Bool}
    (hP : strong = true → Γ' = Γ ∧ Γ.toLftCtx.live ⊆ Ξ.live)
    (hb : strong = true → Γ_b' = Γ_b ∧ Γ_b.toLftCtx.live ⊆ Ξ.live)
    (hfn : strong = false → ∀ {Γ₀ Γ₀' : LftCtx} {f : String} {τs : List BC.Value}
      {τ τ' : BC.Value}, SharedEndCtx Γ₀ Γ₀' Ξ → BC.EndCtx Γ₀.killGhosts Γ₀'.killGhosts Ξ →
      (∀ τ_j ∈ τs, BC.Value.WellFormed D Δ.toBC τ_j) → BC.Value.WellFormed D Δ.toBC τ →
      PinProt D Δ Γ₀ Γ_b f τs τ true → BC.Value.EndLifetimes D Ξ τ τ' →
      PinProt D Δ Γ₀' Γ_b' f (τs.map (BC.Value.endDeadLifetimes Ξ)) τ' true)
    (hview : strong = false → ViewEnd D Δ Ξ Γ_b Γ_b')
    {v v' : Value} {τ τ' : BC.Value}
    (hty : SharedSubtypeVTP Γ_b D Δ Γ v τ)
    (hwfv : v.BCWellFormed D Δ) (hwv : strong = true → v.WellFormed D Δ Γw Αw allow)
    (hwfτ : BC.Value.WellFormed D Δ.toBC τ)
    (hendv : v.EndLifetimes D Ξ v')
    (hend : (τ.sanitize []).EndLifetimes D Ξ τ') {Γv : BC.LftCtx}
    (hvv : v.AllValidLifetimes Γv) :
    SharedSubtypeVTP Γ_b' D Δ Γ' v' τ' := by
  revert hwfτ hvv
  revert v' τ'
  induction hty generalizing Γ' Γw Αw allow with
  | lit hv hτ hs =>
      intro v' τ' hendv hend hwfτ hvv
      subst hv
      subst hτ
      simp only [BC.Value.sanitize] at hend
      cases hendv with
      | lit hsource hout =>
        injection hsource
        subst_vars
        cases hend with
        | lit hsource hout =>
          injection hsource
          subst_vars
          exact .lit rfl rfl
            (hs.endLifetimesRec hD hctx.endCtx hg (by simp) (.lit rfl rfl) (.lit rfl rfl))
        | _ => simp only [reduceCtorEq] at *
      | _ => simp only [reduceCtorEq] at *
  | symbolicElim hv hτ hs ih =>
      intro v' τ' hendv hend hwfτ hvv
      subst hv; subst hτ
      simp only [BC.Value.sanitize] at hend
      rw [hendv.symbolic_inv, hend.lit_inv]
      exact .symbolicElim rfl rfl
        (ih (Γw := Γw) (Αw := Αw) (allow := allow) hctx hg hP trivial (fun _ => trivial) (.lit rfl rfl) (litSanEnd _) (by simp) trivial)
  | symbolicSubtype hv hτ hs ih =>
      intro v' τ' hendv hend hwfτ hvv
      subst hv; subst hτ
      simp only [BC.Value.sanitize] at hend
      rw [hendv.symbolic_inv, bcSymbolicEnd_inv hend]
      exact .symbolicSubtype rfl rfl
        (ih (Γw := Γw) (Αw := Αw) (allow := allow) hctx hg hP trivial (fun _ => trivial) (.lit rfl rfl) (litSanEnd _) (by simp) trivial)
  | ifThenElseTrue hv hτ hs hi ih =>
      intro v' τ' hendv hend hwfτ hvv
      subst hv; subst hτ
      simp only [BC.Value.sanitize] at hend
      obtain ⟨w, pin, alt, ho, hw, hpin, ha⟩ := hendv.ifThenElse_inv
      obtain ⟨a, b, ht', hea, heb⟩ := bcConditionalEnd_inv hend
      rw [ho, ht']
      have hwt := BC.Value.WellFormed.ifThenElse_iff.mp hwfτ
      exact .ifThenElseTrue rfl rfl
        (ih hctx hg hP hwfv.1 (fun h => (hwv h).1) hw hea hwt.2.1 hvv.1)
        (shrEndLSG hD hctx.endCtx hg hi hwfv.2.2.2 hpin heb)
  | ifThenElseFalse hv hτ hi hs ih =>
      intro v' τ' hendv hend hwfτ hvv
      subst hv; subst hτ
      simp only [BC.Value.sanitize] at hend
      obtain ⟨w, pin, alt, ho, hw, hpin, ha⟩ := hendv.ifThenElse_inv
      obtain ⟨a, b, ht', hea, heb⟩ := bcConditionalEnd_inv hend
      rw [ho, ht']
      have hwt := BC.Value.WellFormed.ifThenElse_iff.mp hwfτ
      exact .ifThenElseFalse rfl rfl
        (shrEndLSG hD hctx.endCtx hg hi hwfv.2.2.2 hpin hea)
        (ih hctx hg hP hwfv.1 (fun h => (hwv h).1) hw heb hwt.2.2 hvv.1)
  | var hv hτ hcontains =>
      intro v' τ' hendv hend hwfτ hvv
      subst hv
      subst hτ
      simp only [BC.Value.sanitize] at hend
      cases hendv with
      | var hsource hout hinner =>
        injection hsource
        subst_vars
        cases hend with
        | var hsourceBC houtBC =>
          injection hsourceBC
          subst_vars
          exact .var rfl rfl hcontains
        | _ => simp only [reduceCtorEq] at *
      | _ => simp only [reduceCtorEq] at *
  | tuple hv hτ hlenType htypes ih =>
      intro v' τ' hendv hend hwfτ hvv
      subst hv
      subst hτ
      simp only [BC.Value.sanitize] at hend
      cases hendv with
      | tuple hsource hout hlenV hendsV =>
        injection hsource
        subst_vars
        cases hend with
        | tuple hsource hout hlenT hendsT =>
          injection hsource
          subst_vars
          simp only [List.length_map] at hlenT
          exact .tuple rfl rfl
            (hlenV.symm.trans (hlenType.trans hlenT))
            (fun i hi =>
              ih i (by grind) hctx hg hP
                (Values.BCWellFormed.get hwfv i (by grind)) (fun h => Values.WellFormed.get (hwv h) i (by grind))
                (hendsV i (by grind))
                (endLifetimes_map_getElem _ (hendsT i (by simp only [List.length_map]; grind)))
                (BC.Value.WellFormed.tuple_iff.mp hwfτ _ (List.getElem_mem _))
                (Values.AllValidLifetimes.get hvv i (by grind)))
        | _ => simp only [reduceCtorEq] at *
      | _ => simp only [reduceCtorEq] at *
  | mutBorrow hv hτ hα hpromise hcurrent ih =>
      intro v' τ' hendv hend hwfτ hvv
      subst hv
      subst hτ
      simp only [BC.Value.sanitize, BC.LftVar.sanitize_bind_free] at hend
      have hα' := hα
      cases hendv with
      | mutBorrow hsource hout hendp₀ _ hendc =>
        injection hsource
        subst_vars
        obtain ⟨τ'''_p, τ'_c, houtT, hendp', hendc'⟩ :=
          hend.mutBorrow_inv
        have hle := hctx.lftLeLeft hα'
        rw [houtT]
        exact .mutBorrow rfl rfl hle
          (shrEndSLG hD hctx.endCtx hg hpromise
            (BC.Value.WellFormed.mutBorrow_iff.mp hwfτ).2.1 hendp' hendp₀)
          (ih hctx hg hP hwfv.2.2 (fun h => (hwv h).2.2.2.1) hendc hendc'
            (BC.Value.WellFormed.mutBorrow_iff.mp hwfτ).2.2.1 hvv.2.2.2.2)
      | _ => simp only [reduceCtorEq] at *
  | deadMutBorrow hv hτ hα hpromise hcurrent =>
      intro v' τ' hendv hend hwfτ hvv
      subst hv
      subst hτ
      simp only [BC.Value.sanitize, BC.LftVar.sanitize_bind_free] at hend
      have hα' := hα
      obtain ⟨τ'''_p, τ'_c, rfl, hendp', hendc'⟩ :=
        hend.mutBorrow_inv
      obtain ⟨τ''_p_0, τ''_p, τ''_c_0, τ''_c, rfl, hendp₀, hendp, hendc₀, hendc⟩ :=
        hendv.deadMutBorrow_inv
      have hle := hctx.lftLeLeft hα'
      exact .deadMutBorrow rfl rfl hle
        (shrEndSLG hD hctx.endCtx hg hpromise
          (BC.Value.WellFormed.mutBorrow_iff.mp hwfτ).2.1 hendp' hendp₀)
        (hcurrent.endLifetimesLS hD hctx.endCtx hg hwfv.2.2.2 hendc₀ hendc')
  | cyclicMutBorrow hv hτ hα hpromise hcurrent =>
      intro v' τ' hendv hend hwfτ hvv
      subst hv
      subst hτ
      simp only [BC.Value.sanitize, BC.LftVar.sanitize_bind_free] at hend
      have hα' := hα
      obtain ⟨τ'''_p, τ'''_c, rfl, hendp', hendc'⟩ :=
        hend.mutBorrow_inv
      obtain ⟨τ''_p_0, τ''_p, τ''_c_0, τ''_c, v'_c, rfl, hendp₀, hendp, hendc₀, hendc,
        hendInner⟩ := hendv.cyclicMutBorrow_inv
      have hle := hctx.lftLeLeft hα'
      exact .cyclicMutBorrow rfl rfl hle
        (shrEndSLG hD hctx.endCtx hg hpromise
          (BC.Value.WellFormed.mutBorrow_iff.mp hwfτ).2.1 hendp' hendp₀)
        (hcurrent.endLifetimesLS hD hctx.endCtx hg hwfv.2.2.2.2 hendc₀ hendc')
  | shrBorrow hv hτ hα hshared =>
      intro v' τ' hendv hend hwfτ hvv
      subst hv
      subst hτ
      simp only [BC.Value.sanitize, BC.LftVar.sanitize_bind_free] at hend
      have hα' := hα
      obtain ⟨τ'₀, τ'_b, rfl, hend₀, hendb⟩ :=
        hendv.shrBorrow_inv
      obtain ⟨τ'', rfl, hend'⟩ := hend.shrBorrow_inv
      have hle := hctx.lftLeLeft hα'
      exact .shrBorrow rfl rfl hle
        (shrPmSan hD hctx hg hP hb hview hshared hwfv.1.toL (endSan_of_wf hwfv.1 hend₀) hend')
  | deadShrBorrow hv hτ hα hshared =>
      intro v' τ' hendv hend hwfτ hvv
      subst hv
      subst hτ
      simp only [BC.Value.sanitize, BC.LftVar.sanitize_bind_free] at hend
      have hα' := hα
      obtain ⟨τ'', rfl, hend'⟩ := hend.shrBorrow_inv
      obtain ⟨τ'₀, τ'_b, rfl, hend₀, hendb⟩ :=
        hendv.deadShrBorrow_inv
      have hle := hctx.lftLeLeft hα'
      exact .deadShrBorrow rfl rfl hle
        (shrPmSan hD hctx hg hP hb hview hshared hwfv.2.toL (endSan_of_wf hwfv.2 hend₀) hend')
  | fnPtr hv hτ' hs =>
      intro v' τ' hendv hend hwfτ hvv
      subst hv
      subst hτ'
      have hendS := hend
      simp only [BC.Value.sanitize] at hend
      cases hendv with
      | fnPtr hv ho hτs hτ hτf hτ₀ =>
          cases hv
          subst ho
          obtain rfl := list_eq_map_of_getElem hτs hτ
          obtain ⟨τe, τo, w, rfl, -⟩ := hend.fnPtr_inv
          -- the pin of the ended pointer at the ended view (spec § 6 PS-6, § 7 `reinst_end`):
          -- the reading context is unchanged and the ending only ends lifetimes dead in it and
          -- in the protection context (`PinProt.endDead_live`)
          rw [BC.Value.sanitize_of_LC _ [] hwfτ.closed] at hendS
          cases strong with
          | false =>
              exact .fnPtr rfl rfl (hfn rfl hctx hg hwfv.2 hwfτ hs hendS)
          | true =>
              obtain ⟨rfl, hlive⟩ := hP rfl
              obtain ⟨rfl, hliveb⟩ := hb rfl
              obtain ⟨f_d, hf, hlen, _, _, _, _, _, _, _, _, hwτs, _⟩ := hwv rfl
              exact .fnPtr rfl rfl
                (PinProt.endDead_live hD hlive hliveb hf hlen hwτs hwfτ hs hendS)
      | _ => simp only [reduceCtorEq] at *
  | resLoan hv ha hβl hp hcurrent hmem hshared ih =>
      intro v' τ' hendv hend hwfτ hvv
      subst hv
      have ha' := ha
      have hb' := hβl
      have hwres := hshared.pkill.wf_bwd hD hwfτ
      have hwview := BC.Value.WellFormed.resLoan_iff.mp hwres
      cases hendv with
      | resLoan hv ho hep hec hef hlen hes =>
          cases hv
          subst ho
          obtain ⟨view', hmem', heview⟩ := ended_view hef hlen hes hmem
          obtain ⟨p', hep'⟩ := BC.Value.existsEndLifetimes (D := D) Ξ (BC.Value.sanitize [] _)
            (BC.Value.ClosedIn.toLCv (BC.Value.closedIn_sanitize _ []))
          obtain ⟨c', hec'⟩ := BC.Value.existsEndLifetimes (D := D) Ξ (BC.Value.sanitize [] _)
            (BC.Value.ClosedIn.toLCv (BC.Value.closedIn_sanitize _ []))
          have hsrc := endSan_of_wf hwview.2.2.2.2.1 heview
          have hbc := shrPmSan hD hctx hg hP hb hview hshared hwres.toL
            (by
              simp only [BC.Value.sanitize, BC.LftVar.sanitize_bind_free]
              exact BC.Value.EndLifetimes.resLoan rfl rfl rfl rfl hep' hec' hsrc) hend
          exact .resLoan rfl (hctx.lftLeLeft ha') (hctx.lftLeRight hb')
            ((compat_s0 hD hp hwfv.2.2.2.2.1).endLifetimesRec hD hwfv.2.2.2.2.1.toL hep hep')
            (ih hctx hg hP hwfv.2.1 (fun h => (hwv h).2.2.2.1) hec hec' hwview.2.2.2.1 hvv.2.2.2.2.1)
            hmem' hbc
      | lit hv | var hv | tuple hv | mutLoan hv | mutBorrow hv | deadMutBorrow hv
      | ifThenElse hv
      | cyclicMutLoan hv | cyclicMutBorrow hv | virtualMutLoan hv
      | fakeMutLoan hv | shrLoan hv | shrBorrow hv | deadShrBorrow hv
      | resBorrow hv | activatedResLoan hv | activatedResBorrow hv | cyclicResLoan hv
      | cyclicResBorrow hv | box hv | adt hv | cons hv | botNone hv | botSome hv | fnPtr hv => cases hv
  | resBorrow hv ha hβl hmem hf hshared =>
      intro v' τ' hendv hend hwfτ hvv
      subst hv
      have ha' := ha
      have hb' := hβl
      cases hendv with
      | resBorrow hv ho hep hlen hes hef₀ _ =>
          cases hv
          subst ho
          obtain ⟨view', hmem', heview⟩ := ended_view hep hlen hes hmem
          obtain ⟨f', hef'⟩ := BC.Value.existsEndLifetimes (D := D) Ξ (BC.Value.sanitize [] _)
            (BC.Value.ClosedIn.toLCv (BC.Value.closedIn_sanitize _ []))
          have hwres := hshared.pkill.wf_bwd hD hwfτ
          have hwview := BC.Value.WellFormed.resBorrow_iff.mp hwres
          have hsrc := endSan_of_wf hwview.2.1 heview
          have hbc := shrPmSan hD hctx hg hP hb hview hshared hwres.toL
            (by
              simp only [BC.Value.sanitize, BC.LftVar.sanitize_bind_free]
              exact BC.Value.EndLifetimes.resBorrow rfl rfl rfl rfl hsrc hef') hend
          exact .resBorrow rfl (hctx.lftLeRight ha') (hctx.lftLeLeft hb') hmem'
            (shrPmSan hD hctx hg hP hb hview hf hwview.2.2.1.toL hef'
              (by
                rw [BC.Value.sanitize_of_LC _ [] ((hf.closed_iff_pol hD).mp hwview.2.2.1.closed)]
                exact hef₀)
              hwview.2.2.1.closed) hbc
      | lit hv | var hv | tuple hv | mutLoan hv | mutBorrow hv | deadMutBorrow hv
      | ifThenElse hv
      | cyclicMutLoan hv | cyclicMutBorrow hv | virtualMutLoan hv
      | fakeMutLoan hv | shrLoan hv | shrBorrow hv | deadShrBorrow hv
      | resLoan hv | activatedResLoan hv | activatedResBorrow hv | cyclicResLoan hv
      | cyclicResBorrow hv | box hv | adt hv | cons hv | botNone hv | botSome hv | fnPtr hv => cases hv
  | cyclicResLoan hv hβl hmem hshared =>
      intro v' τ' hendv hend hwfτ hvv
      subst hv
      have hb' := hβl
      cases hendv with
      | cyclicResLoan hv ho hef hlen hes hec =>
          cases hv
          subst ho
          obtain ⟨view', hmem', heview⟩ := ended_view hef hlen hes hmem
          have hwres := hshared.pkill.wf_bwd hD hwfτ
          have hsrc := endSan_of_wf (BC.Value.WellFormed.mutLoan_iff.mp hwres).1 heview
          have hbc := shrPmSan hD hctx hg hP hb hview hshared hwres.toL
            (by
              simp only [BC.Value.sanitize, BC.LftVar.sanitize_bind_free]
              exact BC.Value.EndLifetimes.mutLoan_normalized hsrc) hend
          exact .cyclicResLoan rfl (hctx.lftLeRight hb') hmem' hbc
      | lit hv | var hv | tuple hv | mutLoan hv | mutBorrow hv | deadMutBorrow hv
      | ifThenElse hv
      | cyclicMutLoan hv | cyclicMutBorrow hv | virtualMutLoan hv
      | fakeMutLoan hv | shrLoan hv | shrBorrow hv | deadShrBorrow hv
      | resLoan hv | resBorrow hv | activatedResLoan hv | activatedResBorrow hv
      | cyclicResBorrow hv | box hv | adt hv | cons hv | botNone hv | botSome hv | fnPtr hv => cases hv
  | cyclicResBorrow hv hτ hβl hmem hf hcurrent =>
      rename_i Γ₀ v₀ τ₀ f fview p cview view ts ℓ Α_c β₀ β βview
      intro v' τ' hendv hend hwfτ hvv
      subst hv; subst hτ
      simp only [BC.Value.sanitize, BC.LftVar.sanitize_bind_free] at hend
      have hb' := hβl
      obtain ⟨f', c', ho, hef', hec'⟩ := hend.mutBorrow_inv
      rw [ho]
      cases hendv with
      | cyclicResBorrow hv hov hep hlen hes hef₀ _ =>
          cases hv
          subst hov
          obtain ⟨view', hmem', heview⟩ := ended_view hep hlen hes hmem
          have hwview : BC.Value.WellFormed D Δ.toBC view := by
            rcases List.mem_cons.mp hmem with rfl | hm
            · exact hwfv.2.2.1
            · exact hwfv.2.2.2 _ hm
          have hwf := (BC.Value.WellFormed.mutBorrow_iff.mp hwfτ).2.1
          exact .cyclicResBorrow rfl rfl (hctx.lftLeLeft hb') hmem'
            (shrPmSan hD hctx hg hP hb hview hf hwf.toL hef'
              (by
                rw [BC.Value.sanitize_of_LC _ [] ((hf.closed_iff_pol hD).mp hwf.closed)]
                exact hef₀)
              hwf.closed)
            (shrPmSan hD hctx hg hP hb hview hcurrent hwview.toL (endSan_of_wf hwview heview) hec')
      | lit hv | var hv | tuple hv | mutLoan hv | mutBorrow hv | deadMutBorrow hv
      | ifThenElse hv
      | cyclicMutLoan hv | cyclicMutBorrow hv | virtualMutLoan hv
      | fakeMutLoan hv | shrLoan hv | shrBorrow hv | deadShrBorrow hv
      | resLoan hv | resBorrow hv | activatedResLoan hv | activatedResBorrow hv
      | cyclicResLoan hv | box hv | adt hv | cons hv | botNone hv | botSome hv | fnPtr hv => cases hv
  | activatedResLoan hv hτ hd hp hc hi ih =>
      rename_i Γ₀ v₀ l τ₀ p pview c cview f fview α αview β βview
      intro v' τ' hendv hend hwfτ hvv
      subst hv; subst hτ
      simp only [BC.Value.sanitize, BC.LftVar.sanitize_bind_free] at hend
      cases hend with
      | resLoan hsource hout hα hβ hep' hec' hef' =>
          injection hsource
          subst_free
          cases hendv with
          | activatedResLoan hv ho hep hec hef hel =>
              cases hv
              subst ho
              have hsourceWF := hwfv.1
              simp only [Value.toBC, BC.Value.WellFormed.resLoan_iff] at hsourceWF
              have htargetWF := hwfτ
              rw [BC.Value.WellFormed.resLoan_iff] at htargetWF
              have hi' := ih hctx hg hP hwfv.2 (fun h => (hwv h).2.2.1) hel (mutLoan_sanEnd hef')
                (BC.Value.WellFormed.mutLoan_iff.mpr ⟨htargetWF.2.2.2.2.1, htargetWF.2.2.2.2.2.2⟩) hvv.2.2.1
              have hd' : BC.LftDead Γ' _ := hctx.endCtx.lftDead hd
              exact .activatedResLoan rfl rfl hd'
                ((compat_s0 hD hp hsourceWF.2.2.1).endLifetimesRec hD hsourceWF.2.2.1.toL hep hep')
                (shrEndLSG hD hctx.endCtx hg hc hsourceWF.2.2.2.1 hec hec') hi'
          | lit hv | var hv | tuple hv | mutLoan hv | mutBorrow hv | deadMutBorrow hv
          | ifThenElse hv
          | cyclicMutLoan hv | cyclicMutBorrow hv | virtualMutLoan hv
          | fakeMutLoan hv | shrLoan hv | shrBorrow hv | deadShrBorrow hv
          | resLoan hv | resBorrow hv | activatedResBorrow hv | cyclicResLoan hv
          | cyclicResBorrow hv | box hv | adt hv | cons hv | botNone hv | botSome hv | fnPtr hv => cases hv
      | lit hv | var hv | tuple hv | mutBorrowDead hv | mutBorrowLive hv
      | symbolic hv | ifThenElse hv
      | shrBorrowDead hv | shrBorrowLive hv | mutLoanDead hv | mutLoanLive hv
      | shrLoanDead hv | shrLoanLive hv | resBorrow hv | box hv | adt hv | cons hv | bot hv | fnPtr hv => cases hv
  | activatedResBorrow hv hτ hi ih =>
      rename_i Γ₀ v₀ b τ₀ p pview f fview α αview β βview
      intro v' τ' hendv hend hwfτ hvv
      subst hv; subst hτ
      simp only [BC.Value.sanitize, BC.LftVar.sanitize_bind_free] at hend
      cases hend with
      | resBorrow hsource hout hα hβ hep' hef' =>
          injection hsource
          subst_free
          cases hendv with
          | activatedResBorrow hv ho hep hef heb =>
              cases hv
              subst ho
              have hwft := hwfτ
              rw [BC.Value.WellFormed.resBorrow_iff] at hwft
              have hi' := ih hctx hg hP hwfv.2 (fun h => (hwv h).2.1) heb (mutBorrow_sanEnd hef' hep')
                (BC.Value.WellFormed.mutBorrow_iff.mpr ⟨hwft.1.symm, hwft.2.2.1, hwft.2.1, hwft.2.2.2.2⟩)
                hvv.2.2.1
              exact .activatedResBorrow rfl rfl hi'
          | lit hv | var hv | tuple hv | mutLoan hv | mutBorrow hv | deadMutBorrow hv
          | ifThenElse hv
          | cyclicMutLoan hv | cyclicMutBorrow hv | virtualMutLoan hv
          | fakeMutLoan hv | shrLoan hv | shrBorrow hv | deadShrBorrow hv
          | resLoan hv | resBorrow hv | activatedResLoan hv | cyclicResLoan hv
          | cyclicResBorrow hv | box hv | adt hv | cons hv | botNone hv | botSome hv | fnPtr hv => cases hv
      | lit hv | var hv | tuple hv | mutBorrowDead hv | mutBorrowLive hv
      | symbolic hv | ifThenElse hv
      | shrBorrowDead hv | shrBorrowLive hv | mutLoanDead hv | mutLoanLive hv
      | shrLoanDead hv | shrLoanLive hv | resLoan hv | box hv | adt hv | cons hv | bot hv | fnPtr hv => cases hv
  | activatedResLoanSkip hv hi ih =>
      intro v' τ' hendv hend hwfτ hvv
      subst hv
      cases hendv with
      | activatedResLoan hv ho hep hec hef hel =>
          cases hv
          subst ho
          exact .activatedResLoanSkip rfl (ih hctx hg hP hwfv.2 (fun h => (hwv h).2.2.1) hel hend hwfτ hvv.2.2.1)
      | lit hv | var hv | tuple hv | mutLoan hv | mutBorrow hv | deadMutBorrow hv
      | ifThenElse hv
      | cyclicMutLoan hv | cyclicMutBorrow hv | virtualMutLoan hv
      | fakeMutLoan hv | shrLoan hv | shrBorrow hv | deadShrBorrow hv
      | resLoan hv | resBorrow hv | activatedResBorrow hv | cyclicResLoan hv
      | cyclicResBorrow hv | box hv | adt hv | cons hv | botNone hv | botSome hv | fnPtr hv => cases hv
  | activatedResBorrowSkip hv hi ih =>
      intro v' τ' hendv hend hwfτ hvv
      subst hv
      cases hendv with
      | activatedResBorrow hv ho hep hef heb =>
          cases hv
          subst ho
          exact .activatedResBorrowSkip rfl (ih hctx hg hP hwfv.2 (fun h => (hwv h).2.1) heb hend hwfτ hvv.2.2.1)
      | lit hv | var hv | tuple hv | mutLoan hv | mutBorrow hv | deadMutBorrow hv
      | ifThenElse hv
      | cyclicMutLoan hv | cyclicMutBorrow hv | virtualMutLoan hv
      | fakeMutLoan hv | shrLoan hv | shrBorrow hv | deadShrBorrow hv
      | resLoan hv | resBorrow hv | activatedResLoan hv | cyclicResLoan hv
      | cyclicResBorrow hv | box hv | adt hv | cons hv | botNone hv | botSome hv | fnPtr hv => cases hv
  | @mutLoan Γ₀ v₀ τ₀ vis ℓ α₀ α β τ_f τ_view τ_seq
      hv hα hmem hshared =>
      intro v' τ' hendv hend hwfτ hvv
      subst hv
      have hα' := hα
      obtain ⟨τ'_f, τ'_seq, rfl, hendf, hlen, hendseq⟩ :=
        hendv.mutLoan_inv
      obtain ⟨τ'_view, hmem', hendview⟩ :=
        List.exists_of_mem_left_indexed
          (xs := τ_f :: τ_seq) (ys := τ'_f :: τ'_seq)
          (by simp [hlen])
          (fun i hi => by
            cases i with
            | zero => exact hendf
            | succ i =>
                simpa only [List.getElem_cons_succ] using
                  hendseq i (by simpa using hi))
          hmem
      have hwfview : BC.Value.WellFormed D Δ.toBC τ_view := by
        rcases List.mem_cons.mp hmem with rfl | hmem'
        · exact hwfv.1
        · exact hwfv.2 _ hmem'
      have hsource :
          ((BC.Value.mutLoan β τ_view).sanitize []).EndLifetimes D Ξ
            (.mutLoan (BC.LftCtx.endLft Ξ β) τ'_view) := by
        simp only [BC.Value.sanitize, BC.LftVar.sanitize_bind_free]
        exact BC.Value.EndLifetimes.mutLoan_normalized
          (endSan_of_wf hwfview hendview)
      exact .mutLoan rfl
        (hctx.lftLeRight hα') hmem'
        (shrPmSan hD hctx hg hP hb hview hshared
          (BC.Value.WellFormedL.mutLoan_iff.mpr hwfview.toL) hsource hend)
  | @cyclicMutLoan Γ₀ v₀ τ₀ vis ℓ Α_c α β τ_f τ_view τ_seq
      hv hmem hshared =>
      intro v' τ' hendv hend hwfτ hvv
      subst hv
      obtain ⟨τ'_f, τ'_seq, rfl, hendf, hlen, hendseq⟩ :=
        hendv.cyclicMutLoan_inv
      obtain ⟨τ'_view, hmem', hendview⟩ :=
        List.exists_of_mem_left_indexed
          (xs := τ_f :: τ_seq) (ys := τ'_f :: τ'_seq)
          (by simp [hlen])
          (fun i hi => by
            cases i with
            | zero => exact hendf
            | succ i =>
                simpa only [List.getElem_cons_succ] using
                  hendseq i (by simpa using hi))
          hmem
      have hwfview : BC.Value.WellFormed D Δ.toBC τ_view := by
        rcases List.mem_cons.mp hmem with rfl | hmem'
        · exact hwfv.1
        · exact hwfv.2 _ hmem'
      have hsource :
          ((BC.Value.mutLoan β τ_view).sanitize []).EndLifetimes D Ξ
            (.mutLoan (BC.LftCtx.endLft Ξ β) τ'_view) := by
        simp only [BC.Value.sanitize, BC.LftVar.sanitize_bind_free]
        exact BC.Value.EndLifetimes.mutLoan_normalized
          (endSan_of_wf hwfview hendview)
      exact .cyclicMutLoan rfl hmem'
        (shrPmSan hD hctx hg hP hb hview hshared
          (BC.Value.WellFormedL.mutLoan_iff.mpr hwfview.toL) hsource hend)
  | @virtualMutLoan Γ₀ v₀ τ₀ α₀ α β v_inner
      τ_f τ_view τ_seq hv hα hmem hshared =>
      intro v' τ' hendv hend hwfτ hvv
      subst hv
      have hα' := hα
      obtain ⟨v'_inner, τ'_f, τ'_seq, rfl,
        hendInner, hendf, hlen, hendseq⟩ :=
        hendv.virtualMutLoan_inv
      obtain ⟨τ'_view, hmem', hendview⟩ :=
        List.exists_of_mem_left_indexed
          (xs := τ_f :: τ_seq) (ys := τ'_f :: τ'_seq)
          (by simp [hlen])
          (fun i hi => by
            cases i with
            | zero => exact hendf
            | succ i =>
                simpa only [List.getElem_cons_succ] using
                  hendseq i (by simpa using hi))
          hmem
      have hwfview : BC.Value.WellFormed D Δ.toBC τ_view := by
        rcases List.mem_cons.mp hmem with rfl | hmem'
        · exact hwfv.2.1
        · exact hwfv.2.2 _ hmem'
      have hsource :
          ((BC.Value.mutLoan β τ_view).sanitize []).EndLifetimes D Ξ
            (.mutLoan (BC.LftCtx.endLft Ξ β) τ'_view) := by
        simp only [BC.Value.sanitize, BC.LftVar.sanitize_bind_free]
        exact BC.Value.EndLifetimes.mutLoan_normalized
          (endSan_of_wf hwfview hendview)
      exact .virtualMutLoan rfl
        (hctx.lftLeRight hα') hmem'
        (shrPmSan hD hctx hg hP hb hview hshared
          (BC.Value.WellFormedL.mutLoan_iff.mpr hwfview.toL) hsource hend)
  | fakeMutLoan hv hτ hα hinner ih =>
      intro v' τ' hendv hend hwfτ hvv
      subst hv
      subst hτ
      simp only [BC.Value.sanitize, BC.LftVar.sanitize_bind_free] at hend
      have hα' := hα
      obtain ⟨v'_inner, rfl, hendInner⟩ := hendv.fakeMutLoan_inv
      obtain ⟨τ'', rfl, hend'⟩ := hend.mutLoan_inv
      exact .fakeMutLoan rfl rfl
        (hctx.lftLeRight hα')
        (ih hctx hg hP hwfv hwv hendInner hend'
          (BC.Value.WellFormed.mutLoan_iff.mp hwfτ).1 hvv.2)
  | virtualMutLoanSkip hv hinner ih =>
      intro v' τ' hendv hend hwfτ hvv
      subst hv
      obtain ⟨v'_inner, τ'_f, τ'_seq, rfl,
        hendInner, hendf, hlen, hendseq⟩ :=
        hendv.virtualMutLoan_inv
      exact .virtualMutLoanSkip rfl (ih hctx hg hP hwfv.1 (fun h => (hwv h).1) hendInner hend hwfτ hvv.2.2.1)
  | fakeMutLoanSkip hv hinner ih =>
      intro v' τ' hendv hend hwfτ hvv
      subst hv
      obtain ⟨v'_inner, rfl, hendInner⟩ := hendv.fakeMutLoan_inv
      exact .fakeMutLoanSkip rfl (ih hctx hg hP hwfv hwv hendInner hend hwfτ hvv.2)
  | shrLoan hv hτ hinner ih =>
      intro v' τ' hendv hend hwfτ hvv
      subst hv
      subst hτ
      simp only [BC.Value.sanitize, BC.LftVar.sanitize_bind_free] at hend
      obtain ⟨v'_inner, rfl, hendInner⟩ := hendv.shrLoan_inv
      obtain ⟨τ'', rfl, hend'⟩ := hend.shrLoan_inv
      exact .shrLoan rfl rfl
        (ih hctx hg hP hwfv (fun h => (hwv h).2) hendInner hend'
          (BC.Value.WellFormed.shrLoan_iff.mp hwfτ).1 hvv.2)
  | box hv hτ hinner ih =>
      intro v' τ' hendv hend hwfτ hvv
      subst hv
      subst hτ
      simp only [BC.Value.sanitize] at hend
      obtain ⟨v'_inner, rfl, hendInner⟩ := hendv.box_inv
      cases hend with
      | box hsource hout hend' =>
        injection hsource
        subst_vars
        exact .box rfl rfl (ih hctx hg hP hwfv hwv hendInner hend'
          (BC.Value.WellFormed.box_iff.mp hwfτ) hvv)
      | _ => simp only [reduceCtorEq] at *
  | @botBot Γ₀ v₀ τ₀ v_inner τ_stored τ_b hv hτ hcompat =>
      intro v' τ' hendv hend hwfτ hvv
      subst hv
      subst hτ
      simp only [BC.Value.sanitize] at hend
      cases hend with
      | bot hsource hout hcb =>
        injection hsource with hsource
        subst hsource
        subst hout
        rw [BC.Value.sanitize_of_LC _ [] (BC.Value.WellFormed.bot_iff.mp hwfτ).closed] at hcb
        /- The stored annotation is well formed, and both `End-Bottom` and the
           rule's own `Compat` premise transport that along. -/
        cases v_inner with
        | none =>
            obtain ⟨τ'_s, rfl, hcs⟩ := hendv.botNone_inv
            exact .botBot rfl rfl (hcs.symm.trans (hcompat.trans hcb))
        | some v_inner =>
            obtain ⟨v'_inner, τ'_s, rfl, hendInner, hcs⟩ := hendv.botSome_inv
            exact .botBot rfl rfl (hcs.symm.trans (hcompat.trans hcb))
      | _ => simp only [reduceCtorEq] at *
  | botEnter hv hinner ih =>
      intro v' τ' hendv hend hwfτ hvv
      subst hv
      obtain ⟨v'_inner, _, rfl, hendInner, _⟩ := hendv.botSome_inv
      exact .botEnter rfl (ih hctx hg hP hwfv.2 (fun h => (hwv h).2.2.1) hendInner hend hwfτ hvv)
  | bot hτ hcompat =>
      intro v' τ' hendv hend hwfτ hvv
      subst hτ
      simp only [BC.Value.sanitize] at hend
      cases hend with
      | bot hsource hout hcb =>
        injection hsource with hsource
        subst hsource
        subst hout
        rw [BC.Value.sanitize_of_LC _ [] (BC.Value.WellFormed.bot_iff.mp hwfτ).closed] at hcb
        /- `End-Bottom` relates the stored annotations by `Compat` rather than
           by `EndLifetimes`, so we end the value and then compose with `hcb`. -/
        have hc := hcompat.endValue hD hwfv hendv
        exact .bot rfl (BC.Compat.trans hc hcb)
      | _ => simp only [reduceCtorEq] at *
  | shrLoanLeft hv hinner ih =>
      intro v' τ' hendv hend hwfτ hvv
      subst hv
      obtain ⟨v'_inner, rfl, hendInner⟩ := hendv.shrLoan_inv
      exact .shrLoanLeft rfl (ih hctx hg hP hwfv (fun h => (hwv h).2) hendInner hend hwfτ hvv.2)
  | @mutLoanRight Γ₀ v₀ τ₀ α τ_inner hτ hinner ih =>
      intro v' τ' hendv hend hwfτ hvv
      subst hτ
      simp only [BC.Value.sanitize, BC.LftVar.sanitize_bind_free] at hend
      obtain ⟨τ'', rfl, hend'⟩ := hend.mutLoan_inv
      have hk : SharedEndCtx (Γ₀.kill α).toLftCtx (Γ'.kill (Ξ.endLft α)).toLftCtx Ξ := by
        simpa only [LftCtx.toLftCtx_kill] using hctx.kill α
      have hi := ih hk (LftCtx.endCtx_kill hg α) (fun h => kill_liveSubset (hP h) α) hwfv hwv hendv hend'
        (BC.Value.WellFormed.mutLoan_iff.mp hwfτ).1 hvv
      exact .mutLoanRight rfl hi
  | shrLoanRight hτ hinner ih =>
      intro v' τ' hendv hend hwfτ hvv
      subst hτ
      simp only [BC.Value.sanitize, BC.LftVar.sanitize_bind_free] at hend
      obtain ⟨τ'', rfl, hend'⟩ := hend.shrLoan_inv
      exact .shrLoanRight rfl
        (ih hctx hg hP hwfv hwv hendv hend'
          (BC.Value.WellFormed.shrLoan_iff.mp hwfτ).1 hvv)
  | resLoanDeadRight hτ hd hpc hcf hi ih =>
      intro v' τ' hendv hend hwfτ hvv
      subst hτ
      simp only [BC.Value.sanitize, BC.LftVar.sanitize_bind_free] at hend
      rw [BC.Value.WellFormed.resLoan_iff] at hwfτ
      cases hend with
      | resLoan hsource hout hα hβ hep hec hef =>
          injection hsource
          subst_free
          have hi' := ih hctx hg hP hwfv hwv hendv (mutLoan_sanEnd hef)
            (BC.Value.WellFormed.mutLoan_iff.mpr ⟨hwfτ.2.2.2.2.1, hwfτ.2.2.2.2.2.2⟩) hvv
          have hd' := hctx.endCtx.lftDead hd
          exact .resLoanDeadRight rfl hd'
            (BC.Compat.endLifetimesRec hD (BC.Compat.sanitize hD hpc)
              (BC.Value.WellFormedL.sanitize hD _ hwfτ.2.2.1.toL) hep hec
              (BC.Value.closedIn_sanitize _ []))
            (BC.Compat.endLifetimesRec hD (BC.Compat.sanitize hD hcf)
              (BC.Value.WellFormedL.sanitize hD _ hwfτ.2.2.2.1.toL) hec hef
              (BC.Value.closedIn_sanitize _ [])) hi'
      | lit hs | var hs | tuple hs | adt hs | cons hs
      | symbolic hs | ifThenElse hs
      | mutBorrowDead hs | mutBorrowLive hs | shrBorrowDead hs | shrBorrowLive hs
      | mutLoanDead hs | mutLoanLive hs | shrLoanDead hs | shrLoanLive hs
      | resBorrow hs | box hs | bot hs | fnPtr hs => cases hs
  | resBorrowRight hτ hi ih =>
      intro v' τ' hendv hend hwfτ hvv
      subst hτ
      simp only [BC.Value.sanitize, BC.LftVar.sanitize_bind_free] at hend
      rw [BC.Value.WellFormed.resBorrow_iff] at hwfτ
      cases hend with
      | resBorrow hsource hout hα hβ hep hef =>
          injection hsource
          subst_free
          have hi' := ih hctx hg hP hwfv hwv hendv (mutBorrow_sanEnd hef hep)
            (BC.Value.WellFormed.mutBorrow_iff.mpr ⟨hwfτ.1.symm, hwfτ.2.2.1, hwfτ.2.1, hwfτ.2.2.2.2⟩) hvv
          exact .resBorrowRight rfl hi'
      | lit hs | var hs | tuple hs | adt hs | cons hs
      | symbolic hs | ifThenElse hs
      | mutBorrowDead hs | mutBorrowLive hs | shrBorrowDead hs | shrBorrowLive hs
      | mutLoanDead hs | mutLoanLive hs | shrLoanDead hs | shrLoanLive hs
      | resLoan hs | box hs | bot hs | fnPtr hs => cases hs
  | adt hv hτ hd hlenα hlenτV hcompat hm hfieldTypes hlen hfields ih =>
      rename_i Γ₀ v₀ τ₀ T T_d n cons αs? τs αs' τs' τf vs
      intro v' τ' hendv hend hwfτ hvv
      subst hv
      subst hτ
      have hwfS : (BC.Value.adt T (αs'.map BC.LftVar.ofOpt)
          (τs'.map (BC.Value.sanitize []))).WellFormedL D Δ.toBC := by
        have h := BC.Value.WellFormedL.sanitize hD _ hwfτ.toL
        simpa only [BC.Value.sanitize, BC.LftVar.map_sanitize_ofOpt] using h
      simp only [BC.Value.sanitize, BC.LftVar.map_sanitize_ofOpt] at hend
      obtain ⟨αs'', ρs, vs', rfl, hlenτ, hlenυ, hcompτ, hendsυ⟩ :=
        hendv.adt_inv hD hwfv.2.1
      cases hend with
      | adt hsourceBC houtBC hlenαBC hαsBC hlenBC hendsBC =>
          injection hsourceBC with hT hαs hτs
          rw [BC.LftVar.map_ofOpt_inj] at hαs
          subst hαs
          subst_vars
          obtain rfl := BC.endLftArgs_of_pointwise hlenαBC hαsBC
          /- Ending lifetimes on the *target* field types requires a `SubstWfOk`,
             hence the well-formedness of the sanitized BC target, supplied by
             the theorem's `hwfτ` hypothesis. -/
          have hwfTgt' :=
            ((BC.Value.EndLifetimes.adt rfl rfl hlenαBC hαsBC hlenBC hendsBC).wellFormedL_compat
              hD (by
                refine ⟨fun α hα => ?_, BC.Values.LC_iff.mpr fun w hw => ?_⟩
                · obtain ⟨a, -, rfl⟩ := List.mem_map.mp hα
                  exact BC.LftVar.LC_ofOpt [] a
                · obtain ⟨w₀, -, rfl⟩ := List.mem_map.mp hw
                  exact BC.Value.closedIn_sanitize w₀ []) (Δ := Δ.toBC)).1.mp hwfS
          obtain ⟨⟨T_d₀, hd₀, _, hlenTT⟩, hwfτsT⟩ := BC.Value.WellFormedL.adt_iff.mp hwfS
          obtain rfl := hd.unique hd₀
          obtain ⟨⟨T_d₁, hd₁, _, hlenTT'⟩, hwfτs'T⟩ := BC.Value.WellFormedL.adt_iff.mp hwfTgt'
          obtain rfl := hd.unique hd₁
          have hwfτs := (BC.Value.WellFormed.adt_iff.mp hwfτ).2.1
          have hlenBC' := hlenBC
          simp only [List.length_map] at hlenBC'
          have hsf := BC.TypeDecl.sanitize_fieldTypes hD hd n αs' τs'
          obtain ⟨hlenf, hendf⟩ :=
            BC.TypeDecl.fieldTypes_endLifetimes (Δ := Δ.toBC) (n := n)
              (αs := αs')
              (hD.wellFormedCtors hd)
              ⟨hD, hlenTT, hlenTT', hwfτsT, hwfτs'T,
                by
                  refine List.ext_getElem (by simpa using hlenBC) ?_
                  intro j hj hj'
                  simp only [List.length_map] at hj hj'
                  have h := (hendsBC j (by simpa using hj)).shape.symm
                  rw [getElem_map_san] at h
                  simpa only [List.getElem_map] using h,
                fun w hw => by
                  obtain ⟨w₀, -, rfl⟩ := List.mem_map.mp hw
                  exact BC.Value.closedIn_sanitize w₀ [],
                fun w hw => by
                  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hw
                  have hj' : j < (τs'.map (BC.Value.sanitize [])).length := by omega
                  refine BC.Value.EndLifetimes.closed hD (hendsBC j hj') ?_
                  rw [getElem_map_san]
                  exact BC.Value.closedIn_sanitize _ []⟩
              hlenBC hendsBC rfl
          refine .adt rfl rfl hd (by simpa [BC.endLftArgs] using hlenα)
            (hlenτ.symm.trans (hlenτV.trans hlenBC'))
            (fun j hj => ?_) hm rfl ?_ ?_
          · have hc := ((hendsBC j (by simp only [List.length_map]; omega)).wellFormedL_compat
              hD (by rw [getElem_map_san]; exact BC.Value.closedIn_sanitize _ []) |>.2
                (hwfτsT _ (List.getElem_mem _)))
            rw [getElem_map_san] at hc
            exact (hcompτ j (by omega)).symm.trans ((hcompat j (by omega)).trans
              ((BC.Value.compat_sanitize (hwfτs _ (List.getElem_mem _)).closed []).trans hc))
          · simp only [BC.TypeDecl.fieldTypes, List.length_map] at hlen ⊢
            omega
          · intro k hk hk'
            have hk₀ : k < (T_d.fieldTypes n αs' τs').length := by
              simp only [BC.TypeDecl.fieldTypes, List.length_map] at hlen hk' ⊢
              omega
            have hk₁ : k < (List.map (BC.Value.sanitize []) (T_d.fieldTypes n αs' τs')).length := by
              simpa only [List.length_map] using hk₀
            have he := end_getElem_eq hsf hk₁ (hendf k (by rw [← hsf]; exact hk₁))
            rw [getElem_map_san] at he
            exact ih k (by omega) hk₀ hctx hg hP
              (Values.BCWellFormed.get hwfv.2.2 k (by omega)) (fun h => Values.WellFormed.get (hwv h).2.1 k (by omega))
              (hendsυ k (by omega)) he
              (BC.TypeDecl.fieldTypes_wellFormed hD hd hwfτ k hk₀)
              (Values.AllValidLifetimes.get hvv.adt_vs k (by omega))
      | _ => simp only [reduceCtorEq] at *
  | cons hv hτ hlenτV hcompat hlen hfields ih =>
      intro v' τ' hendv hend hwfτ hvv
      subst hv
      subst hτ
      simp only [BC.Value.sanitize] at hend
      obtain ⟨αs', ρs, vs', rfl, hlenτ, hlenυ, hcompτ, hendsυ⟩ :=
        hendv.adt_inv hD hwfv.2.1
      have hwfc := BC.Value.WellFormed.cons_iff.mp hwfτ
      cases hend with
      | cons hsourceBC houtBC hlenBC hcompBC hlenμ hendsμ =>
          injection hsourceBC
          subst_vars
          have hlenBC' := hlenBC
          simp only [List.length_map] at hlenBC'
          have hlenμ' := hlenμ
          simp only [List.length_map] at hlenμ'
          exact .cons rfl rfl
            (hlenτ.symm.trans (hlenτV.trans hlenBC'))
            (fun j hj => (hcompτ j (by omega)).symm.trans
              ((hcompat j (by omega)).trans
                ((BC.Value.compat_sanitize (hwfc.1 _ (List.getElem_mem _)).closed []).trans
                  (by
                    have h := hcompBC j (by simp only [List.length_map]; omega)
                    rw [getElem_map_san] at h
                    exact h))))
            (hlenυ.symm.trans (hlen.trans hlenμ'))
            (fun k hk =>
              ih k (by grind) hctx hg hP
                (Values.BCWellFormed.get hwfv.2.2 k (by grind)) (fun h => Values.WellFormed.get (hwv h).2.1 k (by grind))
                (hendsυ k (by grind))
                (endLifetimes_map_getElem _ (hendsμ k (by simp only [List.length_map]; grind)))
                (hwfc.2.2 _ (List.getElem_mem _))
                (Values.AllValidLifetimes.get hvv.adt_vs k (by grind)))
      | _ => simp only [reduceCtorEq] at *

/-- **LLBCα shared typing survives ending lifetimes already dead in its contexts**: an ending
    context `Ξ` keeping the live lifetimes of the reading context `Γ` and of the protection
    context `Γ_b` normalizes the runtime metadata and the observed BC type without changing the
    contexts (the use of `Reorg-FreshLifetime`, `Sim/Reorg/Fresh.lean`). The value is well
    formed (for the arity of its function pointers). -/
theorem SharedSubtypeVTP.endLifetimesCtxRec {Δ : TyVarCtx}
    (hD : D.WellFormed)
    {Γ_b Γ : LftCtx} {Ξ : BC.LftCtx}
    (hlive : Γ.toLftCtx.live ⊆ Ξ.live) (hg : BC.EndCtx Γ.killGhosts Γ.killGhosts Ξ)
    (hliveb : Γ_b.toLftCtx.live ⊆ Ξ.live)
    {v v' : Value} {τ τ' : BC.Value}
    (hty : SharedSubtypeVTP Γ_b D Δ Γ v τ)
    (hwfv : v.BCWellFormed D Δ) {Γw : LftCtx} {Αw : BC.LftSet} {allow : Bool}
    (hwv : v.WellFormed D Δ Γw Αw allow)
    (hwfτ : BC.Value.WellFormed D Δ.toBC τ)
    (hendv : v.EndLifetimes D Ξ v')
    (hend : τ.EndLifetimes D Ξ τ') {Γv : BC.LftCtx} (hvv : v.AllValidLifetimes Γv) :
    SharedSubtypeVTP Γ_b D Δ Γ v' τ' :=
  hty.endLifetimesSan (strong := true) hD (SharedEndCtx.of_liveSubset hlive) hg
    (fun _ => ⟨rfl, hlive⟩) (fun _ => ⟨rfl, hliveb⟩)
    (fun h => absurd h (by simp)) (fun h => absurd h (by simp)) hwfv (fun _ => hwv) hwfτ hendv
    (endSan_of_wf hwfτ hend) hvv

end BorrowCheck.LLBCA

end
