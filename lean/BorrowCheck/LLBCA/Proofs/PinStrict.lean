module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.FnPtrEnd

@[expose] public section

/-!
# Strict pins

The direction `→` of `Pin.allowDead_iff` (spec § 7, Pin level) and its consequence
`Value.WellFormed.fnPtr_toStrict`: a permissive pin of a function pointer whose type arguments
and pinned type have valid lifetimes is a strict pin.
-/

namespace BorrowCheck.LLBCA

/-- The direction `→` of `Pin.allowDead_iff`. The witness: the lifetime arguments
    `endLftArgs(Γ ∪ β⃗, κ⃗)` and the type arguments `end_Γ(τ⃗′_j)`. The `±Γ` derivation is moved
    by the ending `end_Γ` (`sharedMixed_endTransportPol` at `EndRelFix Γ`), which fixes the
    pinned type (its lifetimes are valid); the strict callability is the permissive one in which
    the `∅` standing for the binders `β⃗` are filled back (`Value.CallableAt.ofLftUndrop`). -/
theorem Pin.toStrict_of_valid {D : BC.DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx} {Γ : LftCtx}
    {f : String} {f_d : BC.FunDecl} {τs : List BC.Value} {τ : BC.Value}
    (hf : D.HasFunDecl f f_d) (hlτ : τs.length = f_d.typeVars.length)
    (hwfs : ∀ τ ∈ τs, BC.Value.WellFormed D Δ.toBC τ)
    (hτs : ∀ τ_j ∈ τs, τ_j.AllValidLifetimes Γ.toLftCtx)
    (hwτ : BC.Value.WellFormed D Δ.toBC τ) (hτv : τ.AllValidLifetimes Γ.toLftCtx)
    (h : Pin D Δ Γ f τs τ true) : Pin D Δ Γ f τs τ false := by
  obtain ⟨f_d', n, C, τs_k, τ_o, βs, κs, τsθ, hf', rfl, hfr, hlenκ, hlen', hre, hsub, hcall,
    hcl⟩ := h
  obtain rfl : f_d = f_d' := Option.some.inj (hf.symm.trans hf')
  have hτ : BC.Value.EndLifetimes D Γ (.fnPtr n C τs_k τ_o) (.fnPtr n C τs_k τ_o) :=
    BC.Value.EndLifetimes.refl_of_noLifetime hτv.noLifetimeFor
  have hβ : BC.Fresh βs.length βs Γ.lifetimes :=
    (hfr.mono (Finset.subset_union_left.trans Finset.subset_union_left)).1 ▸
      hfr.mono (Finset.subset_union_left.trans Finset.subset_union_left)
  have hwθ := ReinstDead.wellFormed_list hD hlen' hre hwfs
  have hlτθ : τsθ.length = f_d.typeVars.length := hlen'.trans hlτ
  have hτβ : ∀ β ∈ βs, ∀ τ ∈ τsθ, β ∉ τ.allLifetimes := by
    intro β hβm τ₁ hτ₁ hm
    obtain ⟨τ₀, hτ₀, hr⟩ := ReinstDead.mem hlen' hre hτ₁
    rcases BC.Value.LftRel.allLifetimes (P := fun a => a ∈ Γ.ghosts) (by
        rintro x x' a (rfl | ⟨-, hx'⟩) rfl
        · exact Or.inl rfl
        · right
          simpa using hx') hr hm with hm | hg
    · exact hfr.not_mem hβm (Finset.mem_union_right _ (BC.Values.mem_foldl_allLifetimes hτ₀ hm))
    · exact hfr.not_mem hβm (Finset.mem_union_left _ (by
        simp [BC.LftCtx.lifetimes, Γ.ghostsLive hg]))
  have hwfsE : ∀ v ∈ τsθ.map (BC.Value.endDeadLifetimes Γ), BC.Value.WellFormed D Δ.toBC v := by
    intro v hv
    obtain ⟨τ, hτ, rfl⟩ := List.mem_map.mp hv
    exact BC.Value.wellFormed_mapOptLifetimesNoLayout hD _ (hwθ τ hτ)
  have hlτ' : f_d.binders.typeVars.length = τsθ.length := by
    simp [BC.FunDecl.binders, hlτθ]
  have hok : BC.SubstWfOk D f_d.binders Δ.toBC τsθ (τsθ.map (BC.Value.endDeadLifetimes Γ)) := by
    refine ⟨hD, hlτ', by simpa using hlτ', fun v hv => (hwθ v hv).toL,
      fun v hv => (hwfsE v hv).toL, ?_, fun v hv => (hwθ v hv).closed,
      fun v hv => (hwfsE v hv).closed⟩
    rw [List.map_map]
    exact List.map_congr_left fun τ hτ =>
      ((BC.Value.EndLifetimes.endDead hD Γ (hwθ τ hτ)).shape).symm
  have hends : ∀ j (hj : j < τsθ.length), BC.Value.EndLifetimes D (Γ.addLives βs) τsθ[j]
      ((τsθ.map (BC.Value.endDeadLifetimes Γ))[j]'(by simpa using hj)) := by
    intro j hj
    simp only [List.getElem_map]
    rw [← BC.Value.endDead_addLives (Ξ := Γ) (fun β hb => hτβ β hb _ (List.getElem_mem hj))]
    exact BC.Value.EndLifetimes.endDead hD _ (hwθ _ (List.getElem_mem hj))
  have hsigEnd := BC.FunDecl.sig_endLifetimes hD hf hβ (κs := κs) hok (by simp) hends
  have hwsig := BC.FunDecl.sig_wellFormed hD hf (Δ := Δ.toBC) βs κs hlτθ hwθ
  have hsub' : SharedSubtypeGhostPol D Δ Γ (.pm Γ)
      (f_d.sig βs (BC.endLftArgs (Γ.addLives βs) κs) (τsθ.map (BC.Value.endDeadLifetimes Γ)))
      (.fnPtr n C τs_k τ_o) :=
    BC.MixedEndAux.sharedMixed_endTransportPol hD (Polarity.endLft_fix Γ) (Polarity.endQ_fix Γ)
      (Polarity.endProt_fix hD Δ.toBC Γ) (ε := .pm Γ) (ε' := .pm Γ) ⟨rfl, rfl⟩ hsub
      hwsig.toL hwτ.toL hwsig.closed hwτ.closed (BC.EndCtx.refl _) (BC.MixedEndAux.EndLeaf.flat_self _ _)
      ⟨subset_refl _, subset_refl _⟩ hsigEnd hτ
  have hg : ∀ x x' : Option BC.Lifetime,
      (x' = x ∨ (¬ BC.LftLiveNonempty (Γ.toLftCtx.killSet Γ.ghosts) x ∧
        x' ∈ ({none} : Finset (Option BC.Lifetime)) ∪ Γ.ghosts.image some)) →
      (Γ.toLftCtx.endLft x' = Γ.toLftCtx.endLft x ∨
        (¬ BC.LftLiveNonempty (Γ.toLftCtx.killSet Γ.ghosts) (Γ.toLftCtx.endLft x) ∧
          Γ.toLftCtx.endLft x' ∈ ({none} : Finset (Option BC.Lifetime)) ∪
            Γ.ghosts.image some)) := by
    rintro x x' (rfl | ⟨hx, hx'⟩)
    · exact Or.inl rfl
    · refine Or.inr ⟨?_, ?_⟩
      · by_cases hd : BC.LftDead Γ.toLftCtx x
        · rw [show Γ.toLftCtx.endLft x = none from if_pos hd]
          exact id
        · rw [show Γ.toLftCtx.endLft x = x from if_neg hd]
          exact hx
      · simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_image] at hx' ⊢
        rcases hx' with rfl | ⟨a, ha, rfl⟩
        · exact Or.inl (BC.LftCtx.endLft_none _)
        · refine Or.inr ⟨a, ha, ?_⟩
          refine (if_neg ?_).symm
          rw [BC.LftDead.some_iff, not_not]
          exact Γ.ghostsLive ha
  refine ⟨f_d, n, C, τs_k, τ_o, βs, BC.endLftArgs (Γ.addLives βs) κs,
    τsθ.map (BC.Value.endDeadLifetimes Γ), hf, rfl, hfr,
    by simp [BC.endLftArgs, hlenκ], by simp [hlen'], ?_, hsub', ?_,
    PinForgetCl.endConstraints (K := Γ.toLftCtx) (Ξ := Γ.toLftCtx) (n := n) (fun _ h => h)
      (fun C₀ τs_s τ_s hsig => BC.Value.EndLifetimes.fnPtr_constraints (hsig ▸ hsigEnd)) hcl⟩
  · intro j hj
    simp only [List.getElem_map]
    have hr := BC.Value.LftRel.mapNoLayout Γ.toLftCtx.endLft hg (fun _ _ h => h) (hre j hj)
    have he : BC.Value.mapOptLifetimesNoLayout Γ.toLftCtx.endLft τs[j] = τs[j] :=
      endDead_self_of_valid (hτs _ (List.getElem_mem hj))
    rw [he] at hr
    exact hr
  · simp only [Bool.false_eq_true, if_false]
    simp only [if_true] at hcall
    have hlenA : (BC.endLftArgs (Γ.addLives βs) κs).length = (κs.map Γ.endLft).length := by
      simp [BC.endLftArgs]
    have hdrop : BC.Value.LftDrop (fun _ => True)
        (f_d.sig βs (BC.endLftArgs (Γ.addLives βs) κs) (τsθ.map (BC.Value.endDeadLifetimes Γ)))
        (f_d.sig βs (κs.map Γ.endLft) (τsθ.map (BC.Value.endDeadLifetimes Γ))) := by
      refine BC.FunDecl.sig_lftDrop f_d βs hlenA (fun i hi hi' => ?_) rfl
        (fun i hi _ => BC.Value.LftDrop.refl_true _)
      have hi₀ : i < κs.length := by simpa [BC.endLftArgs] using hi
      simp only [BC.endLftArgs, List.getElem_map]
      by_cases hd : BC.LftDead Γ.toLftCtx κs[i]
      · exact Or.inl (if_pos hd)
      · have hd' : ¬ BC.LftDead (Γ.toLftCtx.addLives βs) κs[i] := by
          intro hda
          rcases hκ : κs[i] with _ | a
          · exact hd (hκ ▸ BC.LftDead.empty)
          · rw [hκ, BC.LftDead.some_iff] at hda
            rw [hκ, BC.LftDead.some_iff] at hd
            exact hda (BC.LftLive.addLives_iff.mpr (Or.inl (not_not.mp hd)))
        refine Or.inr ⟨?_, fun _ _ => trivial⟩
        show Γ.toLftCtx.endLft κs[i] = (Γ.toLftCtx.addLives βs).endLft κs[i]
        rw [show Γ.toLftCtx.endLft κs[i] = κs[i] from if_neg hd,
          show (Γ.toLftCtx.addLives βs).endLft κs[i] = κs[i] from if_neg hd']
    have hself : BC.Value.LftDrop (BC.LftLive Γ.toLftCtx)
        (f_d.sig βs (BC.endLftArgs (Γ.addLives βs) κs) (τsθ.map (BC.Value.endDeadLifetimes Γ)))
        (f_d.sig βs (BC.endLftArgs (Γ.addLives βs) κs) (τsθ.map (BC.Value.endDeadLifetimes Γ))) := by
      refine BC.FunDecl.sig_lftDrop_bound (P' := fun a => BC.LftLive Γ.toLftCtx a ∨ a ∈ βs) f_d βs
        (fun a ha hβa => ha.resolve_right hβa) rfl (fun i hi _ => ?_) rfl (fun i hi _ => ?_)
      · have hi₀ : i < κs.length := by simpa [BC.endLftArgs] using hi
        simp only [BC.endLftArgs, List.getElem_map]
        by_cases hd : BC.LftDead (Γ.toLftCtx.addLives βs) κs[i]
        · exact Or.inl (if_pos hd)
        · refine Or.inr ⟨rfl, fun x hx => ?_⟩
          rw [show (Γ.toLftCtx.addLives βs).endLft κs[i] = κs[i] from if_neg hd] at hx
          rw [hx, BC.LftDead.some_iff, not_not] at hd
          exact BC.LftLive.addLives_iff.mp hd
      · simp only [List.getElem_map]
        exact (endDead_lftDrop_self Γ.toLftCtx _).mono fun a ha => Or.inl ha
    have hwsig' := BC.FunDecl.sig_wellFormed hD hf (Δ := Δ.toBC) βs
      (BC.endLftArgs (Γ.addLives βs) κs) (by simpa using hlτθ) hwfsE
    exact BC.Value.CallableAt.ofLftUndrop _ (fun _ h => h) hcall hdrop hself
      (BC.Value.ClosedIn.toLCv hwsig'.closed)

/-- `Pin.allowDead_iff` (spec § 7, Pin level): for type arguments and a pinned type with valid
    lifetimes, the flag of the pin is irrelevant. -/
theorem Pin.allowDead_iff {D : BC.DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx} {Γ : LftCtx}
    {f : String} {f_d : BC.FunDecl} {τs : List BC.Value} {τ : BC.Value}
    (hf : D.HasFunDecl f f_d) (hlτ : τs.length = f_d.typeVars.length)
    (hwfs : ∀ τ ∈ τs, BC.Value.WellFormed D Δ.toBC τ)
    (hτs : ∀ τ_j ∈ τs, τ_j.AllValidLifetimes Γ.toLftCtx)
    (hwτ : BC.Value.WellFormed D Δ.toBC τ) (hτv : τ.AllValidLifetimes Γ.toLftCtx) :
    Pin D Δ Γ f τs τ true ↔ Pin D Δ Γ f τs τ false :=
  ⟨Pin.toStrict_of_valid hD hf hlτ hwfs hτs hwτ hτv, Pin.toAllowDead_of_strict⟩

/-- A pin of a function pointer whose type arguments and pinned type have valid lifetimes holds
    with the flag `false` (the direction `→` of `Pin.allowDead_iff`). -/
theorem Pin.toStrict {D : BC.DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx} {Γ : LftCtx}
    {f : String} {f_d : BC.FunDecl} {τs : List BC.Value} {τ : BC.Value} {allowDead : Bool}
    (hf : D.HasFunDecl f f_d) (hlτ : τs.length = f_d.typeVars.length)
    (hwfs : ∀ τ ∈ τs, BC.Value.WellFormed D Δ.toBC τ)
    (hτs : ∀ τ_j ∈ τs, τ_j.AllValidLifetimes Γ.toLftCtx)
    (hwτ : BC.Value.WellFormed D Δ.toBC τ) (hτv : τ.AllValidLifetimes Γ.toLftCtx)
    (h : Pin D Δ Γ f τs τ allowDead) : Pin D Δ Γ f τs τ false := by
  cases allowDead with
  | true => exact (Pin.allowDead_iff hD hf hlτ hwfs hτs hwτ hτv).mp h
  | false => exact h

/-- A well-formed function pointer whose lifetimes are valid is strictly well
    formed: the conditions (*) of the permissive mode are stated for the
    instantiation whose dead lifetimes are replaced by `∅`, which is the
    instantiation itself when its lifetimes are valid; the pins hold in the strict mode
    (`Pin.allowDead_iff`). -/
theorem Value.WellFormed.fnPtr_toStrict {D : BC.DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : LLBCA.LftCtx} {Α Α' : BC.LftSet} {allowDead : Bool} {f : String} {τs : List BC.Value}
    {τ_fn τ_fn_0 : BC.Value}
    (h : (Value.fnPtr f τs τ_fn τ_fn_0).WellFormed D Δ Γ Α allowDead)
    (hall : (Value.fnPtr f τs τ_fn τ_fn_0).AllValidLifetimes Γ) :
    (Value.fnPtr f τs τ_fn τ_fn_0).WellFormed D Δ Γ Α' false := by
  have hτs : ∀ τ ∈ τs, τ.AllValidLifetimes Γ := hall.1
  obtain ⟨f_d, hf, hlτ, -, -, -, -, -, -, -, hwfn, hwfs, -, -, -, -, -, -, hw₀, -⟩ := id h
  have hstar := Value.WellFormed.fnPtr_star hf h
  rw [FnPtrStar.ofValid hτs] at hstar
  exact Value.WellFormed.fnPtr_of_star hf h
    (h.fnPtr_pin.1.toStrict hD hf hlτ hwfs hτs hw₀ hall.2.2)
    (fun _ _ _ _ _ _ _ _ hF => hF) (by rw [FnPtrStar.ofValid hτs]; exact hstar)
    (h.fnPtr_pinVisible.toStrict hD hf hlτ hwfs hτs hwfn hall.2.1)

end BorrowCheck.LLBCA

end
