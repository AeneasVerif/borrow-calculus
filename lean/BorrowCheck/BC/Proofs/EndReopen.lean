/-
  BorrowCheck.BC.Proofs.EndReopen — the premises of `End-FnPtr` hold at every choice of
  opening lifetimes fresh for the context, the pointer and (layout annotations included)
  its ending, for a well-formed pointer; hence lifetime ending only depends on the
  liveness of the lifetimes of the ended type.

  `End-FnPtr` only chooses its opening lifetimes fresh for `lifetimes(τ)`, which ignores
  the layout annotations: an opening lifetime may occur in the layout annotations of the
  pointer, where opening merges it with the bound one. Exchanging two choices along a
  permutation therefore only fixes the pointer up to its layout annotations; the renamed
  pointer is layout-equivalent to the original one (`Ty.layoutEquivalent_mapOptLifetimes`)
  and ending the lifetimes of layout-equivalent types may produce the same result
  (`Ty.LayoutEquivalent.endLifetimes_left`): `End-Bottom` and `End-Cons` replace the
  layout annotations by any compatible ones. Proof-only.
-/
module

public import BorrowCheck.BC.Proofs.HR.LayoutRename

@[expose] public section

namespace BorrowCheck.BC

/-- **Layout equivalence keeps the lifetimes outside the layout annotations.** -/
theorem Ty.LayoutEquivalent.lifetimes_eq {D : DeclCtx} {v w : Ty}
    (h : LayoutEquivalent D v w) : v.lifetimes = w.lifetimes := by
  have hlist : ∀ {vs ws : List Ty} (hlen : vs.length = ws.length),
      (∀ i (hi : i < vs.length), vs[i].lifetimes = (ws[i]'(hlen ▸ hi)).lifetimes) →
      vs.foldl (fun acc τ => acc ∪ τ.lifetimes) ∅ =
        ws.foldl (fun acc τ => acc ∪ τ.lifetimes) ∅ := by
    intro vs ws hlen h
    ext x
    constructor
    · intro hx
      rcases Tys.mem_foldl_lifetimes_iff.mp hx with hx | ⟨v, hv, hxv⟩
      · simp at hx
      · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
        exact Tys.mem_foldl_lifetimes (List.getElem_mem (hlen ▸ hi)) (h i hi ▸ hxv)
    · intro hx
      rcases Tys.mem_foldl_lifetimes_iff.mp hx with hx | ⟨w, hw, hxw⟩
      · simp at hx
      · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
        exact Tys.mem_foldl_lifetimes (List.getElem_mem (hlen.symm ▸ hi))
          ((h i (hlen.symm ▸ hi)).symm ▸ hxw)
  have hopen : ∀ (a b : Ty) (βs : List Lifetime), (∀ β ∈ βs, β ∉ a.lifetimes) →
      (∀ β ∈ βs, β ∉ b.lifetimes) →
      (a.open (βs.map some)).lifetimes = (b.open (βs.map some)).lifetimes →
      a.lifetimes = b.lifetimes := by
    intro a b βs ha hb he
    ext x
    constructor
    · intro hx
      have h₁ := (Ty.mem_lifetimes_openLft βs a 0 x).1 hx
      rw [he] at h₁
      rcases Ty.mem_lifetimes_openBody h₁ with h₂ | h₂
      · exact h₂
      · exact absurd hx (ha x h₂)
    · intro hx
      have h₁ := (Ty.mem_lifetimes_openLft βs b 0 x).1 hx
      rw [← he] at h₁
      rcases Ty.mem_lifetimes_openBody h₁ with h₂ | h₂
      · exact h₂
      · exact absurd hx (hb x h₂)
  induction h with
  | refl he => subst he; rfl
  | tuple hv hw hlen _ ih => subst hv hw; simp only [Ty.lifetimes]; exact hlist hlen ih
  | mutBorrow hv hw _ _ ihp ihc => subst hv hw; simp only [Ty.lifetimes, ihp, ihc]
  | shrBorrow hv hw _ ih => subst hv hw; simp only [Ty.lifetimes, ih]
  | mutLoan hv hw _ ih => subst hv hw; simp only [Ty.lifetimes, ih]
  | shrLoan hv hw _ ih => subst hv hw; simp only [Ty.lifetimes, ih]
  | resBorrow hv hw _ _ ihp ihf => subst hv hw; simp only [Ty.lifetimes, ihp, ihf]
  | resLoan hv hw _ _ _ ihp ihc ihf =>
      subst hv hw; simp only [Ty.lifetimes, ihp, ihc, ihf]
  | box hv hw _ ih => subst hv hw; simp only [Ty.lifetimes, ih]
  | adt hv hw _ hlen _ ih => subst hv hw; simp only [Ty.lifetimes, hlist hlen ih]
  | cons hv hw _ _ hlen _ ih => subst hv hw; simp only [Ty.lifetimes, hlist hlen ih]
  | bot hv hw _ => subst hv hw; simp only [Ty.lifetimes]
  | @fnPtr v w n C τs τs' τ τ' hv hw hlen _ _ ihs ih =>
      subst hv hw
      obtain ⟨βs, hβ⟩ := Fresh.exists ((Ty.fnPtr n C τs τ).lifetimes ∪
        (Ty.fnPtr n C τs' τ').lifetimes) n
      obtain ⟨-, hτsv, hτv⟩ := Ty.lifetimes_fnPtr_components (n := n) (C := C)
        (τs := τs) (τ := τ)
      obtain ⟨-, hτsv', hτv'⟩ := Ty.lifetimes_fnPtr_components (n := n) (C := C)
        (τs := τs') (τ := τ')
      have hnot : ∀ (u : Ty), (∀ x ∈ u.lifetimes, x ∈ (Ty.fnPtr n C τs τ).lifetimes ∪
          (Ty.fnPtr n C τs' τ').lifetimes) → ∀ b ∈ βs, b ∉ u.lifetimes :=
        fun u hu b hb hm => hβ.not_mem hb (hu b hm)
      simp only [Ty.lifetimes]
      rw [hlist hlen fun i hi => hopen _ _ βs
          (hnot _ fun x hx => Finset.mem_union_left _ (hτsv _ (List.getElem_mem hi) x hx))
          (hnot _ fun x hx => Finset.mem_union_right _ (hτsv' _ (List.getElem_mem _) x hx))
          (ihs βs hβ.1 i hi),
        hopen _ _ βs (hnot _ fun x hx => Finset.mem_union_left _ (hτv x hx))
          (hnot _ fun x hx => Finset.mem_union_right _ (hτv' x hx)) (ih βs hβ.1)]
  | ifThenElse hv hw _ _ ih₀ ih₁ => subst hv hw; simp only [Ty.lifetimes, ih₀, ih₁]
  | variants hv hw _ _ _ hnone hlenυ _ ih =>
      subst hv hw
      ext x
      simp only [Ty.mem_lifetimes_variants]
      constructor
      · rintro ⟨υs, hm, υ, hυ, hx⟩
        obtain ⟨n, hn⟩ := Variants.exists_lookup_of_mem hm
        obtain ⟨υs', hn'⟩ := Option.ne_none_iff_exists'.mp
          (show Variants.lookup _ n ≠ none from fun e => by simp [(hnone n).mpr e] at hn)
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hυ
        have hl := hlenυ n υs υs' hn hn'
        exact ⟨υs', Variants.lookup_mem hn', υs'[k], List.getElem_mem (by omega),
          (ih n υs υs' hn hn' k hk (by omega)) ▸ hx⟩
      · rintro ⟨υs', hm, υ, hυ, hx⟩
        obtain ⟨n, hn'⟩ := Variants.exists_lookup_of_mem hm
        obtain ⟨υs, hn⟩ := Option.ne_none_iff_exists'.mp
          (show Variants.lookup _ n ≠ none from fun e => by simp [(hnone n).mp e] at hn')
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hυ
        have hl := hlenυ n υs υs' hn hn'
        exact ⟨υs, Variants.lookup_mem hn, υs[k], List.getElem_mem (by omega),
          (ih n υs υs' hn hn' k (by omega) hk).symm ▸ hx⟩

/-- Ending the lifetimes of a layout-equivalent value may produce the same result:
    `End-Bottom` and `End-Cons` replace the layout annotations by any compatible ones,
    and the binder of a function pointer is opened at the lifetimes of the rule for
    `w`, fresh for `v` too (`Ty.LayoutEquivalent.lifetimes_eq`). -/
theorem Ty.LayoutEquivalent.endLifetimes_left
    {D : DeclCtx} {v w : Ty} (h : LayoutEquivalent D v w) :
    ∀ {Γ : LftCtx} {u : Ty}, EndLifetimes D Γ w u → EndLifetimes D Γ v u := by
  induction h with
  | refl hv =>
      subst hv
      exact fun he => he
  | tuple hv hw hlen hs ih =>
      subst hv; subst hw
      intro Γ u he
      cases he with
      | tuple he hu hl hh =>
          cases he
          exact .tuple rfl hu (hlen.trans hl) (fun i hi => ih i hi (hh i (by omega)))
      | lit he | var he | adt he | cons he | mutBorrowDead he | mutBorrowLive he
      | shrBorrowDead he | shrBorrowLive he | mutLoanDead he | mutLoanLive he
      | shrLoanDead he | shrLoanLive he | resBorrow he | resLoan he | box he
      | bot he | symbolic he | ifThenElse he | fnPtr he
      | variants he => cases he
  | mutBorrow hv hw hp hc ihp ihc =>
      subst hv; subst hw
      intro Γ u he
      cases he with
      | mutBorrowDead he hu hd hep hec =>
          cases he
          exact .mutBorrowDead rfl hu hd (ihp hep) (ihc hec)
      | mutBorrowLive he hu hl hep hec =>
          cases he
          exact .mutBorrowLive rfl hu hl (ihp hep) (ihc hec)
      | lit he | var he | tuple he | adt he | cons he
      | shrBorrowDead he | shrBorrowLive he | mutLoanDead he | mutLoanLive he
      | shrLoanDead he | shrLoanLive he | resBorrow he | resLoan he | box he
      | bot he | symbolic he | ifThenElse he | fnPtr he
      | variants he => cases he
  | shrBorrow hv hw h ih =>
      subst hv; subst hw
      intro Γ u he
      cases he with
      | shrBorrowDead he hu hd hh =>
          cases he
          exact .shrBorrowDead rfl hu hd (ih hh)
      | shrBorrowLive he hu hl hh =>
          cases he
          exact .shrBorrowLive rfl hu hl (ih hh)
      | lit he | var he | tuple he | adt he | cons he
      | mutBorrowDead he | mutBorrowLive he | mutLoanDead he | mutLoanLive he
      | shrLoanDead he | shrLoanLive he | resBorrow he | resLoan he | box he
      | bot he | symbolic he | ifThenElse he | fnPtr he
      | variants he => cases he
  | mutLoan hv hw h ih =>
      subst hv; subst hw
      intro Γ u he
      cases he with
      | mutLoanDead he hu hd hh =>
          cases he
          exact .mutLoanDead rfl hu hd (ih hh)
      | mutLoanLive he hu hl hh =>
          cases he
          exact .mutLoanLive rfl hu hl (ih hh)
      | lit he | var he | tuple he | adt he | cons he
      | mutBorrowDead he | mutBorrowLive he | shrBorrowDead he | shrBorrowLive he
      | shrLoanDead he | shrLoanLive he | resBorrow he | resLoan he | box he
      | bot he | symbolic he | ifThenElse he | fnPtr he
      | variants he => cases he
  | shrLoan hv hw h ih =>
      subst hv; subst hw
      intro Γ u he
      cases he with
      | shrLoanDead he hu hd hh =>
          cases he
          exact .shrLoanDead rfl hu hd (ih hh)
      | shrLoanLive he hu hl hh =>
          cases he
          exact .shrLoanLive rfl hu hl (ih hh)
      | lit he | var he | tuple he | adt he | cons he
      | mutBorrowDead he | mutBorrowLive he | shrBorrowDead he | shrBorrowLive he
      | mutLoanDead he | mutLoanLive he | resBorrow he | resLoan he | box he
      | bot he | symbolic he | ifThenElse he | fnPtr he
      | variants he => cases he
  | resBorrow hv hw hp hf ihp ihf =>
      subst hv; subst hw
      intro Γ u he
      cases he with
      | resBorrow he hu hα hβ hep hef =>
          cases he
          exact .resBorrow rfl hu hα hβ (ihp hep) (ihf hef)
      | lit he | var he | tuple he | adt he | cons he
      | mutBorrowDead he | mutBorrowLive he | shrBorrowDead he | shrBorrowLive he
      | mutLoanDead he | mutLoanLive he | shrLoanDead he | shrLoanLive he
      | resLoan he | box he | bot he | symbolic he | ifThenElse he | fnPtr he
      | variants he => cases he
  | resLoan hv hw hp hc hf ihp ihc ihf =>
      subst hv; subst hw
      intro Γ u he
      cases he with
      | resLoan he hu hα hβ hep hec hef =>
          cases he
          exact .resLoan rfl hu hα hβ (ihp hep) (ihc hec) (ihf hef)
      | lit he | var he | tuple he | adt he | cons he
      | mutBorrowDead he | mutBorrowLive he | shrBorrowDead he | shrBorrowLive he
      | mutLoanDead he | mutLoanLive he | shrLoanDead he | shrLoanLive he
      | resBorrow he | box he | bot he | symbolic he | ifThenElse he | fnPtr he
      | variants he => cases he
  | box hv hw h ih =>
      subst hv; subst hw
      intro Γ u he
      cases he with
      | box he hu hh =>
          cases he
          exact .box rfl hu (ih hh)
      | lit he | var he | tuple he | adt he | cons he
      | mutBorrowDead he | mutBorrowLive he | shrBorrowDead he | shrBorrowLive he
      | mutLoanDead he | mutLoanLive he | shrLoanDead he | shrLoanLive he
      | resBorrow he | resLoan he | bot he | symbolic he | ifThenElse he | fnPtr he
      | variants he => cases he
  | adt hv hw hd hlen hs ih =>
      subst hv; subst hw
      intro Γ u he
      cases he with
      | adt he hu hlα hα hl hh =>
          cases he
          exact .adt rfl hu hlα hα (hlen.trans hl) (fun i hi => ih i hi (hh i (by omega)))
      | lit he | var he | tuple he | cons he
      | mutBorrowDead he | mutBorrowLive he | shrBorrowDead he | shrBorrowLive he
      | mutLoanDead he | mutLoanLive he | shrLoanDead he | shrLoanLive he
      | resBorrow he | resLoan he | box he | bot he | symbolic he | ifThenElse he
      | fnPtr he
      | variants he => cases he
  | cons hv hw hlent ht hlen hs ih =>
      subst hv; subst hw
      intro Γ u he
      cases he with
      | cons he hu hlt hh hlf hf =>
          cases he
          exact .cons rfl hu (hlent.trans hlt)
            (fun i hi => (ht i hi).trans (hh i (by omega)))
            (hlen.trans hlf) (fun i hi => ih i hi (hf i (by omega)))
      | lit he | var he | tuple he | adt he
      | mutBorrowDead he | mutBorrowLive he | shrBorrowDead he | shrBorrowLive he
      | mutLoanDead he | mutLoanLive he | shrLoanDead he | shrLoanLive he
      | resBorrow he | resLoan he | box he | bot he | symbolic he | ifThenElse he
      | fnPtr he
      | variants he => cases he
  | bot hv hw hc =>
      subst hv; subst hw
      intro Γ u he
      cases he with
      | bot he hu hh =>
          cases he
          exact .bot rfl hu (hc.trans hh)
      | lit he | var he | tuple he | adt he | cons he
      | mutBorrowDead he | mutBorrowLive he | shrBorrowDead he | shrBorrowLive he
      | mutLoanDead he | mutLoanLive he | shrLoanDead he | shrLoanLive he
      | resBorrow he | resLoan he | box he | symbolic he | ifThenElse he | fnPtr he
      | variants he => cases he
  | ifThenElse hv hw ha hb iha ihb =>
      subst hv; subst hw
      intro Γ u he
      cases he with
      | ifThenElse he hu hh₀ hh₁ =>
          cases he
          exact .ifThenElse rfl hu (iha hh₀) (ihb hh₁)
      | lit he | var he | tuple he | adt he | cons he
      | mutBorrowDead he | mutBorrowLive he | shrBorrowDead he | shrBorrowLive he
      | mutLoanDead he | mutLoanLive he | shrLoanDead he | shrLoanLive he
      | resBorrow he | resLoan he | box he | bot he | symbolic he | fnPtr he
      | variants he => cases he
  | @fnPtr v w n C τs τs' τ τ' hv hw hlen hs h ihs ih =>
      subst hv; subst hw
      intro Γ u he
      -- the opening lifetimes of the rule for `w` are fresh for `v`, which has the same
      -- lifetimes outside its layout annotations
      have hlt : (Ty.fnPtr n C τs τ).lifetimes = (Ty.fnPtr n C τs' τ').lifetimes :=
        (LayoutEquivalent.fnPtr rfl rfl hlen hs h).lifetimes_eq
      cases he with
      | fnPtr he hu hfr hΓ' hl hl' hends hτs' hend hτ'₀ hC hC' =>
          cases he
          subst hΓ'
          exact .fnPtrOld rfl hu (by rwa [hlt]) rfl (hlen.trans hl) (hlen.trans hl')
            (fun k hk => ihs _ hfr.1 k hk (hends k (by omega)))
            (fun k hk => hτs' k (by omega)) (ih _ hfr.1 hend) hτ'₀ hC hC'
      | lit he | var he | tuple he | adt he | cons he
      | mutBorrowDead he | mutBorrowLive he | shrBorrowDead he | shrBorrowLive he
      | mutLoanDead he | mutLoanLive he | shrLoanDead he | shrLoanLive he
      | resBorrow he | resLoan he | box he | bot he | symbolic he | ifThenElse he
      | variants he => cases he
  | @variants _ _ T τs τs' V V' hv hw hlenτ hτ hV hnone hlenυ _ ih =>
      subst hv; subst hw
      intro Γ u he
      cases he with
      | variants he hu hlenτ' hτ' hV' hnone' hlenυ' hh =>
          cases he
          have hmid : ∀ n υs, Variants.lookup V n = some υs →
              ∃ υs', Variants.lookup V' n = some υs' := fun n υs h =>
            Option.ne_none_iff_exists'.mp fun e => by simp [(hnone n).mpr e] at h
          refine .variants rfl hu (hlenτ.trans hlenτ')
            (fun i hi => (hτ i hi).trans (hτ' i (by omega))) (hV.trans hV')
            (fun n => (hnone n).trans (hnone' n)) (fun n υs υs'' hn => ?_)
            (fun n υs υs'' hn k hk hk'' => ?_)
          · obtain ⟨υs', h'⟩ := hmid n υs hn.1
            exact (hlenυ n υs υs' hn.1 h').trans (hlenυ' n υs' υs'' ⟨h', hn.2⟩)
          · obtain ⟨υs', h'⟩ := hmid n υs hn.1
            have hl := hlenυ n υs υs' hn.1 h'
            exact ih n υs υs' hn.1 h' k hk (by omega) (hh n υs' υs'' ⟨h', hn.2⟩ k (by omega) hk'')
      | lit he | var he | tuple he | adt he | cons he
      | mutBorrowDead he | mutBorrowLive he | shrBorrowDead he | shrBorrowLive he
      | mutLoanDead he | mutLoanLive he | shrLoanDead he | shrLoanLive he
      | resBorrow he | resLoan he | box he | bot he | symbolic he | ifThenElse he
      | fnPtr he => cases he

/-- **Renaming the lifetimes of a well-formed pointer that do not occur outside its layout
    annotations only changes the layout annotations of its components**, at every
    opening. -/
theorem Ty.LayoutEquivalent.fnPtr_rename_components {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {n : Nat} {C : List LftVarConstraint} {τs : List Ty} {τ : Ty}
    (hw : (Ty.fnPtr n C τs τ).WellFormedL D Δ) (hc : (Ty.fnPtr n C τs τ).Closed)
    {π : Lifetime → Lifetime} (hπ : ∀ x ∈ (Ty.fnPtr n C τs τ).lifetimes, π x = x)
    {γs : List Lifetime} (hγ : γs.length = n) :
    (∀ k (hk : k < τs.length), LayoutEquivalent D (τs[k].open (γs.map some))
      ((τs[k].substLifetimes π).open (γs.map some))) ∧
    LayoutEquivalent D (τ.open (γs.map some))
      ((τ.substLifetimes π).open (γs.map some)) := by
  obtain ⟨hCv, -, -⟩ := Ty.lifetimes_fnPtr_components (n := n) (C := C) (τs := τs) (τ := τ)
  have hCπ : LftVarConstraint.substLifetimes π C = C :=
    LftVarConstraint.substLifetimes_eq_self fun x hx => hπ x (hCv x hx)
  have hLE : LayoutEquivalent D (Ty.fnPtr n C τs τ)
      ((Ty.fnPtr n C τs τ).substLifetimes π) := by
    rw [Ty.substLifetimes_eq_mapOpt]
    exact Ty.layoutEquivalent_mapOptLifetimes hD rfl _ hw hc fun x hx => by
      simp only [Option.map_some, hπ x hx]
  rw [Ty.substLifetimes_fnPtr, hCπ] at hLE
  obtain ⟨_, hLEs, hLEτ⟩ := hLE.fnPtr_inv
  refine ⟨fun k hk => ?_, hLEτ γs hγ⟩
  simpa only [List.getElem_map] using hLEs γs hγ k hk

/-- Ending the lifetimes canonically commutes with a permutation of the lifetimes. -/
theorem Ty.substLifetimes_mapOpt_endLft (ρ : Equiv.Perm Lifetime) (Γ : LftCtx) (x : Ty) :
    (x.mapOptLifetimes Γ.endLft).substLifetimes ρ =
      (x.substLifetimes ρ).mapOptLifetimes (Γ.substLifetimes ρ).endLft := by
  rw [Ty.substLifetimes_eq_mapOpt, Ty.substLifetimes_eq_mapOpt,
    Ty.mapOptLifetimes_comp, Ty.mapOptLifetimes_comp]
  congr 1
  funext a
  exact (LftCtx.endLft_substLifetimes ρ Γ a).symm

/-- **The premises of `End-FnPtr` hold at every fresh choice of opening lifetimes**,
    fresh for the context, the lifetimes of the pointer and every lifetime of its ending
    (the latter is closed at the opening lifetimes, layout annotations included), for a
    well-formed pointer: an opening lifetime of the rule occurring in the layout annotations
    of the pointer is exchanged in them too, which layout equivalence absorbs. -/
theorem Ty.EndLifetimes.fnPtr_at {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : LftCtx} {n : Nat} {C : List LftVarConstraint} {τs : List Ty} {τ₀ out : Ty}
    (h : (Ty.fnPtr n C τs τ₀).EndLifetimes D Γ out)
    (hw : (Ty.fnPtr n C τs τ₀).WellFormedL D Δ) (hc : (Ty.fnPtr n C τs τ₀).Closed)
    {βs : List Lifetime}
    (hfr : Fresh n βs (Γ.lifetimes ∪ (Ty.fnPtr n C τs τ₀).lifetimes ∪ out.fullLifetimes)) :
    ∃ (τs'' : List Ty) (τ''₀ : Ty) (hlen : τs.length = τs''.length),
      (∀ k (hk : k < τs.length),
        EndLifetimes D (Γ.addLives βs) (τs[k].open (βs.map some)) (τs''[k]'(hlen ▸ hk))) ∧
      EndLifetimes D (Γ.addLives βs) (τ₀.open (βs.map some)) τ''₀ ∧
      LftVarConstraint.Closed (LftVarConstraint.open (βs.map some) 0 C) ∧
      out = .fnPtr n (LftOptConstraint.close βs
          (endConstraints (Γ.addLives βs) (LftVarConstraint.openFree (βs.map some) C)))
        (τs''.map (Ty.close βs)) (τ''₀.close βs) := by
  cases h with
  | @fnPtr _ _ _ _ _ _ τ₁₀ _ _ C' _ τs' τs₁ βs₁ h₀ h₁ hfr₁ hΓ' hlen hlen' hends hτs' hend hτ'₀ hC
      hC' =>
    cases h₀
    subst hΓ' hτ'₀ hC' h₁
    have hout : ∀ k (hk : k < τs.length), τs'[k] = τs₁[k].close βs₁ := hτs'
    have hτs'eq : τs' = τs₁.map (Ty.close βs₁) :=
      List.ext_getElem (by simp; omega) (fun k hk _ => by
        simp only [List.getElem_map]; exact hout k (by omega))
    subst hτs'eq
    have hfr₁' := hfr₁.union_of_not_mem (Y := (Ty.fnPtr n
      (LftOptConstraint.close βs₁
        (endConstraints (Γ.addLives βs₁) (LftVarConstraint.openFree (βs₁.map some) C)))
      (τs₁.map (Ty.close βs₁)) (τ₁₀.close βs₁)).fullLifetimes)
      (fun β hβ => Ty.not_mem_fullLifetimes_fnPtr_closeBody hβ n _ _ _)
    obtain ⟨ρ, hβρ, hfix⟩ := hfr₁'.exists_perm hfr
    have hΓρ : Γ.substLifetimes ρ = Γ := LftCtx.substLifetimes_eq_self ρ fun x hx =>
      hfix x (Finset.mem_union_left _ (Finset.mem_union_left _ hx))
    have hfixv : ∀ x ∈ (Ty.fnPtr n C τs τ₀).lifetimes, ρ x = x := fun x hx =>
      hfix x (Finset.mem_union_left _ (Finset.mem_union_right _ hx))
    obtain ⟨hCv, -, -⟩ := Ty.lifetimes_fnPtr_components (n := n) (C := C)
      (τs := τs) (τ := τ₀)
    have hCρ : LftVarConstraint.substLifetimes ρ C = C :=
      LftVarConstraint.substLifetimes_eq_self fun x hx => hfixv x (hCv x hx)
    -- the renamed pointer only differs in its layout annotations
    have hLE : Ty.LayoutEquivalent D (Ty.fnPtr n C τs τ₀)
        ((Ty.fnPtr n C τs τ₀).substLifetimes ρ) := by
      rw [Ty.substLifetimes_eq_mapOpt]
      exact Ty.layoutEquivalent_mapOptLifetimes hD rfl _ hw hc fun x hx => by
        simp only [Option.map_some, hfixv x hx]
    rw [Ty.substLifetimes_fnPtr, hCρ] at hLE
    obtain ⟨_, hLEs, hLEτ⟩ := hLE.fnPtr_inv
    have hctx : (Γ.addLives βs₁).substLifetimes ρ = Γ.addLives βs := by
      rw [LftCtx.addLives_substLifetimes, hΓρ, hβρ]
    have houtρ := Ty.substLifetimes_eq_self (f := ρ) (τ := Ty.fnPtr n
      (LftOptConstraint.close βs₁
        (endConstraints (Γ.addLives βs₁) (LftVarConstraint.openFree (βs₁.map some) C)))
      (τs₁.map (Ty.close βs₁)) (τ₁₀.close βs₁))
      (fun x hx => hfix x (Finset.mem_union_right _ hx))
    rw [Ty.substLifetimes_fnPtr, endConstraints_closeBody_substLifetimes,
      Ty.closeBody_substLifetimes ρ.injective, hΓρ, hCρ, hβρ, List.map_map] at houtρ
    refine ⟨τs₁.map (Ty.substLifetimes ρ), τ₁₀.substLifetimes ρ, by simpa using hlen,
      fun k hk => ?_, ?_, ?_, ?_⟩
    · have he := (hends k hk).substLifetimes ρ
      rw [hctx, Ty.substLifetimes_openBody, hβρ] at he
      have := (hLEs βs hfr.1 k hk).endLifetimes_left (by simpa only [List.getElem_map] using he)
      simpa only [List.getElem_map] using this
    · have he := hend.substLifetimes ρ
      rw [hctx, Ty.substLifetimes_openBody, hβρ] at he
      exact (hLEτ βs hfr.1).endLifetimes_left he
    · have := LftVarConstraint.closed_openBody_substLifetimes ρ hC
      rwa [hCρ, hβρ] at this
    · rw [← houtρ]
      congr 1
      simp only [List.map_map]
      refine List.map_congr_left (fun x _ => ?_)
      simp only [Function.comp_apply, Ty.closeBody_substLifetimes ρ.injective, hβρ]
  | _ => simp only [reduceCtorEq] at *

/-- **Lifetime ending only depends on the liveness of the lifetimes of the
    ended type.** -/
theorem Ty.EndLifetimes.congr_agree {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx} :
    ∀ (τ : Ty) {Γ Γ₂ : LftCtx} {τ' : Ty}, τ.EndLifetimes D Γ τ' →
      τ.WellFormedLayout D Δ → Γ.AgreeOn Γ₂ τ.lifetimes → τ.EndLifetimes D Γ₂ τ' := by
  intro τ
  induction hsz : τ.size using Nat.strong_induction_on generalizing τ with
  | _ m ih =>
    have IH : ∀ τ₁ : Ty, τ₁.size < τ.size → ∀ {Γ Γ₂ : LftCtx} {τ' : Ty},
        τ₁.EndLifetimes D Γ τ' → τ₁.WellFormedLayout D Δ → Γ.AgreeOn Γ₂ τ₁.lifetimes →
          τ₁.EndLifetimes D Γ₂ τ' :=
      fun τ₁ h => ih τ₁.size (hsz ▸ h) τ₁ rfl
    intro Γ Γ₂ τ' h hw hag
    cases h with
    | lit h₀ h₁ => exact .lit h₀ h₁
    | var h₀ h₁ => exact .var h₀ h₁
    | symbolic h₀ h₁ => exact .symbolic h₀ h₁
    | bot h₀ h₁ hc => exact .bot h₀ h₁ hc
    | @tuple _ _ _ τs τs' h₀ h₁ hlen hends =>
      subst h₀
      refine .tuple rfl h₁ hlen fun i hi => IH _ ?_ (hends i hi)
        (Ty.WellFormedLayout.tuple_iff.mp hw _ (List.getElem_mem hi)) (hag.mono ?_)
      · have := Tys.size_lt_of_mem (List.getElem_mem hi)
        simp only [Ty.size]; omega
      · intro x hx
        simp only [Ty.lifetimes]
        exact Tys.mem_foldl_lifetimes (List.getElem_mem hi) hx
    | @adt _ _ _ T αs αs' τs τs' h₀ h₁ hlenα hαs hlen hends =>
      subst h₀
      refine .adt rfl h₁ hlenα (fun i hi => ?_) hlen fun j hj => IH _ ?_ (hends j hj)
        ((Ty.WellFormedLayout.adt_iff.mp hw).2.1 _ (List.getElem_mem hj)) (hag.mono ?_)
      · rw [hαs i hi]
        refine hag.endLft fun x hx => ?_
        simp only [Ty.lifetimes, Finset.mem_union, List.mem_toFinset, List.mem_flatMap]
        refine Or.inl ⟨LftVar.ofOpt αs[i], List.mem_map_of_mem (List.getElem_mem hi), ?_⟩
        simp [hx, LftVar.ofOpt, LftVar.toFree?]
      · have := Tys.size_lt_of_mem (List.getElem_mem hj)
        simp only [Ty.size]; omega
      · intro x hx
        simp only [Ty.lifetimes]
        exact Finset.mem_union_right _ (Tys.mem_foldl_lifetimes (List.getElem_mem hj) hx)
    | @cons _ _ _ T n τs τs' υs υs' h₀ h₁ hlenτ hτ hlenυ hends =>
      subst h₀
      refine .cons rfl h₁ hlenτ hτ hlenυ fun k hk => IH _ ?_ (hends k hk)
        ((Ty.WellFormedLayout.cons_iff.mp hw).2.2 _ (List.getElem_mem hk)) (hag.mono ?_)
      · have := Tys.size_lt_of_mem (List.getElem_mem hk)
        simp only [Ty.size]; omega
      · intro x hx
        simp only [Ty.lifetimes]
        exact Tys.mem_foldl_lifetimes (List.getElem_mem hk) hx
    | @mutBorrowDead _ _ _ α τ_p τ_c _ _ h₀ h₁ hd hp hc =>
      subst h₀
      have hS : ∀ x, α = some x → x ∈ (Ty.mutBorrow (↑α : Option LftVar) τ_p τ_c).lifetimes :=
        fun x hx => by simp [Ty.lifetimes, hx, LftVar.freeLifetimes,
          LftVar.toFree?]
      refine .mutBorrowDead rfl h₁ (hag.lftDead hS hd) (IH _ ?_ hp (Ty.WellFormedLayout.mutBorrow_iff.mp hw).2.1 (hag.mono ?_))
        (IH _ ?_ hc (Ty.WellFormedLayout.mutBorrow_iff.mp hw).2.2.1 (hag.mono ?_))
      · simp only [Ty.size]; omega
      · intro x hx; simp [Ty.lifetimes, hx]
      · simp only [Ty.size]; omega
      · intro x hx; simp [Ty.lifetimes, hx]
    | @mutBorrowLive _ _ _ α τ_p τ_c _ _ h₀ h₁ hl hp hc =>
      subst h₀
      have hS : ∀ x, α = some x → x ∈ (Ty.mutBorrow (↑α : Option LftVar) τ_p τ_c).lifetimes :=
        fun x hx => by simp [Ty.lifetimes, hx, LftVar.freeLifetimes,
          LftVar.toFree?]
      refine .mutBorrowLive rfl h₁ (hag.liveNonempty hS hl) (IH _ ?_ hp (Ty.WellFormedLayout.mutBorrow_iff.mp hw).2.1 (hag.mono ?_))
        (IH _ ?_ hc (Ty.WellFormedLayout.mutBorrow_iff.mp hw).2.2.1 (hag.mono ?_))
      · simp only [Ty.size]; omega
      · intro x hx; simp [Ty.lifetimes, hx]
      · simp only [Ty.size]; omega
      · intro x hx; simp [Ty.lifetimes, hx]
    | @shrBorrowDead _ _ _ α τ₀ _ h₀ h₁ hd he =>
      subst h₀
      have hS : ∀ x, α = some x → x ∈ (Ty.shrBorrow (↑α : Option LftVar) τ₀).lifetimes :=
        fun x hx => by simp [Ty.lifetimes, hx, LftVar.freeLifetimes,
          LftVar.toFree?]
      refine .shrBorrowDead rfl h₁ (hag.lftDead hS hd) (IH _ ?_ he (Ty.WellFormedLayout.shrBorrow_iff.mp hw).1 (hag.mono ?_))
      · simp only [Ty.size]; omega
      · intro x hx; simp [Ty.lifetimes, hx]
    | @shrBorrowLive _ _ _ α τ₀ _ h₀ h₁ hl he =>
      subst h₀
      have hS : ∀ x, α = some x → x ∈ (Ty.shrBorrow (↑α : Option LftVar) τ₀).lifetimes :=
        fun x hx => by simp [Ty.lifetimes, hx, LftVar.freeLifetimes,
          LftVar.toFree?]
      refine .shrBorrowLive rfl h₁ (hag.liveNonempty hS hl) (IH _ ?_ he (Ty.WellFormedLayout.shrBorrow_iff.mp hw).1 (hag.mono ?_))
      · simp only [Ty.size]; omega
      · intro x hx; simp [Ty.lifetimes, hx]
    | @mutLoanDead _ _ _ α τ₀ _ h₀ h₁ hd he =>
      subst h₀
      have hS : ∀ x, α = some x → x ∈ (Ty.mutLoan (↑α : Option LftVar) τ₀).lifetimes :=
        fun x hx => by simp [Ty.lifetimes, hx, LftVar.freeLifetimes,
          LftVar.toFree?]
      refine .mutLoanDead rfl h₁ (hag.lftDead hS hd) (IH _ ?_ he (Ty.WellFormedLayout.mutLoan_iff.mp hw).1 (hag.mono ?_))
      · simp only [Ty.size]; omega
      · intro x hx; simp [Ty.lifetimes, hx]
    | @mutLoanLive _ _ _ α τ₀ _ h₀ h₁ hl he =>
      subst h₀
      have hS : ∀ x, α = some x → x ∈ (Ty.mutLoan (↑α : Option LftVar) τ₀).lifetimes :=
        fun x hx => by simp [Ty.lifetimes, hx, LftVar.freeLifetimes,
          LftVar.toFree?]
      refine .mutLoanLive rfl h₁ (hag.liveNonempty hS hl) (IH _ ?_ he (Ty.WellFormedLayout.mutLoan_iff.mp hw).1 (hag.mono ?_))
      · simp only [Ty.size]; omega
      · intro x hx; simp [Ty.lifetimes, hx]
    | @shrLoanDead _ _ _ α τ₀ _ h₀ h₁ hd he =>
      subst h₀
      have hS : ∀ x, α = some x → x ∈ (Ty.shrLoan (↑α : Option LftVar) τ₀).lifetimes :=
        fun x hx => by simp [Ty.lifetimes, hx, LftVar.freeLifetimes,
          LftVar.toFree?]
      refine .shrLoanDead rfl h₁ (hag.lftDead hS hd) (IH _ ?_ he (Ty.WellFormedLayout.shrLoan_iff.mp hw).1 (hag.mono ?_))
      · simp only [Ty.size]; omega
      · intro x hx; simp [Ty.lifetimes, hx]
    | @shrLoanLive _ _ _ α τ₀ _ h₀ h₁ hl he =>
      subst h₀
      have hS : ∀ x, α = some x → x ∈ (Ty.shrLoan (↑α : Option LftVar) τ₀).lifetimes :=
        fun x hx => by simp [Ty.lifetimes, hx, LftVar.freeLifetimes,
          LftVar.toFree?]
      refine .shrLoanLive rfl h₁ (hag.liveNonempty hS hl) (IH _ ?_ he (Ty.WellFormedLayout.shrLoan_iff.mp hw).1 (hag.mono ?_))
      · simp only [Ty.size]; omega
      · intro x hx; simp [Ty.lifetimes, hx]
    | @resBorrow _ _ _ τ_p _ τ_f _ α _ β _ h₀ h₁ hα hβ hp hf =>
      subst h₀ hα hβ
      have hSα : ∀ x, α = some x →
          x ∈ (Ty.resBorrow (↑α : Option LftVar) τ_p (↑β : Option LftVar) τ_f).lifetimes :=
        fun x hx => by simp [Ty.lifetimes, hx, LftVar.freeLifetimes, LftVar.ofOpt,
          LftVar.toFree?]
      have hSβ : ∀ x, β = some x →
          x ∈ (Ty.resBorrow (↑α : Option LftVar) τ_p (↑β : Option LftVar) τ_f).lifetimes :=
        fun x hx => by simp [Ty.lifetimes, hx, LftVar.freeLifetimes, LftVar.ofOpt,
          LftVar.toFree?]
      refine .resBorrow rfl (by rw [h₁, hag.endLft hSα, hag.endLft hSβ]) rfl rfl
        (IH _ ?_ hp (Ty.WellFormedLayout.resBorrow_iff.mp hw).2.1 (hag.mono ?_)) (IH _ ?_ hf (Ty.WellFormedLayout.resBorrow_iff.mp hw).2.2.1 (hag.mono ?_))
      · simp only [Ty.size]; omega
      · intro x hx; simp [Ty.lifetimes, hx]
      · simp only [Ty.size]; omega
      · intro x hx; simp [Ty.lifetimes, hx]
    | @resLoan _ _ _ τ_p _ τ_c _ τ_f _ α _ β _ h₀ h₁ hα hβ hp hc hf =>
      subst h₀ hα hβ
      have hSα : ∀ x, α = some x →
          x ∈ (Ty.resLoan (↑α : Option LftVar) τ_p τ_c (↑β : Option LftVar) τ_f).lifetimes :=
        fun x hx => by simp [Ty.lifetimes, hx, LftVar.freeLifetimes, LftVar.ofOpt,
          LftVar.toFree?]
      have hSβ : ∀ x, β = some x →
          x ∈ (Ty.resLoan (↑α : Option LftVar) τ_p τ_c (↑β : Option LftVar) τ_f).lifetimes :=
        fun x hx => by simp [Ty.lifetimes, hx, LftVar.freeLifetimes, LftVar.ofOpt,
          LftVar.toFree?]
      refine .resLoan rfl (by rw [h₁, hag.endLft hSα, hag.endLft hSβ]) rfl rfl
        (IH _ ?_ hp (Ty.WellFormedLayout.resLoan_iff.mp hw).2.2.1 (hag.mono ?_)) (IH _ ?_ hc (Ty.WellFormedLayout.resLoan_iff.mp hw).2.2.2.1 (hag.mono ?_)) (IH _ ?_ hf (Ty.WellFormedLayout.resLoan_iff.mp hw).2.2.2.2.1 (hag.mono ?_))
      · simp only [Ty.size]; omega
      · intro x hx; simp [Ty.lifetimes, hx]
      · simp only [Ty.size]; omega
      · intro x hx; simp [Ty.lifetimes, hx]
      · simp only [Ty.size]; omega
      · intro x hx; simp [Ty.lifetimes, hx]
    | @box _ _ _ τ₀ _ h₀ h₁ he =>
      subst h₀
      refine .box rfl h₁ (IH _ ?_ he (Ty.WellFormedLayout.box_iff.mp hw) (hag.mono ?_))
      · simp only [Ty.size]; omega
      · intro x hx; simpa [Ty.lifetimes] using hx
    | @ifThenElse _ _ _ τ₀ τ₁ _ _ s h₀ h₁ he₀ he₁ =>
      subst h₀
      refine .ifThenElse rfl h₁ (IH _ ?_ he₀ (Ty.WellFormedLayout.ifThenElse_iff.mp hw).2.1 (hag.mono ?_)) (IH _ ?_ he₁ (Ty.WellFormedLayout.ifThenElse_iff.mp hw).2.2 (hag.mono ?_))
      · simp only [Ty.size]; omega
      · intro x hx; simp [Ty.lifetimes, hx]
      · simp only [Ty.size]; omega
      · intro x hx; simp [Ty.lifetimes, hx]
    | @variants _ _ _ T τs τs' V V' h₀ h₁ hlenτ hτ hV hnone hlenυ hends =>
      subst h₀
      have hwV := (Ty.WellFormedLayout.variants_iff.mp hw).2.2
      refine .variants rfl h₁ hlenτ hτ hV hnone hlenυ fun n υs υs' hn k hk hk' =>
        IH _ ?_ (hends n υs υs' hn k hk hk')
          (hwV υs (Variants.lookup_mem hn.1) _ (List.getElem_mem hk)) (hag.mono ?_)
      · have h₁ := Tys.size_lt_of_mem (List.getElem_mem hk)
        have h₂ := Variants.size_lt_of_mem (Variants.lookup_mem hn.1)
        simp only [Ty.size]
        omega
      · intro x hx
        exact Ty.mem_lifetimes_variants.mpr
          ⟨υs, Variants.lookup_mem hn.1, _, List.getElem_mem hk, hx⟩
    | @fnPtr _ _ _ _ τ₀ _ _ n C _ τs _ _ βs₀ h₀ h₁ hfr₀ hΓ' hlen hlen' hends hτs' hend hτ'₀ hC hC' =>
      subst h₀
      have hfull := Ty.EndLifetimes.fnPtrOld rfl h₁ hfr₀ hΓ' hlen hlen' hends hτs' hend hτ'₀ hC hC'
      obtain ⟨hcl, hwl⟩ := Ty.WellFormedLayout.iff_closed_L.mp hw
      obtain ⟨γs, hγ⟩ := Fresh.exists
        (Γ.lifetimes ∪ (Ty.fnPtr n C τs τ₀).lifetimes ∪ τ'.fullLifetimes ∪ Γ₂.lifetimes) n
      obtain ⟨τs'', τ''₀, hlen₂, hends₂, hend₂, hC₂, hout⟩ :=
        Ty.EndLifetimes.fnPtr_at hD hfull hwl hcl (hγ.mono Finset.subset_union_left)
      obtain ⟨-, hwS, hwS₀⟩ := hw.fnPtr_at hD hγ.1
      have hag' : (Γ.addLives γs).AgreeOn (Γ₂.addLives γs)
          ((Ty.fnPtr n C τs τ₀).lifetimes ∪ γs.toFinset) := hag.addLives γs
      obtain ⟨hCv, hτsv, hτv⟩ := Ty.lifetimes_fnPtr_components (n := n) (C := C)
        (τs := τs) (τ := τ₀)
      have hopen : ∀ υ : Ty, (∀ x ∈ υ.lifetimes, x ∈ (Ty.fnPtr n C τs τ₀).lifetimes) →
          (Γ.addLives γs).AgreeOn (Γ₂.addLives γs) (υ.open (γs.map some)).lifetimes :=
        fun υ hυ => hag'.mono fun x hx => by
          rcases Ty.mem_lifetimes_openBody hx with hx | hx
          · exact Finset.mem_union_left _ (hυ x hx)
          · exact Finset.mem_union_right _ (List.mem_toFinset.mpr hx)
      rw [hout, hag'.mono (S' := LftVarConstraint.lifetimes C ∪ γs.toFinset)
        (Finset.union_subset_union (fun x hx => hCv x hx) (Finset.Subset.refl _))
        |>.endConstraints_openFree]
      refine .fnPtrOld rfl rfl (hγ.mono (fun x hx => ?_)) rfl hlen₂ (by simpa using hlen₂)
        (fun k hk => IH _ ?_ (hends₂ k hk) (hwS _ (List.getElem_mem hk))
          (hopen _ (hτsv _ (List.getElem_mem hk))))
        (fun k hk => by simp) (IH _ ?_ hend₂ hwS₀ (hopen _ hτv)) rfl hC₂ rfl
      · simp only [Finset.mem_union] at hx ⊢
        rcases hx with hx | hx
        · exact Or.inr hx
        · exact Or.inl (Or.inl (Or.inr hx))
      · have := Tys.size_lt_of_mem (List.getElem_mem hk)
        simp only [Ty.size, Ty.size_openLft]; omega
      · simp only [Ty.size, Ty.size_openLft]; omega

/-- Lifetime ending survives adding live lifetimes that do not occur in the
    ended type. -/
theorem Ty.EndLifetimes.addLives_fresh {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : LftCtx} {τ τ' : Ty} (h : τ.EndLifetimes D Γ τ') (hw : τ.WellFormedLayout D Δ)
    {βs : List Lifetime} (hβ : ∀ β ∈ βs, β ∉ τ.lifetimes) :
    τ.EndLifetimes D (Γ.addLives βs) τ' :=
  Ty.EndLifetimes.congr_agree hD τ h hw fun x hx => by
    rw [LftCtx.addLives_live]
    simp only [Finset.mem_union, List.mem_toFinset]
    exact ⟨Or.inl, fun h' => h'.resolve_right fun hxβ => hβ x hxβ hx⟩

end BorrowCheck.BC

end
