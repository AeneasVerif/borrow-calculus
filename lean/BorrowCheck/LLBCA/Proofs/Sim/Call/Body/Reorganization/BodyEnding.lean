module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Body.Reorganization.BodyEndable
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Body.Context.BodySubst
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Instantiation.LayoutSubst
public import BorrowCheck.LLBCA.Proofs.RenSubst

@[expose] public section

namespace BorrowCheck.BC

/-! ### Closing commutes with renamings sending the closed lifetimes to the new ones -/

/-- The position of an image lifetime, for a map injective on `βs` whose other images
    avoid the image of `βs`. -/
theorem List.idxOf?_map_of_out {f : Lifetime → Lifetime} :
    ∀ (βs : List Lifetime), (βs.map f).Nodup → ∀ a, (a ∉ βs → f a ∉ βs.map f) →
      (βs.map f).idxOf? (f a) = βs.idxOf? a
  | [], _, _, _ => rfl
  | b :: bs, hnd, a, hout => by
      have hnd' : (bs.map f).Nodup := (List.nodup_cons.mp hnd).2
      by_cases hab : b = a
      · subst hab
        simp only [List.map_cons, List.idxOf?_cons, beq_self_eq_true, if_true]
      · have hfab : f b ≠ f a := by
          intro he
          by_cases ha : a ∈ bs
          · exact (List.nodup_cons.mp hnd).1 (he ▸ List.mem_map_of_mem ha)
          · exact hout (fun h => (List.mem_cons.mp h).elim (fun h' => hab h'.symm) ha)
              (he ▸ List.mem_cons_self ..)
        have hout' : a ∉ bs → f a ∉ bs.map f := fun ha hm =>
          hout (fun h => (List.mem_cons.mp h).elim (fun h' => hab h'.symm) ha)
            (List.mem_cons_of_mem _ hm)
        simp only [List.map_cons, List.idxOf?_cons, beq_iff_eq, hab, hfab, if_false,
          List.idxOf?_map_of_out bs hnd' a hout']

theorem LftVar.closeLft_rename_of {σ : Lifetime → Lifetime} {βs : List Lifetime}
    (hidx : ∀ a, (βs.map σ).idxOf? (σ a) = βs.idxOf? a) (k : Nat) (a : LftVar) :
    (LftVar.close βs k a).rename σ = LftVar.close (βs.map σ) k (a.rename σ) := by
  cases a with
  | free α =>
      simp only [LftVar.close, LftVar.rename, hidx]
      cases βs.idxOf? α with
      | none => rfl
      | some i => rfl
  | bound b => rfl

theorem LftVarConstraint.closeLft_substLifetimes_of {σ : Lifetime → Lifetime}
    {βs : List Lifetime} (hidx : ∀ a, (βs.map σ).idxOf? (σ a) = βs.idxOf? a) (k : Nat)
    (C : List LftVarConstraint) :
    LftVarConstraint.substLifetimes σ (LftVarConstraint.close βs k C) =
      LftVarConstraint.close (βs.map σ) k (LftVarConstraint.substLifetimes σ C) := by
  simp only [LftVarConstraint.substLifetimes, LftVarConstraint.close, List.map_map,
    Function.comp_def, Option.map_map]
  refine List.map_congr_left (fun c _ => ?_)
  simp only [LftVar.closeLft_rename_of hidx]

theorem Ty.closeLft_substLifetimes_of {σ : Lifetime → Lifetime} {βs : List Lifetime}
    (hidx : ∀ a, (βs.map σ).idxOf? (σ a) = βs.idxOf? a) (τ : Ty) :
    ∀ k, (τ.close βs k).substLifetimes σ = (τ.substLifetimes σ).close (βs.map σ) k := by
  have hopt : ∀ k (a : Option LftVar),
      (a.map (LftVar.close βs k)).map (LftVar.rename σ) =
        (a.map (LftVar.rename σ)).map (LftVar.close (βs.map σ) k) := by
    intro k a
    cases a with
    | none => rfl
    | some a => simp only [Option.map_some, LftVar.closeLft_rename_of hidx]
  have hlist : ∀ (τs : List Ty),
      (∀ τ ∈ τs, ∀ k, (τ.close βs k).substLifetimes σ =
        (τ.substLifetimes σ).close (βs.map σ) k) →
      ∀ k, (τs.map (Ty.close βs k)).map (Ty.substLifetimes σ) =
        (τs.map (Ty.substLifetimes σ)).map (Ty.close (βs.map σ) k) := by
    intro τs ih k
    simp only [List.map_map]
    exact List.map_congr_left (fun τ hτ => ih τ hτ k)
  induction τ using Ty.induct with
  | lit | var | symbolic => intro k; simp only [Ty.close, Ty.substLifetimes]
  | tuple τs ih =>
      intro k; simp only [Ty.close, Ty.substLifetimes, hlist τs ih k]
  | mutBorrow α p c ihp ihc =>
      intro k; simp only [Ty.close, Ty.substLifetimes, hopt, ihp, ihc]
  | shrBorrow α τ ih =>
      intro k; simp only [Ty.close, Ty.substLifetimes, hopt, ih]
  | mutLoan α τ ih =>
      intro k; simp only [Ty.close, Ty.substLifetimes, hopt, ih]
  | shrLoan α τ ih =>
      intro k; simp only [Ty.close, Ty.substLifetimes, hopt, ih]
  | resLoan α p c β f ihp ihc ihf =>
      intro k; simp only [Ty.close, Ty.substLifetimes, hopt, ihp, ihc, ihf]
  | resBorrow α p β f ihp ihf =>
      intro k; simp only [Ty.close, Ty.substLifetimes, hopt, ihp, ihf]
  | box τ ih => intro k; simp only [Ty.close, Ty.substLifetimes, ih]
  | bot τ ih => intro k; simp only [Ty.close, Ty.substLifetimes, ih]
  | adt T αs τs ih =>
      intro k
      simp only [Ty.close, Ty.substLifetimes, hlist τs ih k, List.map_map,
        Function.comp_def, hopt]
  | cons T n τs υs ihτ ihυ =>
      intro k; simp only [Ty.close, Ty.substLifetimes, hlist τs ihτ k, hlist υs ihυ k]
  | fnPtr n C τs τ ihs ih =>
      intro k
      simp only [Ty.close, Ty.substLifetimes_fnPtr, hlist τs ihs (k + 1), ih (k + 1),
        LftVarConstraint.closeLft_substLifetimes_of hidx]
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro k; simp only [Ty.close, Ty.substLifetimes, ih₀, ih₁]
  | variants T τs V ihτ ihV =>
      intro k
      rw [Ty.close_variants, Ty.substLifetimes_variants, Ty.substLifetimes_variants,
        Ty.close_variants, hlist τs ihτ k,
        Variants.map_optMap_comm (fun υs hυs => hlist υs (fun υ hυ => ihV υs hυs υ hυ) k)]

theorem LftOptConstraint.closeBody_substLifetimes_of {σ : Lifetime → Lifetime}
    {βs : List Lifetime} (hidx : ∀ a, (βs.map σ).idxOf? (σ a) = βs.idxOf? a)
    (C : List LftOptConstraint) :
    LftVarConstraint.substLifetimes σ (LftOptConstraint.close βs C) =
      LftOptConstraint.close (βs.map σ) (LftOptConstraint.substLifetimes σ C) := by
  simp only [LftOptConstraint.close]
  rw [LftVarConstraint.closeLft_substLifetimes_of hidx]
  congr 1
  simp only [LftVarConstraint.substLifetimes, LftOptConstraint.substLifetimes, List.map_map,
    Function.comp_def, LftOptConstraint.toVar, LftVar.map_rename_ofOpt]

end BorrowCheck.BC


namespace BorrowCheck.LLBCA.Call



private theorem not_dead_subst {Ξ Γ : BC.LftCtx} {σ : BC.RenSubst}
    (hlive : ∀ α, BC.LftLive Ξ α → BC.LftLive Γ (σ.applyLft α))
    {α : Option Lifetime} (h : ¬ BC.LftDead Ξ α) :
    ¬ BC.LftDead Γ (α.map σ.lft) := by
  match α with
  | none => exact (h (.emptyDead rfl)).elim
  | some α =>
      have hs : BC.LftLive Ξ α := by
        by_contra hn
        exact h (.dead rfl hn)
      intro hd
      cases hd with
      | dead h hn =>
          simp only [Option.map_some, Option.some.injEq] at h
          subst h
          exact hn (hlive α hs)
      | emptyDead h => simp at h

private theorem endLifetime_subst {Ξ Γ : BC.LftCtx} {σ : BC.RenSubst}
    (hdead : ∀ {α : Option Lifetime}, BC.LftDead Ξ α → BC.LftDead Γ (α.map σ.lft))
    (hlive : ∀ α, BC.LftLive Ξ α → BC.LftLive Γ (σ.applyLft α))
    (α : Option Lifetime) :
    (Ξ.endLft α).map σ.lft = Γ.endLft (α.map σ.lft) := by
  simp only [BC.LftCtx.endLft]
  by_cases hd : BC.LftDead Ξ α
  · rw [if_pos hd, if_pos (hdead hd), Option.map_none]
  · rw [if_neg hd, if_neg (not_dead_subst hlive hd)]

private theorem liveNonempty_subst {Ξ Γ : BC.LftCtx} {σ : BC.RenSubst}
    (hlive : ∀ α, BC.LftLive Ξ α → BC.LftLive Γ (σ.applyLft α))
    {α : Option Lifetime} (h : BC.LftLiveOpt Ξ α) :
    BC.LftLiveOpt Γ (α.map σ.lft) := by
  match α, h with
  | some a, h => exact hlive a h

/-- Actual ending derivations commute with total substitution when substituted
type variables have no metadata left to end in the selected target context. The
instantiations of the variables of `Δ` are well formed in `Δ'`; the other variables are
left unchanged. -/
theorem endLifetimes_subst {D : BC.DeclCtx} {Δ Δ' Δw : BC.TyVarCtx} {Ξ Γ : BC.LftCtx}
    {σ : BC.RenSubst}
    (hD : D.WellFormed)
    (hdead : ∀ {α : Option Lifetime}, BC.LftDead Ξ α → BC.LftDead Γ (α.map σ.lft))
    (hlive : ∀ α, BC.LftLive Ξ α → BC.LftLive Γ (σ.applyLft α))
    (hvars : ∀ a, (σ.applyTy a).ValidLifetimes Γ)
    (hcl : ∀ a, (σ.ty a).ClosedIn []) (Z : Finset Lifetime)
    (hZ : ∀ a, (σ.ty a).fullLifetimes ⊆ Z)
    (hσwf : ∀ a ∈ Δ.names, (σ.applyTy a).WellFormed D Δ')
    (hσvar : ∀ a, a ∉ Δ.names → σ.applyTy a = .var a)
    {τ τ' : BC.Ty} (h : τ.EndLifetimes D Ξ τ') :
    τ.ArityOk D → τ.WellFormedLayout D Δw → (τ.subst σ).EndLifetimes D Γ (τ'.subst σ) := by
  induction h generalizing σ Γ with
  | symbolic hs ht =>
      intro ha hw
      subst hs; subst ht
      simp only [BC.Ty.subst]
      exact .symbolic rfl rfl
  | ifThenElse hs ht hl hr ihl ihr =>
      intro ha hw
      subst hs; subst ht
      simp only [BC.Ty.subst]
      exact .ifThenElse rfl rfl (ihl hdead hlive hvars hcl hZ hσwf hσvar ha.1 (BC.Ty.WellFormedLayout.ifThenElse_iff.mp hw).2.1) (ihr hdead hlive
          hvars hcl hZ hσwf hσvar ha.2 (BC.Ty.WellFormedLayout.ifThenElse_iff.mp hw).2.2)
  | lit hτ hτ' =>
      intro ha hw
      subst hτ; subst hτ'
      simp only [BC.Ty.subst]
      exact .lit rfl rfl
  | @fnPtr Ξ₀ _ _ _ τ₀ τ'₀ τ''₀ n C C' τs τs' τs'' βs hτ hτ' hfr hΞ' hlen hlen' hs hs' h₀ h₀' hC hC'
      ihs ih₀ =>
      intro ha hw
      subst hτ hτ' hΞ'
      have hsh := BC.RenSubst.shift_eq_of_LC hcl
      have hcompl := @BC.Ty.lifetimes_fnPtr_components n C τs τ₀
      have hcomp' := @BC.Ty.fullLifetimes_fnPtr_components n C' τs' τ'₀
      have hlivemem : ∀ {K : BC.LftCtx} {x : Lifetime}, x ∈ K.live → x ∈ K.lifetimes := by
        intro K x h
        simp only [BC.LftCtx.lifetimes, Finset.mem_union]
        exact .inl h
      have hnotFresh : ∀ {m : Nat} {ys : List Lifetime} {Y : Finset Lifetime},
          BC.Fresh m ys Y → ∀ x ∈ ys, x ∉ Y := by
        intro m ys Y h x hx hY
        have : x ∈ ys.toFinset ∩ Y := Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hx, hY⟩
        rw [h.2.2] at this
        exact Finset.notMem_empty _ this
      obtain ⟨γs, ρ, hfrγ, hρ, -, -, -⟩ := BC.Fresh.exists_swap (Y := Γ.lifetimes ∪
        ((BC.Ty.fnPtr n C τs τ₀).subst σ).fullLifetimes ∪
        ((BC.Ty.fnPtr n C τs τ₀).fullLifetimes ∪
          (BC.Ty.fnPtr n C' τs' τ'₀).fullLifetimes).image σ.lft ∪ Z) hfr
      obtain ⟨ω, hω⟩ := Infinite.exists_notMem_finset (Γ.lifetimes ∪ γs.toFinset)
      set g' := openedLftMap σ.lft ρ βs γs ω with hg'
      set σ₁ : BC.RenSubst := ⟨g', σ.ty⟩ with hσ₁
      have hnotβ := hnotFresh hfr
      have hnotγ := hnotFresh hfrγ
      have hndγ : γs.Nodup := hfrγ.2.1
      have hmapβ : βs.map g' = γs := by
        rw [← hρ]
        exact List.map_congr_left (fun x hx => by simp only [hg', openedLftMap, if_pos hx])
      have hgσ : ∀ x, x ∉ βs → σ.lft x ∉ γs → g' x = σ.lft x := by
        intro x hx hγ
        simp only [hg', openedLftMap, if_neg hx, if_neg hγ]
      have hout : ∀ x, x ∉ βs → g' x ∉ γs := by
        intro x hx
        by_cases hγ : σ.lft x ∈ γs
        · simp only [hg', openedLftMap, if_neg hx, if_pos hγ]
          exact fun h => hω (Finset.mem_union_right _ (List.mem_toFinset.mpr h))
        · rw [hgσ x hx hγ]; exact hγ
      have hidx : ∀ a, (βs.map g').idxOf? (g' a) = βs.idxOf? a := by
        intro a
        refine BC.List.idxOf?_map_of_out βs (hmapβ ▸ hndγ) a (fun ha => ?_)
        rw [hmapβ]
        exact hout a ha
      -- the lifetimes of the source type (outside its layout annotations) are not opened,
      -- and are sent by `σ` outside `γ⃗`
      have hWτ : ∀ x ∈ (BC.Ty.fnPtr n C τs τ₀).lifetimes, x ∉ βs ∧ σ.lft x ∉ γs :=
        fun x hx => ⟨fun h => hnotβ x h (Finset.mem_union_right _ hx), fun h => hnotγ _ h
          (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _
            (Finset.mem_union_left _ (BC.Ty.lifetimes_subset_fullLifetimes _ hx)))))⟩
      have hWτ' : ∀ x ∈ (BC.Ty.fnPtr n C' τs' τ'₀).fullLifetimes, σ.lft x ∉ γs :=
        fun x hx h => hnotγ _ h (Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_image_of_mem _ (Finset.mem_union_right _ hx))))
      have hγZ : ∀ a, ∀ γ ∈ γs, γ ∉ (σ.ty a).fullLifetimes :=
        fun a γ hγ hγa => hnotγ γ hγ (Finset.mem_union_right _ (hZ a hγa))
      -- the extended morphism
      have hlive' : ∀ x, BC.LftLive (Ξ₀.addLives βs) x →
          BC.LftLive (Γ.addLives γs) (σ₁.applyLft x) := by
        intro x hx
        change BC.LftLive (Γ.addLives γs) (g' x)
        rcases BC.LftLive.addLives_iff.mp hx with hx | hx
        · have hσx := hlive x hx
          have hnin : σ.lft x ∉ γs := fun h => hnotγ _ h
            (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
              (hlivemem hσx))))
          have hxβ : x ∉ βs := fun h => hnotβ x h
            (Finset.mem_union_left _ (hlivemem hx))
          rw [hgσ x hxβ hnin]
          exact BC.LftLive.addLives_iff.mpr (.inl hσx)
        · have hgx : g' x = ρ x := by simp only [hg', openedLftMap, if_pos hx]
          rw [hgx]
          refine BC.LftLive.addLives_iff.mpr (.inr ?_)
          rw [← hρ]
          exact List.mem_map_of_mem hx
      have hdead' : ∀ {α : Option Lifetime}, BC.LftDead (Ξ₀.addLives βs) α →
          BC.LftDead (Γ.addLives γs) (α.map σ₁.lft) := by
        intro α hd
        cases hd with
        | emptyDead h => subst h; exact .emptyDead rfl
        | @dead x hαx hx =>
            subst hαx
            have hx' : ¬ (BC.LftLive Ξ₀ x ∨ x ∈ βs) := fun h =>
              hx (BC.LftLive.addLives_iff.mpr h)
            have hxβ : x ∉ βs := fun h => hx' (.inr h)
            have hdσ : BC.LftDead Γ (some (σ.lft x)) := hdead (.dead rfl fun h => hx' (.inl h))
            change BC.LftDead (Γ.addLives γs) (some (g' x))
            by_cases hin : σ.lft x ∈ γs
            · have hgx : g' x = ω := by simp only [hg', openedLftMap, if_neg hxβ, if_pos hin]
              rw [hgx]
              refine .dead rfl fun h => (BC.LftLive.addLives_iff.mp h).elim
                (fun h' => hω (Finset.mem_union_left _ (hlivemem h')))
                (fun h' => hω (Finset.mem_union_right _ (List.mem_toFinset.mpr h')))
            · rw [hgσ x hxβ hin]
              cases hdσ with
              | dead hy hn =>
                  simp only [Option.some.injEq] at hy
                  subst hy
                  exact .dead rfl fun h => (BC.LftLive.addLives_iff.mp h).elim hn hin
              | emptyDead hy => simp at hy
      have hvars' : ∀ a, (σ₁.applyTy a).ValidLifetimes (Γ.addLives γs) := fun a =>
        BC.Ty.ValidLifetimes.monoLive
          (fun x hx => BC.LftLive.addLives_iff.mpr (.inl hx)) (hvars a)
      have hcl₁ : ∀ a, (σ₁.ty a).ClosedIn [] := hcl
      have hZ₁ : ∀ a, (σ₁.ty a).fullLifetimes ⊆ Z := hZ
      -- opening and closing under the extended instantiation
      have hA₁ : ∀ v : BC.Ty,
          (v.open (βs.map some)).subst σ₁ = (v.subst σ₁).open (γs.map some) := by
        intro v
        rw [BC.Ty.subst_openLft hcl₁]
        congr 1
        rw [← hmapβ]
        simp only [List.map_map]
        rfl
      -- the instantiations along `σ` and `σ₁` agree outside the layout annotations of the
      -- pointer, where an opening lifetime of the rule may occur
      have hwfl := BC.Ty.WellFormedLayout.iff_closed_L.mp hw
      have hLEfn : BC.Ty.LayoutEquivalent D ((BC.Ty.fnPtr n C τs τ₀).subst σ)
          ((BC.Ty.fnPtr n C τs τ₀).subst σ₁) := by
        rw [BC.Ty.subst_eq_substLifetimes_ty _ σ, BC.Ty.subst_eq_substLifetimes_ty _ σ₁,
          BC.Ty.substLifetimes_eq_mapOpt, BC.Ty.substLifetimes_eq_mapOpt]
        change BC.Ty.LayoutEquivalent D
          (BC.Ty.subst (⟨id, σ.ty⟩ : BC.RenSubst)
            ((BC.Ty.fnPtr n C τs τ₀).mapOptLifetimes (Option.map σ.lft)))
          (BC.Ty.subst (⟨id, σ.ty⟩ : BC.RenSubst)
            ((BC.Ty.fnPtr n C τs τ₀).mapOptLifetimes (Option.map g')))
        refine (BC.Ty.layoutEquivalent_mapOptLifetimes_agree hD _ (Option.map σ.lft)
          (Option.map g') Γ hwfl.2 hwfl.1 (fun x hx => ?_) (.inl rfl)).substRec hD
          (σ := ⟨id, σ.ty⟩) (Δ := Δw) (fun x _ => hcl x)
          ((BC.Ty.WellFormedL.mapOptLifetimes_iff hD _ _ hwfl.1).mpr hwfl.2)
          ((BC.Ty.WellFormedL.mapOptLifetimes_iff hD _ _ hwfl.1).mpr hwfl.2)
        simp only [Option.map_some, hgσ x (hWτ x hx).1 (hWτ x hx).2]
      simp only [BC.Ty.subst, BC.RenSubst.coe_shift, hsh, BC.RenSubst.shift_eq_of_LC hcl₁] at hLEfn
      obtain ⟨_, hLEs, hLEτ⟩ := hLEfn.fnPtr_inv
      have hlenγ : γs.length = n := hfrγ.1
      obtain ⟨-, hwβs, hwβ₀⟩ := hw.fnPtr_at hD hfr.1
      have hB : ∀ v : BC.Ty, (∀ x ∈ (v.close βs).fullLifetimes, σ.lft x ∉ γs) →
          (v.close βs).subst σ = (v.subst σ₁).close γs := by
        intro v hv
        have hcongr : (v.close βs).substLifetimes σ.lft =
            (v.close βs).substLifetimes g' :=
          BC.Ty.substLifetimes_congr _ (fun x hx => (hgσ x
            (fun hxβ => BC.Ty.not_mem_fullLifetimes_closeLft hxβ v 0 hx) (hv x hx)).symm)
        rw [BC.Ty.subst_eq_substLifetimes_ty _ σ, hcongr,
          BC.Ty.closeLft_substLifetimes_of hidx, hmapβ,
          closeLft_subst_ty hcl hndγ hγZ, BC.Ty.subst_eq_substLifetimes_ty v σ₁]
      have hCσ : C.map (fun c => (⟨c.shorter.map (BC.LftVar.rename σ.lft),
          c.longer.map (BC.LftVar.rename σ.lft)⟩ : BC.LftVarConstraint)) =
          BC.LftVarConstraint.substLifetimes g' C :=
        BC.LftVarConstraint.map_rename_congr C (fun x hx =>
          (hgσ x (hWτ x (hcompl.1 x hx)).1 (hWτ x (hcompl.1 x hx)).2).symm)
      have hEnd : ∀ E : List BC.LftOptConstraint,
          BC.LftOptConstraint.substLifetimes g' (BC.endConstraints (Ξ₀.addLives βs) E) =
            BC.endConstraints (Γ.addLives γs) (BC.LftOptConstraint.substLifetimes g' E) := by
        intro E
        simp only [BC.endConstraints, BC.LftOptConstraint.substLifetimes, List.map_map,
          Function.comp_def]
        refine List.map_congr_left (fun c _ => ?_)
        rw [endLifetime_subst (σ := σ₁) hdead' hlive' c.shorter,
          endLifetime_subst (σ := σ₁) hdead' hlive' c.longer]
      have hshL : (BC.Ty.fnPtr n C τs τ₀).subst σ = .fnPtr n
          (C.map (fun c => ⟨c.shorter.map (BC.LftVar.rename σ.lft),
            c.longer.map (BC.LftVar.rename σ.lft)⟩))
          (τs.map (BC.Ty.subst σ)) (τ₀.subst σ) := by
        rw [BC.Ty.subst, BC.RenSubst.coe_shift, hsh, BC.RenSubst.lftVar_subst_eq]
      have hshR : (BC.Ty.fnPtr n C' τs' τ'₀).subst σ = .fnPtr n
          (C'.map (fun c => ⟨c.shorter.map (BC.LftVar.rename σ.lft),
            c.longer.map (BC.LftVar.rename σ.lft)⟩))
          (τs'.map (BC.Ty.subst σ)) (τ'₀.subst σ) := by
        rw [BC.Ty.subst, BC.RenSubst.coe_shift, hsh, BC.RenSubst.lftVar_subst_eq]
      have hfrT : BC.Fresh n γs (Γ.lifetimes ∪
          ((BC.Ty.fnPtr n C τs τ₀).subst σ).lifetimes) :=
        hfrγ.mono (fun x hx => by
          rcases Finset.mem_union.mp hx with hx | hx
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hx))
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
              (BC.Ty.lifetimes_subset_fullLifetimes _ hx))))
      rw [hshL] at hfrT
      rw [hshL, hshR]
      refine .fnPtrOld (βs := γs) (τs'' := τs''.map (BC.Ty.subst σ₁)) (τ''₀ := τ''₀.subst σ₁)
        rfl rfl hfrT rfl
        (by simpa using hlen) (by simpa using hlen') (fun k hk => ?_) (fun k hk => ?_) ?_ ?_ ?_ ?_
      · have hk' : k < τs.length := by simpa using hk
        rw [List.getElem_map, List.getElem_map]
        have he := ihs k hk' hdead' hlive' hvars' hcl₁ hZ₁ hσwf hσvar
          ((BC.Ty.ArityOk.openLft_iff _ _ 0).mpr (ha.1.get k hk'))
          (hwβs _ (List.getElem_mem hk'))
        rw [hA₁] at he
        have hLEk : BC.Ty.LayoutEquivalent D ((τs[k].subst σ).open (γs.map some))
            ((τs[k].subst σ₁).open (γs.map some)) := by
          have h := hLEs γs hlenγ k (by simpa using hk')
          rw [List.getElem_map] at h
          simpa only [List.getElem_map] using h
        exact hLEk.endLifetimes_left he
      · have hk' : k < τs.length := by simpa using hk
        rw [List.getElem_map, List.getElem_map, hs' k hk']
        refine hB _ (fun x hx => hWτ' x (hcomp'.2.1 _ ?_ x hx))
        rw [← hs' k hk']
        exact List.getElem_mem _
      · have he := ih₀ hdead' hlive' hvars' hcl₁ hZ₁ hσwf hσvar
          ((BC.Ty.ArityOk.openLft_iff _ _ 0).mpr ha.2) hwβ₀
        rw [hA₁] at he
        exact (hLEτ γs hlenγ).endLifetimes_left he
      · rw [h₀']
        exact hB _ (fun x hx => hWτ' x (hcomp'.2.2 x (h₀' ▸ hx)))
      · rw [hCσ, ← hmapβ, ← BC.LftVarConstraint.substLifetimes_openBody,
          BC.LftVarConstraint.closed_substLifetimes_iff]
        exact hC
      · have hC'σ : C'.map (fun c => (⟨c.shorter.map (BC.LftVar.rename σ.lft),
            c.longer.map (BC.LftVar.rename σ.lft)⟩ : BC.LftVarConstraint)) =
            BC.LftVarConstraint.substLifetimes g' C' :=
          BC.LftVarConstraint.map_rename_congr C' (fun x hx => (hgσ x
            (fun hxβ => by
              rw [hC'] at hx
              exact BC.LftVarConstraint.not_mem_lifetimes_closeLft hxβ _ hx)
            (hWτ' x (hcomp'.1 x hx))).symm)
        rw [hC'σ, hC', BC.LftOptConstraint.closeBody_substLifetimes_of hidx, hmapβ, hEnd,
          BC.LftVarConstraint.substLifetimes_openFree, hmapβ, ← hCσ]
  | var hτ hτ' =>
      rename_i a
      intro ha hw
      subst hτ; subst hτ'
      simp only [BC.Ty.subst]
      by_cases hmem : a ∈ Δ.names
      · exact BC.Ty.EndLifetimes.refl_of_noLifetime hD
          (BC.Ty.ValidLifetimes.noLifetimeFor_of_closed _ (hvars a) (hcl a)) (hσwf a hmem)
      · rw [BC.RenSubst.toSubst_ty, hσvar a hmem]
        exact .var rfl rfl
  | tuple hτ hτ' hlen hs ih =>
      rename_i τs τs'
      intro ha hw
      subst hτ; subst hτ'
      simp only [BC.Ty.subst]
      refine .tuple rfl rfl (by simpa only [List.length_map] using hlen) ?_
      intro i hi
      have hi' : i < τs.length := by simpa only [List.length_map] using hi
      simpa only [List.getElem_map] using ih i hi' hdead hlive hvars hcl hZ hσwf hσvar (ha.get i
          hi') (BC.Ty.WellFormedLayout.tuple_iff.mp hw _ (List.getElem_mem hi'))
  | adt hτ hτ' hlenα hαs hlen hs ih =>
      rename_i T αs αs' τs τs'
      intro ha hw
      subst hτ; subst hτ'
      obtain ⟨T_d, hd, hlenT, ha⟩ := ha
      simp only [BC.Ty.subst, BC.RenSubst.lftVar_subst_eq, map_ofOpt_rename]
      refine .adt rfl rfl (by simpa only [List.length_map] using hlenα) ?_
        (by simpa only [List.length_map] using hlen) ?_
      · intro i hi
        have hi' : i < αs.length := by simpa only [List.length_map] using hi
        simp only [List.getElem_map, hαs i hi']
        exact endLifetime_subst hdead hlive _
      · intro i hi
        have hi' : i < τs.length := by simpa only [List.length_map] using hi
        simpa only [List.getElem_map] using ih i hi' hdead hlive hvars hcl hZ hσwf hσvar (ha.get i
            hi') ((BC.Ty.WellFormedLayout.adt_iff.mp hw).2.1 _ (List.getElem_mem hi'))
  | cons hτ hτ' hlenτ hsτ hlenυ hsυ ihυ =>
      rename_i T n τs τs' υs υs'
      intro ha hw
      subst hτ; subst hτ'
      obtain ⟨T_d, hd, hlenT, haτ, haυ⟩ := ha
      simp only [BC.Ty.subst]
      refine .cons rfl rfl (by simpa only [List.length_map] using hlenτ) ?_
        (by simpa only [List.length_map] using hlenυ) ?_
      · intro i hi
        have hi' : i < τs.length := by simpa only [List.length_map] using hi
        simpa only [List.getElem_map] using compat_subst_of_closed hD hcl (haτ.get i hi') (hsτ i hi')
      · intro i hi
        have hi' : i < υs.length := by simpa only [List.length_map] using hi
        simpa only [List.getElem_map] using ihυ i hi' hdead hlive hvars hcl hZ hσwf hσvar (haυ.get i
            hi') ((BC.Ty.WellFormedLayout.cons_iff.mp hw).2.2 _ (List.getElem_mem hi'))
  | variants hτ hτ' hlenτ hsτ hV hnone hlenυ hends ih =>
      rename_i T τs τs' V V'
      intro ha hw
      subst hτ; subst hτ'
      obtain ⟨T_d, hd, hlenT, haτ, haV⟩ := ha
      obtain ⟨-, -, hwυ⟩ := BC.Ty.WellFormedLayout.variants_iff.mp hw
      rw [BC.Ty.subst_variants, BC.Ty.subst_variants]
      refine .variants rfl rfl (by simpa only [List.length_map] using hlenτ) ?_
        (by simpa only [List.length_map] using hV) (fun n => ?_) (fun n υs υs' h => ?_)
        (fun n υs υs' h k hk hk' => ?_)
      · intro i hi
        have hi' : i < τs.length := by simpa only [List.length_map] using hi
        simpa only [List.getElem_map] using
          compat_subst_of_closed hD hcl (haτ.get i hi') (hsτ i hi')
      · rw [BC.Variants.lookup_map_optMap_eq_none, BC.Variants.lookup_map_optMap_eq_none]
        exact hnone n
      · obtain ⟨υs₀, h₀, rfl⟩ := BC.Variants.lookup_map_optMap_eq_some.mp h.1
        obtain ⟨υs₀', h₀', rfl⟩ := BC.Variants.lookup_map_optMap_eq_some.mp h.2
        simpa only [List.length_map] using hlenυ n υs₀ υs₀' ⟨h₀, h₀'⟩
      · obtain ⟨υs₀, h₀, rfl⟩ := BC.Variants.lookup_map_optMap_eq_some.mp h.1
        obtain ⟨υs₀', h₀', rfl⟩ := BC.Variants.lookup_map_optMap_eq_some.mp h.2
        have hk₀ : k < υs₀.length := by simpa using hk
        have hk₀' : k < υs₀'.length := by simpa using hk'
        simpa only [List.getElem_map] using
          ih n υs₀ υs₀' ⟨h₀, h₀'⟩ k hk₀ hk₀' hdead hlive hvars hcl hZ hσwf hσvar
            ((BC.Variants.ArityOk_iff.mp haV υs₀ (BC.Variants.lookup_mem h₀)).get k hk₀)
            (hwυ υs₀ (BC.Variants.lookup_mem h₀) _ (List.getElem_mem hk₀))
  | mutBorrowDead hτ hτ' hd hp hc ihp ihc =>
      intro ha hw
      subst hτ; subst hτ'
      simp only [BC.Ty.subst, BC.RenSubst.lftVar_subst_eq, BC.LftVar.map_rename_bind, Option.map_none]
      exact .mutBorrowDead rfl rfl (hdead hd) (ihp hdead hlive hvars hcl hZ hσwf hσvar ha.1 (BC.Ty.WellFormedLayout.mutBorrow_iff.mp hw).2.1)
        (ihc hdead hlive hvars hcl hZ hσwf hσvar ha.2 (BC.Ty.WellFormedLayout.mutBorrow_iff.mp hw).2.2.1)
  | mutBorrowLive hτ hτ' hl hp hc ihp ihc =>
      intro ha hw
      subst hτ; subst hτ'
      simp only [BC.Ty.subst, BC.RenSubst.lftVar_subst_eq, BC.LftVar.map_rename_bind]
      exact .mutBorrowLive rfl rfl (liveNonempty_subst hlive hl) (ihp hdead hlive hvars hcl hZ hσwf
          hσvar ha.1 (BC.Ty.WellFormedLayout.mutBorrow_iff.mp hw).2.1)
        (ihc hdead hlive hvars hcl hZ hσwf hσvar ha.2 (BC.Ty.WellFormedLayout.mutBorrow_iff.mp hw).2.2.1)
  | shrBorrowDead hτ hτ' hd hs ih =>
      intro ha hw
      subst hτ; subst hτ'
      simp only [BC.Ty.subst, BC.RenSubst.lftVar_subst_eq, BC.LftVar.map_rename_bind, Option.map_none]
      exact .shrBorrowDead rfl rfl (hdead hd) (ih hdead hlive hvars hcl hZ hσwf hσvar ha (BC.Ty.WellFormedLayout.shrBorrow_iff.mp hw).1)
  | shrBorrowLive hτ hτ' hl hs ih =>
      intro ha hw
      subst hτ; subst hτ'
      simp only [BC.Ty.subst, BC.RenSubst.lftVar_subst_eq, BC.LftVar.map_rename_bind]
      exact .shrBorrowLive rfl rfl (liveNonempty_subst hlive hl) (ih hdead hlive hvars hcl hZ hσwf
          hσvar ha (BC.Ty.WellFormedLayout.shrBorrow_iff.mp hw).1)
  | mutLoanDead hτ hτ' hd hs ih =>
      intro ha hw
      subst hτ; subst hτ'
      simp only [BC.Ty.subst, BC.RenSubst.lftVar_subst_eq, BC.LftVar.map_rename_bind, Option.map_none]
      exact .mutLoanDead rfl rfl (hdead hd) (ih hdead hlive hvars hcl hZ hσwf hσvar ha (BC.Ty.WellFormedLayout.mutLoan_iff.mp hw).1)
  | mutLoanLive hτ hτ' hl hs ih =>
      intro ha hw
      subst hτ; subst hτ'
      simp only [BC.Ty.subst, BC.RenSubst.lftVar_subst_eq, BC.LftVar.map_rename_bind]
      exact .mutLoanLive rfl rfl (liveNonempty_subst hlive hl) (ih hdead hlive hvars hcl hZ hσwf
          hσvar ha (BC.Ty.WellFormedLayout.mutLoan_iff.mp hw).1)
  | shrLoanDead hτ hτ' hd hs ih =>
      intro ha hw
      subst hτ; subst hτ'
      simp only [BC.Ty.subst, BC.RenSubst.lftVar_subst_eq, BC.LftVar.map_rename_bind, Option.map_none]
      exact .shrLoanDead rfl rfl (hdead hd) (ih hdead hlive hvars hcl hZ hσwf hσvar ha (BC.Ty.WellFormedLayout.shrLoan_iff.mp hw).1)
  | shrLoanLive hτ hτ' hl hs ih =>
      intro ha hw
      subst hτ; subst hτ'
      simp only [BC.Ty.subst, BC.RenSubst.lftVar_subst_eq, BC.LftVar.map_rename_bind]
      exact .shrLoanLive rfl rfl (liveNonempty_subst hlive hl) (ih hdead hlive hvars hcl hZ hσwf
          hσvar ha (BC.Ty.WellFormedLayout.shrLoan_iff.mp hw).1)
  | resLoan hτ hτ' hα hβ hp hc hf ihp ihc ihf =>
      intro ha hw
      subst hτ; subst hτ'
      simp only [BC.Ty.subst, BC.RenSubst.lftVar_subst_eq, BC.LftVar.map_rename_bind]
      exact .resLoan rfl rfl
        ((congrArg (Option.map σ.lft) hα).trans (endLifetime_subst hdead hlive _))
        ((congrArg (Option.map σ.lft) hβ).trans (endLifetime_subst hdead hlive _))
        (ihp hdead hlive hvars hcl hZ hσwf hσvar ha.1 (BC.Ty.WellFormedLayout.resLoan_iff.mp hw).2.2.1) (ihc hdead hlive hvars hcl hZ hσwf hσvar
            ha.2.1 (BC.Ty.WellFormedLayout.resLoan_iff.mp hw).2.2.2.1) (ihf hdead hlive hvars hcl hZ hσwf hσvar ha.2.2 (BC.Ty.WellFormedLayout.resLoan_iff.mp hw).2.2.2.2.1)
  | resBorrow hτ hτ' hα hβ hp hf ihp ihf =>
      intro ha hw
      subst hτ; subst hτ'
      simp only [BC.Ty.subst, BC.RenSubst.lftVar_subst_eq, BC.LftVar.map_rename_bind]
      exact .resBorrow rfl rfl
        ((congrArg (Option.map σ.lft) hα).trans (endLifetime_subst hdead hlive _))
        ((congrArg (Option.map σ.lft) hβ).trans (endLifetime_subst hdead hlive _))
        (ihp hdead hlive hvars hcl hZ hσwf hσvar ha.1 (BC.Ty.WellFormedLayout.resBorrow_iff.mp hw).2.1) (ihf hdead hlive hvars hcl hZ hσwf hσvar
            ha.2 (BC.Ty.WellFormedLayout.resBorrow_iff.mp hw).2.2.1)
  | box hτ hτ' hs ih =>
      intro ha hw
      subst hτ; subst hτ'
      simp only [BC.Ty.subst]
      exact .box rfl rfl (ih hdead hlive hvars hcl hZ hσwf hσvar ha (BC.Ty.WellFormedLayout.box_iff.mp hw))
  | bot hτ hτ' hc =>
      intro ha hw
      subst hτ; subst hτ'
      simp only [BC.Ty.subst]
      exact .bot rfl rfl (compat_subst_of_closed hD hcl ha hc)

end BorrowCheck.LLBCA.Call

end
