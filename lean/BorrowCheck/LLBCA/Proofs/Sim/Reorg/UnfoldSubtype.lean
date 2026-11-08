module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldSubtype
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.LayoutArgs
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HiddenTransport
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Body.Operations.BodyPathWellFormed

attribute [local semireducible] BorrowCheck.LLBCA.Env.wfCtx

/-!
# The BC subtyping that ends a reveal

After the normalization of a reveal (Reorg-SubstLifetimes with a permutation `ρ` fixing the
lifetimes of `Γ`) and the plain unfold, the LLBCα view differs from BC's result in two ways
only: the layout annotations renamed by `ρ` (BC's views only mention lifetimes of `Γ`, which
`ρ` fixes, outside their layout annotations), and the fields at the unfolded place, which have
the declared field types only up to subtyping. This module provides the BC facts used to
relate them by BC Reorg-Subtype.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

private theorem optRename_agree {f g : Lifetime → Lifetime} {x : Option BC.LftVar}
    (h : ∀ a ∈ BC.LftVar.freeLifetimes x, f a = g a) :
    x.map (BC.LftVar.rename f) = x.map (BC.LftVar.rename g) := by
  rcases x with _ | ⟨a⟩ | ⟨b⟩
  · rfl
  · simp only [Option.map_some, BC.LftVar.rename,
      h a (by simp [BC.LftVar.freeLifetimes, BC.LftVar.toFree?])]
  · rfl

private theorem mem_lifetimes_foldl {τs : List BC.Value} {τ : BC.Value} (hτ : τ ∈ τs)
    {a : Lifetime} (ha : a ∈ τ.lifetimes) :
    a ∈ τs.foldl (fun acc τ => acc ∪ τ.lifetimes) ∅ :=
  mem_foldl_union_lifetimes.mpr (.inr ⟨τ, hτ, ha⟩)

private theorem compat_substLifetimes_agree {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {τ : BC.Value}
    (h : τ.WellFormedLayout D Δ) (f g : Lifetime → Lifetime) :
    BC.Compat D (τ.substLifetimes f) (τ.substLifetimes g) :=
  BC.Compat.trans (BC.Compat.symm (h.compat_substLifetimes f)) (h.compat_substLifetimes g)

/-- **Two renamings agreeing on the lifetimes of a type outside its layout annotations give
    layout-equivalent types.** -/
theorem BC.Value.layoutEquivalent_substLifetimes_agree {D : BC.DeclCtx} (hD : D.WellFormed)
    {Δ : BC.TyVarCtx} : ∀ (N : Nat) (τ : BC.Value), τ.size < N → τ.WellFormedLayout D Δ →
      ∀ f g : Lifetime → Lifetime, (∀ a ∈ τ.lifetimes, f a = g a) →
      BC.Value.LayoutEquivalent D (τ.substLifetimes f) (τ.substLifetimes g)
  | 0, _, hs, _, _, _, _ => absurd hs (Nat.not_lt_zero _)
  | N + 1, τ, hs, hw, f, g, hfg => by
      have ih := BC.Value.layoutEquivalent_substLifetimes_agree hD (Δ := Δ) N
      cases hw with
      | lit hv =>
          subst hv
          simp only [BC.Value.substLifetimes]
          exact .refl rfl
      | var hv _ =>
          subst hv
          simp only [BC.Value.substLifetimes]
          exact .refl rfl
      | symbolic hv =>
          subst hv
          simp only [BC.Value.substLifetimes]
          exact .refl rfl
      | tuple hv hτs =>
          subst hv
          simp only [BC.Value.substLifetimes]
          refine .tuple rfl rfl (by simp) (fun i hi => ?_)
          simp only [List.length_map] at hi
          simp only [List.getElem_map]
          have hm := List.getElem_mem hi
          have hsz := BC.Values.size_getElem_lt hi
          simp only [BC.Value.size] at hs
          exact ih _ (by omega) (hτs _ hm) f g fun a ha =>
            hfg a (by simpa only [BC.Value.lifetimes] using mem_lifetimes_foldl hm ha)
      | @adt _ T αs τs T_d hv hT _ _ hτs =>
          subst hv
          simp only [BC.Value.substLifetimes]
          have hα : (αs.map BC.LftVar.ofOpt).map (fun α => α.map (BC.LftVar.rename f)) =
              (αs.map BC.LftVar.ofOpt).map (fun α => α.map (BC.LftVar.rename g)) := by
            apply List.map_congr_left
            intro x hx
            apply optRename_agree
            intro a ha
            apply hfg a
            simp only [BC.Value.lifetimes, Finset.mem_union]
            left
            simp only [List.mem_toFinset, List.mem_flatMap]
            exact ⟨x, hx, by simpa [BC.LftVar.freeLifetimes] using ha⟩
          rw [hα]
          refine .adt rfl rfl hT (by simp) (fun i hi => ?_)
          simp only [List.length_map] at hi
          simp only [List.getElem_map]
          have hm := List.getElem_mem hi
          have hsz := BC.Values.size_getElem_lt hi
          simp only [BC.Value.size] at hs
          exact ih _ (by omega) (hτs _ hm) f g fun a ha => hfg a (by
            simp only [BC.Value.lifetimes, Finset.mem_union]
            exact .inr (mem_lifetimes_foldl hm ha))
      | cons hv hτs _ _ _ _ _ hυs =>
          subst hv
          simp only [BC.Value.substLifetimes]
          refine .cons rfl rfl (by simp) (fun i hi => ?_) (by simp) (fun i hi => ?_)
          · simp only [List.length_map] at hi
            simp only [List.getElem_map]
            exact compat_substLifetimes_agree (hτs _ (List.getElem_mem hi)) f g
          · simp only [List.length_map] at hi
            simp only [List.getElem_map]
            have hm := List.getElem_mem hi
            have hsz := BC.Values.size_getElem_lt hi
            simp only [BC.Value.size] at hs
            exact ih _ (by omega) (hυs _ hm) f g fun a ha =>
              hfg a (by simpa only [BC.Value.lifetimes] using mem_lifetimes_foldl hm ha)
      | box hv h =>
          subst hv
          simp only [BC.Value.substLifetimes]
          simp only [BC.Value.size] at hs
          exact .box rfl rfl (ih _ (by omega) h f g fun a ha => hfg a (by
            simpa only [BC.Value.lifetimes] using ha))
      | mutBorrow hv _ hp hc =>
          subst hv
          simp only [BC.Value.substLifetimes]
          simp only [BC.Value.size] at hs
          simp only [BC.Value.lifetimes, Finset.mem_union] at hfg
          rw [optRename_agree fun a ha => hfg a (.inl (.inl ha))]
          exact .mutBorrow rfl rfl (ih _ (by omega) hp f g fun a ha => hfg a (.inl (.inr ha)))
            (ih _ (by omega) hc f g fun a ha => hfg a (.inr ha))
      | shrBorrow hv h =>
          subst hv
          simp only [BC.Value.substLifetimes]
          simp only [BC.Value.size] at hs
          simp only [BC.Value.lifetimes, Finset.mem_union] at hfg
          rw [optRename_agree fun a ha => hfg a (.inl ha)]
          exact .shrBorrow rfl rfl (ih _ (by omega) h f g fun a ha => hfg a (.inr ha))
      | mutLoan hv h =>
          subst hv
          simp only [BC.Value.substLifetimes]
          simp only [BC.Value.size] at hs
          simp only [BC.Value.lifetimes, Finset.mem_union] at hfg
          rw [optRename_agree fun a ha => hfg a (.inl ha)]
          exact .mutLoan rfl rfl (ih _ (by omega) h f g fun a ha => hfg a (.inr ha))
      | shrLoan hv h =>
          subst hv
          simp only [BC.Value.substLifetimes]
          simp only [BC.Value.size] at hs
          simp only [BC.Value.lifetimes, Finset.mem_union] at hfg
          rw [optRename_agree fun a ha => hfg a (.inl ha)]
          exact .shrLoan rfl rfl (ih _ (by omega) h f g fun a ha => hfg a (.inr ha))
      | resBorrow hv _ hp hf =>
          subst hv
          simp only [BC.Value.substLifetimes]
          simp only [BC.Value.size] at hs
          simp only [BC.Value.lifetimes, Finset.mem_union] at hfg
          rw [optRename_agree fun a ha => hfg a (.inl (.inl (.inl ha))),
            optRename_agree fun a ha => hfg a (.inl (.inr ha))]
          exact .resBorrow rfl rfl
            (ih _ (by omega) hp f g fun a ha => hfg a (.inl (.inl (.inr ha))))
            (ih _ (by omega) hf f g fun a ha => hfg a (.inr ha))
      | resLoan hv _ _ hp hc hf =>
          subst hv
          simp only [BC.Value.substLifetimes]
          simp only [BC.Value.size] at hs
          simp only [BC.Value.lifetimes, Finset.mem_union] at hfg
          rw [optRename_agree fun a ha => hfg a (.inl (.inl (.inl (.inl ha)))),
            optRename_agree fun a ha => hfg a (.inl (.inr ha))]
          exact .resLoan rfl rfl
            (ih _ (by omega) hp f g fun a ha => hfg a (.inl (.inl (.inl (.inr ha)))))
            (ih _ (by omega) hc f g fun a ha => hfg a (.inl (.inl (.inr ha))))
            (ih _ (by omega) hf f g fun a ha => hfg a (.inr ha))
      | bot hv h =>
          subst hv
          simp only [BC.Value.substLifetimes]
          exact .bot rfl rfl (compat_substLifetimes_agree h f g)
      | ifThenElse hv _ h₀ h₁ =>
          subst hv
          simp only [BC.Value.substLifetimes]
          simp only [BC.Value.size] at hs
          simp only [BC.Value.lifetimes, Finset.mem_union] at hfg
          exact .ifThenElse rfl rfl (ih _ (by omega) h₀ f g fun a ha => hfg a (.inl ha))
            (ih _ (by omega) h₁ f g fun a ha => hfg a (.inr ha))
      | @fnPtr _ n C τs τ₀ βs hv hlenβ hC hτs hτ =>
          subst hv
          have hwfn : (BC.Value.fnPtr n C τs τ₀).WellFormedLayout D Δ :=
            .fnPtr rfl hlenβ hC hτs hτ
          simp only [BC.Value.size] at hs
          simp only [BC.Value.lifetimes, Finset.mem_union] at hfg
          have hCeq : C.map (fun c => (⟨c.shorter.map (BC.LftVar.rename f),
                c.longer.map (BC.LftVar.rename f)⟩ : BC.LftVarConstraint)) =
              C.map (fun c => (⟨c.shorter.map (BC.LftVar.rename g),
                c.longer.map (BC.LftVar.rename g)⟩ : BC.LftVarConstraint)) := by
            apply List.map_congr_left
            intro c hc
            have hsub : BC.LftVar.freeLifetimes c.shorter ∪ BC.LftVar.freeLifetimes c.longer ⊆
                BC.LftVarConstraint.lifetimes C := by
              intro a ha
              unfold BC.LftVarConstraint.lifetimes
              simp only [Finset.union_assoc]
              exact (BorrowCheck.mem_foldl_union _ C ∅ a).mpr (.inr ⟨c, hc, ha⟩)
            rw [optRename_agree fun a ha =>
                hfg a (.inl (.inl (hsub (Finset.mem_union_left _ ha)))),
              optRename_agree fun a ha =>
                hfg a (.inl (.inl (hsub (Finset.mem_union_right _ ha))))]
          simp only [BC.Value.substLifetimes]
          rw [hCeq]
          set C' := C.map (fun c => (⟨c.shorter.map (BC.LftVar.rename g),
            c.longer.map (BC.LftVar.rename g)⟩ : BC.LftVarConstraint)) with hC'
          obtain ⟨ζs, hlenζ, hnd, hfr⟩ := BC.Lifetime.exists_fresh_list
            ((BC.Value.fnPtr n C τs τ₀).allLifetimes ∪
              ((BC.Value.fnPtr n C' (τs.map (BC.Value.substLifetimes f))
                (τ₀.substLifetimes f)).allLifetimes ∪
              (BC.Value.fnPtr n C' (τs.map (BC.Value.substLifetimes g))
                (τ₀.substLifetimes g)).allLifetimes)) n
          have hcomp : ∀ x, (x ∈ τs ∨ x = τ₀) → ∀ a ∈ x.allLifetimes,
              a ∈ (BC.Value.fnPtr n C τs τ₀).allLifetimes := by
            intro x hx a ha
            simp only [BC.Value.allLifetimes, Finset.mem_union]
            rcases hx with hx | rfl
            · exact .inl (.inr (BC.Values.mem_foldl_allLifetimes hx ha))
            · exact .inr ha
          have hopen : ∀ (h : Lifetime → Lifetime) (x : BC.Value),
              (∀ a ∈ x.allLifetimes, a ∉ ζs) →
              (x.substLifetimes h).openBody (ζs.map some) =
                (x.openBody (ζs.map some)).substLifetimes
                  (fun a => if a ∈ ζs then a else h a) := by
            intro h x hx
            rw [BC.Value.substLifetimes_openBody]
            have hmap : ζs.map (fun a => if a ∈ ζs then a else h a) = ζs := by
              conv_rhs => rw [← List.map_id ζs]
              exact List.map_congr_left fun a ha => by simp [ha]
            rw [hmap, BC.Value.substLifetimes_congr (f := fun a => if a ∈ ζs then a else h a)
              (g := h) x
              (fun a ha => by simp [hx a ha])]
          obtain ⟨-, hτsζ, hτζ⟩ := BC.Value.WellFormedLayout.fnPtr_at hD hwfn hlenζ
          have hcase : ∀ x, (x ∈ τs ∨ x = τ₀) → x.size < N →
              (x.openBody (ζs.map some)).WellFormedLayout D Δ →
              BC.Value.LayoutEquivalent D ((x.substLifetimes f).openBody (ζs.map some))
                ((x.substLifetimes g).openBody (ζs.map some)) := by
            intro x hxm hsz hwx
            have hxζ : ∀ a ∈ x.allLifetimes, a ∉ ζs := fun a ha hz =>
              hfr a hz (Finset.mem_union_left _ (hcomp x hxm a ha))
            rw [hopen f x hxζ, hopen g x hxζ]
            refine ih _ (by rw [BC.Value.size_openBody]; exact hsz) hwx _ _ (fun a ha => ?_)
            simp only [BC.Value.openBody] at ha
            by_cases hz : a ∈ ζs
            · simp [hz]
            · rcases ((BC.Value.mem_lifetimes_openLft ζs x 0 a).2 ha) with ha | ha
              · have hfa : f a = g a := by
                  rcases hxm with hxm | rfl
                  · exact hfg a (.inl (.inr (mem_lifetimes_foldl hxm ha)))
                  · exact hfg a (.inr ha)
                simp [hz, hfa]
              · exact absurd ha hz
          refine BC.Value.LayoutEquivalent.fnPtr_fresh (by simp) ζs hlenζ hnd
            (fun a hz hm => hfr a hz (Finset.mem_union_right _ hm)) (fun i hi => ?_) ?_
          · simp only [List.length_map] at hi
            simp only [List.getElem_map]
            have hm := List.getElem_mem hi
            have hsz := BC.Values.size_lt_of_mem hm
            exact hcase _ (.inl hm) (by omega) (hτsζ _ hm)
          · exact hcase _ (.inr rfl) (by omega) hτζ

/-- A BC write along a path does not depend on the written value. -/
theorem bcWrite_exists {v a b o : BC.Value} {P : BC.PathElems} (h : BC.Write v P a o) :
    ∃ o', BC.Write v P b o' := by
  induction h with
  | base hp _ => exact ⟨b, .base hp rfl⟩
  | derefBox hv hp _ _ ih =>
      obtain ⟨o', h'⟩ := ih
      exact ⟨_, .derefBox hv hp rfl h'⟩
  | derefMutBorrow hv hp _ _ ih =>
      obtain ⟨o', h'⟩ := ih
      exact ⟨_, .derefMutBorrow hv hp rfl h'⟩
  | mutLoan hv hp _ _ ih =>
      obtain ⟨o', h'⟩ := ih
      exact ⟨_, .mutLoan hv hp rfl h'⟩
  | derefShrBorrow hv hp _ _ ih =>
      obtain ⟨o', h'⟩ := ih
      exact ⟨_, .derefShrBorrow hv hp rfl h'⟩
  | shrLoan hv hp _ _ ih =>
      obtain ⟨o', h'⟩ := ih
      exact ⟨_, .shrLoan hv hp rfl h'⟩
  | resLoan hv hp _ _ ih =>
      obtain ⟨o', h'⟩ := ih
      exact ⟨_, .resLoan hv hp rfl h'⟩
  | fieldTuple hv hg hp _ _ ih =>
      obtain ⟨o', h'⟩ := ih
      exact ⟨_, .fieldTuple hv hg hp rfl h'⟩
  | fieldCons hv hg hp _ _ ih =>
      obtain ⟨o', h'⟩ := ih
      exact ⟨_, .fieldCons hv hg hp rfl h'⟩

/-- A BC environment write does not depend on the written value. -/
theorem bcEnvWrite_exists {Ω Ω' : BC.Env} {π : BC.Path} {a : BC.Value} (b : BC.Value)
    (h : BC.EnvWrite Ω π a Ω') : ∃ Ω'', BC.EnvWrite Ω π b Ω'' := by
  cases h with
  | base hl hw _ =>
      obtain ⟨o', h'⟩ := bcWrite_exists (b := b) hw
      exact ⟨_, .base hl h' rfl⟩

/-- BC environment subtyping is transitive. -/
theorem bcEnvSubtype_trans {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {Ω₀ Ω₁ Ω₂ : BC.Env} (h₀ : BC.EnvSubtype D Δ Γ Ω₀ Ω₁) (h₁ : BC.EnvSubtype D Δ Γ Ω₁ Ω₂) :
    BC.EnvSubtype D Δ Γ Ω₀ Ω₂ := by
  unfold BC.EnvSubtype at *
  generalize Ω₀.bindings = ps at *
  generalize Ω₁.bindings = qs at *
  generalize Ω₂.bindings = rs at *
  induction h₀ generalizing rs with
  | nil =>
      cases h₁ with
      | nil => exact .nil
  | cons hpq _ ih =>
      cases h₁ with
      | cons hqr hrest =>
          exact .cons ⟨hpq.1.trans hqr.1, BC.Subtype.trans hpq.2 hqr.2⟩ (ih _ hrest)

/-- Layout-equivalent well-formed environments are subtypes of each other. -/
theorem bcEnvSubtype_of_layoutEquivalent {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : BC.Env} (hD : D.WellFormed) (h : BC.Env.LayoutEquivalent D Ω Ω')
    (hw : ∀ p ∈ Ω.bindings, p.2.WellFormed D Δ) (hw' : ∀ p ∈ Ω'.bindings, p.2.WellFormed D Δ) :
    BC.EnvSubtype D Δ Γ Ω Ω' := by
  unfold BC.Env.LayoutEquivalent BC.EnvSubtype at *
  generalize Ω.bindings = ps at *
  generalize Ω'.bindings = qs at *
  induction h with
  | nil => exact .nil
  | @cons p q ps qs hpq _ ih =>
      exact .cons ⟨hpq.1, (hpq.2.subtype hD Δ Γ ∅ (hw p (List.mem_cons_self ..))
        (hw' q (List.mem_cons_self ..))).1⟩
        (ih (fun r hr => hw r (List.mem_cons_of_mem _ hr))
          (fun r hr => hw' r (List.mem_cons_of_mem _ hr)))

/-- A constructor application of the declared field types is compatible with its ADT type. -/
theorem bcCons_adt_compat {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {T : String} {T_d : BC.TypeDecl}
    {αs : List (Option BC.Lifetime)} {ts : List BC.Value} {n : Nat}
    {γs : List (Option BC.Lifetime)}
    (hD : D.WellFormed) (hd : D.HasTypeDecl T T_d) (hn : n < T_d.constructors.length)
    (hw : (BC.Value.adt T (αs.map BC.LftVar.ofOpt) ts).WellFormedV D Δ) :
    BC.Compat D (.cons T n ts (T_d.fieldTypes n αs ts γs))
      (.adt T (αs.map BC.LftVar.ofOpt) ts) := by
  obtain ⟨⟨U_d, hu, hα, hτ⟩, hargs, -⟩ := BC.Value.WellFormedV.adt_iff.mp hw
  have hU := hd.unique hu
  subst U_d
  have hc : ∀ τ ∈ ts, τ.Closed := fun τ hτ' => (hargs τ hτ').1
  refine .consAdt rfl rfl hd (by simpa only [List.length_map] using hα.symm) rfl
    (fun _ _ => .refl rfl) hn rfl (by simp [BC.TypeDecl.fieldTypes]) (fun k hk => ?_)
  exact BC.TypeDecl.fieldTypes_compatRec hD hd hw.2 hw.2 rfl hc hc k
    (by simpa [BC.TypeDecl.fieldTypes] using hk) (by simpa [BC.TypeDecl.fieldTypes] using hk)

end BorrowCheck.LLBCA
