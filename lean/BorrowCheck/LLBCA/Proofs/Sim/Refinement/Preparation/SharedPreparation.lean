module

public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Cyclic.CyclicViews
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Initial.InitialViewConstruction
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Constructors.ConstructorViewFrozen
public import BorrowCheck.LLBCA.Refinement
public import BorrowCheck.LLBCA.Proofs.RawRepresentationWrites
public import BorrowCheck.LLBCA.Proofs.StrongToWeak
public import BorrowCheck.LLBCA.Proofs.WfCtxP2
public import BorrowCheck.LLBCA.Proofs.WfCtxP3

@[expose] public section

namespace BorrowCheck.LLBCA

theorem CurrentViewSpine.read {Γ : BC.LftCtx} {v w : Value} {Pi : PathElems}
    (h : CurrentViewSpine Γ v Pi w) : Read v Pi w := by
  induction Pi generalizing v with
  | nil => exact .base rfl h.symm
  | cons e Pi ih =>
      cases v with
      | box v =>
          cases e with
          | deref => exact .derefBox rfl rfl (ih h)
          | var | loan | cycle | bot | field | ifThenElse => cases h
      | mutBorrow ℓ α₀ α τ v =>
          cases e with
          | deref => exact .derefMutBorrow rfl rfl (ih h)
          | var | loan | cycle | bot | field | ifThenElse => cases h
      | shrLoan vis ℓ α v =>
          cases e with
          | loan => exact .shrLoan rfl rfl (ih h)
          | var | deref | cycle | bot | field | ifThenElse => cases h
      | fakeMutLoan α v =>
          cases e with
          | loan => exact .fakeMutLoan rfl rfl (ih h.2)
          | var | deref | cycle | bot | field | ifThenElse => cases h
      | tuple vs =>
          cases e with
          | field i =>
              obtain ⟨hi, h⟩ := h
              exact .fieldTuple rfl (List.getElem?_eq_getElem hi) rfl (ih h)
          | var | deref | loan | cycle | bot | ifThenElse => cases h
      | adt T n cons αs τs vs =>
          cases cons with
          | false =>
              cases e with
              | var | deref | loan | cycle | bot | field | ifThenElse => cases h
          | true =>
              cases e with
              | field i =>
                  obtain ⟨hi, h⟩ := h
                  exact .fieldAdt rfl (List.getElem?_eq_getElem hi) rfl (ih h)
              | var | deref | loan | cycle | bot | ifThenElse => cases h
      | lit q l | var x v | mutLoan vis ℓ α₀ α τ_f τs
      | deadMutBorrow α τ_p τ_c v | cyclicMutLoan vis ℓ Α_c α τ_f τs
      | cyclicMutBorrow ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c v | virtualMutLoan α₀ α v τ_f τs
      | pinnedMutBorrow ℓ α₀ β_c τ_p_0 τ_p τ_c v
      | shrBorrow ℓ α₀ τ₀ α τ | deadShrBorrow α τ v | bot v τ
      | ifThenElse s b v τ_i_0 τ | fnPtr | variants =>
          cases e with
          | var | deref | loan | cycle | bot | field | ifThenElse => cases h
      | resLoan | resBorrow | activatedResLoan | activatedResBorrow | cyclicResLoan
      | cyclicResBorrow =>
          cases e with
          | var | deref | loan | cycle | bot | field | ifThenElse => cases h

/-- A checked binding step embeds into whole-environment refinement. -/
theorem DirectRefine.toRaw {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} (h : DirectRefine D Δ Γ Ω Ω') (hD : D.WellFormed)
    (hw : ∀ p ∈ Ω.bindings, p.2.WeakWellFormed D Δ) :
    RawRefine D Δ Γ Ω Ω' := by
  cases h with
  | physical hlook hsub _ _ hcheck hwrite =>
      have he := hwrite.det (.base hlook (.base rfl rfl) rfl)
      subst Ω'
      exact .subtype (EnvSubtype.update_lookup_hctx hlook hsub)
  | initial hlook hread hs hsupport hwrite hcheck henv =>
      obtain ⟨b, old, hl, hnew, hrest⟩ := hcheck
      have hsb := hnew.read_at hwrite.readback
      simp only [Value.WellFormed] at hsb
      obtain ⟨b₀, hb₀⟩ := Env.mem_bindings_of_lookup hlook
      have hrepr := hwrite.raw_repr (hw _ hb₀) hread
        (.shrBorrow rfl (hs.toCompatRec hD hsb.2.2.1.toL).symm (.refl) rfl)
      have he := henv.det (.base hlook (.base rfl rfl) rfl)
      subst Ω'
      exact .eqModComp (EnvEqModComp.update hw hlook hrepr)
  | current hlook hspine hlive hsupport hs hwrite hcheck henv =>
      obtain ⟨b, old, hl, hnew, hrest⟩ := hcheck
      have hsb := hnew.read_at hwrite.readback
      simp only [Value.WellFormed] at hsb
      obtain ⟨b₀, hb₀⟩ := Env.mem_bindings_of_lookup hlook
      have hrepr := hwrite.raw_repr (hw _ hb₀) hspine.read
        (.shrBorrow rfl (.refl) (hs.toCompatRec hD hsb.2.2.2.toL).symm rfl)
      have he := henv.det (.base hlook (.base rfl rfl) rfl)
      subst Ω'
      exact .eqModComp (EnvEqModComp.update hw hlook hrepr)
  | cyclic hlook hrepr hcheck hpairs hob hinit hwrite =>
      obtain ⟨b, old, hl, hnew, hrest⟩ := hcheck
      have he := hwrite.det (.base hlook (.base rfl rfl) rfl)
      subst Ω'
      obtain ⟨b₀, hb₀⟩ := Env.mem_bindings_of_lookup hlook
      exact .eqModComp (EnvEqModComp.update hw hlook (hrepr.toRaw hD (hw _ hb₀) hnew))

theorem Refine.toRaw {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} (h : Refine D Δ Γ Ω Ω') (hD : D.WellFormed)
    (hinv : Env.SimInvariant D Δ Γ [] Ω) :
    RawRefine D Δ Γ Ω Ω' := by
  revert hinv
  induction h with
  | refl he => intro hinv; exact .refl he
  | step hd ht ih =>
      intro hinv
      have hwf := hinv.core.1
      simp only [Env.consAnonList_nil] at hwf
      exact .trans (hd.toRaw hD (fun p hp => (hwf.bindingsWf p hp).weak hD))
        (ih (hd.preserves hinv))

theorem Env.InitialViews.trans
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γw : BC.LftCtx} {Ω Ω₁ Ω₂ : Env}
    (hD : D.WellFormed) (h : Env.InitialViews D Δ Γ Ω Ω₁)
    (h' : Env.InitialViews D Δ Γ Ω₁ Ω₂)
    (hw : ∀ p ∈ Ω₂.bindings, p.2.WellFormed D Δ Γw ∅ false) :
    Env.InitialViews D Δ Γ Ω Ω₂ := by
  intro i
  have hleft := h i
  have hright := h' i
  cases hs : Ω.bindings[i]? with
  | none =>
      rw [hs] at hleft
      cases hm : Ω₁.bindings[i]? with
      | some mid =>
          rw [hm] at hleft
          cases hleft
      | none =>
          rw [hm] at hright
          exact hright
  | some v =>
      rw [hs] at hleft
      cases hm : Ω₁.bindings[i]? with
      | none =>
          rw [hm] at hleft
          cases hleft
      | some mid =>
          rw [hm] at hleft hright
          cases he : Ω₂.bindings[i]? with
          | none =>
              rw [he] at hright
              cases hright
          | some w =>
              rw [he] at hright
              cases hleft with
              | some hvm =>
                  cases hright with
                  | some hmw =>
                      exact .some ⟨hvm.1.trans hmw.1,
                        hvm.2.trans hD hmw.2 (hw w (List.mem_of_getElem? he))⟩

theorem Env.InitialViews.update_both
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    {i : Nat} {b b' : Binder} {old old' v w : Value}
    (h : Env.InitialViews D Δ Γ Ω Ω')
    (hget : Ω.bindings[i]? = some (b, old))
    (hget' : Ω'.bindings[i]? = some (b', old'))
    (hnew : LLBCA.InitialViews D Δ Γ v w) :
    Env.InitialViews D Δ Γ (Ω.update i v) (Ω'.update i w) := by
  have hbind := h i
  rw [hget, hget'] at hbind
  cases hbind with
  | some hb =>
      intro j
      rw [Env.bindings_update Ω i v hget, Env.bindings_update Ω' i w hget']
      by_cases hij : i = j
      · subst j
        have hi := (List.getElem?_eq_some_iff.mp hget).1
        have hi' := (List.getElem?_eq_some_iff.mp hget').1
        have hs : (Ω.bindings.set i (b, v))[i]? = some (b, v) := by simp [hi]
        have hs' : (Ω'.bindings.set i (b', w))[i]? = some (b', w) := by simp [hi']
        rw [hs, hs']
        exact .some ⟨hb.1, hnew⟩
      · have hs : (Ω.bindings.set i (b, v))[j]? = Ω.bindings[j]? := by simp [hij]
        have hs' : (Ω'.bindings.set i (b', w))[j]? = Ω'.bindings[j]? := by simp [hij]
        rw [hs, hs']
        exact h j

/-- The original selected environment write has a corresponding write after
    preparation, with related complete outputs, not just equal leaf images. -/
theorem Env.InitialViews.write
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' out : Env}
    {π : Path} {v w : Value}
    (h : Env.InitialViews D Δ Γ Ω Ω')
    (hnew : LLBCA.InitialViews D Δ Γ v w)
    (hw : EnvWrite Ω π v out) :
    ∃ out', EnvWrite Ω' π w out' ∧ Env.InitialViews D Δ Γ out out' := by
  cases hw with
  | @base root target hlook hw heq =>
      subst out
      obtain ⟨root', hlook', hroot⟩ := h.lookup hlook
      obtain ⟨target', hw', htarget⟩ := hroot.write hnew hw
      refine ⟨Ω'.update π.pos target', .base hlook' hw' rfl, ?_⟩
      obtain ⟨⟨b, old⟩, hget, heq⟩ := Option.map_eq_some_iff.mp hlook
      simp only at heq
      subst old
      obtain ⟨⟨b', old'⟩, hget', heq'⟩ := Option.map_eq_some_iff.mp hlook'
      simp only at heq'
      subst old'
      exact h.update_both hget hget' htarget

/-- A checked refinement step keeps the hidden list of the environment. -/
theorem DirectRefine.hidden_eq {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} (h : DirectRefine D Δ Γ Ω Ω') : Ω'.hidden = Ω.hidden := by
  cases h with
  | physical hlook _ _ _ hcheck hw =>
      rw [hw.root_eq hlook]
      exact hcheck.hidden_eq hlook
  | initial hlook _ _ _ _ hcheck hw =>
      rw [hw.root_eq hlook]
      exact hcheck.hidden_eq hlook
  | current hlook _ _ _ _ _ hcheck hw =>
      rw [hw.root_eq hlook]
      exact hcheck.hidden_eq hlook
  | cyclic hlook _ hcheck _ _ _ hw =>
      rw [hw.root_eq hlook]
      exact hcheck.hidden_eq hlook

/-- Checked refinement keeps the hidden list of the environment. -/
theorem Refine.hidden_eq {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} (h : Refine D Δ Γ Ω Ω') : Ω'.hidden = Ω.hidden := by
  induction h with
  | refl he => rw [he]
  | step hd _ ih => exact ih.trans hd.hidden_eq

/-- A checked refinement step keeps `Γ^Ω`: each step keeps the anchor pairs of the replaced
    binding (subtyping keeps them, a shared-borrow write has none, and a cyclic representation
    relates the folds of a well-formed target to folds of the source). -/
theorem DirectRefine.hctx_eq {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} (h : DirectRefine D Δ Γ Ω Ω') (hD : D.WellFormed) :
    Env.hctx Γ Ω' = Env.hctx Γ Ω := by
  cases h with
  | physical hlook hsub _ _ hcheck hw =>
      rw [hw.root_eq hlook]
      exact hcheck.hctx_eq hlook fun p => by rw [Subtype.anchorList_eq hsub]
  | initial hlook hread _ _ hwrite hcheck hw =>
      rw [hw.root_eq hlook]
      exact hcheck.hctx_eq hlook fun p => (hwrite.anchorList_perm fun r hr => by
        rw [Read.det hr hread]; exact .refl _).mem_iff
  | current hlook hspine _ _ _ hwrite hcheck hw =>
      rw [hw.root_eq hlook]
      exact hcheck.hctx_eq hlook fun p => (hwrite.anchorList_perm fun r hr => by
        rw [Read.det hr hspine.read_target]; exact .refl _).mem_iff
  | cyclic hlook hrel hcheck _ _ _ hw =>
      rw [hw.root_eq hlook]
      obtain ⟨-, -, -, hwfv, -⟩ := id hcheck
      exact hcheck.hctx_eq hlook (hrel.anchorList_iff hD hwfv)

/-- Checked refinement keeps `Γ^Ω`. -/
theorem Refine.hctx_eq {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} (h : Refine D Δ Γ Ω Ω') (hD : D.WellFormed) :
    Env.hctx Γ Ω' = Env.hctx Γ Ω := by
  induction h with
  | refl he => rw [he]
  | step hd _ ih => exact ih.trans (hd.hctx_eq hD)

/-- A checked refinement step keeps `upConstraints`. -/
theorem DirectRefine.upConstraints_eq {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} (h : DirectRefine D Δ Γ Ω Ω') : Ω'.upConstraints = Ω.upConstraints := by
  cases h with
  | physical _ _ _ _ _ hw =>
      cases hw with | base _ _ hΩ => subst hΩ; exact Env.upConstraints_update _ _ _
  | initial _ _ _ _ _ _ hw =>
      cases hw with | base _ _ hΩ => subst hΩ; exact Env.upConstraints_update _ _ _
  | current _ _ _ _ _ _ _ hw =>
      cases hw with | base _ _ hΩ => subst hΩ; exact Env.upConstraints_update _ _ _
  | cyclic _ _ _ _ _ _ hw =>
      cases hw with | base _ _ hΩ => subst hΩ; exact Env.upConstraints_update _ _ _

/-- Checked refinement keeps `upConstraints`. -/
theorem Refine.upConstraints_eq {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} (h : Refine D Δ Γ Ω Ω') : Ω'.upConstraints = Ω.upConstraints := by
  induction h with
  | refl he => rw [he]
  | step hd _ ih => exact ih.trans hd.upConstraints_eq

/-- A finite checked preparation retains runtime structure and every initial
    annotation's decreasing relation, as well as the actual frame boundary.
    Invariant preservation follows from the checked refinement, not a target
    invariant assumed as part of a semantic generator. -/
structure InitialPreparation (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx)
    (Ω Ω' : Env) : Prop where
  refinement : Refine D Δ Γ Ω Ω'
  views : Env.InitialViews D Δ (Env.hctx Γ Ω) Ω Ω'
  frameLength : Ω'.curFrame.bindings.length = Ω.curFrame.bindings.length

theorem InitialPreparation.refl {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    (Ω : Env) : InitialPreparation D Δ Γ Ω Ω := by
  refine ⟨.refl rfl, ?_, rfl⟩
  intro i
  cases Ω.bindings[i]? with
  | none => exact .none
  | some p => exact .some ⟨rfl, InitialViews.refl p.2⟩

theorem InitialPreparation.trans
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω₁ Ω₂ : Env}
    (h : InitialPreparation D Δ Γ Ω Ω₁) (h' : InitialPreparation D Δ Γ Ω₁ Ω₂)
    (hinv : Env.SimInvariant D Δ Γ [] Ω) :
    InitialPreparation D Δ Γ Ω Ω₂ := by
  have href := h.refinement.trans h'.refinement
  have hinv₂ := href.preserves hinv
  have hwf : Env.WellFormedAndLive D Δ Γ Ω₂ := by
    simpa only [Env.consAnonList_nil] using hinv₂.core.wellFormedAndLive
  have hviews := h'.views
  rw [h.refinement.hctx_eq hwf.declsWf] at hviews
  exact ⟨href, h.views.trans hwf.declsWf hviews hwf.bindingsWf,
    h'.frameLength.trans h.frameLength⟩

theorem InitialPreparation.toBC_eq
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (h : InitialPreparation D Δ Γ Ω Ω') : Ω'.toBC = Ω.toBC :=
  h.views.toBC_eq h.frameLength

theorem InitialPreparation.findVarPos_eq
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (h : InitialPreparation D Δ Γ Ω Ω') (x : String) :
    Ω'.findVarPos x = Ω.findVarPos x :=
  h.views.findVarPos_eq h.frameLength x

/-- The concrete constructor originally selected by the match is retained by
    every finite preparation, at the identical endpoint path. -/
theorem InitialPreparation.place_adt
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    {p : BC.Place} {k : Capa} {π : Path} {T : String} {c : Nat} {cons : Bool}
    {αs : Option AdtHeader} {τs : List BC.Ty} {vs : List Value}
    (h : InitialPreparation D Δ Γ Ω Ω')
    (hp : Place Γ Ω p k (.adt T c cons αs τs vs ηs ζ φ) π) :
    ∃ ws, Place Γ Ω' p k (.adt T c cons αs τs ws ηs ζ φ) π ∧
      InitialViewsList D Δ (Env.hctx Γ Ω) vs ws :=
  h.views.place_adt h.frameLength hp h.refinement.upConstraints_eq

/-- Preparation retains the actual admissible current spine, not merely a
    physical WriteRead. Only the initial type decreases; the current lifetime,
    current type, pointer, and binding position stay fixed. -/
theorem InitialPreparation.shared_spine
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    {π : Path} {ℓ : LoanId} {α₀ : Lifetime}
    {τ₀ τ : BC.Ty} {α : Option Lifetime}
    (h : InitialPreparation D Δ Γ Ω Ω')
    (hr : EnvRead Ω π (.shrBorrow ℓ α₀ τ₀ α τ))
    (hs : ∀ root, Ω.lookup π.pos = some root →
      CurrentViewSpine Γ root π.projs (.shrBorrow ℓ α₀ τ₀ α τ)) :
    ∃ η, EnvRead Ω' π (.shrBorrow ℓ α₀ η α τ) ∧
      (∀ root, Ω'.lookup π.pos = some root →
        CurrentViewSpine Γ root π.projs (.shrBorrow ℓ α₀ η α τ)) ∧
      BC.SharedSubtype D Δ.toBC (Env.hctx Γ Ω) η τ₀ := by
  cases hr with
  | @base root hlook hr =>
      obtain ⟨root', hlook', hrel⟩ := h.views.lookup hlook
      obtain ⟨out, hs', hout⟩ := hrel.currentViewSpine (hs root hlook)
      obtain ⟨η, rfl, hbelow⟩ := hout.invert
      refine ⟨η, .base hlook' hs'.read, ?_, hbelow⟩
      intro other hother
      have heq := Option.some.inj (hother.symm.trans hlook')
      simpa only [heq] using hs'

/-- Complete the ORIGINAL selected constructor write after initial-only
    preparation has made its initial view ready. Both the constructor c and
    the chosen BC environment remain fixed throughout the construction. -/
theorem InitialPreparation.finish_constructor
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω₁ : Env} {Ω_c : BC.Env}
    {π : Path} {x : String} {ℓ : LoanId} {α₀ : Lifetime}
    {τ₀ τ τ' : BC.Ty} {α : Option Lifetime}
    {Q : BC.Projs} {Pi : BC.PathElems} {T : String} {T_d : BC.TypeDecl} {c : Nat}
    {αs : List (Option Lifetime)} {τs : List BC.Ty}
    (h : InitialPreparation D Δ Γ Ω Ω₁)
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hfind : Ω.findVarPos x = some π.pos)
    (hr : EnvRead Ω π (.shrBorrow ℓ α₀ τ₀ α τ))
    (hs : ∀ root, Ω.lookup π.pos = some root →
      CurrentViewSpine Γ root π.projs (.shrBorrow ℓ α₀ τ₀ α τ))
    (hnonempty : α ≠ none)
    (hacc : BC.Ty.PlaceProj Γ τ Q .immut (.adt T αs τs) Pi)
    (hT : D.HasTypeDecl T T_d) (hc : c < T_d.constructors.length)
    (hex : T_d.ctorExists c = [])
    (hwr : BC.Ty.Write τ Pi (.cons T c τs (T_d.fieldTypes c αs τs)) τ')
    (hready : ∃ η, EnvRead Ω₁ π (.shrBorrow ℓ α₀ η α τ) ∧
      BC.SharedSubtype D Δ.toBC (Env.hctx Γ Ω₁) η τ')
    (hchosen : ∀ η,
      ∃ selected, EnvWrite Ω π (.shrBorrow ℓ α₀ η α τ') selected ∧
        selected.toBC = Ω_c) :
    ∃ Ω_l, Refine D Δ Γ Ω Ω_l ∧ Env.SimInvariant D Δ Γ [] Ω_l ∧
      Ω_l.toBC = Ω_c := by
  obtain ⟨η, hr₁, hs₁, -⟩ := h.shared_spine hr hs
  obtain ⟨η', hr', hready⟩ := hready
  have heq := hr'.det hr₁
  cases heq
  obtain ⟨selected, hwselected, hbc⟩ :=
    hchosen η
  obtain ⟨Ω_l, hwfinal, houtputs⟩ :=
    h.views.write (InitialViews.refl (.shrBorrow ℓ α₀ η α τ')) hwselected
  have hinv₁ := h.refinement.preserves hinv
  have hfind₁ := (h.findVarPos_eq x).trans hfind
  obtain ⟨href, hinv_l⟩ :=
    hwfinal.current_constructor_refines hinv₁ hfind₁ hr₁ hs₁ hnonempty
      hready hacc hT hc hex hwr
  have hframe : Ω_l.curFrame.bindings.length = selected.curFrame.bindings.length :=
    (hwfinal.curFrame_bindings_length.trans h.frameLength).trans
      hwselected.curFrame_bindings_length.symm
  exact ⟨Ω_l, h.refinement.trans href, hinv_l,
    (houtputs.toBC_eq hframe).trans hbc⟩

end BorrowCheck.LLBCA

end
