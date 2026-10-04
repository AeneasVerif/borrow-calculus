module

public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Cyclic.CyclicViews
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.ViewUpdate.ViewUpdate
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Initial.InitialViewConstruction
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Constructors.ConstructorViewFrozen
public import BorrowCheck.LLBCA.Refinement
public import BorrowCheck.LLBCA.Proofs.RawRepresentationWrites
public import BorrowCheck.LLBCA.Proofs.StrongToWeak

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
      | deadMutBorrow α τ_p τ_c v | cyclicMutLoan vis ℓ α τ_f τs
      | cyclicMutBorrow ℓ α τ_p τ_c v | virtualMutLoan α₀ α v τ_f τs
      | shrBorrow ℓ P α₀ τ₀ α τ | deadShrBorrow α τ v | bot v τ
      | ifThenElse s b v τ =>
          cases e with
          | var | deref | loan | cycle | bot | field | ifThenElse => cases h
      | resLoan | resBorrow | activatedResLoan | activatedResBorrow | cyclicResLoan | cyclicResBorrow =>
          cases e with
          | var | deref | loan | cycle | bot | field | ifThenElse => cases h

/-- A checked binding step embeds into whole-environment refinement. -/
theorem DirectRefine.toRaw {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} (h : DirectRefine D Δ Γ S Ω Ω') (hD : D.WellFormed)
    (hw : ∀ p ∈ Ω.bindings, p.2.WeakWellFormed D Δ) :
    RawRefine D Δ Γ S Ω Ω' := by
  cases h with
  | physical hlook hsub hcheck hwrite =>
      have he := hwrite.det (.base hlook (.base rfl rfl) rfl)
      subst Ω'
      exact .subtype (EnvSubtype.update_lookup hlook hsub)
  | initial hlook hread hs hsupport hwrite hcheck henv =>
      obtain ⟨b, old, hl, hnew, hrest⟩ := hcheck
      have hsb := hnew.read_at hwrite.readback
      simp only [Value.WellFormed] at hsb
      obtain ⟨b₀, hb₀⟩ := Env.mem_bindings_of_lookup hlook
      have hold := (hw _ hb₀).read hread
      simp only [Value.WeakWellFormed] at hold
      have hrepr := hwrite.raw_repr (hw _ hb₀) hread
        (.shrBorrow rfl ((S.compat_resolve hold.2.1).trans
          ((hs.toCompat hD (S.wellFormed_resolve hD hsb.2.2.1)).symm.trans
            (S.compat_resolve hsb.2.2.1).symm)) (.refl rfl) rfl)
      have he := henv.det (.base hlook (.base rfl rfl) rfl)
      subst Ω'
      exact .eqModComp (EnvEqModComp.update hw hlook hrepr)
  | current hlook hspine hlive hsupport hs hwrite hcheck henv =>
      obtain ⟨b, old, hl, hnew, hrest⟩ := hcheck
      have hsb := hnew.read_at hwrite.readback
      simp only [Value.WellFormed] at hsb
      obtain ⟨b₀, hb₀⟩ := Env.mem_bindings_of_lookup hlook
      have hrepr := hwrite.raw_repr (hw _ hb₀) hspine.read
        (.shrBorrow rfl (.refl rfl) (hs.toCompat hD hsb.2.2.2).symm rfl)
      have he := henv.det (.base hlook (.base rfl rfl) rfl)
      subst Ω'
      exact .eqModComp (EnvEqModComp.update hw hlook hrepr)
  | cyclic hlook hrepr hcheck hpairs hwrite =>
      obtain ⟨b, old, hl, hnew, hrest⟩ := hcheck
      have he := hwrite.det (.base hlook (.base rfl rfl) rfl)
      subst Ω'
      obtain ⟨b₀, hb₀⟩ := Env.mem_bindings_of_lookup hlook
      exact .eqModComp (EnvEqModComp.update hw hlook (hrepr.toRaw hD (hw _ hb₀) hnew))

theorem Refine.toRaw {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} (h : Refine D Δ Γ S Ω Ω') (hD : D.WellFormed)
    (hinv : Env.SimInvariant D Δ Γ S [] Ω) :
    RawRefine D Δ Γ S Ω Ω' := by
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
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω₁ Ω₂ : Env}
    (hD : D.WellFormed) (h : Env.InitialViews D Δ Γ S Ω Ω₁)
    (h' : Env.InitialViews D Δ Γ S Ω₁ Ω₂)
    (hw : ∀ p ∈ Ω₂.bindings, p.2.WellFormed D Δ Γ S ∅ false) :
    Env.InitialViews D Δ Γ S Ω Ω₂ := by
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
    (h : Env.InitialViews D Δ Γ S Ω Ω')
    (hget : Ω.bindings[i]? = some (b, old))
    (hget' : Ω'.bindings[i]? = some (b', old'))
    (hnew : LLBCA.InitialViews D Δ Γ S v w) :
    Env.InitialViews D Δ Γ S (Ω.update i v) (Ω'.update i w) := by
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
    (h : Env.InitialViews D Δ Γ S Ω Ω')
    (hnew : LLBCA.InitialViews D Δ Γ S v w)
    (hw : EnvWrite Ω π v out) :
    ∃ out', EnvWrite Ω' π w out' ∧ Env.InitialViews D Δ Γ S out out' := by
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

/-- A finite checked preparation retains runtime structure and every initial
    annotation's decreasing relation, as well as the actual frame boundary.
    Invariant preservation follows from the checked refinement, not a target
    invariant assumed as part of a semantic generator. -/
structure InitialPreparation (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (S : SymbolFacts)
    (Ω Ω' : Env) : Prop where
  refinement : Refine D Δ Γ S Ω Ω'
  views : Env.InitialViews D Δ Γ S Ω Ω'
  frameLength : Ω'.curFrame.bindings.length = Ω.curFrame.bindings.length

theorem InitialPreparation.refl {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    (Ω : Env) : InitialPreparation D Δ Γ S Ω Ω := by
  refine ⟨.refl rfl, ?_, rfl⟩
  intro i
  cases Ω.bindings[i]? with
  | none => exact .none
  | some p => exact .some ⟨rfl, InitialViews.refl p.2⟩

theorem InitialPreparation.trans
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω₁ Ω₂ : Env}
    (h : InitialPreparation D Δ Γ S Ω Ω₁) (h' : InitialPreparation D Δ Γ S Ω₁ Ω₂)
    (hinv : Env.SimInvariant D Δ Γ S [] Ω) :
    InitialPreparation D Δ Γ S Ω Ω₂ := by
  have href := h.refinement.trans h'.refinement
  have hinv₂ := href.preserves hinv
  have hwf : Env.WellFormedAndLive D Δ Γ S Ω₂ := by
    simpa only [Env.consAnonList_nil] using hinv₂.core.wellFormedAndLive
  exact ⟨href, h.views.trans hwf.declsWf h'.views hwf.bindingsWf,
    h'.frameLength.trans h.frameLength⟩

theorem InitialPreparation.toBC_eq
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (h : InitialPreparation D Δ Γ S Ω Ω') : Ω'.toBC = Ω.toBC :=
  h.views.toBC_eq h.frameLength

theorem InitialPreparation.findVarPos_eq
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (h : InitialPreparation D Δ Γ S Ω Ω') (x : String) :
    Ω'.findVarPos x = Ω.findVarPos x :=
  h.views.findVarPos_eq h.frameLength x

/-- The concrete constructor originally selected by the match is retained by
    every finite preparation, at the identical endpoint path. -/
theorem InitialPreparation.place_adt
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    {p : BC.Place} {k : Capa} {π : Path} {T : String} {c : Nat} {cons : Bool}
    {αs : Option (List (Option Lifetime))} {τs : List BC.Value} {vs : List Value}
    (h : InitialPreparation D Δ Γ S Ω Ω')
    (hp : Place Γ Ω p k (.adt T c cons αs τs vs) π) :
    ∃ ws, Place Γ Ω' p k (.adt T c cons αs τs ws) π ∧
      InitialViewsList D Δ Γ S vs ws :=
  h.views.place_adt h.frameLength hp

/-- Preparation retains the actual admissible current spine, not merely a
    physical WriteRead. Only the initial type decreases; the current lifetime,
    current type, pointer, and binding position stay fixed. -/
theorem InitialPreparation.shared_spine
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    {π : Path} {ℓ : LoanId} {P : Projs} {α₀ : Lifetime}
    {τ₀ τ : BC.Value} {α : Option Lifetime}
    (h : InitialPreparation D Δ Γ S Ω Ω')
    (hr : EnvRead Ω π (.shrBorrow ℓ P α₀ τ₀ α τ))
    (hs : ∀ root, Ω.lookup π.pos = some root →
      CurrentViewSpine Γ root π.projs (.shrBorrow ℓ P α₀ τ₀ α τ)) :
    ∃ η, EnvRead Ω' π (.shrBorrow ℓ P α₀ η α τ) ∧
      (∀ root, Ω'.lookup π.pos = some root →
        CurrentViewSpine Γ root π.projs (.shrBorrow ℓ P α₀ η α τ)) ∧
      ResolvedSharedSubtype D Δ.toBC Γ S η τ₀ := by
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
    {π : Path} {x : String} {ℓ : LoanId} {P : Projs} {α₀ : Lifetime}
    {τ₀ τ τ' : BC.Value} {α : Option Lifetime}
    {Q : BC.Projs} {Pi : BC.PathElems} {T : String} {T_d : BC.TypeDecl} {c : Nat}
    {αs : List (Option Lifetime)} {τs : List BC.Value}
    (h : InitialPreparation D Δ Γ S Ω Ω₁)
    (hinv : Env.SimInvariant D Δ Γ S [] Ω)
    (hfind : Ω.findVarPos x = some π.pos)
    (hr : EnvRead Ω π (.shrBorrow ℓ P α₀ τ₀ α τ))
    (hs : ∀ root, Ω.lookup π.pos = some root →
      CurrentViewSpine Γ root π.projs (.shrBorrow ℓ P α₀ τ₀ α τ))
    (hnonempty : α ≠ none)
    (hacc : BC.Access Γ τ Q .immut (.adt T αs τs) Pi)
    (hT : D.HasTypeDecl T T_d) (hc : c < T_d.constructors.length)
    (hwr : BC.Write τ Pi (.cons T c τs (T_d.fieldTypes c αs τs)) τ')
    (hready : ∃ η, EnvRead Ω₁ π (.shrBorrow ℓ P α₀ η α τ) ∧
      ResolvedSharedSubtype D Δ.toBC Γ S η τ')
    (hchosen : ∀ η, ResolvedSharedSubtype D Δ.toBC Γ S η τ₀ →
      ResolvedSharedSubtype D Δ.toBC Γ S η τ' →
      ∃ selected, EnvWrite Ω π (.shrBorrow ℓ P α₀ η α τ') selected ∧
        selected.toBC = Ω_c) :
    ∃ Ω_l, Refine D Δ Γ S Ω Ω_l ∧ Env.SimInvariant D Δ Γ S [] Ω_l ∧
      Ω_l.toBC = Ω_c := by
  obtain ⟨η, hr₁, hs₁, hbelow⟩ := h.shared_spine hr hs
  obtain ⟨η', hr', hready⟩ := hready
  have heq := hr'.det hr₁
  cases heq
  obtain ⟨selected, hwselected, hbc⟩ := hchosen η hbelow hready
  obtain ⟨Ω_l, hwfinal, houtputs⟩ :=
    h.views.write (InitialViews.refl (.shrBorrow ℓ P α₀ η α τ')) hwselected
  have hinv₁ := h.refinement.preserves hinv
  have hfind₁ := (h.findVarPos_eq x).trans hfind
  obtain ⟨href, hinv_l⟩ :=
    hwfinal.current_constructor_refines hinv₁ hfind₁ hr₁ hs₁ hnonempty
      hready hacc hT hc hwr
  have hframe : Ω_l.curFrame.bindings.length = selected.curFrame.bindings.length :=
    (hwfinal.curFrame_bindings_length.trans h.frameLength).trans
      hwselected.curFrame_bindings_length.symm
  exact ⟨Ω_l, h.refinement.trans href, hinv_l,
    (houtputs.toBC_eq hframe).trans hbc⟩

/-- The folded-ADT base of inside-out preparation works at any actual shared
    borrow, including anonymous/outer bindings and opaque/retained contexts.
    The chosen constructor is fixed by the supplied concrete evaluation. -/
theorem EnvRead.prepare_constructor_initial
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    {π_b pre π : Path} {ℓ : LoanId} {P_b : Projs} {α₀ : Lifetime}
    {α : Option Lifetime} {σ : BC.Value} {T : String} {T_d : BC.TypeDecl}
    {c : Nat} {cons : Bool} {αs : List (Option Lifetime)}
    {αs_a : Option (List (Option Lifetime))}
    {τs τs_a : List BC.Value} {vs : List Value}
    (hinv : Env.SimInvariant D Δ Γ S [] Ω)
    (hT : D.HasTypeDecl T T_d) (hc : c < T_d.constructors.length)
    (hread : EnvRead Ω π_b (.shrBorrow ℓ P_b α₀ (.adt T αs τs) α σ))
    (hselected : PlaceEval Γ Ω pre (.shrBorrow ℓ P_b α₀ (.adt T αs τs) α σ)
      [.deref] .immut (.adt T c cons αs_a τs_a vs) π) :
    ∃ Ω', InitialPreparation D Δ Γ S Ω Ω' ∧
      EnvRead Ω' π_b (.shrBorrow ℓ P_b α₀
        (.cons T c τs (T_d.fieldTypes c αs τs)) α σ) ∧
      Env.SimInvariant D Δ Γ S [] Ω' := by
  have hwf : Env.WellFormedAndLive D Δ Γ S Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  have hlocal := Env.wellFormed_read_at hwf.bindingsWf hread
  have hrefl : BC.SharedSubtype D Δ.toBC Γ (.adt T αs τs) (.adt T αs τs) := .refl rfl
  obtain ⟨hbelow, hcommon, hlive⟩ :=
    hrefl.constructor_common_refinement_of_subtype hwf.declsWf hT hc hlocal.2.2.1
  have hfrozen := BCValueAllFrozenDeep.constructor
    (Γ := Γ) hwf.declsWf hT hc hlocal.2.2.1
  have hlink : (Value.shrBorrow ℓ P_b α₀
      (.cons T c τs (T_d.fieldTypes c αs τs)) α σ).SharedBorrowLinked D Δ Γ S Ω :=
    hwf.shared_borrow_constructor_link hinv.borrowDepAcyclic hT hread hselected
  obtain ⟨Ω', hwrite⟩ := hread.write_exists
    (new := .shrBorrow ℓ P_b α₀ (.cons T c τs (T_d.fieldTypes c αs τs)) α σ)
  have href := hwrite.initialRefine hinv hread hbelow hlive hfrozen hlink
  have hprep : InitialPreparation D Δ Γ S Ω Ω' :=
    ⟨href, hwrite.initialViews_at hread
      (ResolvedSharedSubtype.of_sharedSubtype hwf.declsWf S hbelow
        ((hbelow.wellFormed_iff hwf.declsWf).mpr hlocal.2.2.1)),
      hwrite.curFrame_bindings_length⟩
  have hread' : EnvRead Ω' π_b (.shrBorrow ℓ P_b α₀
      (.cons T c τs (T_d.fieldTypes c αs τs)) α σ) := by
    simpa only [List.append_nil] using
      hwrite.read_append.mpr (Read.base rfl rfl)
  exact ⟨Ω', hprep, hread', href.preserves hinv⟩

end BorrowCheck.LLBCA

end
