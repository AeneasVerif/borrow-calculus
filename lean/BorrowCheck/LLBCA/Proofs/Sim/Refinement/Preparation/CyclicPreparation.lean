module

public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Preparation.SharedPreparation
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.BindingImages

@[expose] public section

namespace BorrowCheck.LLBCA

theorem Env.CyclicRepr.curFrame_binders
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (h : Env.CyclicRepr D Δ Γ Ω Ω')
    (hlen : Ω'.curFrame.bindings.length = Ω.curFrame.bindings.length) :
    Ω'.curFrame.bindings.map Prod.fst = Ω.curFrame.bindings.map Prod.fst := by
  refine List.ext_getElem (by simp [hlen]) ?_
  intro i hi' hi
  have hi₀ : i < Ω.curFrame.bindings.length := by simpa using hi
  have hi₁ : i < Ω'.curFrame.bindings.length := by simpa using hi'
  have hp := h i
  rw [← Env.curFrame_bindings_getElem? hi₀,
    ← Env.curFrame_bindings_getElem? hi₁,
    List.getElem?_eq_getElem hi₀, List.getElem?_eq_getElem hi₁] at hp
  cases hp with
  | some hr =>
      simp only [List.getElem_map]
      exact hr.1.symm

theorem Env.CyclicRepr.findVarPos_eq
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (h : Env.CyclicRepr D Δ Γ Ω Ω')
    (hlen : Ω'.curFrame.bindings.length = Ω.curFrame.bindings.length) (x : String) :
    Ω'.findVarPos x = Ω.findVarPos x := by
  have heq := congrArg (List.findIdx? fun b : Binder => b == .named x)
    (h.curFrame_binders hlen)
  simpa only [List.findIdx?_map, Function.comp_def, Env.findVarPos] using heq

theorem Env.CyclicRepr.place
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ_s : BC.LftCtx} {Ω Ω' : Env}
    {p : BC.Place} {k : Capa} {v : Value} {π : Path}
    (h : Env.CyclicRepr D Δ Γ_s Ω Ω')
    (hlen : Ω'.curFrame.bindings.length = Ω.curFrame.bindings.length)
    (hk : ∀ γ, k ≠ .deref γ)
    (hp : Place Γ Ω p k v π) :
    ∃ w, Place Γ Ω' p k w π ∧ LLBCA.CyclicRepr D Δ Γ_s v w := by
  cases hp with
  | base hfind hlook heval =>
      obtain ⟨root, hlook', hroot⟩ := h.lookup hlook
      obtain ⟨w, heval', hrel⟩ := h.placeEval hroot heval
      exact ⟨w, .base ((h.findVarPos_eq hlen p.var).trans hfind) hlook'
        (heval'.changeCtx_of_ne_deref hk), hrel⟩

/-- The chosen constructor and endpoint survive cyclic preparation even when
    the concrete constructor flag and nested CML annotations change. -/
theorem Env.CyclicRepr.place_adt
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ_s : BC.LftCtx} {Ω Ω' : Env}
    {p : BC.Place} {k : Capa} {π : Path} {T : String} {c : Nat} {cons : Bool}
    {αs : Option AdtHeader} {τs : List BC.Ty} {vs : List Value}
    (h : Env.CyclicRepr D Δ Γ_s Ω Ω')
    (hlen : Ω'.curFrame.bindings.length = Ω.curFrame.bindings.length)
    (hk : ∀ γ, k ≠ .deref γ)
    (hp : Place Γ Ω p k (.adt T c cons αs τs vs ηs ζ φ) π) :
    ∃ cons' αs' ws ηs ζ φ, Place Γ Ω' p k (.adt T c cons' αs' τs ws ηs ζ φ) π ∧
      ((cons' = cons ∧ αs' = αs) ∨ (cons = false ∧ cons' = true ∧ αs' = none)) ∧
      CyclicReprList D Δ Γ_s vs ws := by
  obtain ⟨w, hp', hrel⟩ := h.place hlen hk hp
  obtain ⟨cons', αs', ws, ζ', φ', rfl, hflag, hfields, -⟩ := hrel.invert
  exact ⟨cons', αs', ws, ηs, ζ', φ', hp',
    hflag.imp id (fun hf => ⟨hf.1, hf.2.1, hf.2.2.1⟩), hfields⟩

theorem CyclicRepr.currentViewSpine
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ_s : BC.LftCtx}
    {v w out : Value} {Pi : PathElems}
    (h : CyclicRepr D Δ Γ v w) (hs : CurrentViewSpine Γ_s v Pi out) :
    ∃ out', CurrentViewSpine Γ_s w Pi out' ∧ CyclicRepr D Δ Γ out out' := by
  induction Pi generalizing v w with
  | nil =>
      change v = out at hs
      subst out
      exact ⟨w, rfl, h⟩
  | cons e Pi ih =>
      cases v with
      | resLoan | resBorrow | activatedResLoan | activatedResBorrow | cyclicResLoan
      | cyclicResBorrow =>
          cases e with
          | var | deref | loan | cycle | bot | field | ifThenElse => cases hs
      | box v =>
          cases e with
          | deref =>
              obtain ⟨c, rfl, hc⟩ := h.invert
              exact ih hc hs
          | var | loan | cycle | bot | field | ifThenElse => cases hs
      | mutBorrow ℓ α₀ α τ v =>
          cases e with
          | deref =>
              obtain ⟨c, rfl, hc⟩ := h.invert
              exact ih hc hs
          | var | loan | cycle | bot | field | ifThenElse => cases hs
      | shrLoan vis ℓ α v =>
          cases e with
          | loan =>
              obtain ⟨vis', c, rfl, -, hc⟩ := h.invert
              exact ih hc hs
          | var | deref | cycle | bot | field | ifThenElse => cases hs
      | fakeMutLoan α v =>
          cases e with
          | loan =>
              obtain ⟨c, rfl, hc⟩ := h.invert
              obtain ⟨out', hs', ho⟩ := ih hc hs.2
              exact ⟨out', ⟨hs.1, hs'⟩, ho⟩
          | var | deref | cycle | bot | field | ifThenElse => cases hs
      | tuple vs =>
          cases e with
          | field i =>
              obtain ⟨ws, rfl, hr⟩ := h.invert
              obtain ⟨hi, hs⟩ := hs
              have hlen := hr.forall₂.length_eq
              have hi' : i < ws.length := by omega
              obtain ⟨out', hs', ho⟩ := ih (hr.forall₂.get hi hi') hs
              exact ⟨out', ⟨hi', hs'⟩, ho⟩
          | var | deref | loan | cycle | bot | ifThenElse => cases hs
      | adt T n cons αs τs vs =>
          cases cons with
          | false =>
              cases e with
              | var | deref | loan | cycle | bot | field | ifThenElse => cases hs
          | true =>
              cases e with
              | field i =>
                  obtain ⟨q, αs', ws, ζ', φ', rfl, hflag, hr, -⟩ := h.invert
                  have hq : q = true := by
                    cases hflag with
                    | inl heq => exact heq.1
                    | inr hfalse => cases hfalse.1
                  subst q
                  obtain ⟨hi, hs⟩ := hs
                  have hlen := hr.forall₂.length_eq
                  have hi' : i < ws.length := by omega
                  obtain ⟨out', hs', ho⟩ := ih (hr.forall₂.get hi hi') hs
                  exact ⟨out', ⟨hi', hs'⟩, ho⟩
              | var | deref | loan | cycle | bot | ifThenElse => cases hs
      | lit q l | var x v | mutLoan vis ℓ α₀ α τ_f τs | deadMutBorrow α τ_p τ_c v
      | cyclicMutLoan vis ℓ Α_c α τ_f τs | cyclicMutBorrow ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c v
      | pinnedMutBorrow ℓ α₀ β_c τ_p_0 τ_p τ_c v
      | virtualMutLoan α₀ α v τ_f τs | shrBorrow ℓ α₀ τ₀ α τ
      | deadShrBorrow α τ v | bot v τ | ifThenElse s b v τ | fnPtr | variants =>
          cases e with
          | var | deref | loan | cycle | bot | field | ifThenElse => cases hs

private theorem image_at {vs ws : List Value} {i : Nat} {v w : Value}
    (heq : ws.map Value.toBC = vs.map Value.toBC)
    (hv : vs[i]? = some v) (hw : ws[i]? = some w) : w.toBC = v.toBC := by
  have hi := congrArg (fun xs => xs[i]?) heq
  simpa only [List.getElem?_map, hv, hw, Option.map_some, Option.some.injEq] using hi

/-- On a convertible canonical spine, equality of the enclosing images
    determines the endpoint image. Generic cyclic representation alone does
    not determine an SB current annotation. -/
theorem CyclicRepr.spine_image
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ_s : BC.LftCtx}
    {v w out out' : Value} {Pi : PathElems}
    (h : CyclicRepr D Δ Γ_s v w)
    (hs : CurrentViewSpine Γ v Pi out) (hs' : CurrentViewSpine Γ w Pi out')
    (heq : w.toBC = v.toBC) (hsv : CyclicRepr.SpineVis v w) : out'.toBC = out.toBC := by
  induction hs.read generalizing w with
  | ifThenElse hv hP hr ih =>
      subst_vars
      cases hs
  | base hP hv =>
      subst_vars
      exact heq
  | var hv hP hr ih
  | resLoan hv hP hr ih | cyclicResLoan hv hP hr ih
  | activatedResLoan hv hP hr ih | activatedResBorrow hv hP hr ih
  | cyclicMutBorrow hv hP hr ih | pinnedMutBorrow hv hP hr ih
  | virtualMutLoan hv hP hr ih | bot hv hP hr ih | deadShrBorrow hv hP hr ih | deadMutBorrow hv hP hr ih =>
      subst_vars
      cases hs
  | derefBox hv hP hr ih =>
      subst_vars
      obtain ⟨c, rfl, hc⟩ := h.invert
      simp only [Value.toBC] at heq
      simp only [CyclicRepr.SpineVis] at hsv
      exact ih hc hs hs' (BC.Ty.box.inj heq) hsv
  | derefMutBorrow hv hP hr ih =>
      subst_vars
      obtain ⟨c, rfl, hc⟩ := h.invert
      simp only [Value.toBC] at heq
      simp only [CyclicRepr.SpineVis] at hsv
      exact ih hc hs hs' (BC.Ty.mutBorrow.inj heq).2.2 hsv
  | @shrLoan source inner result vis ℓ α P Q hv hP hr ih =>
      subst_vars
      obtain ⟨vis', c, rfl, -, hc⟩ := h.invert
      simp only [CyclicRepr.SpineVis] at hsv
      obtain ⟨hvv, hsv⟩ := hsv
      subst vis'
      cases vis with
      | false =>
          simp only [Value.toBC] at heq
          exact ih hc hs hs' heq hsv
      | true =>
          simp only [Value.toBC] at heq
          exact ih hc hs hs' (BC.Ty.shrLoan.inj heq).2 hsv
  | fakeMutLoan hv hP hr ih =>
      subst_vars
      obtain ⟨c, rfl, hc⟩ := h.invert
      simp only [Value.toBC] at heq
      simp only [CyclicRepr.SpineVis] at hsv
      exact ih hc hs.2 hs'.2 (BC.Ty.mutLoan.inj heq).2 hsv
  | fieldTuple hv hget hP hr ih =>
      subst_vars
      obtain ⟨ws, rfl, hlist⟩ := h.invert
      obtain ⟨c, hc, hrel⟩ := hlist.lookup hget
      obtain ⟨hi, hs⟩ := hs
      obtain ⟨hi', hs'⟩ := hs'
      rw [(List.getElem?_eq_some_iff.mp hget).2] at hs
      rw [(List.getElem?_eq_some_iff.mp hc).2] at hs'
      simp only [Value.toBC] at heq
      simp only [CyclicRepr.SpineVis] at hsv
      exact ih hrel hs hs' (image_at (BC.Ty.tuple.inj heq) hget hc)
        (CyclicRepr.SpineVis.of_lookup hsv hget hc)
  | @fieldAdt source inner result T n cons αs τs vs _ _ _ i P Q hv hget hP hr ih =>
      subst_vars
      cases cons with
      | false => cases hs
      | true =>
          obtain ⟨q, αs', ws, ζ', φ', rfl, hflag, hlist, -⟩ := h.invert
          have hq : q = true := by
            cases hflag with
            | inl heq => exact heq.1
            | inr hfalse => cases hfalse.1
          subst q
          obtain ⟨c, hc, hrel⟩ := hlist.lookup hget
          obtain ⟨hi, hs⟩ := hs
          obtain ⟨hi', hs'⟩ := hs'
          rw [(List.getElem?_eq_some_iff.mp hget).2] at hs
          rw [(List.getElem?_eq_some_iff.mp hc).2] at hs'
          simp only [Value.toBC] at heq
          simp only [CyclicRepr.SpineVis] at hsv
          exact ih hrel hs hs'
            (image_at (BC.Ty.cons.inj heq).2.2.2 hget hc)
            (CyclicRepr.SpineVis.of_lookup hsv hget hc)
  | fieldVariants hv hget hP hr ih =>
      subst_vars
      cases hs

/-- Equality of the whole source image survives the original current-spine
    write. The hypothesis is deliberately not inferred from CyclicRepr:
    replacing a CML base with an empty suffix can change its local image. -/
theorem CyclicRepr.write_current_image
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ_s : BC.LftCtx}
    {v w out new endpoint : Value} {Pi : PathElems}
    (h : CyclicRepr D Δ Γ_s v w)
    (hs : CurrentViewSpine Γ v Pi endpoint)
    (heq : w.toBC = v.toBC) (hw : Write v Pi new out) (hsv : CyclicRepr.SpineVis v w) :
    ∃ out', Write w Pi new out' ∧ out'.toBC = out.toBC := by
  induction hw generalizing w with
  | ifThenElse hv hP hout hinner ih =>
      subst_vars
      cases hs
  | @base source new target P hP hout =>
      subst P
      subst target
      exact ⟨new, .base rfl rfl, rfl⟩
  | var hv hP hout hinner ih
  | resLoan hv hP hout hinner ih
  | cyclicResLoan hv hP hout hinner ih
  | activatedResLoan hv hP hout hinner ih
  | activatedResBorrow hv hP hout hinner ih
  | cyclicMutBorrow hv hP hout hinner ih
  | pinnedMutBorrow hv hP hout hinner ih
  | virtualMutLoan hv hP hout hinner ih
  | bot hv hP hout hinner ih =>
      subst_vars
      cases hs
  | deadShrBorrow hv hP hout hinner ih =>
      subst_vars
      cases hs
  | deadMutBorrow hv hP hout hinner ih =>
      subst_vars
      cases hs
  | derefBox hv hP hout hinner ih =>
      subst_vars
      obtain ⟨c, rfl, hc⟩ := h.invert
      simp only [Value.toBC] at heq
      have heq' := BC.Ty.box.inj heq
      simp only [CyclicRepr.SpineVis] at hsv
      obtain ⟨out', hw', heq'⟩ := ih hc hs heq' hsv
      refine ⟨.box out', .derefBox rfl rfl rfl hw', ?_⟩
      simpa only [Value.toBC] using congrArg BC.Ty.box heq'
  | derefMutBorrow hv hP hout hinner ih =>
      subst_vars
      obtain ⟨c, rfl, hc⟩ := h.invert
      simp only [Value.toBC] at heq
      have heq' := (BC.Ty.mutBorrow.inj heq).2.2
      simp only [CyclicRepr.SpineVis] at hsv
      obtain ⟨out', hw', heq'⟩ := ih hc hs heq' hsv
      refine ⟨_, .derefMutBorrow rfl rfl rfl hw', ?_⟩
      simp only [Value.toBC, heq']
  | @shrLoan source new target inner inner' vis ℓ α P Q hv hP hout hinner ih =>
      subst_vars
      obtain ⟨vis', c, rfl, -, hc⟩ := h.invert
      simp only [CyclicRepr.SpineVis] at hsv
      obtain ⟨hvv, hsv⟩ := hsv
      subst vis'
      cases vis with
      | false =>
          simp only [Value.toBC] at heq
          obtain ⟨out', hw', heq'⟩ := ih hc hs heq hsv
          refine ⟨.shrLoan false ℓ α out', .shrLoan rfl rfl rfl hw', ?_⟩
          simpa only [Value.toBC] using heq'
      | true =>
          simp only [Value.toBC] at heq
          have heq' := (BC.Ty.shrLoan.inj heq).2
          obtain ⟨out', hw', heq'⟩ := ih hc hs heq' hsv
          refine ⟨.shrLoan true ℓ α out', .shrLoan rfl rfl rfl hw', ?_⟩
          simp only [Value.toBC, heq']
  | fakeMutLoan hv hP hout hinner ih =>
      subst_vars
      obtain ⟨c, rfl, hc⟩ := h.invert
      simp only [Value.toBC] at heq
      have heq' := (BC.Ty.mutLoan.inj heq).2
      simp only [CyclicRepr.SpineVis] at hsv
      obtain ⟨out', hw', heq'⟩ := ih hc hs.2 heq' hsv
      refine ⟨_, .fakeMutLoan rfl rfl rfl hw', ?_⟩
      simp only [Value.toBC, heq']
  | fieldTuple hv hget hP hout hinner ih =>
      subst_vars
      obtain ⟨ws, rfl, hr⟩ := h.invert
      obtain ⟨c, hc, hrel⟩ := hr.lookup hget
      obtain ⟨hi, hs⟩ := hs
      rw [(List.getElem?_eq_some_iff.mp hget).2] at hs
      simp only [Value.toBC] at heq
      have hm := BC.Ty.tuple.inj heq
      simp only [CyclicRepr.SpineVis] at hsv
      obtain ⟨out', hw', heq'⟩ := ih hrel hs (image_at hm hget hc)
        (CyclicRepr.SpineVis.of_lookup hsv hget hc)
      refine ⟨_, .fieldTuple rfl hc rfl rfl hw', ?_⟩
      simp only [Value.toBC, List.map_set, hm, heq']
  | @fieldAdt source new target inner inner' T n cons αs τs vs _ _ _ i P Q
      hv hget hP hout hinner ih =>
      subst_vars
      cases cons with
      | false => cases hs
      | true =>
          obtain ⟨q, αs', ws, ζ', φ', rfl, hflag, hr, -⟩ := h.invert
          have hq : q = true := by
            cases hflag with
            | inl heq => exact heq.1
            | inr hfalse => cases hfalse.1
          subst q
          obtain ⟨c, hc, hrel⟩ := hr.lookup hget
          obtain ⟨hi, hs⟩ := hs
          rw [(List.getElem?_eq_some_iff.mp hget).2] at hs
          simp only [Value.toBC] at heq
          have hm := (BC.Ty.cons.inj heq).2.2.2
          simp only [CyclicRepr.SpineVis] at hsv
          obtain ⟨out', hw', heq'⟩ := ih hrel hs (image_at hm hget hc)
            (CyclicRepr.SpineVis.of_lookup hsv hget hc)
          refine ⟨_, .fieldAdt rfl hc rfl rfl hw', ?_⟩
          simp only [Value.toBC, List.map_set, hm, heq']
  | fieldVariants hv hget hP hout hinner ih =>
      subst_vars
      cases hs

theorem Env.InitialViews.bindingImages
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (h : Env.InitialViews D Δ Γ Ω Ω') : Env.BindingImages Ω Ω' := by
  intro i
  have hp := h i
  generalize Ω.bindings[i]? = source at hp ⊢
  generalize Ω'.bindings[i]? = target at hp ⊢
  cases hp with
  | none => exact .none
  | some hp => exact .some ⟨hp.1, hp.2.toBC_eq⟩

theorem Env.BindingImages.lookups {Ω Ω' : Env} {i : Nat} {v w : Value}
    (h : Env.BindingImages Ω Ω') (hv : Ω.lookup i = some v)
    (hw : Ω'.lookup i = some w) : w.toBC = v.toBC := by
  obtain ⟨⟨b, old⟩, hget, heq⟩ := Option.map_eq_some_iff.mp hv
  simp only at heq
  subst old
  obtain ⟨⟨b', old'⟩, hget', heq'⟩ := Option.map_eq_some_iff.mp hw
  simp only at heq'
  subst old'
  have hp := h i
  rw [hget, hget'] at hp
  cases hp with
  | some hp => exact hp.2

theorem Env.BindingImages.update_both
    {Ω Ω' : Env} {i : Nat} {b b' : Binder} {old old' v w : Value}
    (h : Env.BindingImages Ω Ω')
    (hget : Ω.bindings[i]? = some (b, old))
    (hget' : Ω'.bindings[i]? = some (b', old'))
    (hnew : w.toBC = v.toBC) :
    Env.BindingImages (Ω.update i v) (Ω'.update i w) := by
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

theorem Env.CyclicRepr.write_current_image
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ_s : BC.LftCtx} {Ω Ω' out : Env}
    {π : Path} {endpoint new : Value}
    (h : Env.CyclicRepr D Δ Γ_s Ω Ω') (hi : Env.BindingImages Ω Ω')
    (hs : ∀ root, Ω.lookup π.pos = some root →
      CurrentViewSpine Γ root π.projs endpoint)
    (hw : EnvWrite Ω π new out) (hv : Env.SpineVis Ω Ω') :
    ∃ out', EnvWrite Ω' π new out' ∧ Env.BindingImages out out' := by
  cases hw with
  | @base root target hlook hw heq =>
      subst out
      obtain ⟨root', hlook', hroot⟩ := h.lookup hlook
      obtain ⟨target', hw', htarget⟩ :=
        hroot.write_current_image (hs root hlook) (hi.lookups hlook hlook') hw
          (hv.lookups hlook hlook')
      refine ⟨Ω'.update π.pos target', .base hlook' hw' rfl, ?_⟩
      obtain ⟨⟨b, old⟩, hget, heq⟩ := Option.map_eq_some_iff.mp hlook
      simp only at heq
      subst old
      obtain ⟨⟨b', old'⟩, hget', heq'⟩ := Option.map_eq_some_iff.mp hlook'
      simp only at heq'
      subst old'
      exact hi.update_both hget hget' htarget

/-- Every node decreases ordinarily onto itself. -/
theorem CyclicRepr.OrdinaryBases.refl {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    (v : Value) : CyclicRepr.OrdinaryBases D Δ Γ v v where
  cml h := ⟨_, _, h, .reflOld rfl⟩
  rb h := ⟨_, h, .reflOld rfl⟩
  crb h := ⟨_, _, h, .reflOld rfl⟩
  adt h hd := by
    rw [Read.det hd h]
    exact .reflOld rfl

/-- Every binding of `Ω` decreases ordinarily onto the binding at the same position of `Ω'`. -/
def Env.OrdinaryBases (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω Ω' : Env) : Prop :=
  ∀ (i : Nat) (v v' : Value), Ω.lookup i = some v → Ω'.lookup i = some v' →
    CyclicRepr.OrdinaryBases D Δ Γ v v'

/-- Updating one binding with an ordinary decrease of its value. -/
theorem Env.OrdinaryBases.update {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    {i : Nat} {v w : Value} (hlook : Ω.lookup i = some v)
    (hob : CyclicRepr.OrdinaryBases D Δ Γ v w) : Env.OrdinaryBases D Δ Γ Ω (Ω.update i w) := by
  intro j u u' hu hu'
  by_cases hij : i = j
  · subst hij
    rw [hlook] at hu
    rw [Env.lookup_update_self hlook] at hu'
    cases hu
    cases hu'
    exact hob
  · rw [Env.lookup_update_ne hij, hu] at hu'
    cases hu'
    exact .refl u

/-- Proof-only (round m173B): the bindings of `Ω'` are spine-fixed rewrites of those of `Ω`
    (`Value.SpineFixed`, the premise of Refine-Cyclic), index by index. -/
def Env.SpineFixed_m173B (Ω Ω' : Env) : Prop :=
  ∀ i : Nat, Option.Rel (fun x y : Binder × Value => Value.SpineFixed x.2 y.2)
    Ω.bindings[i]? Ω'.bindings[i]?

theorem Env.SpineFixed_m173B.update {Ω : Env} {i : Nat} {b : Binder} {v w : Value}
    (hget : Ω.bindings[i]? = some (b, v)) (h : Value.SpineFixed v w) :
    Env.SpineFixed_m173B Ω (Ω.update i w) := by
  intro j
  rw [Env.bindings_update Ω i w hget]
  by_cases hij : i = j
  · subst j
    have hi := (List.getElem?_eq_some_iff.mp hget).1
    have hget' : (Ω.bindings.set i (b, w))[i]? = some (b, w) := by simp [hi]
    rw [hget, hget']
    exact .some h
  · have heq : (Ω.bindings.set i (b, w))[j]? = Ω.bindings[j]? := by simp [hij]
    rw [heq]
    cases Ω.bindings[j]? with
    | none => exact .none
    | some entry => exact .some (Value.SpineFixed.refl entry.2)

/-- A checked cyclic preparation, restricted by actual equal binding images.
    This is proof-only bookkeeping, not an extra semantic generator. (Round m173B: with the
    spine-fixedness of every binding, `spineFixed`, for the anchor carry.) -/
structure CyclicPreparation (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx)
    (Ω Ω' : Env) : Prop where
  refinement : Refine D Δ Γ Ω Ω'
  views : Env.CyclicRepr D Δ (Env.hctx Γ Ω) Ω Ω'
  images : Env.BindingImages Ω Ω'
  frameLength : Ω'.curFrame.bindings.length = Ω.curFrame.bindings.length
  spineVis : Env.SpineVis Ω Ω'
  ordinaryBases : Env.OrdinaryBases D Δ (Env.hctx Γ Ω) Ω Ω'
  spineFixed : Env.SpineFixed_m173B Ω Ω'

theorem CyclicPreparation.of_root
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} {i : Nat} {v w : Value}
    (hlook : Ω.lookup i = some v) (hrel : CyclicRepr D Δ (Env.hctx Γ Ω) v w)
    (hcheck : CheckBinding D Δ Γ Ω i w) (hpairs : CyclicPairs D Δ (Env.hctx Γ Ω) w)
    (hob : CyclicRepr.OrdinaryBases D Δ (Env.hctx Γ Ω) v w)
    (hinit : w.initLfts ⊆ v.initLfts)
    (himage : w.toBC = v.toBC) (hw : EnvWrite Ω ⟨i, []⟩ w Ω')
    (hvis : CyclicRepr.SpineVis v w) (hfix : Value.SpineFixed v w) :
    CyclicPreparation D Δ Γ Ω Ω' := by
  refine ⟨.step (.cyclic hlook hrel hcheck hpairs hob hinit hw hfix) (.refl rfl),
    hw.cyclicRepr hlook hrel, ?_, hw.curFrame_bindings_length, ?_, ?_, ?_⟩
  · rw [hw.root_eq hlook]
    obtain ⟨⟨b, old⟩, hget, heq⟩ := Option.map_eq_some_iff.mp hlook
    simp only at heq
    subst old
    exact Env.BindingImages.update hget himage
  · rw [hw.root_eq hlook]
    obtain ⟨⟨b, old⟩, hget, heq⟩ := Option.map_eq_some_iff.mp hlook
    simp only at heq
    subst old
    exact Env.SpineVis.update hget hvis
  · rw [hw.root_eq hlook]
    exact Env.OrdinaryBases.update hlook hob
  · rw [hw.root_eq hlook]
    obtain ⟨⟨b, old⟩, hget, heq⟩ := Option.map_eq_some_iff.mp hlook
    simp only at heq
    subst old
    exact Env.SpineFixed_m173B.update hget hfix

theorem CyclicPreparation.shared_spine
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    {π : Path} {ℓ : LoanId} {α₀ : Lifetime}
    {τ₀ τ : BC.Ty} {α : Option Lifetime}
    (h : CyclicPreparation D Δ Γ Ω Ω')
    (hr : EnvRead Ω π (.shrBorrow ℓ α₀ τ₀ α τ))
    (hs : ∀ root, Ω.lookup π.pos = some root →
      CurrentViewSpine Γ root π.projs (.shrBorrow ℓ α₀ τ₀ α τ)) :
    EnvRead Ω' π (.shrBorrow ℓ α₀ τ₀ α τ) ∧
      (∀ root, Ω'.lookup π.pos = some root →
        CurrentViewSpine Γ root π.projs (.shrBorrow ℓ α₀ τ₀ α τ)) := by
  cases hr with
  | @base root hlook hr =>
      obtain ⟨root', hlook', hrel⟩ := h.views.lookup hlook
      obtain ⟨out, hs', hout⟩ := hrel.currentViewSpine (hs root hlook)
      obtain ⟨τ', rfl, hcurrent⟩ := hout.invert
      have himage := hrel.spine_image (hs root hlook) hs'
        (h.images.lookups hlook hlook') (h.spineVis.lookups hlook hlook')
      simp only [Value.toBC] at himage
      have heq : τ' = τ := (BC.Ty.shrBorrow.inj himage).2
      subst τ'
      refine ⟨.base hlook' hs'.read, ?_⟩
      intro other hother
      have heq := Option.some.inj (hother.symm.trans hlook')
      simpa only [heq] using hs'

end BorrowCheck.LLBCA

end
