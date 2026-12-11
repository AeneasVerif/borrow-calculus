module

public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Preparation.MixedPreparation
public import BorrowCheck.LLBCA.Proofs.Sim.Paths.VisibleViewSpine

@[expose] public section

namespace BorrowCheck.LLBCA

theorem InitialViews.visibleViewSpine
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Ξ : BC.LftCtx} {v w out : Value} {P : PathElems}
    (h : InitialViews D Δ Γ v w) (hs : VisibleViewSpine Ξ v P out) :
    ∃ out', VisibleViewSpine Ξ w P out' ∧ InitialViews D Δ Γ out out' := by
  induction P generalizing v w with
  | nil =>
      change v = out at hs
      subst out
      exact ⟨w, rfl, h⟩
  | cons e P ih =>
      cases v with
      | box child =>
          cases e with
          | deref =>
              obtain ⟨c, rfl, hc⟩ := h.invert
              exact ih hc hs
          | var | loan | cycle | bot | field | ifThenElse => cases hs
      | mutBorrow ℓ a₀ a p child =>
          cases e with
          | deref =>
              obtain ⟨c, rfl, hc⟩ := h.invert
              exact ih hc hs
          | var | loan | cycle | bot | field | ifThenElse => cases hs
      | shrLoan vis ℓ a child =>
          cases e with
          | loan =>
              obtain ⟨c, rfl, hc⟩ := h.invert
              exact ih hc hs
          | var | deref | cycle | bot | field | ifThenElse => cases hs
      | fakeMutLoan a child =>
          cases e with
          | loan =>
              obtain ⟨c, rfl, hc⟩ := h.invert
              obtain ⟨out', hs', ho⟩ := ih hc hs.2
              exact ⟨out', ⟨hs.1, hs'⟩, ho⟩
          | var | deref | cycle | bot | field | ifThenElse => cases hs
      | resLoan res ℓ a₀ a p child vis b₀ b f ts =>
          cases res with
          | false =>
              cases e with
              | var | deref | loan | cycle | bot | field | ifThenElse => cases hs
          | true =>
              cases e with
              | loan =>
                  obtain ⟨c, rfl, hc⟩ := h.invert
                  exact ih hc hs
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
      | adt T n cons as args vs =>
          cases cons with
          | false =>
              cases e with
              | var | deref | loan | cycle | bot | field | ifThenElse => cases hs
          | true =>
              cases e with
              | field i =>
                  obtain ⟨ws, rfl, hr⟩ := h.invert
                  obtain ⟨hi, hs⟩ := hs
                  have hlen := hr.forall₂.length_eq
                  have hi' : i < ws.length := by omega
                  obtain ⟨out', hs', ho⟩ := ih (hr.forall₂.get hi hi') hs
                  exact ⟨out', ⟨hi', hs'⟩, ho⟩
              | var | deref | loan | cycle | bot | ifThenElse => cases hs
      | lit | var | mutLoan | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow | pinnedMutBorrow
      | virtualMutLoan | shrBorrow | deadShrBorrow | bot | resBorrow
      | activatedResLoan | activatedResBorrow | cyclicResLoan | cyclicResBorrow
      | ifThenElse | fnPtr | variants =>
          cases e with
          | var | deref | loan | cycle | bot | field | ifThenElse => cases hs

theorem CyclicRepr.visibleViewSpine
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Ξ : BC.LftCtx} {v w out : Value} {P : PathElems}
    (h : CyclicRepr D Δ Γ v w) (hs : VisibleViewSpine Ξ v P out) :
    ∃ out', VisibleViewSpine Ξ w P out' ∧ CyclicRepr D Δ Γ out out' := by
  induction P generalizing v w with
  | nil =>
      change v = out at hs
      subst out
      exact ⟨w, rfl, h⟩
  | cons e P ih =>
      cases v with
      | box child =>
          cases e with
          | deref =>
              obtain ⟨c, rfl, hc⟩ := h.invert
              exact ih hc hs
          | var | loan | cycle | bot | field | ifThenElse => cases hs
      | mutBorrow ℓ a₀ a p child =>
          cases e with
          | deref =>
              obtain ⟨c, rfl, hc⟩ := h.invert
              exact ih hc hs
          | var | loan | cycle | bot | field | ifThenElse => cases hs
      | shrLoan vis ℓ a child =>
          cases e with
          | loan =>
              obtain ⟨vis', c, rfl, -, hc⟩ := h.invert
              exact ih hc hs
          | var | deref | cycle | bot | field | ifThenElse => cases hs
      | fakeMutLoan a child =>
          cases e with
          | loan =>
              obtain ⟨c, rfl, hc⟩ := h.invert
              obtain ⟨out', hs', ho⟩ := ih hc hs.2
              exact ⟨out', ⟨hs.1, hs'⟩, ho⟩
          | var | deref | cycle | bot | field | ifThenElse => cases hs
      | resLoan res ℓ a₀ a p child vis b₀ b f ts =>
          cases res with
          | false =>
              cases e with
              | var | deref | loan | cycle | bot | field | ifThenElse => cases hs
          | true =>
              cases e with
              | loan =>
                  obtain ⟨c, ts', rfl, -, hc⟩ := h.invert
                  exact ih hc hs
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
      | adt T n cons as args vs =>
          cases cons with
          | false =>
              cases e with
              | var | deref | loan | cycle | bot | field | ifThenElse => cases hs
          | true =>
              cases e with
              | field i =>
                  obtain ⟨q, as', ws, ζ', φ', rfl, hflag, hr, -⟩ := h.invert
                  have hq : q = true := by
                    rcases hflag with hflag | hflag
                    · exact hflag.1
                    · cases hflag.1
                  subst q
                  obtain ⟨hi, hs⟩ := hs
                  have hlen := hr.forall₂.length_eq
                  have hi' : i < ws.length := by omega
                  obtain ⟨out', hs', ho⟩ := ih (hr.forall₂.get hi hi') hs
                  exact ⟨out', ⟨hi', hs'⟩, ho⟩
              | var | deref | loan | cycle | bot | ifThenElse => cases hs
      | lit | var | mutLoan | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow | pinnedMutBorrow
      | virtualMutLoan | shrBorrow | deadShrBorrow | bot | resBorrow
      | activatedResLoan | activatedResBorrow | cyclicResLoan | cyclicResBorrow
      | ifThenElse | fnPtr | variants =>
          cases e with
          | var | deref | loan | cycle | bot | field | ifThenElse => cases hs

theorem CyclicRepr.visible_spine_image
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Ξ : BC.LftCtx}
    {v w out out' : Value} {P : PathElems}
    (h : CyclicRepr D Δ Γ v w) (hs : VisibleViewSpine Ξ v P out)
    (hs' : VisibleViewSpine Ξ w P out') (heq : w.toBC = v.toBC)
    (hsv : CyclicRepr.SpineVis v w) : out'.toBC = out.toBC := by
  induction hs.read generalizing w with
  | ifThenElse hv hp hr ih =>
      subst_vars
      cases hs
  | pinnedMutBorrow hv hp hr ih =>
      subst_vars
      cases hs
  | base hp hv =>
      subst_vars
      exact heq
  | derefBox hv hp hr ih =>
      subst_vars
      obtain ⟨child, rfl, hc⟩ := h.invert
      simp only [Value.toBC] at heq
      simp only [CyclicRepr.SpineVis] at hsv
      exact ih hc hs hs' (BC.Ty.box.inj heq) hsv
  | derefMutBorrow hv hp hr ih =>
      subst_vars
      obtain ⟨child, rfl, hc⟩ := h.invert
      simp only [Value.toBC] at heq
      simp only [CyclicRepr.SpineVis] at hsv
      exact ih hc hs hs' (BC.Ty.mutBorrow.inj heq).2.2 hsv
  | fakeMutLoan hv hp hr ih =>
      subst_vars
      obtain ⟨child, rfl, hc⟩ := h.invert
      simp only [Value.toBC] at heq
      simp only [CyclicRepr.SpineVis] at hsv
      exact ih hc hs.2 hs'.2 (BC.Ty.mutLoan.inj heq).2 hsv
  | @shrLoan source out child vis ℓ a P Q hv hp hr ih =>
      subst_vars
      obtain ⟨vis', child', rfl, -, hc⟩ := h.invert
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
  | @resLoan source out child res vis ℓ a₀ b₀ a b p f ts P Q hv hp hr ih =>
      subst_vars
      cases res with
      | false => cases hs
      | true =>
          obtain ⟨child', ts', rfl, -, hc⟩ := h.invert
          simp only [Value.toBC, BC.Ty.resLoan.injEq, true_and] at heq
          simp only [CyclicRepr.SpineVis] at hsv
          exact ih hc hs hs' heq.1 hsv
  | @fieldTuple source out child vs i P Q hv hget hp hr ih =>
      subst_vars
      obtain ⟨ws, rfl, hrel⟩ := h.invert
      obtain ⟨hi, hs⟩ := hs
      obtain ⟨hi', hs'⟩ := hs'
      have hc := hrel.forall₂.get hi hi'
      simp only [List.get_eq_getElem] at hc
      have hv : vs[i] = child := Option.some.inj ((List.getElem?_eq_getElem hi).symm.trans hget)
      have himage := congrArg (fun xs => xs[i]?) (BC.Ty.tuple.inj (by simpa only [Value.toBC] using heq))
      simp only [CyclicRepr.SpineVis] at hsv
      simp only [List.getElem?_map, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hi',
        Option.map_some, Option.some.injEq] at himage
      have hsv' := hsv i hi hi'
      rw [hv] at hc hs himage hsv'
      exact ih hc hs hs' himage hsv'
  | @fieldAdt source out child T n cons as args vs _ _ _ i P Q hv hget hp hr ih =>
      subst_vars
      cases cons with
      | false => cases hs
      | true =>
          obtain ⟨q, as', ws, ζ', φ', rfl, hflag, hrel, -⟩ := h.invert
          have hq : q = true := by
            rcases hflag with hflag | hflag
            · exact hflag.1
            · cases hflag.1
          subst q
          obtain ⟨hi, hs⟩ := hs
          obtain ⟨hi', hs'⟩ := hs'
          have hc := hrel.forall₂.get hi hi'
          simp only [List.get_eq_getElem] at hc
          have hv : vs[i] = child := Option.some.inj ((List.getElem?_eq_getElem hi).symm.trans hget)
          simp only [Value.toBC, BC.Ty.cons.injEq, true_and] at heq
          have himage := congrArg (fun xs => xs[i]?) heq
          simp only [List.getElem?_map, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hi',
            Option.map_some, Option.some.injEq] at himage
          simp only [CyclicRepr.SpineVis] at hsv
          have hsv' := hsv i hi hi'
          rw [hv] at hc hs himage hsv'
          exact ih hc hs hs' himage hsv'
  | var hv hp hr ih
  | cyclicMutBorrow hv hp hr ih | virtualMutLoan hv hp hr ih | bot hv hp hr ih
  | deadShrBorrow hv hp hr ih | deadMutBorrow hv hp hr ih
  | activatedResLoan hv hp hr ih | activatedResBorrow hv hp hr ih | cyclicResLoan hv hp hr ih =>
      subst_vars
      cases hs
  | fieldVariants hv hget hp hr ih =>
      subst_vars
      cases hs

private theorem image_at {vs ws : List Value} {i : Nat} {v w : Value}
    (heq : ws.map Value.toBC = vs.map Value.toBC)
    (hv : vs[i]? = some v) (hw : ws[i]? = some w) : w.toBC = v.toBC := by
  have hi := congrArg (fun xs => xs[i]?) heq
  simpa only [List.getElem?_map, hv, hw, Option.map_some, Option.some.injEq] using hi

theorem CyclicRepr.write_visible_image
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Ξ : BC.LftCtx}
    {v w out new endpoint : Value} {P : PathElems}
    (h : CyclicRepr D Δ Γ v w) (hs : VisibleViewSpine Ξ v P endpoint)
    (heq : w.toBC = v.toBC) (hw : Write v P new out) (hsv : CyclicRepr.SpineVis v w) :
    ∃ out', Write w P new out' ∧ out'.toBC = out.toBC := by
  induction hw generalizing w with
  | ifThenElse hv hp hout hw ih =>
      subst_vars
      cases hs
  | pinnedMutBorrow hv hp hout hw ih =>
      subst_vars
      cases hs
  | @base source replacement target P hp hout =>
      subst hp; subst hout
      exact ⟨target, .base rfl rfl, rfl⟩
  | derefBox hv hp hout hw ih =>
      subst_vars
      obtain ⟨child, rfl, hc⟩ := h.invert
      simp only [Value.toBC] at heq
      simp only [CyclicRepr.SpineVis] at hsv
      obtain ⟨out', hw', heq'⟩ := ih hc hs (BC.Ty.box.inj heq) hsv
      refine ⟨.box out', .derefBox rfl rfl rfl hw', ?_⟩
      simp only [Value.toBC, heq']
  | derefMutBorrow hv hp hout hw ih =>
      subst_vars
      obtain ⟨child, rfl, hc⟩ := h.invert
      simp only [Value.toBC] at heq
      simp only [CyclicRepr.SpineVis] at hsv
      obtain ⟨out', hw', heq'⟩ := ih hc hs (BC.Ty.mutBorrow.inj heq).2.2 hsv
      refine ⟨_, .derefMutBorrow rfl rfl rfl hw', ?_⟩
      simp only [Value.toBC, heq']
  | fakeMutLoan hv hp hout hw ih =>
      subst_vars
      obtain ⟨child, rfl, hc⟩ := h.invert
      simp only [Value.toBC] at heq
      simp only [CyclicRepr.SpineVis] at hsv
      obtain ⟨out', hw', heq'⟩ := ih hc hs.2 (BC.Ty.mutLoan.inj heq).2 hsv
      refine ⟨_, .fakeMutLoan rfl rfl rfl hw', ?_⟩
      simp only [Value.toBC, heq']
  | @shrLoan source new target child child' vis ℓ a P Q hv hp hout hw ih =>
      subst_vars
      obtain ⟨vis', child, rfl, -, hc⟩ := h.invert
      simp only [CyclicRepr.SpineVis] at hsv
      obtain ⟨hvv, hsv⟩ := hsv
      subst vis'
      cases vis with
      | false =>
          simp only [Value.toBC] at heq
          obtain ⟨out', hw', heq'⟩ := ih hc hs heq hsv
          exact ⟨.shrLoan false ℓ a out', .shrLoan rfl rfl rfl hw',
            by simpa only [Value.toBC] using heq'⟩
      | true =>
          simp only [Value.toBC] at heq
          obtain ⟨out', hw', heq'⟩ := ih hc hs (BC.Ty.shrLoan.inj heq).2 hsv
          refine ⟨.shrLoan true ℓ a out', .shrLoan rfl rfl rfl hw', ?_⟩
          simp only [Value.toBC, heq']
  | @resLoan source new target child child' res vis ℓ a₀ b₀ a b p f ts P Q hv hp hout hw ih =>
      subst_vars
      cases res with
      | false => cases hs
      | true =>
          obtain ⟨child, ts', rfl, -, hc⟩ := h.invert
          simp only [Value.toBC, BC.Ty.resLoan.injEq, true_and] at heq
          simp only [CyclicRepr.SpineVis] at hsv
          obtain ⟨out', hw', heq'⟩ := ih hc hs heq.1 hsv
          refine ⟨.resLoan true ℓ a₀ a p out' vis b₀ b f ts', .resLoan rfl rfl rfl hw', ?_⟩
          simp only [Value.toBC, heq', heq.2]
  | fieldTuple hv hget hp hout hw ih =>
      subst_vars
      obtain ⟨ws, rfl, hr⟩ := h.invert
      obtain ⟨child, hchild, hc⟩ := hr.lookup hget
      obtain ⟨hi, hs⟩ := hs
      rw [(List.getElem?_eq_some_iff.mp hget).2] at hs
      simp only [Value.toBC] at heq
      have hmap := BC.Ty.tuple.inj heq
      simp only [CyclicRepr.SpineVis] at hsv
      obtain ⟨out', hw', heq'⟩ := ih hc hs (image_at hmap hget hchild)
        (CyclicRepr.SpineVis.of_lookup hsv hget hchild)
      refine ⟨_, .fieldTuple rfl hchild rfl rfl hw', ?_⟩
      simp only [Value.toBC, List.map_set, hmap, heq']
  | @fieldAdt source new target child child' T n cons as args vs _ _ _ i P Q hv hget hp hout hw ih =>
      subst_vars
      cases cons with
      | false => cases hs
      | true =>
          obtain ⟨q, as', ws, ζ', φ', rfl, hflag, hr, -⟩ := h.invert
          have hq : q = true := by
            rcases hflag with hflag | hflag
            · exact hflag.1
            · cases hflag.1
          subst q
          obtain ⟨child, hchild, hc⟩ := hr.lookup hget
          obtain ⟨hi, hs⟩ := hs
          rw [(List.getElem?_eq_some_iff.mp hget).2] at hs
          simp only [Value.toBC] at heq
          have hmap := (BC.Ty.cons.inj heq).2.2.2
          simp only [CyclicRepr.SpineVis] at hsv
          obtain ⟨out', hw', heq'⟩ := ih hc hs (image_at hmap hget hchild)
            (CyclicRepr.SpineVis.of_lookup hsv hget hchild)
          refine ⟨_, .fieldAdt rfl hchild rfl rfl hw', ?_⟩
          simp only [Value.toBC, List.map_set, hmap, heq']
  | var hv hp hout hw ih
  | cyclicMutBorrow hv hp hout hw ih | virtualMutLoan hv hp hout hw ih | bot hv hp hout hw ih
  | deadShrBorrow hv hp hout hw ih | deadMutBorrow hv hp hout hw ih
  | activatedResLoan hv hp hout hw ih | activatedResBorrow hv hp hout hw ih
  | cyclicResLoan hv hp hout hw ih => subst_vars; cases hs
  | fieldVariants hv hget hp hout hw ih =>
      subst_vars
      cases hs

theorem InitialPreparation.visible_shared_spine
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    {π : Path} {ℓ : LoanId} {a₀ : Lifetime} {initial current : BC.Ty} {a : Option Lifetime}
    (h : InitialPreparation D Δ Γ Ω Ω')
    (hr : EnvRead Ω π (.shrBorrow ℓ a₀ initial a current))
    (hs : ∀ root, Ω.lookup π.pos = some root →
      VisibleViewSpine Γ root π.projs (.shrBorrow ℓ a₀ initial a current)) :
    ∃ initial', EnvRead Ω' π (.shrBorrow ℓ a₀ initial' a current) ∧
      (∀ root, Ω'.lookup π.pos = some root →
        VisibleViewSpine Γ root π.projs (.shrBorrow ℓ a₀ initial' a current)) ∧
      BC.SharedSubtype D Δ.toBC (Env.hctx Γ Ω) initial' initial := by
  cases hr with
  | @base root hlook hr =>
      obtain ⟨root', hlook', hrel⟩ := h.views.lookup hlook
      obtain ⟨leaf, hspine, hleaf⟩ := hrel.visibleViewSpine (hs root hlook)
      obtain ⟨initial', rfl, hbelow⟩ := hleaf.invert
      refine ⟨initial', .base hlook' hspine.read, ?_, hbelow⟩
      intro other hother
      cases Option.some.inj (hlook'.symm.trans hother)
      exact hspine

theorem CyclicPreparation.visible_shared_spine
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    {π : Path} {ℓ : LoanId} {a₀ : Lifetime} {initial current : BC.Ty} {a : Option Lifetime}
    (h : CyclicPreparation D Δ Γ Ω Ω')
    (hr : EnvRead Ω π (.shrBorrow ℓ a₀ initial a current))
    (hs : ∀ root, Ω.lookup π.pos = some root →
      VisibleViewSpine Γ root π.projs (.shrBorrow ℓ a₀ initial a current)) :
    EnvRead Ω' π (.shrBorrow ℓ a₀ initial a current) ∧
      (∀ root, Ω'.lookup π.pos = some root →
        VisibleViewSpine Γ root π.projs (.shrBorrow ℓ a₀ initial a current)) := by
  cases hr with
  | @base root hlook hr =>
      obtain ⟨root', hlook', hrel⟩ := h.views.lookup hlook
      obtain ⟨leaf, hspine, hleaf⟩ := hrel.visibleViewSpine (hs root hlook)
      obtain ⟨current', rfl, hbelow⟩ := hleaf.invert
      have himage := hrel.visible_spine_image (hs root hlook) hspine
        (h.images.lookups hlook hlook') (h.spineVis.lookups hlook hlook')
      simp only [Value.toBC] at himage
      have heq := (BC.Ty.shrBorrow.inj himage).2
      subst current'
      refine ⟨.base hlook' hspine.read, ?_⟩
      intro other hother
      cases Option.some.inj (hlook'.symm.trans hother)
      exact hspine

theorem MatchPreparation.visible_shared_spine
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    {π : Path} {ℓ : LoanId} {a₀ : Lifetime} {initial current : BC.Ty} {a : Option Lifetime}
    (h : MatchPreparation D Δ Γ Ω Ω')
    (hr : EnvRead Ω π (.shrBorrow ℓ a₀ initial a current))
    (hs : ∀ root, Ω.lookup π.pos = some root →
      VisibleViewSpine Γ root π.projs (.shrBorrow ℓ a₀ initial a current)) :
    ∃ initial', EnvRead Ω' π (.shrBorrow ℓ a₀ initial' a current) ∧
      (∀ root, Ω'.lookup π.pos = some root →
        VisibleViewSpine Γ root π.projs (.shrBorrow ℓ a₀ initial' a current)) := by
  induction h generalizing initial with
  | initial h =>
      obtain ⟨initial', hr', hs', -⟩ := h.visible_shared_spine hr hs
      exact ⟨initial', hr', hs'⟩
  | cyclic h =>
      obtain ⟨hr', hs'⟩ := h.visible_shared_spine hr hs
      exact ⟨initial, hr', hs'⟩
  | trans h₀ h₁ ih₀ ih₁ =>
      obtain ⟨middle, hr₀, hs₀⟩ := ih₀ hr hs
      exact ih₁ hr₀ hs₀

theorem Env.CyclicRepr.write_visible_image
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Ξ : BC.LftCtx} {Ω Ω' out : Env}
    {π : Path} {endpoint new : Value}
    (h : Env.CyclicRepr D Δ Γ Ω Ω') (hi : Env.BindingImages Ω Ω')
    (hs : ∀ root, Ω.lookup π.pos = some root → VisibleViewSpine Ξ root π.projs endpoint)
    (hw : EnvWrite Ω π new out) (hv : Env.SpineVis Ω Ω') :
    ∃ out', EnvWrite Ω' π new out' ∧ Env.BindingImages out out' := by
  cases hw with
  | @base root target hlook hw heq =>
      subst out
      obtain ⟨root', hlook', hroot⟩ := h.lookup hlook
      obtain ⟨target', hw', htarget⟩ := hroot.write_visible_image
        (hs root hlook) (hi.lookups hlook hlook') hw (hv.lookups hlook hlook')
      refine ⟨Ω'.update π.pos target', .base hlook' hw' rfl, ?_⟩
      obtain ⟨⟨b, old⟩, hget, he⟩ := Option.map_eq_some_iff.mp hlook
      simp only at he
      subst old
      obtain ⟨⟨b', old'⟩, hget', he'⟩ := Option.map_eq_some_iff.mp hlook'
      simp only at he'
      subst old'
      exact hi.update_both hget hget' htarget

theorem MatchPreparation.write_visible_image
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' out : Env}
    {π : Path} {ℓ : LoanId} {a₀ : Lifetime} {initial current : BC.Ty}
    {a : Option Lifetime} {new : Value}
    (h : MatchPreparation D Δ Γ Ω Ω')
    (hr : EnvRead Ω π (.shrBorrow ℓ a₀ initial a current))
    (hs : ∀ root, Ω.lookup π.pos = some root →
      VisibleViewSpine Γ root π.projs (.shrBorrow ℓ a₀ initial a current))
    (hw : EnvWrite Ω π new out) :
    ∃ out', EnvWrite Ω' π new out' ∧ out'.toBC = out.toBC := by
  induction h generalizing initial out with
  | initial h =>
      obtain ⟨out', hw', houtputs⟩ := h.views.write (InitialViews.refl new) hw
      have hframe : out'.curFrame.bindings.length = out.curFrame.bindings.length :=
        (hw'.curFrame_bindings_length.trans h.frameLength).trans hw.curFrame_bindings_length.symm
      exact ⟨out', hw', houtputs.toBC_eq hframe⟩
  | cyclic h =>
      obtain ⟨out', hw', houtputs⟩ := h.views.write_visible_image h.images hs hw h.spineVis
      have hframe : out'.curFrame.bindings.length = out.curFrame.bindings.length :=
        (hw'.curFrame_bindings_length.trans h.frameLength).trans hw.curFrame_bindings_length.symm
      exact ⟨out', hw', houtputs.toBC_eq hframe⟩
  | trans h₀ h₁ ih₀ ih₁ =>
      obtain ⟨middle, hr₀, hs₀⟩ := h₀.visible_shared_spine hr hs
      obtain ⟨out₀, hw₀, he₀⟩ := ih₀ hr hs hw
      obtain ⟨out₁, hw₁, he₁⟩ := ih₁ hr₀ hs₀ hw₀
      exact ⟨out₁, hw₁, he₁.trans he₀⟩

end BorrowCheck.LLBCA

end
