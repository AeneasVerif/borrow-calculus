module

public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Refinement

@[expose] public section

namespace BorrowCheck.LLBCA

/-- Initial changes preserve the current frame's binders and converted values
    once its actual boundary is fixed. A binding relation alone is insufficient
    to identify that boundary. -/
theorem Env.InitialViews.curFrame_map
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (h : Env.InitialViews D Δ Γ Ω Ω')
    (hlen : Ω'.curFrame.bindings.length = Ω.curFrame.bindings.length) :
    Ω'.curFrame.bindings.map (fun p => (p.1, p.2.toBC)) =
      Ω.curFrame.bindings.map (fun p => (p.1, p.2.toBC)) := by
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
      exact Prod.ext hr.1.symm hr.2.toBC_eq

theorem Env.InitialViews.toBC_eq
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (h : Env.InitialViews D Δ Γ Ω Ω')
    (hlen : Ω'.curFrame.bindings.length = Ω.curFrame.bindings.length) :
    Ω'.toBC = Ω.toBC := by
  let f := fun p : Binder × BC.Ty =>
    match p.1 with
    | .named x => some (x, p.2)
    | .anon => none
  have hmap (xs : List (Binder × Value)) :
      (xs.map (fun p => (p.1, p.2.toBC))).filterMap f = bindingsToBC xs := by
    rw [List.filterMap_map]
    unfold bindingsToBC
    congr 1
  have hm := h.curFrame_map hlen
  have heq := congrArg (List.filterMap f) hm
  rw [hmap, hmap] at heq
  exact congrArg BC.Env.mk heq

theorem Env.InitialViews.findVarPos_eq
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (h : Env.InitialViews D Δ Γ Ω Ω')
    (hlen : Ω'.curFrame.bindings.length = Ω.curFrame.bindings.length) (x : String) :
    Ω'.findVarPos x = Ω.findVarPos x := by
  have heq := congrArg
    (List.findIdx? fun p : Binder × BC.Ty => p.1 == .named x)
    (h.curFrame_map hlen)
  simpa only [List.findIdx?_map, Function.comp_def, Env.findVarPos] using heq

theorem Env.InitialViews.place
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γp : BC.LftCtx} {Ω Ω' : Env}
    {p : BC.Place} {k : Capa} {v : Value} {π : Path}
    (h : Env.InitialViews D Δ Γ Ω Ω')
    (hlen : Ω'.curFrame.bindings.length = Ω.curFrame.bindings.length)
    (hp : Place Γp Ω p k v π)
    (hu : Ω'.upConstraints = Ω.upConstraints := by rfl) :
    ∃ w, Place Γp Ω' p k w π ∧ LLBCA.InitialViews D Δ Γ v w := by
  cases hp with
  | base hfind hlook heval =>
      obtain ⟨root, hlook', hroot⟩ := h.lookup hlook
      obtain ⟨w, heval', hrel⟩ := h.placeEval hroot heval
      rw [← h.hctx_eq _ hu] at heval'
      exact ⟨w, .base ((h.findVarPos_eq hlen p.var).trans hfind) hlook' heval', hrel⟩

/-- Initial preparation preserves the actual constructor, header, and endpoint
    path of the original match witness; only nested initial views may differ. -/
theorem Env.InitialViews.place_adt
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γp : BC.LftCtx} {Ω Ω' : Env}
    {p : BC.Place} {k : Capa} {π : Path} {T : String} {c : Nat} {cons : Bool}
    {αs : Option AdtHeader} {τs : List BC.Ty} {vs : List Value}
    (h : Env.InitialViews D Δ Γ Ω Ω')
    (hlen : Ω'.curFrame.bindings.length = Ω.curFrame.bindings.length)
    (hp : Place Γp Ω p k (.adt T c cons αs τs vs ηs ζ φ) π)
    (hu : Ω'.upConstraints = Ω.upConstraints := by rfl) :
    ∃ ws, Place Γp Ω' p k (.adt T c cons αs τs ws ηs ζ φ) π ∧
      InitialViewsList D Δ Γ vs ws := by
  obtain ⟨w, hp', hrel⟩ := h.place hlen hp hu
  obtain ⟨ws, rfl, hfields⟩ := hrel.invert
  exact ⟨ws, hp', hfields⟩

/-- The canonical current-view spine, including its dead-FML and unfolded-ADT
    restrictions, survives initial preparation at the identical physical path. -/
theorem InitialViews.currentViewSpine
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ_s : BC.LftCtx}
    {v w out : Value} {Pi : PathElems}
    (h : InitialViews D Δ Γ v w) (hs : CurrentViewSpine Γ_s v Pi out) :
    ∃ out', CurrentViewSpine Γ_s w Pi out' ∧ InitialViews D Δ Γ out out' := by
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
              obtain ⟨c, rfl, hc⟩ := h.invert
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
                  obtain ⟨ws, rfl, hr⟩ := h.invert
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
      | deadShrBorrow α τ v | bot v τ | ifThenElse s b v τ | fnPtr f τs τ_fn
      | variants T n τs vs V =>
          cases e with
          | var | deref | loan | cycle | bot | field | ifThenElse => cases hs

/-- An actual initial generator preserves the whole current-frame BC image,
    not merely the converted value at the written physical path. -/
theorem EnvWrite.initial_toBC_eq
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    {i : Nat} {v v' : Value} {Pi : PathElems}
    {ℓ : LoanId} {α₀ : Lifetime} {τ₀ τ'₀ τ : BC.Ty}
    {α : Option Lifetime}
    (hlook : Ω.lookup i = some v)
    (hr : Read v Pi (.shrBorrow ℓ α₀ τ₀ α τ))
    (hs : BC.SharedSubtype D Δ.toBC Γ τ'₀ τ₀)
    (hw : Write v Pi (.shrBorrow ℓ α₀ τ'₀ α τ) v')
    (hroot : EnvWrite Ω ⟨i, []⟩ v' Ω') : Ω'.toBC = Ω.toBC := by
  have henv := hroot.initialViews hlook (InitialViews.of_write hr hs hw)
  apply henv.toBC_eq
  rw [hroot.root_eq hlook]
  exact Env.curFrame_bindings_length_update Ω i v'

end BorrowCheck.LLBCA

end
