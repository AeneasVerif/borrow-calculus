module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.GiveBackCarry
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.CallerKillStepsV
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.ContainerCover
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Core.FksLower
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Core.FksExit

/-!
# The mutable borrows below a cyclic conversion

ReorgEnd-MutableBorrow-Cyclic and ReorgEnd-PinnedMutableBorrow-Cyclic rewrite a (pinned) mutable
borrow `o` into a cyclic mutable borrow whose content `v'_c` is `o`'s content `v_c` with one loan
made cyclic. A mutable borrow below the cyclic borrow (at `.cycle :: S₁`) is one of the source
(at `.deref :: S₁`), with a value at most lowered, at a position whose folded ancestors hiding a
lifetime are kept, and which is never inside a folded value not hiding a lifetime (the cyclic
borrow is entered by no visible path). Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx}

/-- Below an invisible path, every path is invisible. -/
theorem Env.not_visiblePath_append {E : Env} {π : Path} (h : ¬ E.VisiblePath π) (S : PathElems) :
    ¬ E.VisiblePath (π ++ S) := fun ⟨x, v, hv, hvis⟩ =>
  h ⟨x, v, hv, Value.VisibleAlong.of_append hvis⟩

/-- Below a node with no visible child at `.deref`, every path through `.deref` is invisible. -/
theorem Env.not_visiblePath_deref {E : Env} {π : Path} {o : Value} (hr : EnvRead E π o)
    (ho : o.visibleChildAt .deref = none) (S : PathElems) :
    ¬ E.VisiblePath (π ++ (PathElem.deref :: S)) := by
  rintro ⟨x, v, hv, hvis⟩
  obtain ⟨hl, hrd⟩ := hr
  change E.bindings[π.pos]? = _ at hv
  have hl' : E.lookup π.pos = some v := by simp [Env.lookup, hv]
  obtain rfl := Option.some.inj (hl'.symm.trans hl)
  have h' := ((Read.visibleAlong_append hrd _).mp hvis).2
  rw [Value.visibleAlong_cons, ho] at h'
  simp at h'

namespace Call

variable {Δ : TyVarCtx}

/-- **A mutable borrow below a cyclic conversion is one of the source** (environment level), at
    an invisible site: the source borrow is at a position BC does not see, as far out of the
    current frame, with a value at most lowered, its folded ancestors hiding a lifetime kept, and
    the target borrow is inside no folded value not hiding a lifetime. -/
theorem EnvWrite.cyclicConvert_back {G : BC.LftCtx} {E E' : Env} {π : Path}
    {o v_c v'_c lo ln : Value} {L : PathElems} {ℓc : LoanId} {Αc : BC.LftSet}
    {β : Option Lifetime} {τ₀ τ₁ τ₂ τ₃ : BC.Ty}
    (hr : EnvRead E π o) (hw : EnvWrite E π (.cyclicMutBorrow ℓc Αc β τ₀ τ₁ τ₂ τ₃ v'_c) E')
    (hnv : E.OutsideCurFrame π → ∀ S, ¬ E.VisiblePath (π ++ (PathElem.deref :: S))) (ho : o.childAt .deref = some v_c)
    (hoadt : ∀ T n cons h τs υs ηs ζ φ, o ≠ .adt T n cons h τs υs ηs ζ φ)
    (hrl : Read v_c L lo) (hwl : Write v_c L ln v'_c) (hlo : ∀ e, lo.childAt e = none)
    (hln : ∀ e, ln.childAt e = none)
    (hloadt : ∀ T n cons h τs υs ηs ζ φ, lo ≠ .adt T n cons h τs υs ηs ζ φ)
    (hsub : ∀ Α, BC.Subtype D Δ.toBC G Α ln.toBC lo.toBC) (hvw : Env.VariantsWf D Δ E)
    {S : PathElems} {ℓ : LoanId} {a₀ : Lifetime} {a : Option Lifetime} {p₀ p : BC.Ty}
    {w : Value} (hx : EnvRead E' (π ++ S) (.mutBorrow ℓ a₀ a p₀ p w)) :
    ∃ S₁ w₀, EnvRead E (π ++ (PathElem.deref :: S₁)) (.mutBorrow ℓ a₀ a p₀ p w₀) ∧
      (E'.OutsideCurFrame (π ++ S) → ¬ E.VisiblePath (π ++ (PathElem.deref :: S₁)) ∧
        E.OutsideCurFrame (π ++ (PathElem.deref :: S₁))) ∧
      (∀ Α, BC.Subtype D Δ.toBC G Α w.toBC w₀.toBC) ∧
      (∀ x, E.InsideFoldedHiding (π ++ (PathElem.deref :: S₁)) x → E'.InsideFoldedHiding (π ++ S) x) ∧
      (∀ x, ¬ E'.InsideFoldedNotHiding (π ++ S) x) := by
  obtain ⟨p, Q⟩ := π
  cases hw with
  | @base root root' hl hwr hE =>
      obtain ⟨hl₀, hrd⟩ := hr
      obtain rfl := Option.some.inj (hl.symm.trans hl₀)
      obtain ⟨⟨b, r⟩, hg, hrb⟩ := Option.map_eq_some_iff.mp hl
      have hrb' : root = r := hrb.symm
      subst hrb' hE
      have hg' : (E.update p root').bindings[p]? = some (b, root') := by
        rw [Env.bindings_update _ _ _ hg, List.getElem?_set_self (List.getElem?_eq_some_iff.mp hg).1]
      have hl' : (E.update p root').lookup p = some root' := by simp [Env.lookup, hg']
      obtain ⟨hlx, hrx⟩ := hx
      change (E.update p root').lookup p = _ at hlx
      obtain rfl := Option.some.inj (hl'.symm.trans hlx)
      obtain ⟨S₁, w₀, rfl, hrS, hle, hIFH, hIFNH⟩ := Value.cyclicConvert_back hrd hwr ho hoadt hrl hwl
        hlo hln hloadt hsub (hvw.root hl) hrx
      refine ⟨S₁, w₀, .base hl hrS, fun ho' => ?_, hle, ?_, ?_⟩
      · have ho₀ : E.OutsideCurFrame ⟨p, Q ++ PathElem.deref :: S₁⟩ := by
          unfold Env.OutsideCurFrame at ho' ⊢
          rw [Env.curFrame_bindings_length_update] at ho'
          exact ho'
        refine ⟨?_, ho₀⟩
        rintro ⟨x, u, hu, hvu⟩
        change E.bindings[p]? = _ at hu
        rw [hg] at hu
        cases hu
        exact hnv ho₀ S₁ ⟨x, root, hg, hvu⟩
      · intro x hi
        obtain ⟨v, hv, hvi⟩ := Env.insideFoldedHiding_iff_along_lookup.mp hi
        change E.lookup p = _ at hv
        obtain rfl := Option.some.inj (hl.symm.trans hv)
        exact Env.insideFoldedHiding_iff_along_lookup.mpr ⟨_, hl', hIFH x hvi⟩
      · intro x hi
        obtain ⟨y, v, hv, hvi⟩ := Env.insideFoldedNotHiding_iff_along.mp hi
        change (E.update p root').bindings[p]? = _ at hv
        rw [hg'] at hv
        cases hv
        exact hIFNH x hvi

/-- **The clauses below a cyclic conversion at an invisible site**, from the source's. -/
theorem Env.CallerKillStepsBelow.of_cyclicConvert {Γ : BC.LftCtx} {F : Finset Lifetime}
    {X : List Lifetime} {E E' : Env} {π : Path}
    {o v_c v'_c lo ln : Value} {L : PathElems} {ℓc : LoanId} {Αc : BC.LftSet}
    {β : Option Lifetime} {τ₀ τ₁ τ₂ τ₃ : BC.Ty}
    (hpre : Env.KillStepsOutside D Δ Γ F X E)
    (hr : EnvRead E π o) (hw : EnvWrite E π (.cyclicMutBorrow ℓc Αc β τ₀ τ₁ τ₂ τ₃ v'_c) E')
    (hnv : E.OutsideCurFrame π → ∀ S, ¬ E.VisiblePath (π ++ (PathElem.deref :: S))) (ho : o.childAt .deref = some v_c)
    (hoadt : ∀ T n cons h τs υs ηs ζ φ, o ≠ .adt T n cons h τs υs ηs ζ φ)
    (hrl : Read v_c L lo) (hwl : Write v_c L ln v'_c) (hlo : ∀ e, lo.childAt e = none)
    (hln : ∀ e, ln.childAt e = none)
    (hloadt : ∀ T n cons h τs υs ηs ζ φ, lo ≠ .adt T n cons h τs υs ηs ζ φ)
    (hsub : ∀ Α, BC.Subtype D Δ.toBC (Γ.extend X []) Α ln.toBC lo.toBC) (hvw : Env.VariantsWf D Δ E) :
    Env.CallerKillStepsBelow D Δ Γ F X E' π := by
  intro S ℓ α₀ α τ_p_0 τ_p w hx _ hout hF hfr hfold
  obtain ⟨S₁, w₀, hx₀, hout₀, hle, hIFH, hIFNH⟩ :=
    EnvWrite.cyclicConvert_back hr hw hnv ho hoadt hrl hwl hlo hln hloadt hsub hvw hx
  obtain ⟨hlive, hkill⟩ := hpre _ ℓ α₀ α τ_p_0 τ_p w₀ hx₀ (hout₀ hout).1 (hout₀ hout).2 hF hfr
    (hfold.imp_right fun hn hi => hn (hIFH α₀ hi))
  refine ⟨fun ha => ?_, fun ha => ?_⟩
  · have h₀ := hlive (ha.imp_right fun hi => absurd hi (hIFNH α₀))
    unfold HasType at h₀ ⊢
    exact (hle ∅).trans h₀
  · have h₀ := hkill ha
    unfold HasType at h₀ ⊢
    exact ((hle ∅).mono (BC.Ctx.Le.kill_self _ _)).trans h₀

/-- **The outer-view clauses below a cyclic conversion at an invisible site**, from the
    source's. -/
theorem Env.CallerKillStepsVBelow.of_cyclicConvert {P : Lifetime → Lifetime → Prop}
    {Θ : BC.LftCtx} {E E' : Env} {π : Path}
    {o v_c v'_c lo ln : Value} {L : PathElems} {ℓc : LoanId} {Αc : BC.LftSet}
    {β : Option Lifetime} {τ₀ τ₁ τ₂ τ₃ : BC.Ty}
    (hpre : Env.CallerKillStepsV D Δ P Θ E)
    (hr : EnvRead E π o) (hw : EnvWrite E π (.cyclicMutBorrow ℓc Αc β τ₀ τ₁ τ₂ τ₃ v'_c) E')
    (hnv : E.OutsideCurFrame π → ∀ S, ¬ E.VisiblePath (π ++ (PathElem.deref :: S))) (ho : o.childAt .deref = some v_c)
    (hoadt : ∀ T n cons h τs υs ηs ζ φ, o ≠ .adt T n cons h τs υs ηs ζ φ)
    (hrl : Read v_c L lo) (hwl : Write v_c L ln v'_c) (hlo : ∀ e, lo.childAt e = none)
    (hln : ∀ e, ln.childAt e = none)
    (hloadt : ∀ T n cons h τs υs ηs ζ φ, lo ≠ .adt T n cons h τs υs ηs ζ φ)
    (hsub : ∀ Α, BC.Subtype D Δ.toBC Θ Α ln.toBC lo.toBC) (hvw : Env.VariantsWf D Δ E) :
    Env.CallerKillStepsVBelow D Δ P Θ E' π := by
  intro S ℓ α₀ a τ_p_0 τ_p w hx _ hout hP
  obtain ⟨S₁, w₀, hx₀, hout₀, hle, -, -⟩ :=
    EnvWrite.cyclicConvert_back hr hw hnv ho hoadt hrl hwl hlo hln hloadt hsub hvw hx
  have h₀ := hpre _ ℓ α₀ a τ_p_0 τ_p w₀ hx₀ (hout₀ hout).1 (hout₀ hout).2 hP
  unfold HasType at h₀ ⊢
  exact ((hle ∅).mono (BC.Ctx.Le.kill_self _ _)).trans h₀

/-- **The carry across a cyclic conversion** at a site invisible in every frame below the current
    one (lemma 21: a dying initial lifetime): the clauses below the converted borrow are the
    source's (`Env.CallerKillStepsBelow.of_cyclicConvert`). -/
theorem Env.KillStepsCarry.cyclicConvert {L Φ : Nat → Finset Lifetime} {Ξ : BC.LftCtx}
    {Ω Ω' : Env} {π : Path} {o v_c v'_c lo ln : Value} {L₀ : PathElems} {ℓc : LoanId}
    {Αc : BC.LftSet} {β : Option Lifetime} {τ₀ τ₁ τ₂ τ₃ : BC.Ty}
    (hr : EnvRead Ω π o) (hw : EnvWrite Ω π (.cyclicMutBorrow ℓc Αc β τ₀ τ₁ τ₂ τ₃ v'_c) Ω')
    (hsubW : ∀ Α, BC.Subtype D Δ.toBC (Env.hctx Ξ.thaw Ω) Α
      (Value.cyclicMutBorrow ℓc Αc β τ₀ τ₁ τ₂ τ₃ v'_c).toBC o.toBC)
    (hK : Env.hctx Ξ Ω = Env.hctx Ξ Ω')
    (hnv : ∀ k (π' : Path), π'.pos + Env.outOffset k Ω = π.pos → π'.projs = π.projs →
      (Env.outFrames^[k] Ω).OutsideCurFrame π' →
        ∀ S, ¬ (Env.outFrames^[k] Ω).VisiblePath (π' ++ (PathElem.deref :: S)))
    (ho : o.childAt .deref = some v_c)
    (hoadt : ∀ T n cons h τs υs ηs ζ φ, o ≠ .adt T n cons h τs υs ηs ζ φ)
    (hrl : Read v_c L₀ lo) (hwl : Write v_c L₀ ln v'_c) (hlo : ∀ e, lo.childAt e = none)
    (hln : ∀ e, ln.childAt e = none)
    (hloadt : ∀ T n cons h τs υs ηs ζ φ, lo ≠ .adt T n cons h τs υs ηs ζ φ)
    (hsub : ∀ Α, BC.Subtype D Δ.toBC (Env.hctx Ξ.thaw Ω) Α ln.toBC lo.toBC)
    (hvw : Env.VariantsWf D Δ Ω) :
    Env.KillStepsCarry D Δ L Φ Ξ Ω Ξ Ω' := fun k _ _ hk => by
  refine Env.KillStepsOutside.ofRun hK (Env.CallerKillSteps.iterate_write k hr hw
    (fun Α => (hsubW Α).mono (Env.hctx_thaw_le_run Ξ Ω)) (.inl hvw) (fun π' hp hq _ => ?_) hk.toRun)
  obtain ⟨hr', hw'⟩ := EnvWrite.iterate_outFrames_at hr hw k hp hq
  exact Env.CallerKillStepsBelow.of_cyclicConvert hk.toRun hr' hw' (hnv k π' hp hq) ho hoadt
    hrl hwl hlo hln hloadt (fun Α => (hsub Α).mono (Env.hctx_thaw_le_run Ξ Ω))
    (Env.VariantsWf.iterate_outFrames hvw k)

/-- **The outer-view carry across a cyclic conversion** at a site invisible in every frame below
    the current one (`Env.CallerKillStepsVBelow.of_cyclicConvert`). -/
theorem Env.KillStepsCarryV.cyclicConvert {L Φ : Nat → Finset Lifetime} {Ξ : BC.LftCtx}
    {Ω Ω' : Env} {π : Path} {o v_c v'_c lo ln : Value} {L₀ : PathElems} {ℓc : LoanId}
    {Αc : BC.LftSet} {β : Option Lifetime} {τ₀ τ₁ τ₂ τ₃ : BC.Ty}
    (hr : EnvRead Ω π o) (hw : EnvWrite Ω π (.cyclicMutBorrow ℓc Αc β τ₀ τ₁ τ₂ τ₃ v'_c) Ω')
    (hsubW : ∀ Α, BC.Subtype D Δ.toBC (Env.hctx Ξ.thaw Ω) Α
      (Value.cyclicMutBorrow ℓc Αc β τ₀ τ₁ τ₂ τ₃ v'_c).toBC o.toBC)
    (hK : Env.hctx Ξ Ω = Env.hctx Ξ Ω')
    (hnv : ∀ k (π' : Path), π'.pos + Env.outOffset k Ω = π.pos → π'.projs = π.projs →
      (Env.outFrames^[k] Ω).OutsideCurFrame π' →
        ∀ S, ¬ (Env.outFrames^[k] Ω).VisiblePath (π' ++ (PathElem.deref :: S)))
    (ho : o.childAt .deref = some v_c)
    (hoadt : ∀ T n cons h τs υs ηs ζ φ, o ≠ .adt T n cons h τs υs ηs ζ φ)
    (hrl : Read v_c L₀ lo) (hwl : Write v_c L₀ ln v'_c) (hlo : ∀ e, lo.childAt e = none)
    (hln : ∀ e, ln.childAt e = none)
    (hloadt : ∀ T n cons h τs υs ηs ζ φ, lo ≠ .adt T n cons h τs υs ηs ζ φ)
    (hsub : ∀ Α, BC.Subtype D Δ.toBC (Env.hctx Ξ.thaw Ω) Α ln.toBC lo.toBC)
    (hvw : Env.VariantsWf D Δ Ω) :
    Env.KillStepsCarryV D Δ L Φ Ξ Ω Ξ Ω' := Env.KillStepsCarryV.of_pairs_m290B fun k _ _ hk => by
  have hk' := hk.mono (fun _ _ => id) (Env.hctx_thaw_le_run Ξ Ω)
  refine (Env.CallerKillStepsV.iterate_write k hr hw
    (fun Α => (hsubW Α).mono (Env.hctx_thaw_le_run Ξ Ω)) (.inl hvw) (fun π' hp hq _ => ?_) hk').mono
    (fun _ _ => id) (Env.hctx_run_le_thaw hK)
  obtain ⟨hr', hw'⟩ := EnvWrite.iterate_outFrames_at hr hw k hp hq
  exact Env.CallerKillStepsVBelow.of_cyclicConvert hk' hr' hw' (hnv k π' hp hq) ho hoadt hrl hwl
    hlo hln hloadt (fun Α => (hsub Α).mono (Env.hctx_thaw_le_run Ξ Ω))
    (Env.VariantsWf.iterate_outFrames hvw k)

end Call

end BorrowCheck.LLBCA

end
