module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.KitRetype
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Core.FksLower
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.CallerKillStepsH
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.GiveBackCarry
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.OutOffset
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.CallerKillStepsV
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.CyclicConvert
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.HeaderClosed

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

/-! # The stored kill-steps across the End-site lowering writes (KC-2, proof layer)

`reports/bc3-hcs-design-v17.md` R27.17 §1 (KC-2, w3's End-site producers), `reports/bc3-w3-kc2.md`.
A lowering write of `ReorgEnd` replaces one node by one of the same shape whose BC view is below
the old one. It lowers the BC view of every ancestor, keeping the mutable-borrow views' lifetime
and promise (`Value.MBViewLe.of_write`, hence `Value.RetypeViews.of_lowerWrite`), so a BC header of
the source at a position not extending the write is one of the target
(`Env.BCHeaderAt.lowerWrite_fwd`) and a header-less position of the target is one of the source.
The stored part of the header-relative kill-steps (`Call.Env.CallerKillStepsN`: header-less
subjects, and every live full form) therefore follows the source's stored part, as in
`Env.KillStepsOutside.write_lower` (`Call.Env.CallerKillStepsP.write_lowerH`). -/

section MBHeaders

variable {D : BC.DeclCtx} {Δ : TyVarCtx} {K : LftCtx} {root root' nt old : Value}
  {Pi : PathElems}

/-- **A header of the source at a mutable borrow of the target is one of the target**, at a
    position not extending the write position: a visible header is the borrow's own view (an
    ancestor of the write keeps its promise and current lifetime, `Write.cons_inv_mutBorrow`); a
    folded header is read from the declarations, along a fold and a field visibility the write
    keeps (`Write.foldField_nonext`). -/
theorem Value.HeaderAt.fwd_mutBorrowW3 (hW : Write root Pi nt root') (hr : Read root Pi old)
    {S : PathElems} (hS : ∀ T, S ≠ Pi ++ T) {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
    {τ_p_0 τ_p : BC.Ty} {w' : Value} (hm : Read root' S (.mutBorrow ℓ α₀ α τ_p_0 τ_p w'))
    {β : Option Lifetime} {P C : BC.Ty} (h : root.HeaderAt D S β P C) :
    ∃ C', root'.HeaderAt D S β P C' := by
  cases h with
  | visible hv hrd he =>
      obtain ⟨r', hrd', hrel⟩ := hW.read_fwd_nonext hr hS hrd
      obtain rfl := Read.det hrd' hm
      have hv' := (hW.visibleAlong_nonext hS).mpr hv
      refine ⟨w'.toBC, .visible hv' hrd' ?_⟩
      rcases hrel with rfl | ⟨T, hPi, hw, -⟩
      · simp only [Value.toBC] at he ⊢
        injection he with h1 h2
        rw [h1, h2]
      · cases T with
        | nil => exact (hS [] (by simp [hPi])).elim
        | cons e T =>
            obtain ⟨w, rfl, -, -⟩ := Write.cons_inv_mutBorrow hw
            simp only [Value.toBC] at he ⊢
            injection he with h1 h2
            rw [h1, h2]
  | @folded Q_f k R T n αs θ₀ τs vs ηs φ v T_d τf hprojs hvf hrf hk hvR hd hτf hst =>
      subst hprojs
      have hQf : ∀ U, Q_f ≠ Pi ++ U := fun U hU => hS (U ++ .field k :: R.toLLBCA) (by rw [hU]; simp)
      obtain ⟨υs, υ, hrf₁, hk₁, hv₁⟩ :=
        (hW.foldField_nonext hr hS).mpr ⟨vs, v, hrf, hk, hvR⟩
      exact ⟨C, .folded rfl ((hW.visibleAlongUpToFolded_nonext hQf).mpr hvf) hrf₁ hk₁ hv₁ hd hτf hst⟩

/-- **A header of the target at a mutable borrow is one of the source, with a larger current
    type**, at a position not extending a lowering write: an ancestor of the write is a mutable
    borrow of the source with the same promise and current lifetime, whose content the write
    lowers (`Write.subtype_back_le`). -/
theorem Value.HeaderAt.back_mutBorrowW3 (hW : Write root Pi nt root') (hr : Read root Pi old)
    (hsub : ∀ Α, BC.Subtype D Δ.toBC K Α nt.toBC old.toBC) (hvw : root.VariantsWf D Δ.toBC)
    {S : PathElems} (hS : ∀ T, S ≠ Pi ++ T) {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
    {τ_p_0 τ_p : BC.Ty} {w' : Value} (hm : Read root' S (.mutBorrow ℓ α₀ α τ_p_0 τ_p w'))
    {β : Option Lifetime} {P C' : BC.Ty} (h : root'.HeaderAt D S β P C') :
    ∃ C, root.HeaderAt D S β P C ∧ ∀ Α, BC.Subtype D Δ.toBC K Α C' C := by
  cases h with
  | visible hv hrd he =>
      obtain rfl := Read.det hrd hm
      obtain ⟨r, hrd₀, hrel⟩ := hW.read_back_nonext hr hS hrd
      have hv₀ := (hW.visibleAlong_nonext hS).mp hv
      rcases hrel with rfl | ⟨T, hPi, hw, hrT⟩
      · exact ⟨C', .visible hv₀ hrd₀ he, fun _ => BC.SubtypeM.reflOld rfl⟩
      · cases T with
        | nil => exact (hS [] (by simp [hPi])).elim
        | cons e T =>
            obtain ⟨w, rfl, hwT, rfl⟩ := Write.cons_inv_mutBorrow hw
            have hle := Write.subtype_back_le (D := D) (Γ := K) hwT
              (hrT.after_child rfl) hsub ((hvw.read hrd₀).child (e := .deref) rfl)
            simp only [Value.toBC] at he
            injection he with h1 h2 h3
            subst h3
            refine ⟨w.toBC, .visible hv₀ hrd₀ ?_, hle⟩
            simp only [Value.toBC]
            rw [h1, h2]
  | @folded Q_f k R T n αs θ₀ τs vs ηs φ v T_d τf hprojs hvf hrf hk hvR hd hτf hst =>
      subst hprojs
      have hQf : ∀ U, Q_f ≠ Pi ++ U := fun U hU => hS (U ++ .field k :: R.toLLBCA) (by rw [hU]; simp)
      obtain ⟨υs, υ, hrf₀, hk₀, hv₀⟩ :=
        (hW.foldField_nonext hr hS).mp ⟨vs, v, hrf, hk, hvR⟩
      exact ⟨C', .folded rfl ((hW.visibleAlongUpToFolded_nonext hQf).mp hvf) hrf₀ hk₀ hv₀ hd hτf hst,
        fun _ => BC.SubtypeM.reflOld rfl⟩

/-- **A same-shape write keeps the BC headers strictly below it**: the positions below the written
    node read the same values through the same children, with the same visibility
    (`Value.SameShape`); a fold below the node is read the same way, a fold at the node is
    excluded (`Value.SameShape.notFolded`), and a fold above it keeps its header, the field's
    visibility through the written node being kept. -/
theorem Value.HeaderAt.below_sameShapeW3 {D : BC.DeclCtx} {root root' old new : Value}
    {Pi : PathElems} (hW : Write root Pi new root') (hr : Read root Pi old)
    (hs : old.SameShape new) {e : PathElem} {S : PathElems} {β : Option Lifetime}
    {P C : BC.Ty} (h : root.HeaderAt D (Pi ++ e :: S) β P C) :
    root'.HeaderAt D (Pi ++ e :: S) β P C := by
  have hlen : ∀ (A : PathElems) (e' : PathElem) (S' : PathElems), A ≠ A ++ e' :: S' :=
    fun A e' S' h' => by
      have := congrArg List.length h'
      simp at this
  have hrb := hW.readback
  have hnf : ∀ {T n αs θ₀ τs vs ηs φ},
      ¬ Read root Pi (.adt T n false (some (αs, θ₀)) τs vs ηs none φ) :=
    fun hf => (hs.notFolded _ _ _ _ _ _ _ _).2 (Read.det hr hf)
  cases h with
  | visible hv hrd he =>
      obtain ⟨m, hm, hmT⟩ := Read.split hrd
      obtain rfl := Read.det hm hr
      obtain ⟨hv₁, hv₂⟩ := (hm.visibleAlong_append (e :: S)).mp hv
      exact .visible ((hrb.visibleAlong_append (e :: S)).mpr
          ⟨(hW.visibleAlong_iff Pi (hlen Pi)).mpr hv₁, hs.visibleAlong.mpr hv₂⟩)
        (Read.append hrb (hs.read.mpr hmT)) he
  | @folded Q_f k R T n αs θ₀ τs vs ηs φ v T_d τf hprojs hvf hrf hk hvR hd hτf hst =>
      rcases List.append_eq_append_iff.mp hprojs with ⟨a', hQ, hea⟩ | ⟨c', hPi, hfc⟩
      · cases a' with
        | nil =>
            rw [List.append_nil] at hQ
            subst hQ
            exact absurd hrf hnf
        | cons e' a'' =>
            subst hQ
            obtain ⟨m, hm, hmT⟩ := Read.split hrf
            obtain rfl := Read.det hm hr
            obtain ⟨hv₁, hv₂⟩ := (hm.visibleAlongUpToFolded_append (e' :: a'')).mp hvf
            exact .folded hprojs ((hrb.visibleAlongUpToFolded_append (e' :: a'')).mpr
                ⟨(hW.visibleAlongUpToFolded_iff Pi (hlen Pi)).mpr hv₁,
                  hs.visibleAlongUpToFolded.mpr hv₂⟩)
              (Read.append hrb (hs.read.mpr hmT)) hk hvR hd hτf hst
      · cases c' with
        | nil =>
            rw [List.append_nil] at hPi
            subst hPi
            exact absurd hrf hnf
        | cons c₀ c'' =>
            obtain ⟨rfl, hR⟩ := List.cons.inj hfc
            subst hPi
            obtain ⟨x, x', hx, hwx, hWx⟩ := Write.split hW
            obtain rfl := Read.det hx hrf
            obtain ⟨y, hy, hry⟩ := Read.split hr
            obtain rfl := Read.det hy hrf
            obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hry
            simp only [Value.childAt] at hc
            rw [hk] at hc
            obtain rfl := Option.some.inj hc
            have hinv : ∃ v', Write v c'' new v' ∧
                x' = .adt T n false (some (αs, θ₀)) τs (vs.set k v') ηs none φ := by
              cases hwx with
              | fieldAdt hv' hi hP hout hw' =>
                  simp only [Value.adt.injEq] at hv'
                  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hv'
                  simp only [List.cons.injEq, PathElem.field.injEq] at hP
                  obtain ⟨rfl, rfl⟩ := hP
                  rw [hk] at hi
                  obtain rfl := Option.some.inj hi
                  exact ⟨_, hw', hout⟩
              | _ => simp_all
            obtain ⟨v', hwv, rfl⟩ := hinv
            have hkl : k < vs.length := (List.getElem?_eq_some_iff.mp hk).1
            rw [hR] at hvR
            obtain ⟨hv₁, hv₂⟩ := (hcr.visibleAlong_append (e :: S)).mp hvR
            have hvR' : v'.VisibleAlong (c'' ++ e :: S) :=
              (hwv.readback.visibleAlong_append (e :: S)).mpr
                ⟨(hwv.visibleAlong_iff c'' (hlen c'')).mpr hv₁, hs.visibleAlong.mpr hv₂⟩
            refine .folded (by rw [hR]; simp) ((hW.visibleAlongUpToFolded_iff Q_f
                fun e₁ S₁ h₁ => by
                  have := congrArg List.length h₁
                  simp at this).mpr hvf) hWx.readback
              (by rw [List.getElem?_set_self hkl]) (by rw [hR]; exact hvR') hd hτf hst

end MBHeaders

/-- **A mutable borrow of the target of a write, header-less there and not below the write, is
    header-less in the source** (`Value.HeaderAt.fwd_mutBorrowW3`). -/
theorem Env.BCHeaderless.back_mutBorrowW3 {D : BC.DeclCtx} {Ω Ω' : Env} {π : Path}
    {old nt : Value} (hr : EnvRead Ω π old) (hw : EnvWrite Ω π nt Ω') {ρ : Path}
    (hρ : ∀ S : PathElems, ρ ≠ π ++ S) {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
    {τ_p_0 τ_p : BC.Ty} {w' : Value} (hm : EnvRead Ω' ρ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w'))
    (h : Ω'.BCHeaderless D ρ) : Ω.BCHeaderless D ρ := fun β P C hh => by
  obtain ⟨b, v, hb, hhv⟩ := Env.bcHeaderAt_iff_value.mp hh
  by_cases hpos : ρ.pos = π.pos
  · obtain ⟨hl, hwr, hΩ⟩ := hw
    rename_i root out
    subst hΩ
    have hl' : Ω.lookup π.pos = some v := by simp [Env.lookup, ← hpos, hb]
    obtain rfl := Option.some.inj (hl.symm.trans hl')
    have hro : Read root π.projs old := by
      cases hr with
      | base hl₂ hr₂ =>
          rw [hl] at hl₂
          cases hl₂
          exact hr₂
    have hb' : (Ω.update π.pos out).bindings[ρ.pos]? = some (b, out) := by
      rw [hpos, Env.bindings_update Ω π.pos out (by rw [← hpos]; exact hb),
        List.getElem?_set_self (List.getElem?_eq_some_iff.mp (by rw [← hpos]; exact hb)).1]
    have hmo : Read out ρ.projs (.mutBorrow ℓ α₀ α τ_p_0 τ_p w') := by
      obtain ⟨b₁, v₁, hb₁, hr₁⟩ := EnvRead.iff_bindings.mp hm
      rw [hb'] at hb₁
      cases hb₁
      exact hr₁
    have hS : ∀ T, ρ.projs ≠ π.projs ++ T := fun T hT => hρ T (by
      obtain ⟨rp, rP⟩ := ρ
      obtain ⟨pp, pP⟩ := π
      simp only at hpos hT
      rw [hpos, hT]
      rfl)
    obtain ⟨C', hh'⟩ := hhv.fwd_mutBorrowW3 hwr hro hS hmo
    exact h β P C' (Env.bcHeaderAt_iff_value.mpr ⟨b, out, hb', hh'⟩)
  · exact h β P C (Env.bcHeaderAt_iff_value.mpr ⟨b, v, by rw [hw.bindings_getElem?_ne hpos]; exact hb,
      hhv⟩)

/-- **A header-less position strictly below a same-shape write in the target is header-less in
    the source** (`Value.HeaderAt.below_sameShapeW3`). -/
theorem Env.BCHeaderless.below_sameShapeW3 {D : BC.DeclCtx} {Ω Ω' : Env} {π : Path}
    {old new : Value} (hr : EnvRead Ω π old) (hw : EnvWrite Ω π new Ω') (hs : old.SameShape new)
    {e : PathElem} {S : PathElems} (h : Ω'.BCHeaderless D (π ++ (e :: S))) :
    Ω.BCHeaderless D (π ++ (e :: S)) := fun β P C hh => by
  obtain ⟨b, v, hb₁, hhv⟩ := Env.bcHeaderAt_iff_value.mp hh
  have hb : Ω.bindings[π.pos]? = some (b, v) := hb₁
  obtain ⟨hl, hwr, hΩ⟩ := hw
  rename_i root out
  subst hΩ
  have hl' : Ω.lookup π.pos = some v := by simp [Env.lookup, hb]
  obtain rfl := Option.some.inj (hl.symm.trans hl')
  have hro : Read root π.projs old := by
    cases hr with
    | base hl₂ hr₂ =>
        rw [hl] at hl₂
        cases hl₂
        exact hr₂
  have hb' : (Ω.update π.pos out).bindings[π.pos]? = some (b, out) := by
    rw [Env.bindings_update Ω π.pos out hb,
      List.getElem?_set_self (List.getElem?_eq_some_iff.mp hb).1]
  exact h β P C (Env.bcHeaderAt_iff_value.mpr ⟨b, out, hb', hhv.below_sameShapeW3 hwr hro hs⟩)


namespace Call

variable {D : BC.DeclCtx} {Δ : TyVarCtx}

/-- **The parametric caller kill-steps across a lowering write** (`Env.KillStepsOutside.write_lower`
    with a header premise `Hd`), for a fixed typing context `Θ`: the node at `π` is replaced by one
    of the same shape whose BC view is below the old one in `Θ`; the premise `Hd` of the target is
    one of the source at the positions not below `π` (`hHd`) and at the subjects strictly below it
    (`hHdB`); at `π` the clauses are given (`hat`). -/
theorem Env.CallerKillStepsP.write_lowerH {Hd : Env → Path → LftCtx → Prop} {lf : Bool}
    {Γ : LftCtx} {F : Finset Lifetime} {Θ : LftCtx} {Ω Ω' : Env}
    (h : Env.CallerKillStepsP D Δ Hd lf Γ F Θ Ω) {π : Path} {old new : Value}
    (hr : EnvRead Ω π old) (hw : EnvWrite Ω π new Ω')
    (hs : (∃ (e : PathElem) (S : PathElems) (x : Value), Read new (e :: S) x) → old.SameShape new)
    (hsub : ∀ Α, BC.Subtype D Δ.toBC Θ Α new.toBC old.toBC)
    (hvw : Env.VariantsWf D Δ Ω)
    (hHd : ∀ ρ Θ' ℓ α₀ α τ_p_0 τ_p w, (∀ S : PathElems, ρ ≠ π ++ S) →
      EnvRead Ω' ρ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) → Hd Ω' ρ Θ' → Hd Ω ρ Θ')
    (hHdB : ∀ e S Θ' x, Read new (e :: S) x → Hd Ω' (π ++ (e :: S)) Θ' →
      Hd Ω (π ++ (e :: S)) Θ')
    (hat : ∀ ℓ α₀ α τ_p_0 τ_p w, new = .mutBorrow ℓ α₀ α τ_p_0 τ_p w →
      ¬ Ω'.VisiblePath π → Ω.OutsideCurFrame π → α₀ ∈ F → α₀ ∉ Γ.frozen →
      (α = none ∨ ¬ Ω'.InsideFoldedHiding π α₀) →
      ((α = none ∨ Ω'.InsideFoldedNotHiding π α₀) → Env.FullPrem Hd lf Ω' π α Θ →
          HasType D Δ Θ ∅ w τ_p) ∧
      (α ≠ none → Hd Ω' π (Θ.killOpt (some α₀)) → HasType D Δ (Θ.killOpt (some α₀)) ∅ w τ_p)) :
    Env.CallerKillStepsP D Δ Hd lf Γ F Θ Ω' := by
  have hout : ∀ ρ : Path, Ω'.OutsideCurFrame ρ ↔ Ω.OutsideCurFrame ρ := by
    intro ρ
    cases hw with
    | base _ _ hΩ =>
        subst hΩ
        unfold Env.OutsideCurFrame
        rw [Env.curFrame_bindings_length_update]
  have hty : ∀ {K : LftCtx} {u u₀ : Value} {p : BC.Ty},
      (∀ Α, BC.Subtype D Δ.toBC K Α u.toBC u₀.toBC) →
      HasType D Δ K ∅ u₀ p → HasType D Δ K ∅ u p := by
    intro K u u₀ p hle h
    unfold HasType at h ⊢
    exact (hle ∅).trans h
  intro π_b ℓ a₀ a p₀ p w hx hnv hout' hF hfr hfold
  have hout₀ : Ω.OutsideCurFrame π_b := (hout _).mp hout'
  by_cases hbelow : ∃ S : PathElems, π_b = π ++ S
  · obtain ⟨S, rfl⟩ := hbelow
    cases S with
    | nil =>
        have hπ : π ++ ([] : PathElems) = π := by
          obtain ⟨πp, πP⟩ := π
          change (⟨πp, πP ++ []⟩ : Path) = ⟨πp, πP⟩
          rw [List.append_nil]
        rw [hπ] at hx hnv hout₀ hfold ⊢
        exact hat ℓ a₀ a p₀ p w (EnvRead.det hw.read_written hx) hnv hout₀ hF hfr hfold
    | cons e S =>
        obtain ⟨v₁, hv₁, hrx⟩ := EnvRead.split (π₀ := π.projs) (pos := π.pos) hx
        obtain rfl := EnvRead.det hv₁ hw.read_written
        have hs := hs ⟨e, S, _, hrx⟩
        have hx₀ : EnvRead Ω (π ++ (e :: S)) (.mutBorrow ℓ a₀ a p₀ p w) :=
          EnvRead.append hr (hs.read.mp hrx)
        have hnv₀ : ¬ Ω.VisiblePath (π ++ (e :: S)) :=
          fun hv => hnv ((hw.visiblePath_below hr hs e S).mpr hv)
        obtain ⟨h₁, h₂⟩ := h _ ℓ a₀ a p₀ p w hx₀ hnv₀ hout₀ hF hfr
          (hfold.imp_right fun hn hi => hn ((hw.insideFoldedHiding_below hr hs e S).mpr hi))
        exact ⟨fun ha hp => h₁ (ha.imp_right (hw.insideFoldedNotHiding_below hr hs e S))
            (hp.map (hHdB e S _ _ hrx) id),
          fun ha hd => h₂ ha (hHdB e S _ _ hrx hd)⟩
  · have hne : ∀ S : PathElems, π_b ≠ π ++ S := fun S hh => hbelow ⟨S, hh⟩
    have hHd' : ∀ Θ', Hd Ω' π_b Θ' → Hd Ω π_b Θ' := fun Θ' => hHd π_b Θ' _ _ _ _ _ _ hne hx
    have hρ : ∀ (e : PathElem) (S : PathElems), π_b ≠ π ++ (e :: S) :=
      fun e S hh => hbelow ⟨e :: S, hh⟩
    have hnv₀ : ¬ Ω.VisiblePath π_b := fun hv => hnv ((hw.visiblePath_iff _ hρ).mpr hv)
    have hfold₀ : a = none ∨ ¬ Ω.InsideFoldedHiding π_b a₀ :=
      hfold.imp_right fun hn hi => hn ((hw.insideFoldedHiding_iff _ hρ).mpr hi)
    have hnh : (a = none ∨ Ω'.InsideFoldedNotHiding π_b a₀) →
        a = none ∨ Ω.InsideFoldedNotHiding π_b a₀ :=
      fun hh => hh.imp_right (hw.insideFoldedNotHiding_iff _ hρ).mp
    rcases EnvWrite.read_cases hw hx with ⟨-, hx₀⟩ | ⟨S, hS, -⟩ | ⟨S, hS, hSne, y, hy, hwy⟩
    · obtain ⟨h₁, h₂⟩ := h π_b ℓ a₀ a p₀ p w hx₀ hnv₀ hout₀ hF hfr hfold₀
      exact ⟨fun ha hp => h₁ (hnh ha) (hp.map (hHd' _) id), fun ha hd => h₂ ha (hHd' _ hd)⟩
    · exact absurd ⟨S, hS⟩ hbelow
    · cases S with
      | nil => exact absurd rfl hSne
      | cons e S =>
          obtain ⟨w₀, rfl, hw₀, rfl⟩ := Write.cons_inv_mutBorrow hwy
          have hread₀ : Read w₀ S old := by
            obtain ⟨πp, πP⟩ := π
            obtain ⟨bp, bP⟩ := π_b
            have hpos : πp = bp := congrArg Path.pos hS
            have hprojs : πP = bP ++ PathElem.deref :: S := congrArg Path.projs hS
            subst hpos hprojs
            obtain ⟨m, hm, hmr⟩ := EnvRead.split hr
            obtain rfl := EnvRead.det hm hy
            obtain ⟨c, hce, hcs⟩ := Read.cons_iff.mp hmr
            simp only [Value.childAt, Option.some.injEq] at hce
            subst hce
            exact hcs
          have hle : ∀ Α, BC.Subtype D Δ.toBC Θ Α w.toBC w₀.toBC :=
            hw₀.subtype_back_le (D := D) hread₀ hsub
              ((hvw _ _ hy).child (e := .deref) rfl)
          obtain ⟨hn₀, hs₀⟩ := h π_b ℓ a₀ a p₀ p w₀ hy hnv₀ hout₀ hF hfr hfold₀
          exact ⟨fun ha hp => hty hle (hn₀ (hnh ha) (hp.map (hHd' _) id)), fun ha hd => hty
            (fun Α => (hle Α).mono (BC.Ctx.Le.kill_self _ _)) (hs₀ ha (hHd' _ hd))⟩

/-- **The parametric outer-view kill-steps across a lowering write** (the `Env.CallerKillStepsVP`
    twin of `Env.CallerKillStepsP.write_lowerH`). -/
theorem Env.CallerKillStepsVP.write_lowerH {Hd : Env → Path → LftCtx → Prop}
    {P : Lifetime → Lifetime → Prop} {Θ : LftCtx} {Ω Ω' : Env}
    (h : Env.CallerKillStepsVP D Δ Hd P Θ Ω) {π : Path} {old new : Value}
    (hr : EnvRead Ω π old) (hw : EnvWrite Ω π new Ω')
    (hs : (∃ (e : PathElem) (S : PathElems) (x : Value), Read new (e :: S) x) → old.SameShape new)
    (hsub : ∀ Α, BC.Subtype D Δ.toBC Θ Α new.toBC old.toBC)
    (hvw : Env.VariantsWf D Δ Ω)
    (hHd : ∀ ρ Θ' ℓ α₀ α τ_p_0 τ_p w, (∀ S : PathElems, ρ ≠ π ++ S) →
      EnvRead Ω' ρ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) → Hd Ω' ρ Θ' → Hd Ω ρ Θ')
    (hHdB : ∀ e S Θ' x, Read new (e :: S) x → Hd Ω' (π ++ (e :: S)) Θ' →
      Hd Ω (π ++ (e :: S)) Θ')
    (hat : ∀ ℓ α₀ a τ_p_0 τ_p w, new = .mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w →
      ¬ Ω'.VisiblePath π → Ω.OutsideCurFrame π → P α₀ a → Hd Ω' π (Θ.killOpt (some a)) →
      HasType D Δ (Θ.killOpt (some a)) ∅ w τ_p) :
    Env.CallerKillStepsVP D Δ Hd P Θ Ω' := by
  have hout : ∀ ρ : Path, Ω'.OutsideCurFrame ρ ↔ Ω.OutsideCurFrame ρ := by
    intro ρ
    cases hw with
    | base _ _ hΩ =>
        subst hΩ
        unfold Env.OutsideCurFrame
        rw [Env.curFrame_bindings_length_update]
  intro π_b ℓ a₀ a p₀ p w hx hnv hout' hP hd
  have hout₀ : Ω.OutsideCurFrame π_b := (hout _).mp hout'
  by_cases hbelow : ∃ S : PathElems, π_b = π ++ S
  · obtain ⟨S, rfl⟩ := hbelow
    cases S with
    | nil =>
        have hπ : π ++ ([] : PathElems) = π := by
          obtain ⟨πp, πP⟩ := π
          change (⟨πp, πP ++ []⟩ : Path) = ⟨πp, πP⟩
          rw [List.append_nil]
        rw [hπ] at hx hnv hout₀ hd
        exact hat ℓ a₀ a p₀ p w (EnvRead.det hw.read_written hx) hnv hout₀ hP hd
    | cons e S =>
        obtain ⟨v₁, hv₁, hrx⟩ := EnvRead.split (π₀ := π.projs) (pos := π.pos) hx
        obtain rfl := EnvRead.det hv₁ hw.read_written
        have hs := hs ⟨e, S, _, hrx⟩
        have hx₀ : EnvRead Ω (π ++ (e :: S)) (.mutBorrow ℓ a₀ (some a) p₀ p w) :=
          EnvRead.append hr (hs.read.mp hrx)
        have hnv₀ : ¬ Ω.VisiblePath (π ++ (e :: S)) :=
          fun hv => hnv ((hw.visiblePath_below hr hs e S).mpr hv)
        exact h _ ℓ a₀ a p₀ p w hx₀ hnv₀ hout₀ hP (hHdB e S _ _ hrx hd)
  · have hne : ∀ S : PathElems, π_b ≠ π ++ S := fun S hh => hbelow ⟨S, hh⟩
    have hd₀ := hHd π_b _ _ _ _ _ _ _ hne hx hd
    have hρ : ∀ (e : PathElem) (S : PathElems), π_b ≠ π ++ (e :: S) :=
      fun e S hh => hbelow ⟨e :: S, hh⟩
    have hnv₀ : ¬ Ω.VisiblePath π_b := fun hv => hnv ((hw.visiblePath_iff _ hρ).mpr hv)
    rcases EnvWrite.read_cases hw hx with ⟨-, hx₀⟩ | ⟨S, hS, -⟩ | ⟨S, hS, hSne, y, hy, hwy⟩
    · exact h π_b ℓ a₀ a p₀ p w hx₀ hnv₀ hout₀ hP hd₀
    · exact absurd ⟨S, hS⟩ hbelow
    · cases S with
      | nil => exact absurd rfl hSne
      | cons e S =>
          obtain ⟨w₀, rfl, hw₀, rfl⟩ := Write.cons_inv_mutBorrow hwy
          have hread₀ : Read w₀ S old := by
            obtain ⟨πp, πP⟩ := π
            obtain ⟨bp, bP⟩ := π_b
            have hpos : πp = bp := congrArg Path.pos hS
            have hprojs : πP = bP ++ PathElem.deref :: S := congrArg Path.projs hS
            subst hpos hprojs
            obtain ⟨m, hm, hmr⟩ := EnvRead.split hr
            obtain rfl := EnvRead.det hm hy
            obtain ⟨c, hce, hcs⟩ := Read.cons_iff.mp hmr
            simp only [Value.childAt, Option.some.injEq] at hce
            subst hce
            exact hcs
          have hle : ∀ Α, BC.Subtype D Δ.toBC Θ Α w.toBC w₀.toBC :=
            hw₀.subtype_back_le (D := D) hread₀ hsub
              ((hvw _ _ hy).child (e := .deref) rfl)
          have h₀ := h π_b ℓ a₀ a p₀ p w₀ hy hnv₀ hout₀ hP hd₀
          unfold HasType at h₀ ⊢
          exact ((hle ∅).mono (BC.Ctx.Le.kill_self _ _)).trans h₀

/-- **The parametric caller kill-steps across a lowering write whose clauses at and below the
    written path are given** (`hbel`; `Env.CallerKillSteps.write_le_below` with a header premise):
    the moving steps, whose moved content is re-typed from the state reached. -/
theorem Env.CallerKillStepsP.write_belowH {Hd : Env → Path → LftCtx → Prop} {lf : Bool}
    {Γ : LftCtx} {F : Finset Lifetime} {Θ : LftCtx} {Ω Ω' : Env}
    (h : Env.CallerKillStepsP D Δ Hd lf Γ F Θ Ω) {π : Path} {old new : Value}
    (hr : EnvRead Ω π old) (hw : EnvWrite Ω π new Ω')
    (hsub : ∀ Α, BC.Subtype D Δ.toBC Θ Α new.toBC old.toBC)
    (hvw : Env.VariantsWf D Δ Ω)
    (hHd : ∀ ρ Θ' ℓ α₀ α τ_p_0 τ_p w, (∀ S : PathElems, ρ ≠ π ++ S) →
      EnvRead Ω' ρ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) → Hd Ω' ρ Θ' → Hd Ω ρ Θ')
    (hbel : ∀ (S : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
      (τ_p_0 τ_p : BC.Ty) (w : Value),
      EnvRead Ω' (π ++ S) (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) → ¬ Ω'.VisiblePath (π ++ S) →
      Ω'.OutsideCurFrame (π ++ S) → α₀ ∈ F → α₀ ∉ Γ.frozen →
      (α = none ∨ ¬ Ω'.InsideFoldedHiding (π ++ S) α₀) →
      ((α = none ∨ Ω'.InsideFoldedNotHiding (π ++ S) α₀) → HasType D Δ Θ ∅ w τ_p) ∧
      (α ≠ none → HasType D Δ (Θ.killOpt (some α₀)) ∅ w τ_p)) :
    Env.CallerKillStepsP D Δ Hd lf Γ F Θ Ω' := by
  have hout : ∀ ρ : Path, Ω'.OutsideCurFrame ρ ↔ Ω.OutsideCurFrame ρ := by
    intro ρ
    cases hw with
    | base _ _ hΩ =>
        subst hΩ
        unfold Env.OutsideCurFrame
        rw [Env.curFrame_bindings_length_update]
  have hty : ∀ {K : LftCtx} {u u₀ : Value} {p : BC.Ty},
      (∀ Α, BC.Subtype D Δ.toBC K Α u.toBC u₀.toBC) →
      HasType D Δ K ∅ u₀ p → HasType D Δ K ∅ u p := by
    intro K u u₀ p hle h
    unfold HasType at h ⊢
    exact (hle ∅).trans h
  intro π_b ℓ a₀ a p₀ p w hx hnv hout' hF hfr hfold
  by_cases hbelow : ∃ S : PathElems, π_b = π ++ S
  · obtain ⟨S, rfl⟩ := hbelow
    obtain ⟨h₁, h₂⟩ := hbel S ℓ a₀ a p₀ p w hx hnv hout' hF hfr hfold
    exact ⟨fun hc _ => h₁ hc, fun hα _ => h₂ hα⟩
  have hout₀ : Ω.OutsideCurFrame π_b := (hout _).mp hout'
  have hne : ∀ S : PathElems, π_b ≠ π ++ S := fun S hh => hbelow ⟨S, hh⟩
  have hHd' : ∀ Θ', Hd Ω' π_b Θ' → Hd Ω π_b Θ' := fun Θ' => hHd π_b Θ' _ _ _ _ _ _ hne hx
  have hρ : ∀ (e : PathElem) (S : PathElems), π_b ≠ π ++ (e :: S) :=
    fun e S hh => hbelow ⟨e :: S, hh⟩
  have hnv₀ : ¬ Ω.VisiblePath π_b := fun hv => hnv ((hw.visiblePath_iff _ hρ).mpr hv)
  have hfold₀ : a = none ∨ ¬ Ω.InsideFoldedHiding π_b a₀ :=
    hfold.imp_right fun hn hi => hn ((hw.insideFoldedHiding_iff _ hρ).mpr hi)
  have hnh : (a = none ∨ Ω'.InsideFoldedNotHiding π_b a₀) →
      a = none ∨ Ω.InsideFoldedNotHiding π_b a₀ :=
    fun hh => hh.imp_right (hw.insideFoldedNotHiding_iff _ hρ).mp
  rcases EnvWrite.read_cases hw hx with ⟨-, hx₀⟩ | ⟨S, hS, -⟩ | ⟨S, hS, hSne, y, hy, hwy⟩
  · obtain ⟨h₁, h₂⟩ := h π_b ℓ a₀ a p₀ p w hx₀ hnv₀ hout₀ hF hfr hfold₀
    exact ⟨fun ha hp => h₁ (hnh ha) (hp.map (hHd' _) id), fun ha hd => h₂ ha (hHd' _ hd)⟩
  · exact absurd ⟨S, hS⟩ hbelow
  · cases S with
    | nil => exact absurd rfl hSne
    | cons e S =>
        obtain ⟨w₀, rfl, hw₀, rfl⟩ := Write.cons_inv_mutBorrow hwy
        have hread₀ : Read w₀ S old := by
          obtain ⟨πp, πP⟩ := π
          obtain ⟨bp, bP⟩ := π_b
          have hpos : πp = bp := congrArg Path.pos hS
          have hprojs : πP = bP ++ PathElem.deref :: S := congrArg Path.projs hS
          subst hpos hprojs
          obtain ⟨m, hm, hmr⟩ := EnvRead.split hr
          obtain rfl := EnvRead.det hm hy
          obtain ⟨c, hce, hcs⟩ := Read.cons_iff.mp hmr
          simp only [Value.childAt, Option.some.injEq] at hce
          subst hce
          exact hcs
        have hle : ∀ Α, BC.Subtype D Δ.toBC Θ Α w.toBC w₀.toBC :=
          hw₀.subtype_back_le (D := D) hread₀ hsub
              ((hvw _ _ hy).child (e := .deref) rfl)
        obtain ⟨hn₀, hs₀⟩ := h π_b ℓ a₀ a p₀ p w₀ hy hnv₀ hout₀ hF hfr hfold₀
        exact ⟨fun ha hp => hty hle (hn₀ (hnh ha) (hp.map (hHd' _) id)), fun ha hd => hty
          (fun Α => (hle Α).mono (BC.Ctx.Le.kill_self _ _)) (hs₀ ha (hHd' _ hd))⟩

/-- The outer-view twin of `Env.CallerKillStepsP.write_belowH`. -/
theorem Env.CallerKillStepsVP.write_belowH {Hd : Env → Path → LftCtx → Prop}
    {P : Lifetime → Lifetime → Prop} {Θ : LftCtx} {Ω Ω' : Env}
    (h : Env.CallerKillStepsVP D Δ Hd P Θ Ω) {π : Path} {old new : Value}
    (hr : EnvRead Ω π old) (hw : EnvWrite Ω π new Ω')
    (hsub : ∀ Α, BC.Subtype D Δ.toBC Θ Α new.toBC old.toBC)
    (hvw : Env.VariantsWf D Δ Ω)
    (hHd : ∀ ρ Θ' ℓ α₀ α τ_p_0 τ_p w, (∀ S : PathElems, ρ ≠ π ++ S) →
      EnvRead Ω' ρ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) → Hd Ω' ρ Θ' → Hd Ω ρ Θ')
    (hbel : Env.CallerKillStepsVBelow D Δ P Θ Ω' π) :
    Env.CallerKillStepsVP D Δ Hd P Θ Ω' := by
  have hout : ∀ ρ : Path, Ω'.OutsideCurFrame ρ ↔ Ω.OutsideCurFrame ρ := by
    intro ρ
    cases hw with
    | base _ _ hΩ =>
        subst hΩ
        unfold Env.OutsideCurFrame
        rw [Env.curFrame_bindings_length_update]
  intro π_b ℓ a₀ a p₀ p w hx hnv hout' hP hd
  by_cases hbelow : ∃ S : PathElems, π_b = π ++ S
  · obtain ⟨S, rfl⟩ := hbelow
    exact hbel S ℓ a₀ a p₀ p w hx hnv hout' hP
  have hout₀ : Ω.OutsideCurFrame π_b := (hout _).mp hout'
  have hne : ∀ S : PathElems, π_b ≠ π ++ S := fun S hh => hbelow ⟨S, hh⟩
  have hd₀ := hHd π_b _ _ _ _ _ _ _ hne hx hd
  have hρ : ∀ (e : PathElem) (S : PathElems), π_b ≠ π ++ (e :: S) :=
    fun e S hh => hbelow ⟨e :: S, hh⟩
  have hnv₀ : ¬ Ω.VisiblePath π_b := fun hv => hnv ((hw.visiblePath_iff _ hρ).mpr hv)
  rcases EnvWrite.read_cases hw hx with ⟨-, hx₀⟩ | ⟨S, hS, -⟩ | ⟨S, hS, hSne, y, hy, hwy⟩
  · exact h π_b ℓ a₀ a p₀ p w hx₀ hnv₀ hout₀ hP hd₀
  · exact absurd ⟨S, hS⟩ hbelow
  · cases S with
    | nil => exact absurd rfl hSne
    | cons e S =>
        obtain ⟨w₀, rfl, hw₀, rfl⟩ := Write.cons_inv_mutBorrow hwy
        have hread₀ : Read w₀ S old := by
          obtain ⟨πp, πP⟩ := π
          obtain ⟨bp, bP⟩ := π_b
          have hpos : πp = bp := congrArg Path.pos hS
          have hprojs : πP = bP ++ PathElem.deref :: S := congrArg Path.projs hS
          subst hpos hprojs
          obtain ⟨m, hm, hmr⟩ := EnvRead.split hr
          obtain rfl := EnvRead.det hm hy
          obtain ⟨c, hce, hcs⟩ := Read.cons_iff.mp hmr
          simp only [Value.childAt, Option.some.injEq] at hce
          subst hce
          exact hcs
        have hle : ∀ Α, BC.Subtype D Δ.toBC Θ Α w.toBC w₀.toBC :=
          hw₀.subtype_back_le (D := D) hread₀ hsub
              ((hvw _ _ hy).child (e := .deref) rfl)
        have h₀ := h π_b ℓ a₀ a p₀ p w₀ hy hnv₀ hout₀ hP hd₀
        unfold HasType at h₀ ⊢
        exact ((hle ∅).mono (BC.Ctx.Le.kill_self _ _)).trans h₀

/-! ### The derived part at a well-typed target -/

/-- **The derived part at a state whose bindings are well formed**, at any depth of its outer
    frames (`Env.CallerKillStepsG.of_wf_iterate_outFrames` with the bindings' well-formedness
    only): the dead clauses are the header typing of the state (`Env.headerFormB` at the empty view
    through `Env.BCHeaderAt.of_iterate_outFrames`); the live kill clauses are `hlive` (the live
    `form_of_target`, R27.12 §1). -/
theorem Env.CallerKillStepsG.of_bindingsWfW3 {Γ Γ₀ Θ : LftCtx} {F : Finset Lifetime} {Ω : Env}
    {ad : Bool} (n : Nat) (hD : D.WellFormed)
    (hbw : ∀ p ∈ Ω.bindings, p.2.WellFormed D Δ (Env.hctx Γ₀ Ω) ∅ ad)
    (hle : BC.Ctx.Le (Env.hctx Γ₀ Ω) Θ)
    (hlive : ∀ (π_b : Path) (ℓ : LoanId) (α₀ a : Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
      EnvRead (Env.outFrames^[n] Ω) π_b (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) →
      ¬ (Env.outFrames^[n] Ω).VisiblePath π_b → (Env.outFrames^[n] Ω).OutsideCurFrame π_b →
      α₀ ∈ F → α₀ ∉ Γ.frozen → ¬ (Env.outFrames^[n] Ω).InsideFoldedHiding π_b α₀ →
      (Env.outFrames^[n] Ω).BCHeaderGood D Δ π_b (Θ.killOpt (some α₀)) →
      HasType D Δ (Θ.killOpt (some α₀)) ∅ w τ_p) :
    Env.CallerKillStepsG D Δ Γ F Θ (Env.outFrames^[n] Ω) := by
  intro π_b ℓ α₀ α τ_p_0 τ_p w hr hnv hout hF hfr hfold
  cases α with
  | none =>
      refine ⟨fun _ hg => ?_, fun hα => absurd rfl hα⟩
      obtain ⟨β, P, C, hh, hCP⟩ := hg.1 rfl
      obtain ⟨π', hr', hh'⟩ := Env.BCHeaderAt.of_iterate_outFrames n hr hh
      exact Env.headerFormB hD hbw hr' hh' hle (.emptyDead rfl) hCP
  | some a =>
      exact ⟨fun _ hp => absurd (hp.2 (by simp)) (by simp),
        fun _ hg => hlive π_b ℓ α₀ a τ_p_0 τ_p w hr hnv hout hF hfr
          (hfold.resolve_left (by simp)) hg⟩

/-! ### The stored carries -/

/-- **The stored carry across a leaf lowering write** (the shared-borrow kills and keeps, the
    dead-borrow resets of `ReorgEnd`): a childless node, no mutable borrow, replaces a node of a
    larger BC view; the header-less subjects of the target are
    header-less subjects of the source (`Env.BCHeaderless.back_mutBorrowW3`), at every depth
    (`EnvWrite.iterate_outFrames_offset`). -/
theorem Env.KillStepsCarryN.leafWrite {L Φ : Nat → Finset Lifetime} {Ξ : LftCtx} {Ω Ω' : Env}
    {π : Path} {old new : Value} (hr : EnvRead Ω π old) (hw : EnvWrite Ω π new Ω')
    (hc : ∀ e, new.childAt e = none)
    (hnm : ∀ ℓ α₀ α τ_p_0 τ_p w, new ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w)
    (hsub : ∀ Α, BC.Subtype D Δ.toBC (Env.hctx Ξ.thaw Ω) Α new.toBC old.toBC)
    (hK : Env.hctx Ξ Ω = Env.hctx Ξ Ω') (hvw : Env.VariantsWf D Δ Ω) :
    Env.KillStepsCarryN D Δ L Φ Ξ Ω Ξ Ω' := by
  have noRead : ∀ e {S : PathElems} {x : Value}, ¬ Read new (e :: S) x := fun e _ _ hx => by
    obtain ⟨c, hce, -⟩ := Read.cons_iff.mp hx
    rw [hc e] at hce
    cases hce
  intro k F _ hk
  have hle : BC.Ctx.Le (Env.hctx Ξ.thaw Ω) (Env.hctx Ξ.thaw Ω') :=
    (Env.hctx_thaw_le_run Ξ Ω).trans (Env.hctx_run_le_thaw hK)
  have hN := hk
  rcases EnvWrite.iterate_outFrames_offset hr hw k with heq | ⟨π', -, -, hr', hw'⟩
  · rw [heq]
    exact hN.mono_ctx hle fun _ ha hfr => ⟨ha, hfr⟩
  · refine Env.CallerKillStepsN.mono_ctx hle (fun _ ha hfr => ⟨ha, hfr⟩)
      (Env.CallerKillStepsP.write_lowerH hN hr' hw' (fun ⟨e, _, _, hx⟩ => absurd hx (noRead e)) hsub
        (Env.VariantsWf.iterate_outFrames hvw k)
      (fun ρ _ _ _ _ _ _ _ hρ hm hd => Env.BCHeaderless.back_mutBorrowW3 hr' hw' hρ hm hd)
      (fun e _ _ _ hx => absurd hx (noRead e))
      (fun _ _ _ _ _ _ he => absurd he (hnm _ _ _ _ _ _)))

/-- The outer-view twin of `Env.KillStepsCarryN.leafWrite`. -/
theorem Env.KillStepsCarryVN.leafWrite {L Φ : Nat → Finset Lifetime} {Ξ : LftCtx} {Ω Ω' : Env}
    {π : Path} {old new : Value} (hr : EnvRead Ω π old) (hw : EnvWrite Ω π new Ω')
    (hc : ∀ e, new.childAt e = none)
    (hnm : ∀ ℓ α₀ α τ_p_0 τ_p w, new ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w)
    (hsub : ∀ Α, BC.Subtype D Δ.toBC (Env.hctx Ξ.thaw Ω) Α new.toBC old.toBC)
    (hK : Env.hctx Ξ Ω = Env.hctx Ξ Ω') (hvw : Env.VariantsWf D Δ Ω) :
    Env.KillStepsCarryVN D Δ L Φ Ξ Ω Ξ Ω' := by
  have noRead : ∀ e {S : PathElems} {x : Value}, ¬ Read new (e :: S) x := fun e _ _ hx => by
    obtain ⟨c, hce, -⟩ := Read.cons_iff.mp hx
    rw [hc e] at hce
    cases hce
  intro k Z F _ _ hk
  have hle : BC.Ctx.Le (Env.hctx Ξ.thaw Ω) (Env.hctx Ξ.thaw Ω') :=
    (Env.hctx_thaw_le_run Ξ Ω).trans (Env.hctx_run_le_thaw hK)
  have hN := hk
  rcases EnvWrite.iterate_outFrames_offset hr hw k with heq | ⟨π', -, -, hr', hw'⟩
  · rw [heq]
    exact hN.mono (fun _ _ h => h) hle
  · refine Env.CallerKillStepsVN.mono (Env.CallerKillStepsVP.write_lowerH hN hr' hw' (fun ⟨e, _, _, hx⟩ => absurd hx (noRead e)) hsub
    (Env.VariantsWf.iterate_outFrames hvw k)
      (fun ρ _ _ _ _ _ _ _ hρ hm hd => Env.BCHeaderless.back_mutBorrowW3 hr' hw' hρ hm hd)
      (fun e _ _ _ hx => absurd hx (noRead e))
      (fun _ _ _ _ _ _ he => absurd he (hnm _ _ _ _ _ _))) (fun _ _ h => h) hle

/-! ### The stored carries across the non-leaf steps (run form) -/

/-- Proof-only: `Env.KillCarryBelow` with the source's stored kill-steps
    (`Env.CallerKillStepsN`) only: the clauses below the moving site are re-typed from the state
    reached (`Env.CallerKillStepsBelow.of_facts`), the source's clauses being read only for the
    subjects ReservedBorrow-Cyclic keeps (round 54, `reports/bc3-w1-r54.md`). -/
def Env.KillCarryBelowR (D : BC.DeclCtx) (Δ : TyVarCtx) (L Φ : Nat → Finset Lifetime)
    (Ξ : LftCtx) (Ω Ω' : Env) (π : Path) : Prop :=
  ∀ (k : Nat) (F : Finset Lifetime), F ⊆ L k \ Φ k →
    Env.CallerKillStepsN D Δ Ξ.thaw F (Env.hctx Ξ.thaw Ω) (Env.outFrames^[k] Ω) →
    ∀ π' : Path, π'.pos + Env.outOffset k Ω = π.pos → π'.projs = π.projs →
      Env.CallerKillStepsBelow D Δ (Env.hctx Ξ Ω).thaw F Ω.hidden (Env.outFrames^[k] Ω') π'

theorem Env.KillCarryBelowR.toOld {L Φ : Nat → Finset Lifetime} {Ξ : LftCtx} {Ω Ω' : Env}
    {π : Path} (h : Env.KillCarryBelowR D Δ L Φ Ξ Ω Ω' π) : Env.KillCarryBelow D Δ L Φ Ξ Ω Ω' π :=
  fun k F hF hk => h k F hF hk.toP

/-- The stored part in the run form. -/
theorem Env.CallerKillStepsN.toRunW3 {Ξ : LftCtx} {F : Finset Lifetime} {Ω E : Env}
    (h : Env.CallerKillStepsN D Δ Ξ.thaw F (Env.hctx Ξ.thaw Ω) E) :
    Env.CallerKillStepsN D Δ (Env.hctx Ξ Ω).thaw F ((Env.hctx Ξ Ω).thaw.extend Ω.hidden []) E :=
  h.mono_ctx (Env.hctx_thaw_le_run Ξ Ω) fun _ ha _ => ⟨ha, Finset.notMem_empty _⟩

/-- The run form back to the stored part, in a state with the same run context. -/
theorem Env.CallerKillStepsN.ofRunW3 {Ξ : LftCtx} {F : Finset Lifetime} {Ω Ω' E : Env}
    (hK : Env.hctx Ξ Ω = Env.hctx Ξ Ω')
    (h : Env.CallerKillStepsN D Δ (Env.hctx Ξ Ω).thaw F ((Env.hctx Ξ Ω).thaw.extend Ω.hidden []) E) :
    Env.CallerKillStepsN D Δ Ξ.thaw F (Env.hctx Ξ.thaw Ω') E :=
  h.mono_ctx (Env.hctx_run_le_thaw hK) fun _ ha _ => ⟨ha, Finset.notMem_empty _⟩

/-- **The stored carry across a step made of one lowering write**, given the clauses at and below
    it (`Env.KillStepsCarry.one_write` with the header premise). -/
theorem Env.KillStepsCarryN.one_writeH {L Φ : Nat → Finset Lifetime} {Ξ : LftCtx} {Ω Ω' : Env}
    {π : Path} {old new : Value} (hr : EnvRead Ω π old) (hw : EnvWrite Ω π new Ω')
    (hsub : ∀ Α, BC.Subtype D Δ.toBC (Env.hctx Ξ.thaw Ω) Α new.toBC old.toBC)
    (hK : Env.hctx Ξ Ω = Env.hctx Ξ Ω') (hin : Env.KillCarryBelowR D Δ L Φ Ξ Ω Ω' π) (hvw : Env.VariantsWf D Δ Ω) :
    Env.KillStepsCarryN D Δ L Φ Ξ Ω Ξ Ω' := by
  intro k F hF hk
  have hN := hk.toRunW3
  refine Env.CallerKillStepsN.ofRunW3 hK ?_
  rcases EnvWrite.iterate_outFrames_offset hr hw k with heq | ⟨π', hp, hq, hr', hw'⟩
  · rw [heq]
    exact hN
  · exact Env.CallerKillStepsP.write_belowH hN hr' hw'
      (fun Α => (hsub Α).mono (Env.hctx_thaw_le_run Ξ Ω)) (Env.VariantsWf.iterate_outFrames hvw k)
      (fun _ _ _ _ _ _ _ _ hρ hm hd => Env.BCHeaderless.back_mutBorrowW3 hr' hw' hρ hm hd)
      (hin k F hF hk π' hp hq)

/-- **The stored carry across a step made of two lowering writes**, the first one writing no
    mutable borrow, given the clauses at and below the second one
    (`Env.KillStepsCarry.two_writes` with the header premise). -/
theorem Env.KillStepsCarryN.two_writesH {L Φ : Nat → Finset Lifetime} {Ξ : LftCtx}
    {Ω Ω₁ Ω' : Env} {π₀ π₁ : Path} {old₀ new₀ old₁ new₁ : Value} (hr₀ : EnvRead Ω π₀ old₀)
    (hw₀ : EnvWrite Ω π₀ new₀ Ω₁)
    (hsub₀ : ∀ Α, BC.Subtype D Δ.toBC (Env.hctx Ξ.thaw Ω) Α new₀.toBC old₀.toBC)
    (hno₀ : new₀.NoMutBorrow) (hr₁ : EnvRead Ω₁ π₁ old₁) (hw₁ : EnvWrite Ω₁ π₁ new₁ Ω')
    (hsub₁ : ∀ Α, BC.Subtype D Δ.toBC (Env.hctx Ξ.thaw Ω) Α new₁.toBC old₁.toBC)
    (hK : Env.hctx Ξ Ω = Env.hctx Ξ Ω') (hin : Env.KillCarryBelowR D Δ L Φ Ξ Ω Ω' π₁) (hvw : Env.VariantsWf D Δ Ω)
    (hvn₀ : new₀.VariantsWf D Δ.toBC) :
    Env.KillStepsCarryN D Δ L Φ Ξ Ω Ξ Ω' := by
  intro k F hF hk
  have hN := hk.toRunW3
  have h₁ : Env.CallerKillStepsN D Δ (Env.hctx Ξ Ω).thaw F
      ((Env.hctx Ξ Ω).thaw.extend Ω.hidden []) (Env.outFrames^[k] Ω₁) := by
    rcases EnvWrite.iterate_outFrames_offset hr₀ hw₀ k with heq | ⟨π', -, -, hr', hw'⟩
    · rw [heq]
      exact hN
    · exact Env.CallerKillStepsP.write_belowH hN hr' hw'
        (fun Α => (hsub₀ Α).mono (Env.hctx_thaw_le_run Ξ Ω))
          (Env.VariantsWf.iterate_outFrames hvw k)
        (fun _ _ _ _ _ _ _ _ hρ hm hd => Env.BCHeaderless.back_mutBorrowW3 hr' hw' hρ hm hd)
        (Env.CallerKillStepsBelow.of_noMutBorrow hw' hno₀)
  refine Env.CallerKillStepsN.ofRunW3 hK ?_
  rcases EnvWrite.iterate_outFrames_offset hr₁ hw₁ k with heq | ⟨π', hp, hq, hr', hw'⟩
  · rw [heq]
    exact h₁
  · exact Env.CallerKillStepsP.write_belowH h₁ hr' hw'
      (fun Α => (hsub₁ Α).mono (Env.hctx_thaw_le_run Ξ Ω))
        (Env.VariantsWf.iterate_outFrames (hw₀.variantsWf hvw hvn₀) k)
      (fun _ _ _ _ _ _ _ _ hρ hm hd => Env.BCHeaderless.back_mutBorrowW3 hr' hw' hρ hm hd)
      (hin k F hF hk π' (by rw [← EnvWrite.outOffset_eq hw₀ k]; exact hp) hq)

/-- **The stored carry across a same-shape rewrite**, the clauses at the written node given
    (`hat`, vacuous when no mutable borrow is written): a header-less subject strictly below the
    node is one of the source (`Env.BCHeaderless.below_sameShapeW3`), one elsewhere by
    `Env.BCHeaderless.back_mutBorrowW3`. -/
theorem Env.KillStepsCarryN.sameShapeH {L Φ : Nat → Finset Lifetime} {Ξ : LftCtx} {Ω Ω' : Env}
    {π : Path} {old new : Value} (hr : EnvRead Ω π old) (hw : EnvWrite Ω π new Ω')
    (hs : old.SameShape new)
    (hsub : ∀ Α, BC.Subtype D Δ.toBC (Env.hctx Ξ.thaw Ω) Α new.toBC old.toBC)
    (hK : Env.hctx Ξ Ω = Env.hctx Ξ Ω')
    (hat : ∀ (k : Nat) (F : Finset Lifetime), F ⊆ L k \ Φ k → ∀ π' : Path,
      π'.pos + Env.outOffset k Ω = π.pos → π'.projs = π.projs →
      ∀ ℓ α₀ α τ_p_0 τ_p w, new = .mutBorrow ℓ α₀ α τ_p_0 τ_p w →
      ¬ (Env.outFrames^[k] Ω').VisiblePath π' → (Env.outFrames^[k] Ω).OutsideCurFrame π' →
      α₀ ∈ F → α₀ ∉ (Env.hctx Ξ Ω).thaw.frozen →
      (α = none ∨ ¬ (Env.outFrames^[k] Ω').InsideFoldedHiding π' α₀) →
      ((α = none ∨ (Env.outFrames^[k] Ω').InsideFoldedNotHiding π' α₀) →
        HasType D Δ ((Env.hctx Ξ Ω).thaw.extend Ω.hidden []) ∅ w τ_p) ∧
      (α ≠ none → HasType D Δ (((Env.hctx Ξ Ω).thaw.extend Ω.hidden []).killOpt (some α₀)) ∅ w τ_p)) (hvw : Env.VariantsWf D Δ Ω) :
    Env.KillStepsCarryN D Δ L Φ Ξ Ω Ξ Ω' := by
  intro k F hF hk
  have hN := hk.toRunW3
  refine Env.CallerKillStepsN.ofRunW3 hK ?_
  rcases EnvWrite.iterate_outFrames_offset hr hw k with heq | ⟨π', hp, hq, hr', hw'⟩
  · rw [heq]
    exact hN
  · exact Env.CallerKillStepsP.write_lowerH hN hr' hw' (fun _ => hs)
      (fun Α => (hsub Α).mono (Env.hctx_thaw_le_run Ξ Ω)) (Env.VariantsWf.iterate_outFrames hvw k)
      (fun _ _ _ _ _ _ _ _ hρ hm hd => Env.BCHeaderless.back_mutBorrowW3 hr' hw' hρ hm hd)
      (fun _ _ _ _ _ hd => Env.BCHeaderless.below_sameShapeW3 hr' hw' hs hd)
      fun ℓ α₀ α τ_p_0 τ_p w he hnv hout hF' hfr hfold =>
        have h := hat k F hF π' hp hq ℓ α₀ α τ_p_0 τ_p w he hnv hout hF' hfr hfold
        ⟨fun hc _ => h.1 hc, fun hα _ => h.2 hα⟩

/-- The outer-view twin of `Env.KillStepsCarryN.one_writeH`. -/
theorem Env.KillStepsCarryVN.one_writeH {L Φ : Nat → Finset Lifetime} {Ξ : LftCtx} {Ω Ω' : Env}
    {π : Path} {old new : Value} (hr : EnvRead Ω π old) (hw : EnvWrite Ω π new Ω')
    (hsub : ∀ Α, BC.Subtype D Δ.toBC (Env.hctx Ξ.thaw Ω) Α new.toBC old.toBC)
    (hK : Env.hctx Ξ Ω = Env.hctx Ξ Ω') (hin : Env.KillCarryBelowV D Δ Φ Ξ Ω Ω' π) (hvw : Env.VariantsWf D Δ Ω) :
    Env.KillStepsCarryVN D Δ L Φ Ξ Ω Ξ Ω' := by
  intro k Z F _ _ hk
  have hN := hk.mono (fun _ _ h => h)
    (Env.hctx_thaw_le_run Ξ Ω)
  refine Env.CallerKillStepsVN.mono ?_ (fun _ _ h => h) (Env.hctx_run_le_thaw hK)
  rcases EnvWrite.iterate_outFrames_offset hr hw k with heq | ⟨π', hp, hq, hr', hw'⟩
  · rw [heq]
    exact hN
  · exact Env.CallerKillStepsVP.write_belowH hN hr' hw'
      (fun Α => (hsub Α).mono (Env.hctx_thaw_le_run Ξ Ω)) (Env.VariantsWf.iterate_outFrames hvw k)
      (fun _ _ _ _ _ _ _ _ hρ hm hd => Env.BCHeaderless.back_mutBorrowW3 hr' hw' hρ hm hd)
      ((hin k π' hp hq).mono (fun _ _ h => h.2.2) (BC.Ctx.Le.refl _))

/-- The outer-view twin of `Env.KillStepsCarryN.two_writesH`. -/
theorem Env.KillStepsCarryVN.two_writesH {L Φ : Nat → Finset Lifetime} {Ξ : LftCtx}
    {Ω Ω₁ Ω' : Env} {π₀ π₁ : Path} {old₀ new₀ old₁ new₁ : Value} (hr₀ : EnvRead Ω π₀ old₀)
    (hw₀ : EnvWrite Ω π₀ new₀ Ω₁)
    (hsub₀ : ∀ Α, BC.Subtype D Δ.toBC (Env.hctx Ξ.thaw Ω) Α new₀.toBC old₀.toBC)
    (hno₀ : new₀.NoMutBorrow) (hr₁ : EnvRead Ω₁ π₁ old₁) (hw₁ : EnvWrite Ω₁ π₁ new₁ Ω')
    (hsub₁ : ∀ Α, BC.Subtype D Δ.toBC (Env.hctx Ξ.thaw Ω) Α new₁.toBC old₁.toBC)
    (hK : Env.hctx Ξ Ω = Env.hctx Ξ Ω') (hin : Env.KillCarryBelowV D Δ Φ Ξ Ω Ω' π₁) (hvw : Env.VariantsWf D Δ Ω)
    (hvn₀ : new₀.VariantsWf D Δ.toBC) :
    Env.KillStepsCarryVN D Δ L Φ Ξ Ω Ξ Ω' := by
  intro k Z F _ _ hk
  have hN := hk.mono (fun _ _ h => h)
    (Env.hctx_thaw_le_run Ξ Ω)
  have h₁ : Env.CallerKillStepsVN D Δ (fun α₀ a => α₀ ∈ Z ∧ a ∈ F ∧ (α₀ ∉ Φ k ∨ a ∉ Φ k))
      ((Env.hctx Ξ Ω).thaw.extend Ω.hidden []) (Env.outFrames^[k] Ω₁) := by
    rcases EnvWrite.iterate_outFrames_offset hr₀ hw₀ k with heq | ⟨π', -, -, hr', hw'⟩
    · rw [heq]
      exact hN
    · exact Env.CallerKillStepsVP.write_belowH hN hr' hw'
        (fun Α => (hsub₀ Α).mono (Env.hctx_thaw_le_run Ξ Ω))
          (Env.VariantsWf.iterate_outFrames hvw k)
        (fun _ _ _ _ _ _ _ _ hρ hm hd => Env.BCHeaderless.back_mutBorrowW3 hr' hw' hρ hm hd)
        (Env.CallerKillStepsVBelow.of_noMutBorrow hw' hno₀)
  refine Env.CallerKillStepsVN.mono ?_ (fun _ _ h => h) (Env.hctx_run_le_thaw hK)
  rcases EnvWrite.iterate_outFrames_offset hr₁ hw₁ k with heq | ⟨π', hp, hq, hr', hw'⟩
  · rw [heq]
    exact h₁
  · exact Env.CallerKillStepsVP.write_belowH h₁ hr' hw'
      (fun Α => (hsub₁ Α).mono (Env.hctx_thaw_le_run Ξ Ω))
        (Env.VariantsWf.iterate_outFrames (hw₀.variantsWf hvw hvn₀) k)
      (fun _ _ _ _ _ _ _ _ hρ hm hd => Env.BCHeaderless.back_mutBorrowW3 hr' hw' hρ hm hd)
      ((hin k π' (by rw [← EnvWrite.outOffset_eq hw₀ k]; exact hp) hq).mono
        (fun _ _ h => h.2.2) (BC.Ctx.Le.refl _))

/-- The outer-view twin of `Env.KillStepsCarryN.sameShapeH`, no live mutable borrow being written
    (`hno`). -/
theorem Env.KillStepsCarryVN.sameShapeH {L Φ : Nat → Finset Lifetime} {Ξ : LftCtx} {Ω Ω' : Env}
    {π : Path} {old new : Value} (hr : EnvRead Ω π old) (hw : EnvWrite Ω π new Ω')
    (hs : old.SameShape new)
    (hno : ∀ ℓ α₀ a τ_p_0 τ_p w, new ≠ .mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w)
    (hsub : ∀ Α, BC.Subtype D Δ.toBC (Env.hctx Ξ.thaw Ω) Α new.toBC old.toBC)
    (hK : Env.hctx Ξ Ω = Env.hctx Ξ Ω') (hvw : Env.VariantsWf D Δ Ω) :
    Env.KillStepsCarryVN D Δ L Φ Ξ Ω Ξ Ω' := by
  intro k Z F _ _ hk
  have hle : BC.Ctx.Le (Env.hctx Ξ.thaw Ω) (Env.hctx Ξ.thaw Ω') :=
    (Env.hctx_thaw_le_run Ξ Ω).trans (Env.hctx_run_le_thaw hK)
  have hN := hk
  rcases EnvWrite.iterate_outFrames_offset hr hw k with heq | ⟨π', -, -, hr', hw'⟩
  · rw [heq]
    exact hN.mono (fun _ _ h => h) hle
  · exact Env.CallerKillStepsVN.mono (Env.CallerKillStepsVP.write_lowerH hN hr' hw' (fun _ => hs)
      hsub
        (Env.VariantsWf.iterate_outFrames hvw k) (fun _ _ _ _ _ _ _ _ hρ hm hd => Env.BCHeaderless.back_mutBorrowW3 hr' hw' hρ hm hd)
      (fun _ _ _ _ _ hd => Env.BCHeaderless.below_sameShapeW3 hr' hw' hs hd)
      (fun _ _ _ _ _ _ he => absurd he (hno _ _ _ _ _ _))) (fun _ _ h => h) hle

/-- **The stored carry across a cyclic conversion of a node entered by no visibility** (the
    pinned case, ReorgEnd-PinnedMutableBorrow-Cyclic): a subject below the converted node is one of
    the source below the old node (`EnvWrite.cyclicConvert_back`), which is header-less there
    (`Env.BCHeaderAt.not_below_closed`), so its stored clause applies
    (`Env.CallerKillStepsBelow.of_cyclicConvert` with the header premise). -/
theorem Env.KillStepsCarryN.cyclicConvertClosedH {L Φ : Nat → Finset Lifetime} {Ξ : LftCtx}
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
    (hcv : ∀ e S, ¬ o.VisibleAlong (e :: S)) (hcu : ∀ e S, ¬ o.VisibleAlongUpToFolded (e :: S)) (hvw : Env.VariantsWf D Δ Ω) :
    Env.KillStepsCarryN D Δ L Φ Ξ Ω Ξ Ω' := by
  intro k F hF hk
  have hN := hk.toRunW3
  refine Env.CallerKillStepsN.ofRunW3 hK ?_
  rcases EnvWrite.iterate_outFrames_offset hr hw k with heq | ⟨π', hp, hq, hr', hw'⟩
  · rw [heq]
    exact hN
  refine Env.CallerKillStepsP.write_belowH hN hr' hw'
    (fun Α => (hsubW Α).mono (Env.hctx_thaw_le_run Ξ Ω)) (Env.VariantsWf.iterate_outFrames hvw k)
    (fun _ _ _ _ _ _ _ _ hρ hm hd => Env.BCHeaderless.back_mutBorrowW3 hr' hw' hρ hm hd) ?_
  intro S ℓ α₀ α τ_p_0 τ_p w hx _ hout hF' hfr hfold
  obtain ⟨S₁, w₀, hx₀, hout₀, hle, hIFH, hIFNH⟩ :=
    EnvWrite.cyclicConvert_back hr' hw' (hnv k π' hp hq) ho hoadt hrl hwl hlo hln hloadt
      (fun Α => (hsub Α).mono (Env.hctx_thaw_le_run Ξ Ω))
        (Env.VariantsWf.iterate_outFrames hvw k) hx
  have hnone : (Env.outFrames^[k] Ω).BCHeaderless D (π' ++ (PathElem.deref :: S₁)) :=
    fun β P C hh => Env.BCHeaderAt.not_below_closed hr' hcv hcu
      (fun _ _ _ _ _ _ _ _ => hoadt _ _ _ _ _ _ _ _ _) .deref S₁ hh
  obtain ⟨hlive, hkill⟩ := hN _ ℓ α₀ α τ_p_0 τ_p w₀ hx₀ (hout₀ hout).1 (hout₀ hout).2 hF' hfr
    (hfold.imp_right fun hn hi => hn (hIFH α₀ hi))
  refine ⟨fun ha => ?_, fun ha => ?_⟩
  · have h₀ := hlive (ha.imp_right fun hi => absurd hi (hIFNH α₀)) ⟨fun _ => hnone, fun _ => rfl⟩
    unfold HasType at h₀ ⊢
    exact (hle ∅).trans h₀
  · have h₀ := hkill ha hnone
    unfold HasType at h₀ ⊢
    exact ((hle ∅).mono (BC.Ctx.Le.kill_self _ _)).trans h₀

/-- The outer-view twin of `Env.KillStepsCarryN.cyclicConvertClosedH`. -/
theorem Env.KillStepsCarryVN.cyclicConvertClosedH {L Φ : Nat → Finset Lifetime} {Ξ : LftCtx}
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
    (hcv : ∀ e S, ¬ o.VisibleAlong (e :: S)) (hcu : ∀ e S, ¬ o.VisibleAlongUpToFolded (e :: S)) (hvw : Env.VariantsWf D Δ Ω) :
    Env.KillStepsCarryVN D Δ L Φ Ξ Ω Ξ Ω' := by
  intro k Z F _ _ hk
  have hN := hk.mono (fun _ _ h => h)
    (Env.hctx_thaw_le_run Ξ Ω)
  refine Env.CallerKillStepsVN.mono ?_ (fun _ _ h => h) (Env.hctx_run_le_thaw hK)
  rcases EnvWrite.iterate_outFrames_offset hr hw k with heq | ⟨π', hp, hq, hr', hw'⟩
  · rw [heq]
    exact hN
  refine Env.CallerKillStepsVP.write_belowH hN hr' hw'
    (fun Α => (hsubW Α).mono (Env.hctx_thaw_le_run Ξ Ω)) (Env.VariantsWf.iterate_outFrames hvw k)
    (fun _ _ _ _ _ _ _ _ hρ hm hd => Env.BCHeaderless.back_mutBorrowW3 hr' hw' hρ hm hd) ?_
  intro S ℓ α₀ a τ_p_0 τ_p w hx _ hout hP
  obtain ⟨S₁, w₀, hx₀, hout₀, hle, -, -⟩ :=
    EnvWrite.cyclicConvert_back hr' hw' (hnv k π' hp hq) ho hoadt hrl hwl hlo hln hloadt
      (fun Α => (hsub Α).mono (Env.hctx_thaw_le_run Ξ Ω))
        (Env.VariantsWf.iterate_outFrames hvw k) hx
  have hnone : (Env.outFrames^[k] Ω).BCHeaderless D (π' ++ (PathElem.deref :: S₁)) :=
    fun β P C hh => Env.BCHeaderAt.not_below_closed hr' hcv hcu
      (fun _ _ _ _ _ _ _ _ => hoadt _ _ _ _ _ _ _ _ _) .deref S₁ hh
  have h₀ := hN _ ℓ α₀ a τ_p_0 τ_p w₀ hx₀ (hout₀ hout).1 (hout₀ hout).2 hP hnone
  unfold HasType at h₀ ⊢
  exact ((hle ∅).mono (BC.Ctx.Le.kill_self _ _)).trans h₀

end Call

end BorrowCheck.LLBCA

end
