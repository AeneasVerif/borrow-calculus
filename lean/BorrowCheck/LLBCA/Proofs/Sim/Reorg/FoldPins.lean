module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldTransfer
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HiddenCtx
public import BorrowCheck.BC.Proofs.SymbolsEnding
public import BorrowCheck.BC.Proofs.SymbolsCompat
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.FoldPassFramed


/-!
# Policy P's pins before a hide

Before Reorg-Fold hides `γ⃗`, every visible dead mutable borrow of the current frame whose
initial lifetime is in `γ⃗` is pinned (Reorg-PinDeadMutableBorrow). The premise of each pin is
the dead clause of BC's `endable(Γ, Ω)` at the borrow, read along its visible path; the pins
terminate because each one replaces a dead mutable borrow by a pinned one.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

/-! ### The measure: the number of dead mutable borrows -/

mutual
/-- The number of dead mutable borrows `MB(ℓ, α₀, ∅, …)` of a value. -/
def Value.deadMbCount : Value → Nat
  | .mutBorrow _ _ α _ _ v => v.deadMbCount + (if α = none then 1 else 0)
  | .lit _ _ | .mutLoan .. | .deadMutBorrow _ _ _ _ _ none | .cyclicMutLoan ..
  | .shrBorrow .. | .deadShrBorrow _ _ _ none | .resBorrow .. | .cyclicResBorrow ..
  | .bot none _ | .fnPtr .. => 0
  | .ifThenElse _ _ v _ _ | .var _ v | .pinnedMutBorrow _ _ _ _ _ _ v
  | .cyclicMutBorrow _ _ _ _ _ _ _ v
  | .virtualMutLoan _ _ v _ _ | .fakeMutLoan _ v | .shrLoan _ _ _ v
  | .activatedResLoan _ _ _ _ _ v | .resLoan _ _ _ _ _ v _ _ _ _ _
  | .activatedResBorrow _ _ _ _ v | .cyclicResLoan _ _ _ _ _ _ _ v | .box v
  | .bot (some v) _ | .deadMutBorrow _ _ _ _ _ (some v) | .deadShrBorrow _ _ _ (some v) =>
      v.deadMbCount
  | .tuple vs | .adt _ _ _ _ _ vs _ _ _ | .variants _ _ _ vs _ => Values.deadMbCount vs

def Values.deadMbCount : List Value → Nat
  | [] => 0
  | v :: vs => v.deadMbCount + Values.deadMbCount vs
end

theorem Values.deadMbCount_set :
    ∀ {vs : List Value} {i : Nat} {x y : Value}, vs[i]? = some y →
      Values.deadMbCount (vs.set i x) + y.deadMbCount = Values.deadMbCount vs + x.deadMbCount
  | [], _, _, _, h => by simp at h
  | v :: vs, 0, x, y, h => by
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      simp only [List.set_cons_zero, Values.deadMbCount]
      omega
  | v :: vs, i + 1, x, y, h => by
      simp only [List.getElem?_cons_succ] at h
      have ih := Values.deadMbCount_set (x := x) h
      simp only [List.set_cons_succ, Values.deadMbCount]
      omega

/-- A pin removes exactly one dead mutable borrow. -/
theorem Write.deadMbCount_pin {w w' nv : Value} {P : PathElems}
    {ℓ : LoanId} {α₀ : Lifetime} {τ_p_0 τ_p : BC.Ty} {v_c : Value}
    (hw : Write w P nv w') (hnv : nv = .pinnedMutBorrow ℓ α₀ none τ_p_0 τ_p v_c.toBC v_c) :
    Read w P (.mutBorrow ℓ α₀ none τ_p_0 τ_p v_c) → w'.deadMbCount + 1 = w.deadMbCount := by
  induction hw with
  | base hP hout =>
      intro hr
      subst hP hout hnv
      have h := hr.det (.base rfl rfl)
      subst h
      simp [Value.deadMbCount]
  | var hv hP hout hinner ih | derefBox hv hP hout hinner ih
  | pinnedMutBorrow hv hP hout hinner ih | cyclicMutBorrow hv hP hout hinner ih
  | virtualMutLoan hv hP hout hinner ih | fakeMutLoan hv hP hout hinner ih
  | bot hv hP hout hinner ih | shrLoan hv hP hout hinner ih
  | deadMutBorrow hv hP hout hinner ih | deadShrBorrow hv hP hout hinner ih
  | activatedResBorrow hv hP hout hinner ih | resLoan hv hP hout hinner ih
  | activatedResLoan hv hP hout hinner ih | cyclicResLoan hv hP hout hinner ih
  | ifThenElse hv hP hout hinner ih =>
      intro hr
      subst hv hP hout
      have h := ih hnv (hr.after_child rfl)
      simp only [Value.deadMbCount]
      omega
  | derefMutBorrow hv hP hout hinner ih =>
      intro hr
      subst hv hP hout
      have h := ih hnv (hr.after_child rfl)
      simp only [Value.deadMbCount]
      omega
  | @fieldTuple v v_n out v_i v_i' vs i projs Pi hv hlookup hP hout hinner ih =>
      intro hr
      subst hv hP hout
      have h := ih hnv (hr.after_child hlookup)
      have hs := Values.deadMbCount_set (x := v_i') hlookup
      simp only [Value.deadMbCount]
      omega
  | @fieldAdt v v_n out υ_f υ' T n cons αs τs υs ηs ζ φ f projs Pi hv hlookup hP hout hinner
      ih =>
      intro hr
      subst hv hP hout
      have h := ih hnv (hr.after_child hlookup)
      have hs := Values.deadMbCount_set (x := υ') hlookup
      simp only [Value.deadMbCount]
      omega
  | @fieldVariants v v_n out υ_f υ' T n τs υs V f projs Pi hv hlookup hP hout hinner ih =>
      intro hr
      subst hv hP hout
      have h := ih hnv (hr.after_child hlookup)
      have hs := Values.deadMbCount_set (x := υ') hlookup
      simp only [Value.deadMbCount]
      omega

/-- The number of dead mutable borrows of an environment. -/
def Env.deadMbCount (Ω : Env) : Nat :=
  (Ω.bindings.map fun q => q.2.deadMbCount).sum

private theorem sum_map_set {f : BC.Binder × Value → Nat} :
    ∀ {l : List (BC.Binder × Value)} {i : Nat} {x y : BC.Binder × Value}, l[i]? = some y →
      ((l.set i x).map f).sum + f y = (l.map f).sum + f x
  | [], _, _, _, h => by simp at h
  | a :: l, 0, x, y, h => by
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      simp only [List.set_cons_zero, List.map_cons, List.sum_cons]
      omega
  | a :: l, i + 1, x, y, h => by
      simp only [List.getElem?_cons_succ] at h
      have ih := sum_map_set (f := f) (x := x) h
      simp only [List.set_cons_succ, List.map_cons, List.sum_cons]
      omega

theorem EnvWrite.deadMbCount_pin {Ω Ω' : Env} {π : Path} {b : BC.Binder} {root : Value}
    {ℓ : LoanId} {α₀ : Lifetime} {τ_p_0 τ_p : BC.Ty} {v_c : Value}
    (hget : Ω.bindings[π.pos]? = some (b, root))
    (hr : Read root π.projs (.mutBorrow ℓ α₀ none τ_p_0 τ_p v_c))
    (hw : EnvWrite Ω π (.pinnedMutBorrow ℓ α₀ none τ_p_0 τ_p v_c.toBC v_c) Ω') :
    Ω'.deadMbCount < Ω.deadMbCount := by
  obtain ⟨hl, hwv, hΩ⟩ := hw
  rename_i root₀ out
  have hl' : Ω.lookup π.pos = some root := by simp [Env.lookup, hget]
  have he : root₀ = root := Option.some.inj (hl.symm.trans hl')
  subst he hΩ
  have hc := hwv.deadMbCount_pin rfl hr
  unfold Env.deadMbCount
  rw [Env.bindings_update Ω π.pos out hget]
  have hs : ((Ω.bindings.set π.pos (b, out)).map fun q => q.2.deadMbCount).sum +
      root₀.deadMbCount = (Ω.bindings.map fun q => q.2.deadMbCount).sum + out.deadMbCount :=
    sum_map_set hget
  omega

/-! ### The dead clause of `endable` along a visible path -/

/-- BC's `endable` descends to the BC view of every visible child. -/
theorem Value.endable_visibleChild {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {v c : Value} {e : PathElem}
    (h : v.visibleChildAt e = some c) (hend : v.toBC.Endable D Δ Γ) :
    c.toBC.Endable D Δ Γ := by
  cases v with
  | tuple vs =>
      cases e with
      | field i =>
          simp only [Value.visibleChildAt] at h
          obtain ⟨hi, hget⟩ := List.getElem?_eq_some_iff.mp h
          simp only [Value.toBC] at hend
          cases hend with
          | tuple hv hall =>
              injection hv with hv
              subst hv
              have h' := hall i (by simpa using hi)
              simpa [hget] using h'
          | _ => simp_all
      | _ => simp [Value.visibleChildAt] at h
  | mutBorrow ℓ α₀ α τ_p_0 τ_p w =>
      cases e with
      | deref =>
          simp only [Value.visibleChildAt, Option.some.injEq] at h
          subst h
          simp only [Value.toBC] at hend
          cases hend with
          | mutBorrow hv _ hc =>
              injection hv with h1 h2 h3
              subst h3
              exact hc
          | _ => simp_all
      | _ => simp [Value.visibleChildAt] at h
  | fakeMutLoan α w =>
      cases e with
      | loan =>
          simp only [Value.visibleChildAt, Option.some.injEq] at h
          subst h
          simp only [Value.toBC] at hend
          cases hend with
          | mutLoan hv hc =>
              injection hv with h1 h2
              subst h2
              exact hc
          | _ => simp_all
      | _ => simp [Value.visibleChildAt] at h
  | shrLoan vis ℓ α w =>
      cases e with
      | loan =>
          simp only [Value.visibleChildAt, Option.some.injEq] at h
          subst h
          cases vis with
          | false => simpa only [Value.toBC] using hend
          | true =>
              simp only [Value.toBC] at hend
              cases hend with
              | shrLoan hv hc =>
                  injection hv with h1 h2
                  subst h2
                  exact hc
              | _ => simp_all
      | _ => simp [Value.visibleChildAt] at h
  | resLoan res ℓ α₀ α τ_p w vis β₀ β τ_f τs =>
      cases e with
      | loan =>
          cases res with
          | false => simp [Value.visibleChildAt] at h
          | true =>
              simp only [Value.visibleChildAt, Option.some.injEq] at h
              subst h
              simp only [Value.toBC] at hend
              cases hend with
              | resLoan hv hc _ _ =>
                  injection hv with h1 h2 h3 h4 h5
                  subst h3
                  exact hc
              | _ => simp_all
      | _ => simp [Value.visibleChildAt] at h
  | box w =>
      cases e with
      | deref =>
          simp only [Value.visibleChildAt, Option.some.injEq] at h
          subst h
          simp only [Value.toBC] at hend
          cases hend with
          | box hv hc =>
              injection hv with h1
              subst h1
              exact hc
          | _ => simp_all
      | _ => simp [Value.visibleChildAt] at h
  | adt T n cons αs τs vs ηs ζ φ =>
      cases e with
      | field i =>
          cases cons with
          | false => simp [Value.visibleChildAt] at h
          | true =>
              simp only [Value.visibleChildAt] at h
              obtain ⟨hi, hget⟩ := List.getElem?_eq_some_iff.mp h
              simp only [Value.toBC] at hend
              cases hend with
              | cons hv hall =>
                  injection hv with h1 h2 h3 h4
                  subst h4
                  have h' := hall i (by simpa using hi)
                  simpa [hget] using h'
              | _ => simp_all
      | _ => simp [Value.visibleChildAt] at h
  | variants T n τs vs V =>
      cases e with
      | field i =>
          have hn : n < V.length := by
            by_contra hn
            simp [Value.visibleChildAt, hn] at h
          simp only [Value.visibleChildAt, hn, if_true] at h
          obtain ⟨hi, hget⟩ := List.getElem?_eq_some_iff.mp h
          simp only [Value.toBC] at hend
          cases hend with
          | variants hv hall =>
              injection hv with h1 h2 h3
              subst h3
              have hl : BC.Variants.lookup (V.set n (some (vs.map Value.toBC))) n =
                  some (vs.map Value.toBC) := by
                simp [BC.Variants.lookup, hn]
              have h' := hall n _ hl i (by simpa using hi)
              simpa [hget] using h'
          | _ => simp_all
      | _ => simp [Value.visibleChildAt] at h
  | ifThenElse s b w τ_i_0 τ =>
      cases e with
      | ifThenElse =>
          simp only [Value.visibleChildAt, Option.some.injEq] at h
          subst h
          cases b with
          | true =>
              simp only [Value.toBC, if_true] at hend
              cases hend with
              | ifThenElse hv h₀ _ =>
                  injection hv with h1 h2 h3
                  subst h2
                  exact h₀
              | _ => simp_all
          | false =>
              simp only [Value.toBC, Bool.false_eq_true, if_false] at hend
              cases hend with
              | ifThenElse hv _ h₁ =>
                  injection hv with h1 h2 h3
                  subst h3
                  exact h₁
              | _ => simp_all
      | _ => simp [Value.visibleChildAt] at h
  | _ =>
      cases e with
      | _ => simp [Value.visibleChildAt] at h

/-- **The dead clause of `endable`**: a dead mutable borrow read along a visible path of an
    endable BC view gives back a current type below its promise. -/
theorem Value.endable_deadMutBorrow {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {ℓ : LoanId} {α₀ : Lifetime} {τ_p_0 τ_p : BC.Ty} {v_c : Value} :
    ∀ {P : PathElems} {v : Value}, v.VisibleAlong P →
      Read v P (.mutBorrow ℓ α₀ none τ_p_0 τ_p v_c) → v.toBC.Endable D Δ Γ →
      BC.Subtype D Δ Γ ∅ v_c.toBC τ_p
  | [], v, _, hr, hend => by
      have h := hr.det (.base rfl rfl)
      subst h
      simp only [Value.toBC] at hend
      cases hend with
      | @mutBorrow _ α' _ _ hv hd _ =>
          injection hv with h1 h2 h3
          subst h2 h3
          cases α' with
          | none => exact hd (.emptyDead rfl)
          | some a => cases h1
      | _ => simp_all
  | e :: P, v, hvis, hr, hend => by
      obtain ⟨c, hc, hvis'⟩ := Value.visibleAlong_cons.mp hvis
      have hchild : v.childAt e = some c := Value.visibleChildAt_childAt hc
      exact Value.endable_deadMutBorrow hvis' (hr.after_child hchild)
        (Value.endable_visibleChild hc hend)

/-! ### The pins -/

/-- BC's `endable` of the environment, without the symbol renaming of the simulation. -/
theorem Env.endable_toBC_of_withSymbols {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} {σ : SymbolicId → SymbolicId} (hinj : Function.Injective σ) (hD : D.WellFormed)
    (hbw : ∀ q ∈ Ω.bindings, q.2.toBC.WellFormed D Δ.toBC)
    (hend : BC.Env.Endable D Δ.toBC Γ (Ω.toBCWithSymbolicIds σ)) :
    BC.Env.Endable D Δ.toBC Γ Ω.toBC := by
  obtain ⟨η, hη⟩ := exists_namespace_permutation hinj Ω.symbolicIds
  have he : Ω.toBCWithSymbolicIds σ = Ω.toBCWithSymbolicIds η :=
    Ω.toBCWithSymbolicIds_congr_of_symbolicIds (fun s hs => (hη s hs).symm)
  rw [he] at hend
  have hw : ∀ p ∈ (Ω.toBCWithSymbolicIds η).bindings, p.2.WellFormed D Δ.toBC := by
    intro p hp
    simp only [Env.toBCWithSymbolicIds, Env.toBC, BC.Env.substSymbolicIds, bindingsToBC] at hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    obtain ⟨⟨b, w⟩, hbw', hq'⟩ := List.mem_filterMap.mp hq
    cases b with
    | anon => cases hq'
    | named x =>
        cases hq'
        have hmem : (BC.Binder.named x, w) ∈ Ω.bindings := by
          rw [Ω.bindings_eq_curFrame_append]
          exact List.mem_append_left _ hbw'
        exact (hbw _ hmem).substSymbolicIds η
  have h := hend.substSymbolicIds hD hw η.symm
  rw [Env.toBCWithSymbolicIds_comp] at h
  have hid : ((η.symm : SymbolicId → SymbolicId) ∘ η) = id := funext η.symm_apply_apply
  rwa [hid, Env.toBCWithSymbolicIds_id] at h

/-- **Policy P's pins**, by induction on the number of dead mutable borrows: while a visible
    dead mutable borrow of the current frame has its initial lifetime in `γ⃗`, pin it. -/
theorem fold_hide_pins_aux {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {γs : List Lifetime}
    (hh : HideCtx Γ γs) (A : Lifetime → Prop) :
    ∀ (n : Nat) (Ω : Env), Ω.deadMbCount = n →
      Env.SimInvariant D Δ (hideBase Γ γs) [] Ω → BC.Env.Endable D Δ.toBC Γ Ω.toBC →
      ∃ Ω₁, Reorg D Δ (hideBase Γ γs) Ω (hideBase Γ γs) Ω₁ ∧
        Env.SimInvariant D Δ (hideBase Γ γs) [] Ω₁ ∧ Ω₁.toBC = Ω.toBC ∧
        Env.DeadVisiblePinnedP A Ω₁ ∧ Ω₁.hidden = Ω.hidden ∧
        (∀ p, p ∈ Ω₁.anchors ↔ p ∈ Ω.anchors) ∧
        Call.Env.FoldPassFramed Ω Ω₁ ∧ Ω₁.outFrames = Ω.outFrames := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro Ω hn hinv hend
  by_cases hdone : Env.DeadVisiblePinnedP A Ω
  · exact ⟨Ω, .refl, hinv, rfl, hdone, rfl, fun _ => Iff.rfl, .refl _, rfl⟩
  · simp only [Env.DeadVisiblePinnedP, not_forall, not_not] at hdone
    obtain ⟨π, ℓ, α₀, τ_p_0, τ_p, v_c, hr, hvis, hcur, hγ⟩ := hdone
    obtain ⟨x, root, hget, hva⟩ := hvis
    have hl : Ω.lookup π.pos = some root := by simp [Env.lookup, hget]
    have hrr : Read root π.projs (.mutBorrow ℓ α₀ none τ_p_0 τ_p v_c) := by
      cases hr with
      | base hl' hr' =>
          rw [hl] at hl'
          cases hl'
          exact hr'
    have hcons : ∀ Ω₀ : Env, Env.consAnonList [] Ω₀ = Ω₀ := fun _ => by
      simp [Env.consAnonList]
    have hwf : Env.WellFormedAndLive D Δ (hideBase Γ γs) Ω :=
      hcons Ω ▸ hinv.core.wellFormedAndLive
    have hhw : Env.HiddenWf (hideBase Γ γs) Ω := hcons Ω ▸ hinv.hiddenWf
    have hD := hwf.declsWf
    have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
    have hlt : π.pos < Ω.curFrame.bindings.length := by
      unfold Env.OutsideCurFrame at hcur
      omega
    have hcurget : Ω.curFrame.bindings[π.pos]? = some (.named x, root) := by
      rw [Ω.bindings_eq_curFrame_append, List.getElem?_append_left hlt] at hget
      exact hget
    have hendr : root.toBC.Endable D Δ.toBC Γ := by
      apply hend x root.toBC
      simp only [Env.toBC, bindingsToBC]
      exact List.mem_filterMap.mpr ⟨_, List.mem_of_getElem? hcurget, rfl⟩
    have hsubΓ := Value.endable_deadMutBorrow hva hrr hendr
    obtain ⟨-, -, -, hcw, hτ⟩ := (hwf.bindingsWf _ hmem).read_at hrr hD
    have hlts := hrr.toBC_lifetimes_subset hva
    have hdisj := hhw.2.2.1 x root hmem
    have hnot : ∀ τ : BC.Ty,
        τ.lifetimes ⊆ (Value.mutBorrow ℓ α₀ none τ_p_0 τ_p v_c).toBC.lifetimes →
        ∀ a ∈ Ω.hidden, a ∉ τ.lifetimes := by
      intro τ hτs a ha hat
      have h : a ∈ Ω.hidden.toFinset ∩ root.toBC.lifetimes :=
        Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr ha, hlts (hτs hat)⟩
      rw [hdisj] at h
      simp at h
    have hsub : BC.Subtype D Δ.toBC ((hideBase Γ γs).extend Ω.hidden []) ∅ v_c.toBC τ_p :=
      BC.Subtype.extend_nil_of_not_mem hD
        (hnot _ (fun a ha => by simp [Value.toBC, BC.Ty.lifetimes, ha]))
        (hnot _ (fun a ha => by simp [Value.toBC, BC.Ty.lifetimes, ha]))
        (hcw.weak hD).toBCWF.toL (hcw.weak hD).toBC_closed hτ.closed
        (hsubΓ.mono hh.ctxLe_base)
    obtain ⟨out, hwv⟩ := read_write_exists hrr (.pinnedMutBorrow ℓ α₀ none τ_p_0 τ_p v_c.toBC v_c)
    have hw : EnvWrite Ω π (.pinnedMutBorrow ℓ α₀ none τ_p_0 τ_p v_c.toBC v_c)
        (Ω.update π.pos out) := .base hl hwv rfl
    obtain ⟨hr₁, hinv₁, hto₁⟩ :=
      hinv.pinDeadMutBorrow hget hrr (.of_visibleAlong hva)
        (hsub.mono (Env.extend_le_hctx _ _)) hw (.inl hlt)
    have hlt' := EnvWrite.deadMbCount_pin hget hrr hw
    have hhid₁ : (Ω.update π.pos out).hidden = Ω.hidden :=
      EnvWrite.hidden_eq hw hr (by simp only [Value.hidden])
    have hanc₁ := hw.anchors_iff_of_folds hr (by simp [Value.folds])
    have hfr₁ : Call.Env.FoldPassFramed Ω (Ω.update π.pos out) :=
      Call.Env.FoldPassFramed.of_write hget hrr hwv (fun h => absurd hlt (by omega))
        (Value.VisibleAlong.var_not_mem _ hva) (fun _ _ _ h => Read.pinned_var h)
    obtain ⟨Ω₁, hr₂, hinv₂, hto₂, hdvp, hhid₂, hanc₂, hfr₂, hout₂⟩ :=
      ih _ (hn ▸ hlt') _ rfl hinv₁ (hto₁ ▸ hend)
    exact ⟨Ω₁, hr₁.trans hr₂, hinv₂, hto₂.trans hto₁, hdvp, hhid₂.trans hhid₁,
      fun p => (hanc₂ p).trans (hanc₁ p), hfr₁.trans hfr₂,
      hout₂.trans (Env.outFrames_update_of_lt Ω _ _ hlt)⟩

end BorrowCheck.LLBCA
