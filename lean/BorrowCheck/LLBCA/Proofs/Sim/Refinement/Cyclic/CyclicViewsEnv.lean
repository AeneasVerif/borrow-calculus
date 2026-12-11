module

public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Cyclic.CyclicViews
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.Invariant
public import BorrowCheck.LLBCA.Proofs.Sim.BorrowGraph.BorrowDep

@[expose] public section

namespace BorrowCheck.LLBCA

/-- Shared-loan visibility is kept along the spines of a value: through boxes, borrows,
    loans, tuples, exposed constructors and conditionals. Cyclic representation may hide
    shared loans only off these spines (inside realized retained payloads). A set of variants
    is not on a spine (BC never projects into it), but its fields keep their initial
    lifetimes: its BC view does not determine them when its actual constructor has no entry. -/
def CyclicRepr.SpineVis : Value → Value → Prop
  | .box c, .box d => CyclicRepr.SpineVis c d
  | .mutBorrow _ _ _ _ _ c, .mutBorrow _ _ _ _ _ d => CyclicRepr.SpineVis c d
  | .shrLoan vis _ _ c, .shrLoan vis' _ _ d => vis' = vis ∧ CyclicRepr.SpineVis c d
  | .fakeMutLoan _ c, .fakeMutLoan _ d => CyclicRepr.SpineVis c d
  | .resLoan _ _ _ _ _ c _ _ _ _ _, .resLoan _ _ _ _ _ d _ _ _ _ _ =>
      CyclicRepr.SpineVis c d
  | .tuple vs, .tuple ws =>
      ∀ i (h₁ : i < vs.length) (h₂ : i < ws.length), CyclicRepr.SpineVis vs[i] ws[i]
  | .adt _ _ true _ _ vs _ _ _, .adt _ _ _ _ _ ws _ _ _ =>
      ∀ i (h₁ : i < vs.length) (h₂ : i < ws.length), CyclicRepr.SpineVis vs[i] ws[i]
  | .ifThenElse _ _ c _ _, .ifThenElse _ _ d _ _ => CyclicRepr.SpineVis c d
  | .variants _ _ _ vs _, .variants _ _ _ ws _ => Values.initLfts ws = Values.initLfts vs
  | _, _ => True
termination_by v => sizeOf v
decreasing_by
  all_goals simp_wf
  all_goals first
    | omega
    | (have := List.sizeOf_lt_of_mem (List.getElem_mem h₁); omega)

theorem CyclicRepr.SpineVis.refl (v : Value) : CyclicRepr.SpineVis v v := by
  cases v with
  | box c => simpa only [CyclicRepr.SpineVis] using CyclicRepr.SpineVis.refl c
  | mutBorrow _ _ _ _ _ c => simpa only [CyclicRepr.SpineVis] using CyclicRepr.SpineVis.refl c
  | shrLoan _ _ _ c =>
      simpa only [CyclicRepr.SpineVis, true_and] using CyclicRepr.SpineVis.refl c
  | fakeMutLoan _ c => simpa only [CyclicRepr.SpineVis] using CyclicRepr.SpineVis.refl c
  | resLoan _ _ _ _ _ c => simpa only [CyclicRepr.SpineVis] using CyclicRepr.SpineVis.refl c
  | tuple vs =>
      simp only [CyclicRepr.SpineVis]
      intro i h₁ _
      have := List.sizeOf_lt_of_mem (List.getElem_mem h₁)
      exact CyclicRepr.SpineVis.refl vs[i]
  | adt T n cons αs τs vs =>
      cases cons with
      | true =>
          simp only [CyclicRepr.SpineVis]
          intro i h₁ _
          have := List.sizeOf_lt_of_mem (List.getElem_mem h₁)
          exact CyclicRepr.SpineVis.refl vs[i]
      | false => simp only [CyclicRepr.SpineVis]
  | ifThenElse _ _ c => simpa only [CyclicRepr.SpineVis] using CyclicRepr.SpineVis.refl c
  | lit | var | mutLoan | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow | pinnedMutBorrow
  | virtualMutLoan
  | shrBorrow | deadShrBorrow | bot | resBorrow | activatedResLoan | activatedResBorrow
  | cyclicResLoan | cyclicResBorrow | fnPtr | variants => simp only [CyclicRepr.SpineVis]
termination_by sizeOf v
decreasing_by
  all_goals simp_wf
  all_goals omega

theorem CyclicRepr.SpineVis.of_lookup {vs ws : List Value} {i : Nat} {c d : Value}
    (h : ∀ i (h₁ : i < vs.length) (h₂ : i < ws.length), CyclicRepr.SpineVis vs[i] ws[i])
    (hc : vs[i]? = some c) (hd : ws[i]? = some d) : CyclicRepr.SpineVis c d := by
  obtain ⟨h₁, rfl⟩ := List.getElem?_eq_some_iff.mp hc
  obtain ⟨h₂, rfl⟩ := List.getElem?_eq_some_iff.mp hd
  exact h i h₁ h₂

/-- `CyclicRepr.SpineVis` at every binding. -/
def Env.SpineVis (Ω Ω' : Env) : Prop :=
  ∀ i : Nat, Option.Rel (fun x y : Binder × Value => CyclicRepr.SpineVis x.2 y.2)
    Ω.bindings[i]? Ω'.bindings[i]?

theorem Env.SpineVis.lookups {Ω Ω' : Env} {i : Nat} {v w : Value} (h : Env.SpineVis Ω Ω')
    (hv : Ω.lookup i = some v) (hw : Ω'.lookup i = some w) : CyclicRepr.SpineVis v w := by
  obtain ⟨⟨b, old⟩, hget, heq⟩ := Option.map_eq_some_iff.mp hv
  simp only at heq
  subst old
  obtain ⟨⟨b', old'⟩, hget', heq'⟩ := Option.map_eq_some_iff.mp hw
  simp only at heq'
  subst old'
  have hp := h i
  rw [hget, hget'] at hp
  cases hp with
  | some hp => exact hp

private theorem Values.initLfts_eq_of_getElem : ∀ {cs ds : List Value},
    ds.length = cs.length →
    (∀ i (h₁ : i < cs.length) (h₂ : i < ds.length), ds[i].initLfts = cs[i].initLfts) →
    Values.initLfts ds = Values.initLfts cs
  | [], [], _, _ => rfl
  | c :: cs, d :: ds, hl, h => by
      have h0 := h 0 (by simp) (by simp)
      simp only [List.getElem_cons_zero] at h0
      simp only [Values.initLfts]
      rw [h0, Values.initLfts_eq_of_getElem (by simpa using hl)
        (fun i h₁ h₂ => h (i + 1) (by simpa using h₁) (by simpa using h₂))]
  | [], _ :: _, hl, _ => by simp at hl
  | _ :: _, [], hl, _ => by simp at hl

private theorem toBC_getElem_of_map {cs ds : List Value}
    (h : ds.map Value.toBC = cs.map Value.toBC) (i : Nat) (h₁ : i < cs.length)
    (h₂ : i < ds.length) : ds[i].toBC = cs[i].toBC := by
  have hi := congrArg (fun l => l[i]?) h
  simpa only [List.getElem?_map, List.getElem?_eq_getElem h₁, List.getElem?_eq_getElem h₂,
    Option.map_some, Option.some.injEq] using hi

/-- A cyclic representation that keeps the BC view and the visibility of the shared loans along
    the spines keeps the initial lifetimes BC sees: the only change of a borrow or loan the
    relation allows at a position `toBC` converts is the exposure of a folded value, which
    changes its BC view. -/
theorem CyclicRepr.initLfts_eq {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {v w : Value} (h : CyclicRepr D Δ Γ v w) (hs : CyclicRepr.SpineVis v w)
    (heq : w.toBC = v.toBC) : w.initLfts = v.initLfts := by
  cases v with
  | tuple cs =>
      obtain ⟨ds, rfl, hl⟩ := h.invert
      have hf := hl.forall₂
      simp only [Value.toBC, BC.Ty.tuple.injEq] at heq
      simp only [CyclicRepr.SpineVis] at hs
      simp only [Value.initLfts]
      refine Values.initLfts_eq_of_getElem hf.length_eq.symm (fun i h₁ h₂ => ?_)
      have := List.sizeOf_lt_of_mem (List.getElem_mem h₁)
      exact CyclicRepr.initLfts_eq (hf.get h₁ h₂) (hs i h₁ h₂) (toBC_getElem_of_map heq i h₁ h₂)
  | box c =>
      obtain ⟨d, rfl, hc⟩ := h.invert
      simp only [Value.toBC, BC.Ty.box.injEq] at heq
      simp only [CyclicRepr.SpineVis] at hs
      simp only [Value.initLfts, CyclicRepr.initLfts_eq hc hs heq]
  | mutBorrow ℓ α₀ α τ₀ τ c =>
      obtain ⟨d, rfl, hc⟩ := h.invert
      simp only [Value.toBC, BC.Ty.mutBorrow.injEq] at heq
      simp only [CyclicRepr.SpineVis] at hs
      simp only [Value.initLfts, CyclicRepr.initLfts_eq hc hs heq.2.2]
  | fakeMutLoan α c =>
      obtain ⟨d, rfl, hc⟩ := h.invert
      simp only [Value.toBC, BC.Ty.mutLoan.injEq] at heq
      simp only [CyclicRepr.SpineVis] at hs
      simp only [Value.initLfts, CyclicRepr.initLfts_eq hc hs heq.2]
  | shrLoan vis ℓ α c =>
      obtain ⟨vis', d, rfl, -, hc⟩ := h.invert
      simp only [CyclicRepr.SpineVis] at hs
      obtain ⟨rfl, hs⟩ := hs
      cases vis' with
      | false =>
          simp only [Value.toBC] at heq
          simp only [Value.initLfts, CyclicRepr.initLfts_eq hc hs heq]
      | true =>
          simp only [Value.toBC, BC.Ty.shrLoan.injEq] at heq
          simp only [Value.initLfts, CyclicRepr.initLfts_eq hc hs heq.2]
  | resLoan res ℓ a₀ α p c vis b₀ β f ts =>
      obtain ⟨d, ts', rfl, -, hc⟩ := h.invert
      cases res with
      | false => simp only [Value.initLfts, Bool.false_eq_true, ↓reduceIte]
      | true =>
          simp only [Value.toBC, BC.Ty.resLoan.injEq] at heq
          simp only [CyclicRepr.SpineVis] at hs
          simp only [Value.initLfts, CyclicRepr.initLfts_eq hc hs heq.2.2.1]
  | ifThenElse s b c τ_i_0 τ =>
      obtain ⟨d, τ', rfl, -, hc⟩ := h.invert
      simp only [CyclicRepr.SpineVis] at hs
      have hcd : d.toBC = c.toBC := by
        cases b with
        | false =>
            simp only [Value.toBC, Bool.false_eq_true, ↓reduceIte, BC.Ty.ifThenElse.injEq]
              at heq
            exact heq.2.2
        | true =>
            simp only [Value.toBC, ↓reduceIte, BC.Ty.ifThenElse.injEq] at heq
            exact heq.2.1
      simp only [Value.initLfts, CyclicRepr.initLfts_eq hc hs hcd]
  | adt T n q αs τs cs ηs ζ φ =>
      obtain ⟨q', αs', ds, ζ', φ', rfl, hflag, hl, -⟩ := h.invert
      rcases hflag with ⟨rfl, rfl⟩ | ⟨rfl, rfl, rfl, -⟩
      · cases q' with
        | false => simp only [Value.initLfts]
        | true =>
            have hf := hl.forall₂
            simp only [Value.toBC, BC.Ty.cons.injEq] at heq
            simp only [CyclicRepr.SpineVis] at hs
            simp only [Value.initLfts]
            refine Values.initLfts_eq_of_getElem hf.length_eq.symm (fun i h₁ h₂ => ?_)
            have := List.sizeOf_lt_of_mem (List.getElem_mem h₁)
            exact CyclicRepr.initLfts_eq (hf.get h₁ h₂) (hs i h₁ h₂)
              (toBC_getElem_of_map heq.2.2.2 i h₁ h₂)
      · cases αs with
        | none => simp [Value.toBC] at heq
        | some hdr =>
            obtain ⟨αs, θ₀⟩ := hdr
            simp [Value.toBC] at heq
  | variants T n τs cs V =>
      rcases h.invert with ⟨ds, V', rfl, -, -⟩ | ⟨ds, rfl, -⟩
      · simp only [CyclicRepr.SpineVis] at hs
        simp only [Value.toBC, BC.Ty.variants.injEq] at heq
        have hlen := congrArg List.length heq.2.2
        simp only [List.length_set] at hlen
        simp only [Value.initLfts, hs, hlen]
      · simp only [Value.toBC, reduceCtorEq] at heq
  | lit | fnPtr =>
      rw [h.invert]
  | var | cyclicMutBorrow | pinnedMutBorrow | shrBorrow | bot | deadMutBorrow | deadShrBorrow =>
      obtain ⟨d, rfl, -⟩ := h.invert
      simp only [Value.initLfts]
  | mutLoan | resBorrow =>
      obtain ⟨ts', rfl, -⟩ := h.invert
      simp only [Value.initLfts]
  | virtualMutLoan | cyclicMutLoan | activatedResLoan | activatedResBorrow | cyclicResLoan
  | cyclicResBorrow =>
      obtain ⟨d, d', rfl, -⟩ := h.invert
      simp only [Value.initLfts]
termination_by sizeOf v
decreasing_by
  all_goals
    remove_invImage_assumptions
    subst_vars
    simp_wf <;> omega

theorem Env.SpineVis.update {Ω : Env} {i : Nat} {b : Binder} {v w : Value}
    (hget : Ω.bindings[i]? = some (b, v)) (h : CyclicRepr.SpineVis v w) :
    Env.SpineVis Ω (Ω.update i w) := by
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
    | some entry => exact .some (CyclicRepr.SpineVis.refl entry.2)

/-- Structural cyclic changes at fixed binding positions and bare binders. -/
def Env.CyclicRepr (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ_s : BC.LftCtx)
    (Ω Ω' : Env) : Prop :=
  ∀ i : Nat, Option.Rel (fun x y : Binder × Value =>
    x.1 = y.1 ∧ LLBCA.CyclicRepr D Δ Γ_s x.2 y.2) Ω.bindings[i]? Ω'.bindings[i]?

theorem Env.CyclicRepr.update {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ_s : BC.LftCtx}
    {Ω : Env} {i : Nat} {b : Binder} {v w : Value}
    (hget : Ω.bindings[i]? = some (b, v)) (h : LLBCA.CyclicRepr D Δ Γ_s v w) :
    Env.CyclicRepr D Δ Γ_s Ω (Ω.update i w) := by
  intro j
  rw [Env.bindings_update Ω i w hget]
  by_cases hij : i = j
  · subst j
    have hi := (List.getElem?_eq_some_iff.mp hget).1
    have hget' : (Ω.bindings.set i (b, w))[i]? = some (b, w) := by simp [hi]
    rw [hget, hget']
    exact .some ⟨rfl, h⟩
  · have heq : (Ω.bindings.set i (b, w))[j]? = Ω.bindings[j]? := by simp [hij]
    rw [heq]
    cases Ω.bindings[j]? with
    | none => exact .none
    | some entry => exact .some ⟨rfl, LLBCA.CyclicRepr.refl entry.2⟩

theorem Env.CyclicRepr.lookup {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ_s : BC.LftCtx}
    {Ω Ω' : Env} {i : Nat} {v : Value}
    (h : Env.CyclicRepr D Δ Γ_s Ω Ω') (hv : Ω.lookup i = some v) :
    ∃ w, Ω'.lookup i = some w ∧ LLBCA.CyclicRepr D Δ Γ_s v w := by
  obtain ⟨⟨b, old⟩, hget, heq⟩ := Option.map_eq_some_iff.mp hv
  simp only at heq
  subst old
  have hp := h i
  rw [hget] at hp
  cases hget' : Ω'.bindings[i]? with
  | none =>
      rw [hget'] at hp
      cases hp
  | some entry =>
      obtain ⟨b', w⟩ := entry
      rw [hget'] at hp
      cases hp with
      | some hp =>
          exact ⟨w, by simp only [Env.lookup, hget', Option.map_some], hp.2⟩

theorem Env.CyclicRepr.lookup_back {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ_s : BC.LftCtx}
    {Ω Ω' : Env} {i : Nat} {w : Value}
    (h : Env.CyclicRepr D Δ Γ_s Ω Ω') (hw : Ω'.lookup i = some w) :
    ∃ v, Ω.lookup i = some v ∧ LLBCA.CyclicRepr D Δ Γ_s v w := by
  obtain ⟨⟨b, old⟩, hget', heq⟩ := Option.map_eq_some_iff.mp hw
  simp only at heq
  subst old
  have hp := h i
  rw [hget'] at hp
  cases hget : Ω.bindings[i]? with
  | none =>
      rw [hget] at hp
      cases hp
  | some entry =>
      obtain ⟨b', v⟩ := entry
      rw [hget] at hp
      cases hp with
      | some hp =>
          exact ⟨v, by simp only [Env.lookup, hget, Option.map_some], hp.2⟩

theorem Env.CyclicRepr.read {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ_s : BC.LftCtx}
    {Ω Ω' : Env} {π : Path} {v : Value}
    (h : Env.CyclicRepr D Δ Γ_s Ω Ω') (hv : EnvRead Ω π v) :
    ∃ w, EnvRead Ω' π w ∧ LLBCA.CyclicRepr D Δ Γ_s v w := by
  cases hv with
  | base hlook hr =>
      obtain ⟨root, hlook', hroot⟩ := h.lookup hlook
      obtain ⟨w, hr', hrel⟩ := hroot.read hr
      exact ⟨w, .base hlook' hr', hrel⟩

theorem Env.CyclicRepr.read_back {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ_s : BC.LftCtx}
    {Ω Ω' : Env} {π : Path} {w : Value}
    (h : Env.CyclicRepr D Δ Γ_s Ω Ω') (hw : EnvRead Ω' π w) :
    ∃ v, EnvRead Ω π v ∧ LLBCA.CyclicRepr D Δ Γ_s v w := by
  cases hw with
  | base hlook hr =>
      obtain ⟨root, hlook', hroot⟩ := h.lookup_back hlook
      obtain ⟨v, hr', hrel⟩ := hroot.read_back hr
      exact ⟨v, .base hlook' hr', hrel⟩

theorem Env.CyclicRepr.loanUnique
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ_s : BC.LftCtx} {Ω Ω' : Env}
    {allowDead : Bool} (h : Env.CyclicRepr D Δ Γ_s Ω Ω')
    (hwf : Env.WellFormed D Δ Γ Ω allowDead)
    {π π' : Path} {ℓ : LoanId} {v w : Value}
    (hv : EnvRead Ω' π v) (hw : EnvRead Ω' π' w)
    (hid : v.loanId = some ℓ) (hid' : w.loanId = some ℓ) : π' = π := by
  obtain ⟨v₀, hv₀, hrel⟩ := h.read_back hv
  obtain ⟨w₀, hw₀, hrel'⟩ := h.read_back hw
  exact hwf.loanUnique hv₀ hw₀ ((congrArg Prod.fst hrel.ids).symm.trans hid)
    ((congrArg Prod.fst hrel'.ids).symm.trans hid')

theorem Env.CyclicRepr.borrowUnique
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ_s : BC.LftCtx} {Ω Ω' : Env}
    {allowDead : Bool} (h : Env.CyclicRepr D Δ Γ_s Ω Ω')
    (hwf : Env.WellFormed D Δ Γ Ω allowDead)
    {π π' : Path} {ℓ : LoanId} {v w : Value}
    (hv : EnvRead Ω' π v) (hw : EnvRead Ω' π' w)
    (hid : v.mutBorrowId = some ℓ) (hid' : w.mutBorrowId = some ℓ) : π' = π := by
  obtain ⟨v₀, hv₀, hrel⟩ := h.read_back hv
  obtain ⟨w₀, hw₀, hrel'⟩ := h.read_back hw
  exact hwf.borrowUnique hv₀ hw₀ ((congrArg Prod.snd hrel.ids).symm.trans hid)
    ((congrArg Prod.snd hrel'.ids).symm.trans hid')

theorem CyclicRepr.borrowRecognizer {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ_s : BC.LftCtx}
    {v w : Value} (h : CyclicRepr D Δ Γ_s v w) :
    Option.Rel (fun x y : LoanId × Value =>
      x.1 = y.1 ∧ CyclicRepr D Δ Γ_s x.2 y.2)
      v.toBorrowCurrent w.toBorrowCurrent := by
  unfold CyclicRepr at h
  split at h
  case h_6 =>
      obtain ⟨rfl, rfl, rfl, rfl, rfl, hc⟩ := h
      exact .some ⟨rfl, hc⟩
  case h_8 =>
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hc⟩ := h
      exact .some ⟨rfl, hc⟩
  case h_1 | h_2 | h_3 | h_4 | h_5 | h_7 | h_9 | h_10 | h_11
  | h_12 | h_13 | h_14 | h_15 | h_16 => exact .none
  case h_17 | h_21 =>
      obtain ⟨he, -, hc⟩ := h
      cases he
      exact .some ⟨rfl, hc⟩
  case h_18 | h_19 | h_20 | h_22 => exact .none
  case h_23 | h_24 => exact .none
  case h_25 =>
      obtain ⟨rfl, -, -, -, -, -, hc⟩ := h
      exact .some ⟨rfl, hc⟩
  case h_26 | h_27 => exact .none
  case h_28 => cases h

theorem CyclicRepr.borrow_back {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ_s : BC.LftCtx}
    {v w w_c : Value} {ℓ : LoanId} (h : CyclicRepr D Δ Γ_s v w)
    (hw : w.toBorrowCurrent = some (ℓ, w_c)) :
    ∃ v_c, v.toBorrowCurrent = some (ℓ, v_c) ∧ CyclicRepr D Δ Γ_s v_c w_c := by
  have hp := h.borrowRecognizer
  rw [hw] at hp
  cases hv : v.toBorrowCurrent with
  | none =>
      rw [hv] at hp
      cases hp
  | some p =>
      obtain ⟨k, v_c⟩ := p
      rw [hv] at hp
      cases hp with
      | some hp =>
          have hid : k = ℓ := hp.1
          subst k
          exact ⟨v_c, rfl, hp.2⟩

theorem CyclicRepr.loanRecognizer {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ_s : BC.LftCtx}
    {v w : Value} (h : CyclicRepr D Δ Γ_s v w) :
    w.toMutOrCyclicLoan = v.toMutOrCyclicLoan := by
  unfold CyclicRepr at h
  split at h
  case h_5 => obtain ⟨rfl, rfl, rfl, rfl, rfl, -⟩ := h; rfl
  case h_16 => obtain ⟨rfl, rfl, rfl, hb, hs⟩ := h; rfl
  case h_1 | h_2 | h_3 | h_4 | h_6 | h_7 | h_8 | h_9 | h_10 | h_11
  | h_12 | h_13 | h_14 | h_15 => rfl
  case h_17 | h_21 => cases h.1; rfl
  case h_18 | h_19 | h_20 | h_22 => rfl
  case h_23 => rfl
  case h_24 => obtain ⟨rfl, rfl, rfl, rfl⟩ := h; rfl
  case h_25 | h_26 | h_27 => rfl
  case h_28 => cases h

theorem Env.CyclicRepr.directBorrowDep_back
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ_s : BC.LftCtx} {Ω Ω' : Env}
    {ℓ ℓ' : LoanId} {n : Nat}
    (h : Env.CyclicRepr D Δ Γ_s Ω Ω') (hd : DirectBorrowDep Ω' ℓ ℓ' n) :
    DirectBorrowDep Ω ℓ ℓ' n := by
  cases hd with
  | borrow hroot hborrow hread htarget hn =>
      obtain ⟨root, hroot₀, hrel⟩ := h.read_back hroot
      obtain ⟨v, hborrow₀, hv⟩ := hrel.borrow_back hborrow
      obtain ⟨target, hread₀, ht⟩ := hv.read_back hread
      exact .borrow hroot₀ hborrow₀ hread₀ ((congrArg Prod.snd ht.ids).symm.trans htarget) hn
  | loan hroot hborrow hread htarget hn =>
      obtain ⟨root, hroot₀, hrel⟩ := h.read_back hroot
      obtain ⟨v, hborrow₀, hv⟩ := hrel.borrow_back hborrow
      obtain ⟨target, hread₀, ht⟩ := hv.read_back hread
      exact .loan hroot₀ hborrow₀ hread₀ (ht.loanRecognizer.symm.trans htarget) hn

theorem Env.CyclicRepr.borrowDep_back
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ_s : BC.LftCtx} {Ω Ω' : Env}
    {ℓ ℓ' : LoanId} {n : Nat}
    (h : Env.CyclicRepr D Δ Γ_s Ω Ω') (hd : BorrowDep Ω' ℓ ℓ' n) :
    BorrowDep Ω ℓ ℓ' n := by
  induction hd with
  | single hd => exact .single (h.directBorrowDep_back hd)
  | trans hn hd₀ hd₁ ih₀ ih₁ => exact .trans hn ih₀ ih₁

theorem Env.CyclicRepr.borrowDepAcyclic
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ_s : BC.LftCtx} {Ω Ω' : Env}
    (h : Env.CyclicRepr D Δ Γ_s Ω Ω') (ha : Ω.BorrowDepAcyclic) :
    Ω'.BorrowDepAcyclic := by
  intro ℓ n hd
  exact ha (h.borrowDep_back hd)

/-- Runtime place paths are unchanged even when the endpoint's annotations or
    constructor flag change. No equality of local BC conversions is needed. -/
theorem Env.CyclicRepr.placeEval
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ_s : BC.LftCtx} {Ω Ω' : Env}
    {π π' : Path} {v w out : Value} {P : Projs} {k : Capa}
    (hΩ : Env.CyclicRepr D Δ Γ_s Ω Ω') (hrel : LLBCA.CyclicRepr D Δ Γ_s v w)
    (h : PlaceEval Γ Ω π v P k out π') :
    ∃ out', PlaceEval Γ Ω' π w P k out' π' ∧ LLBCA.CyclicRepr D Δ Γ_s out out' := by
  induction h generalizing w with
  | ifThenElse hv hi ih =>
      subst hv
      obtain ⟨c, τ', rfl, -, hc⟩ := hrel.invert
      obtain ⟨out', he, ho⟩ := ih hc
      exact ⟨out', .ifThenElse rfl he, ho⟩
  | enterReservedLoan hv hk hi ih =>
      subst_vars
      obtain ⟨c, ts', rfl, -, hc⟩ := hrel.invert
      obtain ⟨out', he, ho⟩ := ih hc
      exact ⟨out', .enterReservedLoan rfl hk he, ho⟩
  | enterActivatedResLoan hv hi ih =>
      subst_vars
      obtain ⟨c, f', rfl, hf, hc⟩ := hrel.invert
      obtain ⟨out', he, ho⟩ := ih hc
      exact ⟨out', .enterActivatedResLoan rfl he, ho⟩
  | enterActivatedResBorrow hv hi ih =>
      subst_vars
      obtain ⟨c, p', rfl, hp, hc⟩ := hrel.invert
      obtain ⟨out', he, ho⟩ := ih hc
      exact ⟨out', .enterActivatedResBorrow rfl he, ho⟩
  | cyclicResBorrow hv hp hk hl hi ih =>
      subst_vars
      obtain ⟨p', ts', rfl, hbase, hviews⟩ := hrel.invert
      obtain ⟨loan, hl', hloan⟩ := hΩ.read hl
      obtain ⟨c, ts₁, rfl, -, hc⟩ := hloan.invert
      obtain ⟨out', he, ho⟩ := ih hc
      exact ⟨out', .cyclicResBorrow rfl rfl hk hl' he, ho⟩
  | base hp hv =>
      subst_vars
      exact ⟨w, .base rfl rfl, hrel⟩
  | derefBox hv hp hr ih =>
      subst_vars
      obtain ⟨c, rfl, hc⟩ := hrel.invert
      obtain ⟨out', he, ho⟩ := ih hc
      exact ⟨out', .derefBox rfl rfl he, ho⟩
  | derefMutBorrow hv hp hk hr ih =>
      subst_vars
      obtain ⟨c, rfl, hc⟩ := hrel.invert
      obtain ⟨out', he, ho⟩ := ih hc
      exact ⟨out', .derefMutBorrow rfl rfl hk he, ho⟩
  | derefPinnedMutBorrow hv hp hk hr ih =>
      subst_vars
      obtain ⟨c, rfl, hc⟩ := hrel.invert
      obtain ⟨out', he, ho⟩ := ih hc
      exact ⟨out', .derefPinnedMutBorrow rfl rfl hk he, ho⟩
  | derefMutBorrowDerefCapa hv hp hk hle hr ih =>
      subst_vars
      obtain ⟨c, rfl, hc⟩ := hrel.invert
      obtain ⟨out', he, ho⟩ := ih hc
      exact ⟨out', .derefMutBorrowDerefCapa rfl rfl rfl hle he, ho⟩
  | derefShrBorrow hv hl hk hr ih =>
      subst_vars
      obtain ⟨τ', rfl, hcurrent⟩ := hrel.invert
      obtain ⟨loan, hl', hloan⟩ := hΩ.read hl
      obtain ⟨vis', c, rfl, -, hc⟩ := hloan.invert
      obtain ⟨out', he, ho⟩ := ih hc
      exact ⟨out', .derefShrBorrow rfl hl' hk he, ho⟩
  | enterSharedLoan hv hk hr ih =>
      subst_vars
      obtain ⟨vis', c, rfl, -, hc⟩ := hrel.invert
      obtain ⟨out', he, ho⟩ := ih hc
      exact ⟨out', .enterSharedLoan rfl hk he, ho⟩
  | enterVirtualMutLoan hv hk hr ih =>
      subst_vars
      obtain ⟨c, τs', rfl, -, hc⟩ := hrel.invert
      obtain ⟨out', he, ho⟩ := ih hc
      exact ⟨out', .enterVirtualMutLoan rfl hk he, ho⟩
  | enterFakeMutLoan hv hr ih =>
      subst_vars
      obtain ⟨c, rfl, hc⟩ := hrel.invert
      obtain ⟨out', he, ho⟩ := ih hc
      exact ⟨out', .enterFakeMutLoan rfl he, ho⟩
  | cyclicMutLoan hv hb hr ih =>
      subst_vars
      obtain ⟨σ, σs, rfl, hbase, hs⟩ := hrel.invert
      obtain ⟨borrow, hb', hborrow⟩ := hΩ.read hb
      obtain ⟨c, rfl, hc⟩ := hborrow.invert
      obtain ⟨out', he, ho⟩ := ih hc
      exact ⟨out', .cyclicMutLoan rfl hb' he, ho⟩
  | enterVirtualBottom hv hr ih =>
      subst_vars
      obtain ⟨opt, rfl, hc⟩ := hrel.invert
      obtain ⟨c, rfl, hc⟩ := hc.some
      obtain ⟨out', he, ho⟩ := ih hc
      exact ⟨out', .enterVirtualBottom rfl he, ho⟩
  | enterDeadMutBorrow hv hr ih =>
      subst_vars
      obtain ⟨opt, rfl, hc⟩ := hrel.invert
      obtain ⟨c, rfl, hc⟩ := hc.some
      obtain ⟨out', he, ho⟩ := ih hc
      exact ⟨out', .enterDeadMutBorrow rfl he, ho⟩
  | enterDeadShrBorrow hv hr ih =>
      subst_vars
      obtain ⟨opt, rfl, hc⟩ := hrel.invert
      obtain ⟨c, rfl, hc⟩ := hc.some
      obtain ⟨out', he, ho⟩ := ih hc
      exact ⟨out', .enterDeadShrBorrow rfl he, ho⟩
  | fieldTuple hv hget hp hr ih =>
      subst_vars
      obtain ⟨cs, rfl, hcs⟩ := hrel.invert
      obtain ⟨c, hget', hc⟩ := hcs.lookup hget
      obtain ⟨out', he, ho⟩ := ih hc
      exact ⟨out', .fieldTuple rfl hget' rfl he, ho⟩
  | fieldAdt hv hget hp hr ih =>
      subst_vars
      obtain ⟨q, αs', cs, _, _, rfl, hq, hcs, -⟩ := hrel.invert
      obtain ⟨c, hget', hc⟩ := hcs.lookup hget
      obtain ⟨out', he, ho⟩ := ih hc
      exact ⟨out', .fieldAdt rfl hget' rfl he, ho⟩
  | fieldVariants hv hget hp hr ih =>
      subst_vars
      rcases hrel.invert with ⟨cs, V', rfl, -, hcs⟩ | ⟨cs, rfl, hcs⟩
      · obtain ⟨c, hget', hc⟩ := hcs.lookup hget
        obtain ⟨out', he, ho⟩ := ih hc
        exact ⟨out', .fieldVariants rfl hget' rfl he, ho⟩
      · obtain ⟨c, hget', hc⟩ := hcs.lookup hget
        obtain ⟨out', he, ho⟩ := ih hc
        exact ⟨out', .fieldAdt rfl hget' rfl he, ho⟩

theorem CyclicReprOpt.some_back {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {v : Option Value} {w : Value} (h : CyclicReprOpt D Δ Γ v (Option.some w)) :
    ∃ c, v = Option.some c ∧ CyclicRepr D Δ Γ c w := by
  cases v with
  | none => cases h
  | some v => exact ⟨v, rfl, h⟩

theorem CyclicReprList.lookup_back {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {vs ws : List Value} {i : Nat} {w : Value}
    (h : CyclicReprList D Δ Γ vs ws) (hw : ws[i]? = some w) :
    ∃ v, vs[i]? = some v ∧ CyclicRepr D Δ Γ v w := by
  have hp := h.getElem? i
  rw [hw] at hp
  cases hv : vs[i]? with
  | none =>
      rw [hv] at hp
      cases hp
  | some v =>
      rw [hv] at hp
      cases hp with
      | some hr => exact ⟨v, rfl, hr⟩

/-- Transport a place derivation of the represented environment back to the
    original one, with the same runtime path. -/
theorem Env.CyclicRepr.placeEval_back
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ_s : BC.LftCtx} {Ω Ω' : Env}
    {π π' : Path} {v w out : Value} {P : Projs} {k : Capa}
    (hΩ : Env.CyclicRepr D Δ Γ_s Ω Ω') (hrel : LLBCA.CyclicRepr D Δ Γ_s v w)
    (h : PlaceEval Γ Ω' π w P k out π') :
    ∃ out₀, PlaceEval Γ Ω π v P k out₀ π' := by
  induction h generalizing v with
  | ifThenElse hv hi ih =>
      subst hv
      obtain ⟨c, τ', rfl, -, hc⟩ := hrel.invert_back
      obtain ⟨out', he⟩ := ih hc
      exact ⟨out', .ifThenElse rfl he⟩
  | enterReservedLoan hv hk hi ih =>
      subst_vars
      obtain ⟨c, ts', rfl, -, hc⟩ := hrel.invert_back
      obtain ⟨out', he⟩ := ih hc
      exact ⟨out', .enterReservedLoan rfl hk he⟩
  | enterActivatedResLoan hv hi ih =>
      subst_vars
      obtain ⟨c, f', rfl, hf, hc⟩ := hrel.invert_back
      obtain ⟨out', he⟩ := ih hc
      exact ⟨out', .enterActivatedResLoan rfl he⟩
  | enterActivatedResBorrow hv hi ih =>
      subst_vars
      obtain ⟨c, p', rfl, hp, hc⟩ := hrel.invert_back
      obtain ⟨out', he⟩ := ih hc
      exact ⟨out', .enterActivatedResBorrow rfl he⟩
  | cyclicResBorrow hv hp hk hl hi ih =>
      subst_vars
      obtain ⟨p', ts', rfl, hbase, hviews⟩ := hrel.invert_back
      obtain ⟨loan, hl', hloan⟩ := hΩ.read_back hl
      obtain ⟨c, ts₁, rfl, -, hc⟩ := hloan.invert_back
      obtain ⟨out', he⟩ := ih hc
      exact ⟨out', .cyclicResBorrow rfl rfl hk hl' he⟩
  | base hp hv =>
      subst_vars
      exact ⟨v, .base rfl rfl⟩
  | derefBox hv hp hr ih =>
      subst_vars
      obtain ⟨c, rfl, hc⟩ := hrel.invert_back
      obtain ⟨out', he⟩ := ih hc
      exact ⟨out', .derefBox rfl rfl he⟩
  | derefMutBorrow hv hp hk hr ih =>
      subst_vars
      obtain ⟨c, rfl, hc⟩ := hrel.invert_back
      obtain ⟨out', he⟩ := ih hc
      exact ⟨out', .derefMutBorrow rfl rfl hk he⟩
  | derefPinnedMutBorrow hv hp hk hr ih =>
      subst_vars
      obtain ⟨c, rfl, hc⟩ := hrel.invert_back
      obtain ⟨out', he⟩ := ih hc
      exact ⟨out', .derefPinnedMutBorrow rfl rfl hk he⟩
  | derefMutBorrowDerefCapa hv hp hk hle hr ih =>
      subst_vars
      obtain ⟨c, rfl, hc⟩ := hrel.invert_back
      obtain ⟨out', he⟩ := ih hc
      exact ⟨out', .derefMutBorrowDerefCapa rfl rfl rfl hle he⟩
  | derefShrBorrow hv hl hk hr ih =>
      subst_vars
      obtain ⟨τ', rfl, hcurrent⟩ := hrel.invert_back
      obtain ⟨loan, hl', hloan⟩ := hΩ.read_back hl
      obtain ⟨vis', c, rfl, -, hc⟩ := hloan.invert_back
      obtain ⟨out', he⟩ := ih hc
      exact ⟨out', .derefShrBorrow rfl hl' hk he⟩
  | enterSharedLoan hv hk hr ih =>
      subst_vars
      obtain ⟨vis', c, rfl, -, hc⟩ := hrel.invert_back
      obtain ⟨out', he⟩ := ih hc
      exact ⟨out', .enterSharedLoan rfl hk he⟩
  | enterVirtualMutLoan hv hk hr ih =>
      subst_vars
      obtain ⟨c, τs', rfl, -, hc⟩ := hrel.invert_back
      obtain ⟨out', he⟩ := ih hc
      exact ⟨out', .enterVirtualMutLoan rfl hk he⟩
  | enterFakeMutLoan hv hr ih =>
      subst_vars
      obtain ⟨c, rfl, hc⟩ := hrel.invert_back
      obtain ⟨out', he⟩ := ih hc
      exact ⟨out', .enterFakeMutLoan rfl he⟩
  | cyclicMutLoan hv hb hr ih =>
      subst_vars
      obtain ⟨σ, σs, rfl, hbase, hs⟩ := hrel.invert_back
      obtain ⟨borrow, hb', hborrow⟩ := hΩ.read_back hb
      obtain ⟨c, rfl, hc⟩ := hborrow.invert_back
      obtain ⟨out', he⟩ := ih hc
      exact ⟨out', .cyclicMutLoan rfl hb' he⟩
  | enterVirtualBottom hv hr ih =>
      subst_vars
      obtain ⟨opt, rfl, hc⟩ := hrel.invert_back
      obtain ⟨c, rfl, hc⟩ := hc.some_back
      obtain ⟨out', he⟩ := ih hc
      exact ⟨out', .enterVirtualBottom rfl he⟩
  | enterDeadMutBorrow hv hr ih =>
      subst_vars
      obtain ⟨opt, rfl, hc⟩ := hrel.invert_back
      obtain ⟨c, rfl, hc⟩ := hc.some_back
      obtain ⟨out', he⟩ := ih hc
      exact ⟨out', .enterDeadMutBorrow rfl he⟩
  | enterDeadShrBorrow hv hr ih =>
      subst_vars
      obtain ⟨opt, rfl, hc⟩ := hrel.invert_back
      obtain ⟨c, rfl, hc⟩ := hc.some_back
      obtain ⟨out', he⟩ := ih hc
      exact ⟨out', .enterDeadShrBorrow rfl he⟩
  | fieldTuple hv hget hp hr ih =>
      subst_vars
      obtain ⟨cs, rfl, hcs⟩ := hrel.invert_back
      obtain ⟨c, hget', hc⟩ := hcs.lookup_back hget
      obtain ⟨out', he⟩ := ih hc
      exact ⟨out', .fieldTuple rfl hget' rfl he⟩
  | fieldAdt hv hget hp hr ih =>
      subst_vars
      rcases hrel.invert_back with ⟨q, αs', cs, _, _, rfl, hq, hcs, -⟩ | ⟨cs, V, rfl, -, -, hcs, -⟩
      · obtain ⟨c, hget', hc⟩ := hcs.lookup_back hget
        obtain ⟨out', he⟩ := ih hc
        exact ⟨out', .fieldAdt rfl hget' rfl he⟩
      · obtain ⟨c, hget', hc⟩ := hcs.lookup_back hget
        obtain ⟨out', he⟩ := ih hc
        exact ⟨out', .fieldVariants rfl hget' rfl he⟩
  | fieldVariants hv hget hp hr ih =>
      subst_vars
      obtain ⟨cs, V', rfl, -, hcs⟩ := hrel.invert_back
      obtain ⟨c, hget', hc⟩ := hcs.lookup_back hget
      obtain ⟨out', he⟩ := ih hc
      exact ⟨out', .fieldVariants rfl hget' rfl he⟩

theorem Env.CyclicRepr.closedCycles
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ_s : BC.LftCtx} {Ω Ω' : Env}
    (hΩ : Env.CyclicRepr D Δ Γ_s Ω Ω') (hc : Env.ClosedCycles Ω) :
    Env.ClosedCycles Ω' := by
  constructor
  · intro π vis ℓ Α_c α τ_f τs hl
    obtain ⟨old, hl₀, hrel⟩ := hΩ.read_back hl
    obtain ⟨σ_f, σs, rfl, hb, hs⟩ := hrel.invert_back
    obtain ⟨π_b, β, τ_p_0, τ_p, τ_c_0, τ_c, c, hb, hprefix⟩ := hc.1 hl₀
    obtain ⟨borrow, hb', hborrow⟩ := hΩ.read hb
    obtain ⟨d, rfl, hd⟩ := hborrow.invert
    exact ⟨π_b, β, τ_p_0, τ_p, τ_c_0, τ_c, d, hb', hprefix⟩
  · intro π ℓ Α_c b₀ β f₀ f p ts hb
    obtain ⟨old, hb₀, hrel⟩ := hΩ.read_back hb
    obtain ⟨p₀, ts₀, rfl, hbase, hviews⟩ := hrel.invert_back
    obtain ⟨π_l, vis, β_l, f_l, ts_l, c, hl, hprefix⟩ := hc.2 hb₀
    obtain ⟨loan, hl', hloan⟩ := hΩ.read hl
    obtain ⟨d, ts', rfl, -, hd⟩ := hloan.invert
    exact ⟨π_l, vis, β_l, f_l, ts', d, hl', hprefix⟩

end BorrowCheck.LLBCA

end
