module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.OuterAnchPeel
public import BorrowCheck.LLBCA.Proofs.ExpandFn

@[expose] public section

/-!
# `outer_anchor` is blind to the stored types and to the current lifetimes of borrows (round m166A)

The per-root form of `outer_anchor` (`Value.AnchStored_m151D`) reads the visible and structural
paths of a root, the activated reserved loans on them (their lifetimes and children), the head of
an anchor's child and the initial lifetime of a mutable borrow below an anchor's fake loan. None
of this depends on the stored BC types or on the current lifetime of a mutable borrow. The
*skeleton* `Value.skel_m166A` forgets exactly these, at every position; two values with the same
skeleton satisfy the per-root form together (`Value.AnchStored_m151D.of_skel_m166A`).

Two producers of round C (`reports/bc3-wA-m166.md`) rewrite an outer root into one with the same
skeleton after the peel:
* the same-shape mutable borrow of activated NORM (`MB(ℓ, α₀, α, …) → MB(ℓ, α₀, none, …)`,
  `Value.AnchStep_m155I.mbView_m166A`; m155I's `anchStep_mbView`, m161I's scratch);
* the switch expansion, which removes the conditionals on `s` (the peel removes them anyway) and
  expands the stored types (`Value.AnchStep_m155I.expandFn_m166A`; m155I's `anchStep_expand`).
-/

namespace BorrowCheck.LLBCA

/-- The type the skeleton writes in place of every stored BC type. -/
def skelTy_m166A : BC.Ty := .tuple []

mutual
/-- **The skeleton of a value**: its stored BC types and the current lifetimes of its mutable
    borrows forgotten, at every position. -/
noncomputable def Value.skel_m166A : Value → Value
  | .lit q l => .lit q l
  | .var a v => .var a v.skel_m166A
  | .tuple vs => .tuple (Values.skel_m166A vs)
  | .mutLoan vis ℓ α₀ α _ _ => .mutLoan vis ℓ α₀ α skelTy_m166A []
  | .mutBorrow ℓ α₀ _ _ _ c => .mutBorrow ℓ α₀ none skelTy_m166A skelTy_m166A c.skel_m166A
  | .deadMutBorrow α _ _ _ _ none =>
      .deadMutBorrow α skelTy_m166A skelTy_m166A skelTy_m166A skelTy_m166A none
  | .deadMutBorrow α _ _ _ _ (some c) =>
      .deadMutBorrow α skelTy_m166A skelTy_m166A skelTy_m166A skelTy_m166A (some c.skel_m166A)
  | .cyclicMutLoan vis ℓ Α_c α _ _ => .cyclicMutLoan vis ℓ Α_c α skelTy_m166A []
  | .cyclicMutBorrow ℓ Α_c β _ _ _ _ c =>
      .cyclicMutBorrow ℓ Α_c β skelTy_m166A skelTy_m166A skelTy_m166A skelTy_m166A c.skel_m166A
  | .pinnedMutBorrow ℓ α₀ β_c _ _ _ c =>
      .pinnedMutBorrow ℓ α₀ β_c skelTy_m166A skelTy_m166A skelTy_m166A c.skel_m166A
  | .virtualMutLoan α₀ α c _ _ => .virtualMutLoan α₀ α c.skel_m166A skelTy_m166A []
  | .fakeMutLoan α c => .fakeMutLoan α c.skel_m166A
  | .shrLoan vis ℓ α c => .shrLoan vis ℓ α c.skel_m166A
  | .shrBorrow ℓ α₀ _ α _ => .shrBorrow ℓ α₀ skelTy_m166A α skelTy_m166A
  | .deadShrBorrow α _ _ none => .deadShrBorrow α skelTy_m166A skelTy_m166A none
  | .deadShrBorrow α _ _ (some c) =>
      .deadShrBorrow α skelTy_m166A skelTy_m166A (some c.skel_m166A)
  | .resBorrow rsv ℓ α₀ α _ _ β₀ β _ _ =>
      .resBorrow rsv ℓ α₀ α skelTy_m166A [] β₀ β skelTy_m166A skelTy_m166A
  | .activatedResBorrow α _ β _ c =>
      .activatedResBorrow α skelTy_m166A β skelTy_m166A c.skel_m166A
  | .cyclicResBorrow ℓ Α_c β₀ β _ _ _ _ =>
      .cyclicResBorrow ℓ Α_c β₀ β skelTy_m166A skelTy_m166A skelTy_m166A []
  | .resLoan rsv ℓ α₀ α _ c vis β₀ β _ _ =>
      .resLoan rsv ℓ α₀ α skelTy_m166A c.skel_m166A vis β₀ β skelTy_m166A []
  | .activatedResLoan α _ _ β _ c =>
      .activatedResLoan α skelTy_m166A skelTy_m166A β skelTy_m166A c.skel_m166A
  | .cyclicResLoan vis ℓ Α_c β₀ β _ _ c =>
      .cyclicResLoan vis ℓ Α_c β₀ β skelTy_m166A [] c.skel_m166A
  | .box c => .box c.skel_m166A
  | .adt T n cons αs _ vs ηs ζ φ =>
      .adt T n cons (αs.map fun h => (h.1, skelTy_m166A)) [] (Values.skel_m166A vs) ηs ζ φ
  | .variants T n _ vs V => .variants T n [] (Values.skel_m166A vs) (V.map fun _ => none)
  | .bot none _ => .bot none skelTy_m166A
  | .bot (some c) _ => .bot (some c.skel_m166A) skelTy_m166A
  | .fnPtr f _ _ _ => .fnPtr f [] skelTy_m166A skelTy_m166A
  | .ifThenElse s b c _ _ => .ifThenElse s b c.skel_m166A skelTy_m166A skelTy_m166A

/-- `Value.skel_m166A` on a list of values. -/
noncomputable def Values.skel_m166A : List Value → List Value
  | [] => []
  | v :: vs => v.skel_m166A :: Values.skel_m166A vs
end

theorem Values.skel_eq_map_m166A : ∀ vs : List Value,
    Values.skel_m166A vs = vs.map Value.skel_m166A
  | [] => rfl
  | v :: vs => by simp only [Values.skel_m166A, List.map_cons, Values.skel_eq_map_m166A vs]

theorem Values.skel_set_m166A : ∀ (vs : List Value) (i : Nat) (v v' : Value),
    vs[i]? = some v → v'.skel_m166A = v.skel_m166A →
    Values.skel_m166A (vs.set i v') = Values.skel_m166A vs
  | [], _, _, _, h, _ => by simp at h
  | w :: vs, 0, v, v', h, he => by
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      simp only [List.set_cons_zero, Values.skel_m166A, he]
  | w :: vs, i + 1, v, v', h, he => by
      simp only [List.getElem?_cons_succ] at h
      simp only [List.set_cons_succ, Values.skel_m166A, Values.skel_set_m166A vs i v v' h he]

/-! ### The skeleton is a congruence -/

/-- The children of the skeleton are the skeletons of the children. -/
theorem Value.childAt_skel_m166A (v : Value) (e : PathElem) :
    v.skel_m166A.childAt e = (v.childAt e).map Value.skel_m166A := by
  cases v with
  | tuple | adt | variants =>
      cases e with
      | deref | loan | cycle | bot | var | field | ifThenElse =>
          simp [Value.skel_m166A, Value.childAt, Values.skel_eq_map_m166A]
  | bot o | deadMutBorrow _ _ _ _ _ o | deadShrBorrow _ _ _ o =>
      cases o with
      | none | some =>
          cases e with
          | deref | loan | cycle | bot | var | field | ifThenElse =>
              simp [Value.skel_m166A, Value.childAt]
  | lit | var | mutLoan | mutBorrow | cyclicMutLoan | cyclicMutBorrow | pinnedMutBorrow
    | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | resBorrow | activatedResBorrow
    | cyclicResBorrow | resLoan | activatedResLoan | cyclicResLoan | box | fnPtr | ifThenElse =>
      cases e with
      | deref | loan | cycle | bot | var | field | ifThenElse =>
          simp [Value.skel_m166A, Value.childAt]

/-- The visible children of the skeleton are the skeletons of the visible children. -/
theorem Value.visibleChildAt_skel_m166A (v : Value) (e : PathElem) :
    v.skel_m166A.visibleChildAt e = (v.visibleChildAt e).map Value.skel_m166A := by
  cases v with
  | adt T n cons =>
      cases cons with
      | false | true =>
          cases e with
          | deref | loan | cycle | bot | var | field | ifThenElse =>
              simp [Value.skel_m166A, Value.visibleChildAt, Values.skel_eq_map_m166A]
  | resLoan rsv =>
      cases rsv with
      | false | true =>
          cases e with
          | deref | loan | cycle | bot | var | field | ifThenElse =>
              simp [Value.skel_m166A, Value.visibleChildAt]
  | tuple =>
      cases e with
      | deref | loan | cycle | bot | var | field | ifThenElse =>
          simp [Value.skel_m166A, Value.visibleChildAt, Values.skel_eq_map_m166A]
  | variants T n τs vs V =>
      cases e with
      | field i =>
          by_cases hn : n < V.length
          · simp [Value.skel_m166A, Value.visibleChildAt, Values.skel_eq_map_m166A, hn]
          · simp [Value.skel_m166A, Value.visibleChildAt, hn]
      | deref | loan | cycle | bot | var | ifThenElse =>
          simp [Value.skel_m166A, Value.visibleChildAt]
  | bot o | deadMutBorrow _ _ _ _ _ o | deadShrBorrow _ _ _ o =>
      cases o with
      | none | some =>
          cases e with
          | deref | loan | cycle | bot | var | field | ifThenElse =>
              simp [Value.skel_m166A, Value.visibleChildAt]
  | lit | var | mutLoan | mutBorrow | cyclicMutLoan | cyclicMutBorrow | pinnedMutBorrow
    | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | resBorrow | activatedResBorrow
    | cyclicResBorrow | activatedResLoan | cyclicResLoan | box | fnPtr | ifThenElse =>
      cases e with
      | deref | loan | cycle | bot | var | field | ifThenElse =>
          simp [Value.skel_m166A, Value.visibleChildAt]

/-- (C1′) of a direct child only reads its skeleton. -/
theorem Value.anchChildOk_skel_m166A {S : Lifetime → Prop} (c : Value) :
    c.skel_m166A.AnchChildOk_m148I S ↔ c.AnchChildOk_m148I S := by
  cases c with
  | adt T n cons => cases cons with | false | true => simp [Value.skel_m166A, Value.AnchChildOk_m148I]
  | bot o | deadMutBorrow _ _ _ _ _ o | deadShrBorrow _ _ _ o =>
      cases o with
      | none | some => simp [Value.skel_m166A, Value.AnchChildOk_m148I]
  | lit | var | tuple | mutLoan | mutBorrow | cyclicMutLoan | cyclicMutBorrow | pinnedMutBorrow
    | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | resBorrow | activatedResBorrow
    | cyclicResBorrow | resLoan | activatedResLoan | cyclicResLoan | box | fnPtr | ifThenElse
    | variants =>
      simp [Value.skel_m166A, Value.AnchChildOk_m148I]

/-! ### Transport between values with the same skeleton -/

/-- Reads transport between values with the same skeleton. -/
theorem Read.of_skel_m166A : ∀ {P : PathElems} {x y n : Value},
    y.skel_m166A = x.skel_m166A → Read y P n → ∃ n', Read x P n' ∧ n'.skel_m166A = n.skel_m166A
  | [], x, y, n, h, hr => by
      obtain rfl := Read.det hr (.base rfl rfl)
      exact ⟨x, .base rfl rfl, h.symm⟩
  | e :: P, x, y, n, h, hr => by
      obtain ⟨c', hc', hr'⟩ := Read.cons_iff.mp hr
      have hx : (x.childAt e).map Value.skel_m166A = some c'.skel_m166A := by
        rw [← Value.childAt_skel_m166A, ← h, Value.childAt_skel_m166A, hc']
        rfl
      obtain ⟨c, hc, hce⟩ := Option.map_eq_some_iff.mp hx
      obtain ⟨n', hn', hne⟩ := Read.of_skel_m166A hce.symm hr'
      exact ⟨n', Read.cons_iff.mpr ⟨c, hc, hn'⟩, hne⟩

/-- Visibility transports between values with the same skeleton. -/
theorem Value.VisibleAlong.of_skel_m166A : ∀ {P : PathElems} {x y : Value},
    y.skel_m166A = x.skel_m166A → y.VisibleAlong P → x.VisibleAlong P
  | [], x, _, _, _ => Value.visibleAlong_nil x
  | e :: P, x, y, h, hy => by
      obtain ⟨c', hc', hP⟩ := Value.visibleAlong_cons.mp hy
      have hx : (x.visibleChildAt e).map Value.skel_m166A = some c'.skel_m166A := by
        rw [← Value.visibleChildAt_skel_m166A, ← h, Value.visibleChildAt_skel_m166A, hc']
        rfl
      obtain ⟨c, hc, hce⟩ := Option.map_eq_some_iff.mp hx
      exact Value.visibleAlong_cons.mpr ⟨c, hc, Value.VisibleAlong.of_skel_m166A hce.symm hP⟩

/-- The edges a structural path takes (moved here from `EndLifetimes/ExitOSV.lean`). -/
theorem Value.StructAlong.edges_m146D : ∀ {v : Value} {P : PathElems}, v.StructAlong P →
    ∀ e ∈ P, e = .deref ∨ ∃ i, e = .field i
  | _, [], _ => fun _ he => absurd he (List.not_mem_nil)
  | v, e :: P, h => by
      intro e' he'
      rcases List.mem_cons.mp he' with rfl | hm
      · cases v with
        | tuple vs =>
            cases e' with
            | field i => exact .inr ⟨i, rfl⟩
            | var | deref | loan | cycle | bot | ifThenElse => exact (show False from h).elim
        | box c =>
            cases e' with
            | deref => exact .inl rfl
            | var | field _ | loan | cycle | bot | ifThenElse => exact (show False from h).elim
        | mutBorrow _ _ _ _ _ c =>
            cases e' with
            | deref => exact .inl rfl
            | var | field _ | loan | cycle | bot | ifThenElse => exact (show False from h).elim
        | adt _ _ b _ _ vs _ _ _ =>
            cases b with
            | false =>
                cases e' with
                | var | deref | loan | cycle | bot | field _ | ifThenElse =>
                    exact (show False from h).elim
            | true =>
                cases e' with
                | field i => exact .inr ⟨i, rfl⟩
                | var | deref | loan | cycle | bot | ifThenElse => exact (show False from h).elim
        | _ =>
            cases e' with
            | var | deref | loan | cycle | bot | field _ | ifThenElse =>
                exact (show False from h).elim
      · cases v with
        | tuple vs =>
            cases e with
            | field i =>
                obtain ⟨c, -, hc⟩ := h
                exact Value.StructAlong.edges_m146D hc e' hm
            | var | deref | loan | cycle | bot | ifThenElse => exact (show False from h).elim
        | box c =>
            cases e with
            | deref => exact Value.StructAlong.edges_m146D (v := c) h e' hm
            | var | field _ | loan | cycle | bot | ifThenElse => exact (show False from h).elim
        | mutBorrow _ _ _ _ _ c =>
            cases e with
            | deref => exact Value.StructAlong.edges_m146D (v := c) h e' hm
            | var | field _ | loan | cycle | bot | ifThenElse => exact (show False from h).elim
        | adt _ _ b _ _ vs _ _ _ =>
            cases b with
            | false =>
                cases e with
                | var | deref | loan | cycle | bot | field _ | ifThenElse =>
                    exact (show False from h).elim
            | true =>
                cases e with
                | field i =>
                    obtain ⟨c, -, hc⟩ := h
                    exact Value.StructAlong.edges_m146D hc e' hm
                | var | deref | loan | cycle | bot | ifThenElse => exact (show False from h).elim
        | _ =>
            cases e with
            | var | deref | loan | cycle | bot | field _ | ifThenElse =>
                exact (show False from h).elim

theorem Value.isVariantsNode_skel_m637 (v : Value) :
    v.skel_m166A.IsVariantsNode ↔ v.IsVariantsNode := by
  cases v with
  | bot o | deadMutBorrow _ _ _ _ _ o | deadShrBorrow _ _ _ o =>
      cases o with
      | none | some => simp [Value.skel_m166A, Value.IsVariantsNode]
  | lit | var | tuple | mutLoan | mutBorrow | cyclicMutLoan | cyclicMutBorrow | pinnedMutBorrow
    | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | resBorrow | activatedResBorrow
    | cyclicResBorrow | resLoan | activatedResLoan | cyclicResLoan | box | adt | variants | fnPtr
    | ifThenElse =>
      simp [Value.skel_m166A, Value.IsVariantsNode]

/-- Structural paths transport between values with the same skeleton. -/
theorem Value.StructAlong.of_skel_m166A {P : PathElems} {x y : Value}
    (h : y.skel_m166A = x.skel_m166A) (hy : y.StructAlong P) : x.StructAlong P :=
  Value.StructAlong.of_sim_m637 (fun y x => y.skel_m166A = x.skel_m166A)
    (fun y x e c h hc => by
      have hx : (x.visibleChildAt e).map Value.skel_m166A = some c.skel_m166A := by
        rw [← Value.visibleChildAt_skel_m166A, ← h, Value.visibleChildAt_skel_m166A, hc]
        rfl
      obtain ⟨d, hd, hde⟩ := Option.map_eq_some_iff.mp hx
      exact ⟨d, hd, hde.symm⟩)
    (fun y x h hx => (Value.isVariantsNode_skel_m637 y).mp
      (h ▸ (Value.isVariantsNode_skel_m637 x).mpr hx))
    h hy

/-! ### Inversions -/

theorem Value.eq_arl_of_skel_m166A {u : Value} {a β : Option Lifetime} {τ_p τ_c τ_f : BC.Ty}
    {c : Value} (h : u.skel_m166A = (Value.activatedResLoan a τ_p τ_c β τ_f c).skel_m166A) :
    ∃ τ_p₀ τ_c₀ τ_f₀ c₀, u = .activatedResLoan a τ_p₀ τ_c₀ β τ_f₀ c₀ ∧
      c₀.skel_m166A = c.skel_m166A := by
  cases u with
  | activatedResLoan a₀ τ_p₀ τ_c₀ β₀ τ_f₀ c₀ =>
      simp only [Value.skel_m166A, Value.activatedResLoan.injEq] at h
      obtain ⟨rfl, -, -, rfl, -, hc⟩ := h
      exact ⟨τ_p₀, τ_c₀, τ_f₀, c₀, rfl, hc⟩
  | bot o =>
      cases o with
      | none | some => simp [Value.skel_m166A] at h
  | deadMutBorrow _ _ _ _ _ o =>
      cases o with
      | none | some => simp [Value.skel_m166A] at h
  | deadShrBorrow _ _ _ o =>
      cases o with
      | none | some => simp [Value.skel_m166A] at h
  | _ => simp [Value.skel_m166A] at h

theorem Value.eq_fml_of_skel_m166A {u : Value} {γ : Option Lifetime} {v : Value}
    (h : u.skel_m166A = (Value.fakeMutLoan γ v).skel_m166A) :
    ∃ v₀, u = .fakeMutLoan γ v₀ ∧ v₀.skel_m166A = v.skel_m166A := by
  cases u with
  | fakeMutLoan γ₀ v₀ =>
      simp only [Value.skel_m166A, Value.fakeMutLoan.injEq] at h
      obtain ⟨rfl, hv⟩ := h
      exact ⟨v₀, rfl, hv⟩
  | bot o =>
      cases o with
      | none | some => simp [Value.skel_m166A] at h
  | deadMutBorrow _ _ _ _ _ o =>
      cases o with
      | none | some => simp [Value.skel_m166A] at h
  | deadShrBorrow _ _ _ o =>
      cases o with
      | none | some => simp [Value.skel_m166A] at h
  | _ => simp [Value.skel_m166A] at h

theorem Value.eq_mb_of_skel_m166A {u : Value} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
    {τ_p_0 τ_p : BC.Ty} {w : Value}
    (h : u.skel_m166A = (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p w).skel_m166A) :
    ∃ α' τ_p_0' τ_p' w', u = .mutBorrow ℓ α₀ α' τ_p_0' τ_p' w' := by
  cases u with
  | mutBorrow ℓ' α₀' α' τ_p_0' τ_p' w' =>
      simp only [Value.skel_m166A, Value.mutBorrow.injEq] at h
      obtain ⟨rfl, rfl, -⟩ := h
      exact ⟨α', τ_p_0', τ_p', w', rfl⟩
  | bot o =>
      cases o with
      | none | some => simp [Value.skel_m166A] at h
  | deadMutBorrow _ _ _ _ _ o =>
      cases o with
      | none | some => simp [Value.skel_m166A] at h
  | deadShrBorrow _ _ _ o =>
      cases o with
      | none | some => simp [Value.skel_m166A] at h
  | _ => simp [Value.skel_m166A] at h

/-! ### The per-root form only reads the skeleton -/

/-- **Two values with the same skeleton satisfy the per-root form of `outer_anchor`
    together.** -/
theorem Value.AnchStored_m151D.of_skel_m166A {G : Finset Lifetime} {x y : Value}
    (h : x.AnchStored_m151D G) (he : y.skel_m166A = x.skel_m166A) : y.AnchStored_m151D G := by
  have hrd : ∀ {Q : PathElems} {a : Option Lifetime} {τ_p₁ τ_c₁ : BC.Ty} {β : Option Lifetime}
      {τ_f : BC.Ty} {c : Value}, y.VisibleAlong Q →
      Read y Q (.activatedResLoan a τ_p₁ τ_c₁ β τ_f c) →
      x.VisibleAlong Q ∧ ∃ τ_p₀ τ_c₀ τ_f₀ c₀,
        Read x Q (.activatedResLoan a τ_p₀ τ_c₀ β τ_f₀ c₀) ∧ c₀.skel_m166A = c.skel_m166A := by
    intro Q a τ_p₁ τ_c₁ β τ_f c hvis hr
    refine ⟨Value.VisibleAlong.of_skel_m166A he hvis, ?_⟩
    obtain ⟨u, hu, hue⟩ := Read.of_skel_m166A he hr
    obtain ⟨τ_p₀, τ_c₀, τ_f₀, c₀, rfl, hc⟩ := Value.eq_arl_of_skel_m166A hue
    exact ⟨τ_p₀, τ_c₀, τ_f₀, c₀, hu, hc⟩
  refine ⟨fun Q a τ_p₁ τ_c₁ β τ_f c hvis hr => ?_,
    fun Q a τ_p₁ τ_c₁ β τ_f γ v R ℓ α₀ α τ_p_0 τ_p w hvis hr hR hm => ?_⟩
  · obtain ⟨hvis', τ_p₀, τ_c₀, τ_f₀, c₀, hr', hc⟩ := hrd hvis hr
    have h₀ := h.child Q a τ_p₀ τ_c₀ β τ_f₀ c₀ hvis' hr'
    rw [← Value.anchChildOk_skel_m166A, hc, Value.anchChildOk_skel_m166A] at h₀
    exact h₀
  · obtain ⟨hvis', τ_p₀, τ_c₀, τ_f₀, c₀, hr', hc⟩ := hrd hvis hr
    obtain ⟨v₀, rfl, hv⟩ := Value.eq_fml_of_skel_m166A hc
    obtain ⟨n, hn, hne⟩ := Read.of_skel_m166A hv.symm hm
    obtain ⟨α', τ_p_0', τ_p', w', rfl⟩ := Value.eq_mb_of_skel_m166A hne
    exact h.mb Q a τ_p₀ τ_c₀ β τ_f₀ γ v₀ R ℓ α₀ α' τ_p_0' τ_p' w' hvis' hr'
      (Value.StructAlong.of_skel_m166A hv.symm hR) hn

/-! ### Producers -/

/-- **A write of a node with the skeleton of the overwritten one keeps the skeleton.** -/
theorem Write.skel_eq_m166A {root out old nt : Value} {W : PathElems}
    (hw : Write root W nt out) (hr : Read root W old)
    (h : nt.skel_m166A = old.skel_m166A) : out.skel_m166A = root.skel_m166A := by
  induction hw generalizing old with
  | base hP hout =>
      subst_vars
      have hsource := hr.det (.base rfl rfl)
      subst old
      exact h
  | var hv hP hout hinner ih
  | cyclicMutBorrow hv hP hout hinner ih
  | pinnedMutBorrow hv hP hout hinner ih
  | virtualMutLoan hv hP hout hinner ih
  | activatedResLoan hv hP hout hinner ih
  | activatedResBorrow hv hP hout hinner ih
  | cyclicResLoan hv hP hout hinner ih
  | bot hv hP hout hinner ih
  | deadMutBorrow hv hP hout hinner ih
  | deadShrBorrow hv hP hout hinner ih
  | derefBox hv hP hout hinner ih
  | ifThenElse hv hP hout hinner ih
  | shrLoan hv hP hout hinner ih
  | fakeMutLoan hv hP hout hinner ih
  | derefMutBorrow hv hP hout hinner ih
  | resLoan hv hP hout hinner ih =>
      subst_vars
      simp only [Value.skel_m166A, ih (hr.after_child rfl) h]
  | fieldTuple hv hget hP hout hinner ih =>
      subst_vars
      have hb := ih (hr.after_child (by simpa [Value.childAt] using hget)) h
      simp only [Value.skel_m166A, Values.skel_set_m166A _ _ _ _ hget hb]
  | fieldAdt hv hget hP hout hinner ih =>
      subst_vars
      have hb := ih (hr.after_child (by simpa [Value.childAt] using hget)) h
      simp only [Value.skel_m166A, Values.skel_set_m166A _ _ _ _ hget hb]
  | fieldVariants hv hget hP hout hinner ih =>
      subst_vars
      have hb := ih (hr.after_child (by simpa [Value.childAt] using hget)) h
      simp only [Value.skel_m166A, Values.skel_set_m166A _ _ _ _ hget hb]

/-- **The same-shape mutable borrow class keeps the peeled per-root form** (activated NORM:
    a mutable borrow rewritten with another current lifetime and other stored types; m155I's
    `anchStep_mbView`, kernel-checked by m161I on m149A's `write_same`). -/
theorem Value.AnchStep_m155I.mbView_m166A {root out : Value} {W : PathElems} {ℓ : LoanId}
    {α₀ : Lifetime} {α α' : Option Lifetime} {τ_p_0 τ_p τ_p_0' τ_p' : BC.Ty} {w : Value}
    (hr : Read root W (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    (hw : Write root W (.mutBorrow ℓ α₀ α' τ_p_0' τ_p' w) out) : root.AnchStep_m155I out := by
  rintro G - h
  obtain ⟨W', hw', hr', -⟩ := hw.peelW_m158I
  unfold Value.AnchStoredP_m155I at h ⊢
  exact h.of_skel_m166A (Write.skel_eq_m166A hw' (hr' _ hr)
    (by simp only [Value.peelW_m155I, Value.skel_m166A]))

mutual
/-- **The switch expansion is the identity on the skeleton of the peeled root**: the
    conditionals on `s` it removes are removed by the peel, and it changes stored types only. -/
theorem Value.skel_peelW_expandFn_m166A (s : SymbolicId) (b : Bool) :
    ∀ v : Value, ((v.expandFn s b).peelW_m155I).skel_m166A = v.peelW_m155I.skel_m166A
  | .lit .. | .mutLoan .. | .deadMutBorrow _ _ _ _ _ none | .cyclicMutLoan .. | .shrBorrow ..
  | .deadShrBorrow _ _ _ none | .resBorrow .. | .cyclicResBorrow .. | .bot none _ | .fnPtr .. => by
      simp only [Value.expandFn, Value.peelW_m155I, Value.skel_m166A]
  | .var _ c | .mutBorrow _ _ _ _ _ c | .deadMutBorrow _ _ _ _ _ (some c)
  | .cyclicMutBorrow _ _ _ _ _ _ _ c | .pinnedMutBorrow _ _ _ _ _ _ c | .virtualMutLoan _ _ c _ _
  | .fakeMutLoan _ c | .shrLoan _ _ _ c | .deadShrBorrow _ _ _ (some c)
  | .activatedResBorrow _ _ _ _ c | .resLoan _ _ _ _ _ c _ _ _ _ _
  | .activatedResLoan _ _ _ _ _ c | .cyclicResLoan _ _ _ _ _ _ _ c | .box c
  | .bot (some c) _ => by
      simp only [Value.expandFn, Value.peelW_m155I, Value.skel_m166A,
        Value.skel_peelW_expandFn_m166A s b c]
  | .tuple vs => by
      simp only [Value.expandFn, Value.peelW_m155I, Value.skel_m166A,
        Values.skel_peelW_expandFn_m166A s b vs]
  | .adt T n cons αs τs vs ηs ζ φ => by
      cases cons with
      | true =>
          simp only [Value.expandFn, Value.peelW_m155I, Value.skel_m166A, if_true,
            Values.skel_peelW_expandFn_m166A s b vs]
      | false =>
          simp only [Value.expandFn, Value.peelW_m155I, Value.skel_m166A, Bool.false_eq_true,
            if_false, Values.skel_peelW_expandFn_m166A s b vs, Value.adt.injEq, and_true]
          cases αs with
          | none | some => simp
  | .variants T n τs vs V => by
      simp only [Value.expandFn, Value.peelW_m155I, Value.skel_m166A,
        Values.skel_peelW_expandFn_m166A s b vs, List.map_map]
      rfl
  | .ifThenElse s' b' c τ₀ τ => by
      by_cases hs : s = s'
      · simp only [Value.expandFn, if_pos hs, Value.peelW_m155I]
        exact Value.skel_peelW_expandFn_m166A s b c
      · simp only [Value.expandFn, if_neg hs, Value.peelW_m155I]
        exact Value.skel_peelW_expandFn_m166A s b c

theorem Values.skel_peelW_expandFn_m166A (s : SymbolicId) (b : Bool) :
    ∀ vs : List Value, Values.skel_m166A (Values.peelW_m155I (vs.map (Value.expandFn s b))) =
      Values.skel_m166A (Values.peelW_m155I vs)
  | [] => rfl
  | v :: vs => by
      simp only [List.map_cons, Values.peelW_m155I, Values.skel_m166A,
        Value.skel_peelW_expandFn_m166A s b v, Values.skel_peelW_expandFn_m166A s b vs]
end

/-- **The switch expansion keeps the peeled per-root form** (m155I's `anchStep_expand`), for
    any symbol and branch, with no premise. -/
theorem Value.AnchStep_m155I.expandFn_m166A (s : SymbolicId) (b : Bool) (v : Value) :
    v.AnchStep_m155I (v.expandFn s b) := by
  rintro G - h
  unfold Value.AnchStoredP_m155I at h ⊢
  exact h.of_skel_m166A (Value.skel_peelW_expandFn_m166A s b v)

end BorrowCheck.LLBCA

end
