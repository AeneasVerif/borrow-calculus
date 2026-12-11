module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.EnvLemmas
public import BorrowCheck.LLBCA.Proofs.Sim.Paths.WriteReadCases
public import BorrowCheck.LLBCA.Proofs.Sim.Paths.Place

@[expose] public section

namespace BorrowCheck.LLBCA

/-! ### Paths visible up to folded values -/

/-- The children a path visible up to folded values enters: the visible children, and the fields
    of folded ADT values. -/
def Value.upToFoldedChildAt : Value → PathElem → Option Value
  | .tuple vs, .field i => vs[i]?
  | .mutBorrow _ _ _ _ _ v, .deref => some v
  | .fakeMutLoan _ v, .loan => some v
  | .shrLoan _ _ _ v, .loan => some v
  | .resLoan true _ _ _ _ v _ _ _ _ _, .loan => some v
  | .box v, .deref => some v
  | .adt _ _ _ _ _ vs _ _ _, .field i => vs[i]?
  | .variants _ _ _ vs _, .field i => vs[i]?
  | .ifThenElse _ _ v _ _, .ifThenElse => some v
  | _, _ => none

theorem Value.visibleAlongUpToFolded_nil (v : Value) : v.VisibleAlongUpToFolded [] := by
  simp [Value.VisibleAlongUpToFolded]

theorem Value.visibleAlongUpToFolded_cons {v : Value} {e : PathElem} {P : PathElems} :
    v.VisibleAlongUpToFolded (e :: P) ↔ ∃ c, v.upToFoldedChildAt e = some c ∧ c.VisibleAlongUpToFolded P := by
  cases v with
  | tuple vs =>
      cases e with
      | field i => simp [Value.VisibleAlongUpToFolded, Value.upToFoldedChildAt]
      | deref | loan | bot | var | cycle | ifThenElse =>
          simp [Value.VisibleAlongUpToFolded, Value.upToFoldedChildAt]
  | mutBorrow =>
      cases e with
      | deref => simp [Value.VisibleAlongUpToFolded, Value.upToFoldedChildAt]
      | loan | bot | var | cycle | field | ifThenElse =>
          simp [Value.VisibleAlongUpToFolded, Value.upToFoldedChildAt]
  | fakeMutLoan =>
      cases e with
      | loan => simp [Value.VisibleAlongUpToFolded, Value.upToFoldedChildAt]
      | deref | bot | var | cycle | field | ifThenElse =>
          simp [Value.VisibleAlongUpToFolded, Value.upToFoldedChildAt]
  | shrLoan =>
      cases e with
      | loan => simp [Value.VisibleAlongUpToFolded, Value.upToFoldedChildAt]
      | deref | bot | var | cycle | field | ifThenElse =>
          simp [Value.VisibleAlongUpToFolded, Value.upToFoldedChildAt]
  | resLoan res =>
      cases res with
      | true =>
          cases e with
          | loan => simp [Value.VisibleAlongUpToFolded, Value.upToFoldedChildAt]
          | deref | bot | var | cycle | field | ifThenElse =>
              simp [Value.VisibleAlongUpToFolded, Value.upToFoldedChildAt]
      | false => simp [Value.VisibleAlongUpToFolded, Value.upToFoldedChildAt]
  | box =>
      cases e with
      | deref => simp [Value.VisibleAlongUpToFolded, Value.upToFoldedChildAt]
      | loan | bot | var | cycle | field | ifThenElse =>
          simp [Value.VisibleAlongUpToFolded, Value.upToFoldedChildAt]
  | adt =>
      cases e with
      | field i => simp [Value.VisibleAlongUpToFolded, Value.upToFoldedChildAt]
      | deref | loan | bot | var | cycle | ifThenElse =>
          simp [Value.VisibleAlongUpToFolded, Value.upToFoldedChildAt]
  | variants =>
      cases e with
      | field i => simp [Value.VisibleAlongUpToFolded, Value.upToFoldedChildAt]
      | deref | loan | bot | var | cycle | ifThenElse =>
          simp [Value.VisibleAlongUpToFolded, Value.upToFoldedChildAt]
  | ifThenElse =>
      cases e with
      | ifThenElse => simp [Value.VisibleAlongUpToFolded, Value.upToFoldedChildAt]
      | deref | loan | bot | var | cycle | field =>
          simp [Value.VisibleAlongUpToFolded, Value.upToFoldedChildAt]
  | lit | var | mutLoan | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow | pinnedMutBorrow
    | virtualMutLoan | shrBorrow | deadShrBorrow | resBorrow | activatedResBorrow
    | cyclicResBorrow | activatedResLoan | cyclicResLoan | bot | fnPtr =>
      simp [Value.VisibleAlongUpToFolded, Value.upToFoldedChildAt]

theorem Value.childAt_of_upToFoldedChildAt {v c : Value} {e : PathElem}
    (h : v.upToFoldedChildAt e = some c) : v.childAt e = some c := by
  cases v with
  | tuple vs =>
      cases e with
      | field i => simpa [Value.upToFoldedChildAt, Value.childAt] using h
      | _ => simp [Value.upToFoldedChildAt] at h
  | mutBorrow =>
      cases e with
      | deref => simpa [Value.upToFoldedChildAt, Value.childAt] using h
      | _ => simp [Value.upToFoldedChildAt] at h
  | fakeMutLoan =>
      cases e with
      | loan => simpa [Value.upToFoldedChildAt, Value.childAt] using h
      | _ => simp [Value.upToFoldedChildAt] at h
  | shrLoan =>
      cases e with
      | loan => simpa [Value.upToFoldedChildAt, Value.childAt] using h
      | _ => simp [Value.upToFoldedChildAt] at h
  | resLoan res =>
      cases res with
      | true =>
          cases e with
          | loan => simpa [Value.upToFoldedChildAt, Value.childAt] using h
          | _ => simp [Value.upToFoldedChildAt] at h
      | false => simp [Value.upToFoldedChildAt] at h
  | box =>
      cases e with
      | deref => simpa [Value.upToFoldedChildAt, Value.childAt] using h
      | _ => simp [Value.upToFoldedChildAt] at h
  | adt =>
      cases e with
      | field i => simpa [Value.upToFoldedChildAt, Value.childAt] using h
      | _ => simp [Value.upToFoldedChildAt] at h
  | variants =>
      cases e with
      | field i => simpa [Value.upToFoldedChildAt, Value.childAt] using h
      | _ => simp [Value.upToFoldedChildAt] at h
  | ifThenElse =>
      cases e with
      | ifThenElse => simpa [Value.upToFoldedChildAt, Value.childAt] using h
      | _ => simp [Value.upToFoldedChildAt] at h
  | _ => simp [Value.upToFoldedChildAt] at h

/-- Visibility along `P ++ Q` splits at the value read at `P`. -/
theorem Read.visibleAlongUpToFolded_append {v r : Value} {P : PathElems} (h : Read v P r)
    (Q : PathElems) : v.VisibleAlongUpToFolded (P ++ Q) ↔ v.VisibleAlongUpToFolded P ∧ r.VisibleAlongUpToFolded Q := by
  induction P generalizing v with
  | nil =>
      have he := Read.det h (.base rfl rfl)
      subst he
      simp [Value.visibleAlongUpToFolded_nil]
  | cons e P ih =>
      obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp h
      have hvc : ∀ c', v.upToFoldedChildAt e = some c' → c' = c := fun c' h' =>
        Option.some.inj ((Value.childAt_of_upToFoldedChildAt h').symm.trans hc)
      simp only [List.cons_append, Value.visibleAlongUpToFolded_cons]
      constructor
      · rintro ⟨c', hc', hv⟩
        obtain rfl := hvc c' hc'
        exact ⟨⟨c', hc', ((ih hcr).mp hv).1⟩, ((ih hcr).mp hv).2⟩
      · rintro ⟨⟨c', hc', hv⟩, hr⟩
        obtain rfl := hvc c' hc'
        exact ⟨c', hc', (ih hcr).mpr ⟨hv, hr⟩⟩

/-- A write at `P` keeps the visibility of every path that does not strictly extend `P`: the
    values above the written position keep their constructors. -/
theorem Write.visibleAlongUpToFolded_iff {v nv out : Value} {P : PathElems} (h : Write v P nv out)
    (Q : PathElems) (hQ : ∀ e S, Q ≠ P ++ e :: S) :
    out.VisibleAlongUpToFolded Q ↔ v.VisibleAlongUpToFolded Q := by
  induction h generalizing Q with
  | base hP hout =>
      subst hP
      cases Q with
      | nil => simp [Value.visibleAlongUpToFolded_nil]
      | cons e S => exact absurd rfl (hQ e S)
  | var hv hP hout hw ih =>
      subst hv hP hout
      cases Q with
      | nil => simp [Value.visibleAlongUpToFolded_nil]
      | cons e Q => simp [Value.VisibleAlongUpToFolded]
  | derefBox hv hP hout hw ih =>
      subst hv hP hout
      cases Q with
      | nil => simp [Value.visibleAlongUpToFolded_nil]
      | cons e Q =>
          cases e with
          | deref =>
              simp only [Value.visibleAlongUpToFolded_cons, Value.upToFoldedChildAt, Option.some.injEq,
                exists_eq_left']
              exact ih Q (fun e S hQ' => hQ e S (by simp [hQ']))
          | loan | bot | var | cycle | field | ifThenElse => simp [Value.VisibleAlongUpToFolded]
  | derefMutBorrow hv hP hout hw ih =>
      subst hv hP hout
      cases Q with
      | nil => simp [Value.visibleAlongUpToFolded_nil]
      | cons e Q =>
          cases e with
          | deref =>
              simp only [Value.visibleAlongUpToFolded_cons, Value.upToFoldedChildAt, Option.some.injEq,
                exists_eq_left']
              exact ih Q (fun e S hQ' => hQ e S (by simp [hQ']))
          | loan | bot | var | cycle | field | ifThenElse => simp [Value.VisibleAlongUpToFolded]
  | cyclicMutBorrow hv hP hout hw ih =>
      subst hv hP hout
      cases Q with
      | nil => simp [Value.visibleAlongUpToFolded_nil]
      | cons e Q => simp [Value.VisibleAlongUpToFolded]
  | pinnedMutBorrow hv hP hout hw ih =>
      subst hv hP hout
      cases Q with
      | nil => simp [Value.visibleAlongUpToFolded_nil]
      | cons e Q => simp [Value.VisibleAlongUpToFolded]
  | virtualMutLoan hv hP hout hw ih =>
      subst hv hP hout
      cases Q with
      | nil => simp [Value.visibleAlongUpToFolded_nil]
      | cons e Q => simp [Value.VisibleAlongUpToFolded]
  | fakeMutLoan hv hP hout hw ih =>
      subst hv hP hout
      cases Q with
      | nil => simp [Value.visibleAlongUpToFolded_nil]
      | cons e Q =>
          cases e with
          | loan =>
              simp only [Value.visibleAlongUpToFolded_cons, Value.upToFoldedChildAt, Option.some.injEq,
                exists_eq_left']
              exact ih Q (fun e S hQ' => hQ e S (by simp [hQ']))
          | deref | bot | var | cycle | field | ifThenElse => simp [Value.VisibleAlongUpToFolded]
  | bot hv hP hout hw ih =>
      subst hv hP hout
      cases Q with
      | nil => simp [Value.visibleAlongUpToFolded_nil]
      | cons e Q => simp [Value.VisibleAlongUpToFolded]
  | deadMutBorrow hv hP hout hw ih | deadShrBorrow hv hP hout hw ih =>
      subst hv hP hout
      cases Q with
      | nil => simp [Value.visibleAlongUpToFolded_nil]
      | cons e Q => simp [Value.VisibleAlongUpToFolded]
  | shrLoan hv hP hout hw ih =>
      subst hv hP hout
      cases Q with
      | nil => simp [Value.visibleAlongUpToFolded_nil]
      | cons e Q =>
          cases e with
          | loan =>
              simp only [Value.visibleAlongUpToFolded_cons, Value.upToFoldedChildAt, Option.some.injEq,
                exists_eq_left']
              exact ih Q (fun e S hQ' => hQ e S (by simp [hQ']))
          | deref | bot | var | cycle | field | ifThenElse => simp [Value.VisibleAlongUpToFolded]
  | activatedResBorrow hv hP hout hw ih =>
      subst hv hP hout
      cases Q with
      | nil => simp [Value.visibleAlongUpToFolded_nil]
      | cons e Q => simp [Value.VisibleAlongUpToFolded]
  | @resLoan v₀ nv₀ out₀ v_c v'_c res vis ℓ α₀ β₀ α β τ_p τ_f τs P₀ Pi hv hP hout hw ih =>
      subst hv hP hout
      cases Q with
      | nil => simp [Value.visibleAlongUpToFolded_nil]
      | cons e Q =>
          cases res with
          | true =>
              cases e with
              | loan =>
                  simp only [Value.visibleAlongUpToFolded_cons, Value.upToFoldedChildAt, Option.some.injEq,
                    exists_eq_left']
                  exact ih Q (fun e S hQ' => hQ e S (by simp [hQ']))
              | deref | bot | var | cycle | field | ifThenElse =>
                  simp [Value.VisibleAlongUpToFolded]
          | false => simp [Value.VisibleAlongUpToFolded]
  | activatedResLoan hv hP hout hw ih =>
      subst hv hP hout
      cases Q with
      | nil => simp [Value.visibleAlongUpToFolded_nil]
      | cons e Q => simp [Value.VisibleAlongUpToFolded]
  | cyclicResLoan hv hP hout hw ih =>
      subst hv hP hout
      cases Q with
      | nil => simp [Value.visibleAlongUpToFolded_nil]
      | cons e Q => simp [Value.VisibleAlongUpToFolded]
  | @fieldTuple v₀ nv₀ out₀ v_i v_i' vs i P₀ Pi hv hg hP hout hw ih =>
      subst hv hP hout
      have hlt : i < vs.length := (List.getElem?_eq_some_iff.mp hg).1
      cases Q with
      | nil => simp [Value.visibleAlongUpToFolded_nil]
      | cons e Q =>
          cases e with
          | field j =>
              by_cases hj : i = j
              · subst hj
                simp only [Value.visibleAlongUpToFolded_cons, Value.upToFoldedChildAt,
                  List.getElem?_set_self hlt, hg, Option.some.injEq, exists_eq_left']
                exact ih Q (fun e S hQ' => hQ e S (by simp [hQ']))
              · simp [Value.visibleAlongUpToFolded_cons, Value.upToFoldedChildAt, List.getElem?_set_ne hj]
          | deref | loan | bot | var | cycle | ifThenElse => simp [Value.VisibleAlongUpToFolded]
  | @fieldAdt v₀ nv₀ out₀ υ_f υ' T n cons αs τs υs ηs ζ φ f P₀ Pi hv hg hP hout hw ih =>
      subst hv hP hout
      have hlt : f < υs.length := (List.getElem?_eq_some_iff.mp hg).1
      cases Q with
      | nil => simp [Value.visibleAlongUpToFolded_nil]
      | cons e Q =>
          cases e with
          | field j =>
              by_cases hj : f = j
              · subst hj
                simp only [Value.visibleAlongUpToFolded_cons, Value.upToFoldedChildAt,
                  List.getElem?_set_self hlt, hg, Option.some.injEq, exists_eq_left']
                exact ih Q (fun e S hQ' => hQ e S (by simp [hQ']))
              · simp [Value.visibleAlongUpToFolded_cons, Value.upToFoldedChildAt,
                  List.getElem?_set_ne hj]
          | deref | loan | bot | var | cycle | ifThenElse => simp [Value.VisibleAlongUpToFolded]
  | @fieldVariants v₀ nv₀ out₀ υ_f υ' T n τs υs V f P₀ Pi hv hg hP hout hw ih =>
      subst hv hP hout
      have hlt : f < υs.length := (List.getElem?_eq_some_iff.mp hg).1
      cases Q with
      | nil => simp [Value.visibleAlongUpToFolded_nil]
      | cons e Q =>
          cases e with
          | field j =>
              by_cases hj : f = j
              · subst hj
                simp only [Value.visibleAlongUpToFolded_cons, Value.upToFoldedChildAt,
                  List.getElem?_set_self hlt, hg, Option.some.injEq, exists_eq_left']
                exact ih Q (fun e S hQ' => hQ e S (by simp [hQ']))
              · simp [Value.visibleAlongUpToFolded_cons, Value.upToFoldedChildAt,
                  List.getElem?_set_ne hj]
          | deref | loan | bot | var | cycle | ifThenElse => simp [Value.VisibleAlongUpToFolded]
  | ifThenElse hv hP hout hw ih =>
      subst hv hP hout
      cases Q with
      | nil => simp [Value.visibleAlongUpToFolded_nil]
      | cons e Q =>
          cases e with
          | ifThenElse =>
              simp only [Value.visibleAlongUpToFolded_cons, Value.upToFoldedChildAt, Option.some.injEq,
                exists_eq_left']
              exact ih Q (fun e S hQ' => hQ e S (by simp [hQ']))
          | deref | loan | bot | var | cycle | field => simp [Value.VisibleAlongUpToFolded]

theorem Env.visiblePathUpToFolded_consAnon_succ {w : Value} {Ω : Env} {k : Nat} {P : PathElems} :
    (Env.consAnon w Ω).VisiblePathUpToFolded ⟨k + 1, P⟩ ↔ Ω.VisiblePathUpToFolded ⟨k, P⟩ := by
  simp [Env.VisiblePathUpToFolded, Env.bindings_consAnon]

theorem Env.not_visiblePathUpToFolded_consAnon_zero {w : Value} {Ω : Env} {P : PathElems} :
    ¬ (Env.consAnon w Ω).VisiblePathUpToFolded ⟨0, P⟩ := by
  simp [Env.VisiblePathUpToFolded, Env.bindings_consAnon]

theorem Env.not_insideFoldedNotHiding_consAnon_zero {w : Value} {Ω : Env} {P : PathElems}
    {α₀ : Lifetime} : ¬ (Env.consAnon w Ω).InsideFoldedNotHiding ⟨0, P⟩ α₀ := by
  rintro ⟨⟨ρp, Q⟩, _, _, _, _, _, _, _, _, _, _, _, hpos, _, hvf, _⟩
  simp only at hpos
  subst hpos
  exact Env.not_visiblePathUpToFolded_consAnon_zero hvf

/-- A write keeps the visibility of every path that does not strictly extend the written
    one. -/
theorem EnvWrite.visiblePathUpToFolded_iff {Ω Ω' : Env} {π : Path} {nv : Value}
    (hw : EnvWrite Ω π nv Ω') (q : Path) (hq : ∀ (e : PathElem) (S : PathElems), q ≠ π ++ (e :: S)) :
    Ω'.VisiblePathUpToFolded q ↔ Ω.VisiblePathUpToFolded q := by
  cases hw with
  | @base v v' hl hwrite hΩ =>
      subst hΩ
      obtain ⟨p, hp, hpv⟩ := Option.map_eq_some_iff.mp hl
      obtain ⟨b, r⟩ := p
      change r = v at hpv
      subst hpv
      have hget : Ω.bindings[π.pos]? = some (b, r) := hp
      unfold Env.VisiblePathUpToFolded
      rw [Env.bindings_update Ω π.pos v' hget]
      by_cases hpos : π.pos = q.pos
      · rw [← hpos, List.getElem?_set_self (List.getElem?_eq_some_iff.mp hget).1, hget]
        have hQ : ∀ e S, q.projs ≠ π.projs ++ e :: S := by
          intro e S he
          apply hq e S
          obtain ⟨qp, qP⟩ := q
          obtain ⟨πp, πP⟩ := π
          simp only at hpos he
          subst hpos he
          rfl
        constructor
        · rintro ⟨x, u, hu, hvis⟩
          simp only [Option.some.injEq, Prod.mk.injEq] at hu
          obtain ⟨rfl, rfl⟩ := hu
          exact ⟨x, r, rfl, (hwrite.visibleAlongUpToFolded_iff q.projs hQ).mp hvis⟩
        · rintro ⟨x, u, hu, hvis⟩
          simp only [Option.some.injEq, Prod.mk.injEq] at hu
          obtain ⟨rfl, rfl⟩ := hu
          exact ⟨x, v', rfl, (hwrite.visibleAlongUpToFolded_iff q.projs hQ).mpr hvis⟩
      · rw [List.getElem?_set_ne hpos]

/-- The paths below the written one are visible exactly when the written path is, and the
    written value is visible along the rest. -/
theorem EnvWrite.visiblePathUpToFolded_append {Ω Ω' : Env} {π : Path} {nv : Value}
    (hw : EnvWrite Ω π nv Ω') (S : PathElems) :
    Ω'.VisiblePathUpToFolded (π ++ S) ↔ Ω.VisiblePathUpToFolded π ∧ nv.VisibleAlongUpToFolded S := by
  have hπ := hw.visiblePathUpToFolded_iff π (fun e S he => by
    have h : π.projs = π.projs ++ e :: S := congrArg Path.projs he
    simp at h)
  cases hw with
  | @base v v' hl hwrite hΩ =>
      subst hΩ
      have hread := hwrite.readback
      obtain ⟨p, hp, hpv⟩ := Option.map_eq_some_iff.mp hl
      obtain ⟨b, r⟩ := p
      change r = v at hpv
      subst hpv
      have hget : Ω.bindings[π.pos]? = some (b, r) := hp
      have hget' : (Ω.update π.pos v').bindings[π.pos]? = some (b, v') := by
        rw [Env.bindings_update Ω π.pos v' hget,
          List.getElem?_set_self (List.getElem?_eq_some_iff.mp hget).1]
      rw [← hπ]
      unfold Env.VisiblePathUpToFolded
      change (∃ x u, (Ω.update π.pos v').bindings[π.pos]? = some (BC.Binder.named x, u) ∧
          u.VisibleAlongUpToFolded (π.projs ++ S)) ↔
        (∃ x u, (Ω.update π.pos v').bindings[π.pos]? = some (BC.Binder.named x, u) ∧
          u.VisibleAlongUpToFolded π.projs) ∧ nv.VisibleAlongUpToFolded S
      rw [hget']
      constructor
      · rintro ⟨x, u, hu, hvis⟩
        simp only [Option.some.injEq, Prod.mk.injEq] at hu
        obtain ⟨rfl, rfl⟩ := hu
        exact ⟨⟨x, v', rfl, ((hread.visibleAlongUpToFolded_append S).mp hvis).1⟩,
          ((hread.visibleAlongUpToFolded_append S).mp hvis).2⟩
      · rintro ⟨⟨x, u, hu, hvis⟩, hS⟩
        simp only [Option.some.injEq, Prod.mk.injEq] at hu
        obtain ⟨rfl, rfl⟩ := hu
        exact ⟨x, v', rfl, (hread.visibleAlongUpToFolded_append S).mpr ⟨hvis, hS⟩⟩

/-- Visibility up to folded values of a path below a read one splits at the read value. -/
theorem EnvRead.visiblePathUpToFolded_append {Ω : Env} {π : Path} {r : Value}
    (hr : EnvRead Ω π r) (S : PathElems) :
    Ω.VisiblePathUpToFolded (π ++ S) ↔
      Ω.VisiblePathUpToFolded π ∧ r.VisibleAlongUpToFolded S := by
  cases hr with
  | @base root hl hread =>
      obtain ⟨p, hp, hpv⟩ := Option.map_eq_some_iff.mp hl
      obtain ⟨b, r₀⟩ := p
      change r₀ = root at hpv
      subst hpv
      have hget : Ω.bindings[π.pos]? = some (b, r₀) := hp
      unfold Env.VisiblePathUpToFolded
      change (∃ x u, Ω.bindings[π.pos]? = some (BC.Binder.named x, u) ∧
          u.VisibleAlongUpToFolded (π.projs ++ S)) ↔
        (∃ x u, Ω.bindings[π.pos]? = some (BC.Binder.named x, u) ∧
          u.VisibleAlongUpToFolded π.projs) ∧ r.VisibleAlongUpToFolded S
      rw [hget]
      constructor
      · rintro ⟨x, u, hu, hvis⟩
        simp only [Option.some.injEq, Prod.mk.injEq] at hu
        obtain ⟨rfl, rfl⟩ := hu
        exact ⟨⟨x, r₀, rfl, ((hread.visibleAlongUpToFolded_append S).mp hvis).1⟩,
          ((hread.visibleAlongUpToFolded_append S).mp hvis).2⟩
      · rintro ⟨⟨x, u, hu, hvis⟩, hS⟩
        simp only [Option.some.injEq, Prod.mk.injEq] at hu
        obtain ⟨rfl, rfl⟩ := hu
        exact ⟨x, r₀, rfl, (hread.visibleAlongUpToFolded_append S).mpr ⟨hvis, hS⟩⟩



/-- `inside_folded_hiding` transports along a map of paths that sends every strict-prefix read of
    the source path to a strict-prefix read of the target path with the same value. -/
theorem Env.InsideFoldedHiding.of_prefixReads {Ω Ω' : Env} {π π' : Path} {α₀ : Lifetime}
    (hmap : ∀ (Q : PathElems) (e : PathElem) (S : PathElems) (T : String) (n : Nat)
      (αs : Option AdtHeader) (τs : List BC.Ty) (υs : List Value)
      (ηs : List Lifetime) (ζ : Option Lifetime) (φ : Bool),
      π.projs = Q ++ e :: S → EnvRead Ω ⟨π.pos, Q⟩ (.adt T n false αs τs υs ηs ζ φ) →
      ∃ Q' e' S', π'.projs = Q' ++ e' :: S' ∧
        EnvRead Ω' ⟨π'.pos, Q'⟩ (.adt T n false αs τs υs ηs ζ φ))
    (h : Ω.InsideFoldedHiding π α₀) : Ω'.InsideFoldedHiding π' α₀ := by
  obtain ⟨⟨k, Q⟩, e, S, T, n, αs, τs, υs, ηs, ζ, φ, hpos, hprojs, hr, hη⟩ := h
  simp only at hpos
  subst hpos
  obtain ⟨Q', e', S', hprojs', hr'⟩ := hmap Q e S T n αs τs υs ηs ζ φ hprojs hr
  exact ⟨⟨π'.pos, Q'⟩, e', S', T, n, αs, τs, υs, ηs, ζ, φ, rfl, hprojs', hr', hη⟩

/-- Variant of `Env.InsideFoldedHiding.of_prefixReads` where the folded ancestor may change its
    type arguments and its fields. -/
theorem Env.InsideFoldedHiding.of_prefixReads' {Ω Ω' : Env} {π π' : Path} {α₀ : Lifetime}
    (hmap : ∀ (Q : PathElems) (e : PathElem) (S : PathElems) (T : String) (n : Nat)
      (αs : Option AdtHeader) (τs : List BC.Ty) (υs : List Value)
      (ηs : List Lifetime) (ζ : Option Lifetime) (φ : Bool),
      π.projs = Q ++ e :: S → EnvRead Ω ⟨π.pos, Q⟩ (.adt T n false αs τs υs ηs ζ φ) →
      ∃ Q' e' S' τs' υs', π'.projs = Q' ++ e' :: S' ∧
        EnvRead Ω' ⟨π'.pos, Q'⟩ (.adt T n false αs τs' υs' ηs ζ φ))
    (h : Ω.InsideFoldedHiding π α₀) : Ω'.InsideFoldedHiding π' α₀ := by
  obtain ⟨⟨k, Q⟩, e, S, T, n, αs, τs, υs, ηs, ζ, φ, hpos, hprojs, hr, hη⟩ := h
  simp only at hpos
  subst hpos
  obtain ⟨Q', e', S', τs', υs', hprojs', hr'⟩ := hmap Q e S T n αs τs υs ηs ζ φ hprojs hr
  exact ⟨⟨π'.pos, Q'⟩, e', S', T, n, αs, τs', υs', ηs, ζ, φ, rfl, hprojs', hr', hη⟩

/-- `Env.InsideFoldedHiding.of_prefixReads'` where the image may also change the header of
    the folded value (as symbolic expansion does with its pinned initial header). -/
theorem Env.InsideFoldedHiding.of_prefixReadsHeader {Ω Ω' : Env} {π π' : Path}
    {α₀ : Lifetime}
    (hmap : ∀ (Q : PathElems) (e : PathElem) (S : PathElems) (T : String) (n : Nat)
      (αs : Option AdtHeader) (τs : List BC.Ty) (υs : List Value)
      (ηs : List Lifetime) (ζ : Option Lifetime) (φ : Bool),
      π.projs = Q ++ e :: S → EnvRead Ω ⟨π.pos, Q⟩ (.adt T n false αs τs υs ηs ζ φ) →
      ∃ Q' e' S' αs' τs' υs', π'.projs = Q' ++ e' :: S' ∧
        EnvRead Ω' ⟨π'.pos, Q'⟩ (.adt T n false αs' τs' υs' ηs ζ φ))
    (h : Ω.InsideFoldedHiding π α₀) : Ω'.InsideFoldedHiding π' α₀ := by
  obtain ⟨⟨k, Q⟩, e, S, T, n, αs, τs, υs, ηs, ζ, φ, hpos, hprojs, hr, hη⟩ := h
  simp only at hpos
  subst hpos
  obtain ⟨Q', e', S', αs', τs', υs', hprojs', hr'⟩ := hmap Q e S T n αs τs υs ηs ζ φ hprojs hr
  exact ⟨⟨π'.pos, Q'⟩, e', S', T, n, αs', τs', υs', ηs, ζ, φ, rfl, hprojs', hr', hη⟩

/-- The chain exemption is the exemption for `α₀` or for a lifetime of its anchor chain. -/
theorem Env.InsideFoldedHidingChain.iff_exists {Ω : Env} {π : Path} {α₀ : Lifetime} :
    Ω.InsideFoldedHidingChain π α₀ ↔
      Ω.InsideFoldedHiding π α₀ ∨ ∃ η ∈ Env.chain Ω α₀, Ω.InsideFoldedHiding π η := by
  constructor
  · rintro ⟨π_f, e, S, T, n, αs, τs, υs, ηs, ζ, φ, hpos, hprojs, hr, hm | ⟨η, hη, hc⟩⟩
    · exact .inl ⟨π_f, e, S, T, n, αs, τs, υs, ηs, ζ, φ, hpos, hprojs, hr, hm⟩
    · exact .inr ⟨η, hc, π_f, e, S, T, n, αs, τs, υs, ηs, ζ, φ, hpos, hprojs, hr, hη⟩
  · rintro (⟨π_f, e, S, T, n, αs, τs, υs, ηs, ζ, φ, hpos, hprojs, hr, hm⟩ |
      ⟨η, hc, π_f, e, S, T, n, αs, τs, υs, ηs, ζ, φ, hpos, hprojs, hr, hη⟩)
    · exact ⟨π_f, e, S, T, n, αs, τs, υs, ηs, ζ, φ, hpos, hprojs, hr, .inl hm⟩
    · exact ⟨π_f, e, S, T, n, αs, τs, υs, ηs, ζ, φ, hpos, hprojs, hr, .inr ⟨η, hη, hc⟩⟩

/-- **Transport of the chain exemption** from a transport of the plain exemption, for every
    hidden lifetime, along a change that keeps the anchor chain of `α₀`. -/
theorem Env.InsideFoldedHidingChain.transport {Ω Ω' : Env} {π π' : Path} {α₀ : Lifetime}
    (hch : ∀ η ∈ Env.chain Ω α₀, η ∈ Env.chain Ω' α₀)
    (hT : ∀ β, Ω.InsideFoldedHiding π β → Ω'.InsideFoldedHiding π' β)
    (h : Ω.InsideFoldedHidingChain π α₀) : Ω'.InsideFoldedHidingChain π' α₀ :=
  Env.InsideFoldedHidingChain.iff_exists.mpr
    ((Env.InsideFoldedHidingChain.iff_exists.mp h).imp (hT α₀)
      fun ⟨η, hc, hi⟩ => ⟨η, hch η hc, hT η hi⟩)

/-- `Env.InsideFoldedHiding.of_prefixReadsHeader` for the chain exemption, along a change that keeps
    the anchor chain of `α₀`. -/
theorem Env.InsideFoldedHidingChain.of_prefixReadsHeader {Ω Ω' : Env} {π π' : Path}
    {α₀ : Lifetime} (hch : ∀ η, η ∈ Env.chain Ω α₀ → η ∈ Env.chain Ω' α₀)
    (hmap : ∀ (Q : PathElems) (e : PathElem) (S : PathElems) (T : String) (n : Nat)
      (αs : Option AdtHeader) (τs : List BC.Ty) (υs : List Value)
      (ηs : List Lifetime) (ζ : Option Lifetime) (φ : Bool),
      π.projs = Q ++ e :: S → EnvRead Ω ⟨π.pos, Q⟩ (.adt T n false αs τs υs ηs ζ φ) →
      ∃ Q' e' S' αs' τs' υs', π'.projs = Q' ++ e' :: S' ∧
        EnvRead Ω' ⟨π'.pos, Q'⟩ (.adt T n false αs' τs' υs' ηs ζ φ))
    (h : Ω.InsideFoldedHidingChain π α₀) : Ω'.InsideFoldedHidingChain π' α₀ := by
  obtain ⟨⟨k, Q⟩, e, S, T, n, αs, τs, υs, ηs, ζ, φ, hpos, hprojs, hr, hη⟩ := h
  simp only at hpos
  subst hpos
  obtain ⟨Q', e', S', αs', τs', υs', hprojs', hr'⟩ := hmap Q e S T n αs τs υs ηs ζ φ hprojs hr
  exact ⟨⟨π'.pos, Q'⟩, e', S', T, n, αs', τs', υs', ηs, ζ, φ, rfl, hprojs', hr',
    hη.imp_right fun ⟨η, hm, hc⟩ => ⟨η, hm, hch η hc⟩⟩

/-- `Env.insideFoldedHiding_consAnon_succ` for the chain exemption, when the pushed value keeps the
    anchor chain of `α₀`. -/
theorem Env.insideFoldedHidingChain_consAnon_succ {v : Value} {Ω : Env} {k : Nat} {P : PathElems}
    {α₀ : Lifetime} (hC : Env.chain (Env.consAnon v Ω) α₀ = Env.chain Ω α₀) :
    (Env.consAnon v Ω).InsideFoldedHidingChain ⟨k + 1, P⟩ α₀ ↔
      Ω.InsideFoldedHidingChain ⟨k, P⟩ α₀ := by
  constructor
  · exact Env.InsideFoldedHidingChain.of_prefixReadsHeader (fun η h => hC ▸ h)
      fun Q e S _ _ _ _ _ _ _ _ hP hr => ⟨Q, e, S, _, _, _, hP, consAnon_envRead_succ.mp hr⟩
  · exact Env.InsideFoldedHidingChain.of_prefixReadsHeader (fun η h => hC ▸ h)
      fun Q e S _ _ _ _ _ _ _ _ hP hr => ⟨Q, e, S, _, _, _, hP, consAnon_envRead_succ.mpr hr⟩

theorem Env.insideFoldedHiding_consAnon_succ {v : Value} {Ω : Env} {k : Nat} {P : PathElems}
    {α₀ : Lifetime} :
    (Env.consAnon v Ω).InsideFoldedHiding ⟨k + 1, P⟩ α₀ ↔ Ω.InsideFoldedHiding ⟨k, P⟩ α₀ := by
  constructor
  · exact Env.InsideFoldedHiding.of_prefixReads fun Q e S _ _ _ _ _ _ _ _ hP hr =>
      ⟨Q, e, S, hP, consAnon_envRead_succ.mp hr⟩
  · exact Env.InsideFoldedHiding.of_prefixReads fun Q e S _ _ _ _ _ _ _ _ hP hr =>
      ⟨Q, e, S, hP, consAnon_envRead_succ.mpr hr⟩

/-- Unboxing the anonymous value on top of the stack: the folded ancestors of a path into the
    content are read below the `deref`. -/
theorem Env.insideFoldedHiding_consAnon_unbox {v : Value} {Ω : Env} {P : PathElems}
    {α₀ : Lifetime}
    (h : (Env.consAnon (.box v) Ω).InsideFoldedHiding ⟨0, PathElem.deref :: P⟩ α₀) :
    (Env.consAnon v Ω).InsideFoldedHiding ⟨0, P⟩ α₀ := by
  refine Env.InsideFoldedHiding.of_prefixReads (fun Q e S T n αs τs υs ηs ζ φ hP hr => ?_) h
  have hread := consAnon_envRead_zero.mp hr
  cases Q with
  | nil => cases Read.det hread (.base rfl rfl)
  | cons e₀ Q =>
      simp only [List.cons_append, List.cons.injEq] at hP
      obtain ⟨rfl, hP⟩ := hP
      obtain ⟨c, hc, hcS⟩ := Read.cons_iff.mp hread
      simp only [Value.childAt, Option.some.injEq] at hc
      subst hc
      exact ⟨Q, e, S, hP, consAnon_envRead_zero.mpr hcS⟩

/-- A write strictly below a value keeps its folded-ADT header, hence its hidden lifetimes. -/
theorem Write.foldedHiding_iff {old nv r : Value} {e : PathElem} {S : PathElems}
    {α₀ : Lifetime} (h : Write old (e :: S) nv r) :
    (∃ T n αs τs υs ηs ζ φ, r = .adt T n false αs τs υs ηs ζ φ ∧ α₀ ∈ ηs) ↔
      (∃ T n αs τs υs ηs ζ φ, old = .adt T n false αs τs υs ηs ζ φ ∧ α₀ ∈ ηs) := by
  cases h with
  | base hP => cases hP
  | fieldAdt hv hf hP hout hw =>
      subst hv hout
      constructor
      · rintro ⟨T, n, αs, τs, υs, ηs, ζ, φ, he, hη⟩
        cases he
        exact ⟨_, _, _, _, _, _, _, _, rfl, hη⟩
      · rintro ⟨T, n, αs, τs, υs, ηs, ζ, φ, he, hη⟩
        cases he
        exact ⟨_, _, _, _, _, _, _, _, rfl, hη⟩
  | var | derefBox | derefMutBorrow | cyclicMutBorrow | pinnedMutBorrow | virtualMutLoan
    | fakeMutLoan | bot | deadMutBorrow | deadShrBorrow | shrLoan | activatedResBorrow | resLoan
    | activatedResLoan
    | cyclicResLoan | fieldTuple | fieldVariants | ifThenElse =>
      simp_all

/-- A path `q` read through a strict extension of `π` strictly extends `π`. -/
theorem Path.strictExt_of_prefix {π q : Path} {Q S' : PathElems} {e : PathElem}
    {S : PathElems} (hQ : q.projs = Q ++ e :: S) (hρ : (⟨q.pos, Q⟩ : Path) = π ++ S') :
    ∃ (e' : PathElem) (S'' : PathElems), q = π ++ (e' :: S'') := by
  obtain ⟨qp, qP⟩ := q
  obtain ⟨πp, πP⟩ := π
  simp only at hQ
  have hpos : qp = πp := congrArg Path.pos hρ
  have hproj : Q = πP ++ S' := congrArg Path.projs hρ
  subst hpos hQ hproj
  cases hS : S' ++ e :: S with
  | nil => simp at hS
  | cons e' S'' =>
      refine ⟨e', S'', ?_⟩
      change (⟨qp, πP ++ S' ++ e :: S⟩ : Path) = ⟨qp, πP ++ (e' :: S'')⟩
      rw [List.append_assoc, hS]

/-- `inside_folded_hiding` is unchanged by a write at `π` on the paths that do not strictly
    extend `π`. -/
theorem EnvWrite.insideFoldedHiding_iff {Ω Ω' : Env} {π : Path} {nv : Value}
    (hw : EnvWrite Ω π nv Ω') (q : Path)
    (hq : ∀ (e : PathElem) (S : PathElems), q ≠ π ++ (e :: S)) {α₀ : Lifetime} :
    Ω'.InsideFoldedHiding q α₀ ↔ Ω.InsideFoldedHiding q α₀ := by
  constructor
  · rintro ⟨ρ, e, S, T, n, αs, τs, υs, ηs, ζ, φ, hpos, hQ, hr, hη⟩
    obtain ⟨ρp, Q⟩ := ρ
    simp only at hpos hQ
    subst hpos
    rcases EnvWrite.read_cases hw hr with ⟨-, hr₀⟩ | ⟨S', hρ, -⟩ |
        ⟨S', hπ, hne, old, hold, hW⟩
    · exact ⟨⟨q.pos, Q⟩, e, S, T, n, αs, τs, υs, ηs, ζ, φ, rfl, hQ, hr₀, hη⟩
    · obtain ⟨e', S'', he⟩ := Path.strictExt_of_prefix hQ hρ
      exact absurd he (hq e' S'')
    · cases S' with
      | nil => exact absurd rfl hne
      | cons s₀ S'' =>
          obtain ⟨T', n', αs', τs', υs', ηs', ζ', φ', rfl, hη'⟩ :=
            (Write.foldedHiding_iff hW).mp ⟨T, n, αs, τs, υs, ηs, ζ, φ, rfl, hη⟩
          exact ⟨⟨q.pos, Q⟩, e, S, T', n', αs', τs', υs', ηs', ζ', φ', rfl, hQ, hold, hη'⟩
  · rintro ⟨ρ, e, S, T, n, αs, τs, υs, ηs, ζ, φ, hpos, hQ, hr, hη⟩
    obtain ⟨ρp, Q⟩ := ρ
    simp only at hpos hQ
    subst hpos
    by_cases h1 : π.IsPrefix ⟨q.pos, Q⟩
    · obtain ⟨hp1, R, hR⟩ := h1
      have hρ : (⟨q.pos, Q⟩ : Path) = π ++ R := by
        obtain ⟨πp, πP⟩ := π
        simp only at hp1 hR
        subst hp1 hR
        rfl
      obtain ⟨e', S'', he⟩ := Path.strictExt_of_prefix hQ hρ
      exact absurd he (hq e' S'')
    · by_cases h2 : (⟨q.pos, Q⟩ : Path).IsPrefix π
      · obtain ⟨hp2, R, hR⟩ := h2
        obtain ⟨πp, πP⟩ := π
        simp only at hp2 hR
        subst hp2 hR
        cases R with
        | nil =>
            exact absurd ⟨rfl, by simp⟩ h1
        | cons r₀ R' =>
            obtain ⟨v₁, v₁', hr₁, hW, hw₀⟩ := EnvWrite.split hw
            have he := EnvRead.det hr₁ hr
            subst he
            obtain ⟨T', n', αs', τs', υs', ηs', ζ', φ', hv', hη'⟩ :=
              (Write.foldedHiding_iff hW).mpr ⟨T, n, αs, τs, υs, ηs, ζ, φ, rfl, hη⟩
            subst hv'
            exact ⟨⟨q.pos, Q⟩, e, S, T', n', αs', τs', υs', ηs', ζ', φ', rfl, hQ,
              EnvWrite.read_written hw₀, hη'⟩
      · exact ⟨⟨q.pos, Q⟩, e, S, T, n, αs, τs, υs, ηs, ζ, φ, rfl, hQ,
          (EnvWrite.read_disjoint hw ⟨h1, h2⟩).mpr hr, hη⟩

/-- A folded ancestor of a path is a folded ancestor of its extensions. -/
theorem Env.InsideFoldedHiding.append {Ω : Env} {π : Path} {α₀ : Lifetime}
    (h : Ω.InsideFoldedHiding π α₀) (T : PathElems) : Ω.InsideFoldedHiding (π ++ T) α₀ := by
  obtain ⟨ρ, e, S, Tau, n, αs, τs, υs, ηs, ζ, φ, hpos, hQ, hr, hη⟩ := h
  refine ⟨ρ, e, S ++ T, Tau, n, αs, τs, υs, ηs, ζ, φ, hpos, ?_, hr, hη⟩
  change π.projs ++ T = ρ.projs ++ e :: (S ++ T)
  rw [hQ]
  simp

/-- A folded value read below `π` hides its lifetimes from the paths below it. -/
theorem Env.InsideFoldedHiding.of_read {Ω : Env} {π : Path} {v r : Value} {a : PathElems}
    {e : PathElem} {S : PathElems} {α₀ : Lifetime} (hr : EnvRead Ω π v) (ha : Read v a r)
    (hf : ∃ Tau n αs τs υs ηs ζ φ, r = .adt Tau n false αs τs υs ηs ζ φ ∧ α₀ ∈ ηs) :
    Ω.InsideFoldedHiding (π ++ (a ++ e :: S)) α₀ := by
  obtain ⟨Tau, n, αs, τs, υs, ηs, ζ, φ, rfl, hη⟩ := hf
  obtain ⟨πp, πP⟩ := π
  refine ⟨⟨πp, πP ++ a⟩, e, S, Tau, n, αs, τs, υs, ηs, ζ, φ, rfl, ?_, hr.append ha, hη⟩
  change πP ++ (a ++ e :: S) = (πP ++ a) ++ e :: S
  rw [List.append_assoc]

/-- The folded ancestors of `π ++ T` lie above `π`, or inside the value at `π`. -/
theorem Env.InsideFoldedHiding.append_cases {Ω : Env} {π : Path} {v : Value} {T : PathElems}
    {α₀ : Lifetime} (hr : EnvRead Ω π v) (h : Ω.InsideFoldedHiding (π ++ T) α₀) :
    Ω.InsideFoldedHiding π α₀ ∨
      ∃ a e S r, T = a ++ e :: S ∧ Read v a r ∧
        ∃ Tau n αs τs υs ηs ζ φ, r = .adt Tau n false αs τs υs ηs ζ φ ∧ α₀ ∈ ηs := by
  obtain ⟨⟨ρp, Q⟩, e, S, Tau, n, αs, τs, υs, ηs, ζ, φ, hpos, hQ, hrQ, hη⟩ := h
  obtain ⟨πp, πP⟩ := π
  change ρp = πp at hpos
  change πP ++ T = Q ++ e :: S at hQ
  subst hpos
  rcases List.append_eq_append_iff.mp hQ with ⟨a', hQ', hT⟩ | ⟨c', hπ, hc⟩
  · subst hQ'
    obtain ⟨m, hm, hmr⟩ := EnvRead.split hrQ
    have he := EnvRead.det hm hr
    subst he
    exact Or.inr ⟨a', e, S, _, hT, hmr, Tau, n, αs, τs, υs, ηs, ζ, φ, rfl, hη⟩
  · cases c' with
    | nil =>
        simp only [List.append_nil, List.nil_append] at hπ hc
        subst hπ
        have he := EnvRead.det hrQ hr
        subst he
        exact Or.inr ⟨[], e, S, _, hc.symm, .base rfl rfl, Tau, n, αs, τs, υs, ηs, ζ, φ, rfl, hη⟩
    | cons c₀ c'' =>
        exact Or.inl ⟨⟨ρp, Q⟩, c₀, c'', Tau, n, αs, τs, υs, ηs, ζ, φ, rfl, hπ, hrQ, hη⟩

/-- Wrapping the anonymous value on top of the stack: the folded ancestors of a path into the
    wrapped value are read below the wrapper's projection. -/
theorem Env.insideFoldedHiding_consAnon_wrap {v u : Value} {Ω : Env} {e₀ : PathElem}
    {P : PathElems} {α₀ : Lifetime}
    (hchild : ∀ {Q : PathElems} {r : Value}, Read v Q r → Read u (e₀ :: Q) r)
    (h : (Env.consAnon v Ω).InsideFoldedHiding ⟨0, P⟩ α₀) :
    (Env.consAnon u Ω).InsideFoldedHiding ⟨0, e₀ :: P⟩ α₀ :=
  Env.InsideFoldedHiding.of_prefixReads (fun Q e S _ _ _ _ _ _ _ _ hP hr =>
    ⟨e₀ :: Q, e, S, by
      change e₀ :: P = e₀ :: Q ++ e :: S
      change P = Q ++ e :: S at hP
      rw [hP]; rfl,
      consAnon_envRead_zero.mpr (hchild (consAnon_envRead_zero.mp hr))⟩) h

/-- `inside_folded_no_hidden` transports along a map of reads that keeps the positions. -/
theorem Env.InsideFoldedNotHiding.of_reads {Ω Ω' : Env} {π : Path} {α₀ : Lifetime}
    (hr : ∀ {ρ : Path} {v : Value}, EnvRead Ω ρ v → EnvRead Ω' ρ v)
    (hvis : ∀ {ρ : Path}, Ω.VisiblePathUpToFolded ρ → Ω'.VisiblePathUpToFolded ρ)
    (h : Ω.InsideFoldedNotHiding π α₀) : Ω'.InsideFoldedNotHiding π α₀ := by
  obtain ⟨ρ, k, S, T, n, αs, τs, υs, ηs, ζ, φ, υ, hpos, hQ, hvf, hrQ, hη, hυ, hvυ⟩ := h
  exact ⟨ρ, k, S, T, n, αs, τs, υs, ηs, ζ, φ, υ, hpos, hQ, hvis hvf, hr hrQ, hη, hυ, hvυ⟩

end BorrowCheck.LLBCA
