module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.FoldedFieldsAtEmpty

/-!
# R10.3 at the environment level; writes below folds (round m487A)

`reports/bc3-wA-m487.md` (R10.3 part 2). The environment form of R10.3
(`Env.FoldedFieldsAtEmpty`, every binding's value `Value.FFAR` in `Γ^Ω`) across the environment
changes the producers of `sim_inv` make (binding updates, held pushes and pops, context
weakenings), and the value-level lemma for a write whose new node is below the old one at `∅` at
every folded ancestor (the lifetime-end steps, `Value.EndTransform.subtypeBack`).
-/

@[expose] public section

namespace BorrowCheck.LLBCA

section
variable {D : BC.DeclCtx} {Δ : TyVarCtx}

/-- R10.3 of a binding of the environment (`Value.FFAR` form). -/
theorem Env.FoldedFieldsAtEmpty.ffar_m487A {Γ : BC.LftCtx} {held : List Value} {Ω : Env}
    (h : Env.FoldedFieldsAtEmpty D Δ Γ held Ω) {p : Binder × Value}
    (hp : p ∈ (Env.consAnonList held Ω).bindings) :
    p.2.FFAR D Δ (Env.hctx Γ (Env.consAnonList held Ω)) :=
  Env.foldedFieldsAtEmpty_iff_ffar.mp h p hp

/-- **R10.3 of an environment from its bindings**: every binding of the new environment is a
    binding of the old one or satisfies R10.3 itself, in a weaker context. The generic producer
    lemma (binding updates, held pushes and pops, frame changes). -/
theorem Env.FoldedFieldsAtEmpty.of_bindings_m487A {Γ Γ' : BC.LftCtx} {held held' : List Value}
    {Ω Ω' : Env} (h : Env.FoldedFieldsAtEmpty D Δ Γ held Ω)
    (hle : BC.Ctx.Le (Env.hctx Γ (Env.consAnonList held Ω))
      (Env.hctx Γ' (Env.consAnonList held' Ω')))
    (hb : ∀ p ∈ (Env.consAnonList held' Ω').bindings,
      p ∈ (Env.consAnonList held Ω).bindings ∨
        p.2.FFAR D Δ (Env.hctx Γ' (Env.consAnonList held' Ω'))) :
    Env.FoldedFieldsAtEmpty D Δ Γ' held' Ω' := by
  refine Env.foldedFieldsAtEmpty_iff_ffar.mpr fun p hp => ?_
  rcases hb p hp with hm | hf
  · exact (h.ffar_m487A hm).mono hle
  · exact hf

/-- R10.3 of an environment, from every binding's R10.3. -/
theorem Env.FoldedFieldsAtEmpty.of_forall_m487A {Γ : BC.LftCtx} {held : List Value} {Ω : Env}
    (h : ∀ p ∈ (Env.consAnonList held Ω).bindings,
      p.2.FFAR D Δ (Env.hctx Γ (Env.consAnonList held Ω))) :
    Env.FoldedFieldsAtEmpty D Δ Γ held Ω :=
  Env.foldedFieldsAtEmpty_iff_ffar.mpr h

/-- R10.3 along a weakening of the environment's context (same bindings). -/
theorem Env.FoldedFieldsAtEmpty.mono_m487A {Γ Γ' : BC.LftCtx} {held : List Value} {Ω : Env}
    (h : Env.FoldedFieldsAtEmpty D Δ Γ held Ω)
    (hle : BC.Ctx.Le (Env.hctx Γ (Env.consAnonList held Ω)) (Env.hctx Γ' (Env.consAnonList held Ω))) :
    Env.FoldedFieldsAtEmpty D Δ Γ' held Ω :=
  h.of_bindings_m487A hle fun _ hp => .inl hp

/-- R10.3 across a change of the environment that keeps its bindings (up to membership) and
    weakens its context. -/
theorem Env.FoldedFieldsAtEmpty.of_sub_m487A {Γ Γ' : BC.LftCtx} {held held' : List Value}
    {Ω Ω' : Env} (h : Env.FoldedFieldsAtEmpty D Δ Γ held Ω)
    (hle : BC.Ctx.Le (Env.hctx Γ (Env.consAnonList held Ω))
      (Env.hctx Γ' (Env.consAnonList held' Ω')))
    (hb : ∀ p ∈ (Env.consAnonList held' Ω').bindings, p ∈ (Env.consAnonList held Ω).bindings) :
    Env.FoldedFieldsAtEmpty D Δ Γ' held' Ω' :=
  h.of_bindings_m487A hle fun p hp => .inl (hb p hp)

/-- **R10.3 across a one-binding update** (no held values), the new value satisfying R10.3 in
    the new context, the context weakened. -/
theorem Env.FoldedFieldsAtEmpty.update_m487A {Γ Γ' : BC.LftCtx} {Ω : Env} {i : Nat} {b : Binder}
    {root out : Value} (h : Env.FoldedFieldsAtEmpty D Δ Γ [] Ω)
    (hget : Ω.bindings[i]? = some (b, root))
    (hle : BC.Ctx.Le (Env.hctx Γ Ω) (Env.hctx Γ' (Ω.update i out)))
    (hout : out.FFAR D Δ (Env.hctx Γ' (Ω.update i out))) :
    Env.FoldedFieldsAtEmpty D Δ Γ' [] (Ω.update i out) := by
  refine h.of_bindings_m487A (by simpa only [Env.consAnonList_nil] using hle) fun p hp => ?_
  simp only [Env.consAnonList_nil] at hp ⊢
  rw [Env.bindings_update Ω i out hget] at hp
  rcases List.mem_or_eq_of_mem_set hp with hp | rfl
  · exact .inl hp
  · exact .inr hout

/-- **R10.3 across a one-binding update in the same context** (`Env.hctx` kept). -/
theorem Env.FoldedFieldsAtEmpty.update_same_m487A {Γ : BC.LftCtx} {Ω : Env} {i : Nat}
    {b : Binder} {root out : Value} (h : Env.FoldedFieldsAtEmpty D Δ Γ [] Ω)
    (hget : Ω.bindings[i]? = some (b, root))
    (hctx : Env.hctx Γ (Ω.update i out) = Env.hctx Γ Ω)
    (hout : out.FFAR D Δ (Env.hctx Γ Ω)) :
    Env.FoldedFieldsAtEmpty D Δ Γ [] (Ω.update i out) :=
  h.update_m487A hget (by rw [hctx]; exact BC.Ctx.Le.refl _) (by rw [hctx]; exact hout)

/-- The R10.3 of the root of a binding of the environment (no held values). -/
theorem Env.FoldedFieldsAtEmpty.root_m487A {Γ : BC.LftCtx} {Ω : Env} {i : Nat} {b : Binder}
    {root : Value} (h : Env.FoldedFieldsAtEmpty D Δ Γ [] Ω)
    (hget : Ω.bindings[i]? = some (b, root)) : root.FFAR D Δ (Env.hctx Γ Ω) := by
  have h' := h.ffar_m487A (p := (b, root))
    (by simpa only [Env.consAnonList_nil] using List.mem_of_getElem? hget)
  simpa only [Env.consAnonList_nil] using h'

/-- The R10.3 of a value read in a binding of the environment (no held values). -/
theorem Env.FoldedFieldsAtEmpty.read_m487A {Γ : BC.LftCtx} {Ω : Env} {i : Nat} {b : Binder}
    {root u : Value} {P : PathElems} (h : Env.FoldedFieldsAtEmpty D Δ Γ [] Ω)
    (hget : Ω.bindings[i]? = some (b, root)) (hr : Read root P u) :
    u.FFAR D Δ (Env.hctx Γ Ω) :=
  (h.root_m487A hget).read hr

/-- The R10.3 of a value read in the environment (no held values). -/
theorem Env.FoldedFieldsAtEmpty.envRead_m487A {Γ : BC.LftCtx} {Ω : Env} {π : Path} {u : Value}
    (h : Env.FoldedFieldsAtEmpty D Δ Γ [] Ω) (hr : EnvRead Ω π u) :
    u.FFAR D Δ (Env.hctx Γ Ω) := by
  cases hr with
  | base hl hin =>
      obtain ⟨⟨b, w⟩, hget, hw⟩ := Option.map_eq_some_iff.mp hl
      change w = _ at hw
      subst hw
      exact h.read_m487A hget hin

/-- The R10.3 node condition of a folded value read in the environment (no held values). -/
theorem Env.FoldedFieldsAtEmpty.envReadRoot_m487A {Γ : BC.LftCtx} {Ω : Env} {π : Path}
    {u : Value} (h : Env.FoldedFieldsAtEmpty D Δ Γ [] Ω) (hr : EnvRead Ω π u) :
    u.FFRoot D Δ (Env.hctx Γ Ω) :=
  (Value.FFAR_iff_children.mp (h.envRead_m487A hr)).1

/-! ### Writes below folds -/

/-- **R10.3 across a write whose new subvalue is below the old one at `∅` at every folded
    ancestor** (G3: the lifetime-end steps, whose `Value.EndTransform.subtypeBack` holds at every
    level of the written path): for every folded ancestor at `Q` whose field `k` is rewritten,
    the new field's BC view is below the old one's at `∅`. -/
theorem Value.FFAR.write_back_m487A {Γ : BC.LftCtx} {v v' nv : Value} {P : PathElems}
    (h : v.FFAR D Δ Γ) (hw : Write v P nv v') (hnv : nv.FFAR D Δ Γ)
    (hback : ∀ (Q : PathElems) (k : Nat) (T : PathElems) (c c' : Value), P = Q ++ .field k :: T →
      (∃ (T₀ : String) (n : Nat) (αs : List (Option Lifetime)) (θ₀ : BC.Ty) (τs : List BC.Ty)
        (vs : List Value) (ηs : List Lifetime) (ζ : Option Lifetime) (φ : Bool),
        Read v Q (.adt T₀ n false (some (αs, θ₀)) τs vs ηs ζ φ)) →
      Read v (Q ++ [.field k]) c → Write c T nv c' →
      BC.Subtype D Δ.toBC Γ ∅ c'.toBC c.toBC) :
    v'.FFAR D Δ Γ := by
  refine Value.foldedFieldsAtEmpty_iff_ffar.mp
    ((Value.foldedFieldsAtEmpty_iff_ffar.mpr h).write hw
      (Value.foldedFieldsAtEmpty_iff_ffar.mpr hnv) fun Q e T x x' hP hx hwx hloc => ?_)
  by_cases hfold : ∃ (T₀ : String) (n : Nat) (αs : List (Option Lifetime)) (θ₀ : BC.Ty)
      (τs : List BC.Ty) (vs : List Value) (ηs : List Lifetime) (ζ : Option Lifetime) (φ : Bool),
      x = .adt T₀ n false (some (αs, θ₀)) τs vs ηs ζ φ
  · obtain ⟨T₀, n, αs, θ₀, τs, vs, ηs, ζ, φ, rfl⟩ := hfold
    rw [Value.foldedFieldsLocal_iff_ffRoot] at hloc ⊢
    cases hwx with
    | base hp _ => exact absurd hp (by simp)
    | fieldAdt hv hf hp ho hw' =>
        rename_i υ_f υ' T₁ n₁ cons₁ h₁ τs₁ υs ηs₁ ζ₁ φ₁ f Pi
        injection hv with e1 e2 e3 e4 e5 e6 e7 e8 e9
        subst e1 e2 e3 e4 e5 e6 e7 e8 e9
        subst ho
        simp only [List.cons.injEq] at hp
        obtain ⟨rfl, rfl⟩ := hp
        have hf' : f < vs.length := (List.getElem?_eq_some_iff.mp hf).1
        have hget : vs[f] = υ_f := (List.getElem?_eq_some_iff.mp hf).2
        have hcr : Read v (Q ++ [.field f]) υ_f :=
          hx.append (Read.cons_iff.mpr ⟨υ_f, by simp [Value.childAt, hf], .base rfl rfl⟩)
        have hb := hback Q f _ υ_f υ' hP ⟨_, _, _, _, _, _, _, _, _, hx⟩ hcr hw'
        exact Value.FFRoot.setField_back (j := f) hf' hloc (f' := υ') (by rw [hget]; exact hb)
    | _ =>
        subst_vars
        simp only [reduceCtorEq] at *
  · exact hwx.foldedFieldsLocal_of_notFolded fun T₀ n αs θ₀ τs vs ηs ζ φ he =>
      hfold ⟨T₀, n, αs, θ₀, τs, vs, ηs, ζ, φ, he⟩

/-- **R10.3 across a write with no folded ancestor** (the written path crosses no folded value
    with a header): the new value's R10.3 suffices. -/
theorem Value.FFAR.write_noFold_m487A {Γ : BC.LftCtx} {v v' nv : Value} {P : PathElems}
    (h : v.FFAR D Δ Γ) (hw : Write v P nv v') (hnv : nv.FFAR D Δ Γ)
    (hnf : ∀ (Q : PathElems) (e : PathElem) (T : PathElems) (x : Value), P = Q ++ e :: T →
      Read v Q x → x.NotFoldedHd) :
    v'.FFAR D Δ Γ :=
  Value.foldedFieldsAtEmpty_iff_ffar.mp
    ((Value.foldedFieldsAtEmpty_iff_ffar.mpr h).write hw
      (Value.foldedFieldsAtEmpty_iff_ffar.mpr hnv) fun Q _ T x _ hP hx hwx _ =>
        hwx.foldedFieldsLocal_of_notFolded (hnf Q _ T x hP hx))


/-- **An unfolded path crosses no folded value** (BC place projections have no field rule for a
    folded ADT, `Value.UnfoldedPath`): every strict prefix reads a node that is not folded. -/
theorem Value.UnfoldedPath.notFolded_m487A :
    ∀ (Q : PathElems) {v x : Value} {e : PathElem} {T : PathElems},
      v.UnfoldedPath (Q ++ e :: T) → Read v Q x → x.NotFoldedHd
  | [], v, x, e, T, h, hr => by
      cases Read.det hr (.base rfl rfl)
      rintro T₀ n αs θ₀ τs vs ηs ζ φ rfl
      cases h with
      | nil hP => simp at hP
      | step hP hc hcons _ =>
          simp only [List.nil_append, List.cons.injEq] at hP
          obtain ⟨rfl, rfl⟩ := hP
          cases e with
          | field f => exact absurd (hcons rfl rfl) (by simp)
          | var | deref | loan | cycle | bot | ifThenElse => simp [Value.childAt] at hc
  | e' :: Q, v, x, e, T, h, hr => by
      obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hr
      exact Value.UnfoldedPath.notFolded_m487A Q (h.tail hc) hcr

/-- **R10.3 across a write at an unfolded path** (G2: every BC write — assignments, moves, borrow
    creations, the reorganizations writing at a place reached with a BC capability), the new
    value satisfying R10.3. -/
theorem Value.FFAR.write_unfolded_m487A {Γ : BC.LftCtx} {v v' nv : Value} {P : PathElems}
    (h : v.FFAR D Δ Γ) (hu : v.UnfoldedPath P) (hw : Write v P nv v') (hnv : nv.FFAR D Δ Γ) :
    v'.FFAR D Δ Γ :=
  h.write_noFold_m487A hw hnv fun Q _ _ _ hP hx =>
    Value.UnfoldedPath.notFolded_m487A Q (hP ▸ hu) hx

/-- **R10.3 of an environment across a write at an unfolded path of a binding** (no held values),
    the context weakened, the new value satisfying R10.3 in the new context. The generic lemma for
    the BC-step simulations and the place-based reorganizations (Fold, FreshSymbolic,
    AddIfThenElse). -/
theorem Env.FoldedFieldsAtEmpty.writeUnfolded_m487A {Γ Γ' : BC.LftCtx} {Ω : Env} {i : Nat}
    {b : Binder} {root out nv : Value} {P : PathElems} (h : Env.FoldedFieldsAtEmpty D Δ Γ [] Ω)
    (hget : Ω.bindings[i]? = some (b, root)) (hu : root.UnfoldedPath P) (hw : Write root P nv out)
    (hle : BC.Ctx.Le (Env.hctx Γ Ω) (Env.hctx Γ' (Ω.update i out)))
    (hnv : nv.FFAR D Δ (Env.hctx Γ' (Ω.update i out))) :
    Env.FoldedFieldsAtEmpty D Δ Γ' [] (Ω.update i out) :=
  h.update_m487A hget hle (((h.root_m487A hget).mono hle).write_unfolded_m487A hu hw hnv)

/-- `Env.FoldedFieldsAtEmpty.writeUnfolded_m487A` through an environment write at an unfolded
    path. -/
theorem Env.FoldedFieldsAtEmpty.envWriteUnfolded_m487A {Γ Γ' : BC.LftCtx} {Ω Ω' : Env} {π : Path}
    {nv : Value} (h : Env.FoldedFieldsAtEmpty D Δ Γ [] Ω) (hu : Ω.UnfoldedPath π)
    (hw : EnvWrite Ω π nv Ω') (hle : BC.Ctx.Le (Env.hctx Γ Ω) (Env.hctx Γ' Ω'))
    (hnv : nv.FFAR D Δ (Env.hctx Γ' Ω')) : Env.FoldedFieldsAtEmpty D Δ Γ' [] Ω' := by
  cases hw with
  | base hl hwr hΩ' =>
      subst hΩ'
      obtain ⟨⟨b, w⟩, hget, hw⟩ := Option.map_eq_some_iff.mp hl
      change w = _ at hw
      subst hw
      exact h.writeUnfolded_m487A hget (hu _ hl) hwr hle hnv

end

end BorrowCheck.LLBCA

end
