module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ExitActNorm
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.DeadForms
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldPass
public import BorrowCheck.BC.Proofs.DeadRightWrap

/-!
# The exit-cascade WRAP arm through an activated reserved node (design v17 R27.13 §1 item 1)

`reports/bc3-inv-exitlive-arl.md` §3.3, §5 (repair R-W). At the End exit the live cascade must
deal with a live mutable borrow `M` below an activated reserved loan `u` whose stored type
`mut_loan β τ_f` has a `⊥` at `M`'s image (crate ARL3): `M`'s full form fails, so it can be
neither NORMed nor PINned. The repair writes `⊥(some M) τ_b` at `M` through the
Subtype-ActivatedReservedLoan congruence, `u`'s header kept: `Env.ActWrapStep`, the WRAP twin of
`Env.ActNormStep`. Its premises are LLBCα's Subtype-Bot ones (`M` forgettable, compatible with
`τ_b`) and the re-check of the new content against `u`'s stored type.

* `Env.ActWrapStep.reorg`: one activated WRAP is a `Reorg-Subtype` keeping the structural
  invariants and the BC view;
* the wrapped borrow (`Env.ActWrapStep.wrapped`): below a `⊥`, so header-less
  (`Env.BCHeaderless.of_bot_mem`), not inside a folded value not hiding its initial lifetime
  (`Env.not_insideFoldedNotHiding_of_bot_mem`), not pinnable (`Env.not_pinnablePath_of_wrap`),
  and it keeps its killed form (`Value.WellFormed.botSome_mutBorrow_killForm`, from the wrap's
  well-formedness, i.e. its Forgettable premise);
* the measure decreases (`Env.ActWrapStep.openMbCount_lt`).

Proof-side; no rule, invariant or definition of the simulation is changed.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

/-- **A mutable-borrow type crossed by the BC image of a structural path is the image of a crossed
    mutable borrow read at the matching prefix** (`Value.StructAlong.mutBorrow_of_toBC_drr` with the
    prefix's image; local copy of w1's strengthened form, round m3). -/
theorem Value.StructAlong.mutBorrow_of_toBC_wdr :
    ∀ {P : PathElems} {v : Value} {Q₁ Q₂ : BC.PathElems} {β : Option BC.LftVar} {p c : BC.Ty},
      v.StructAlong P → PathElems.toBCS P = Q₁ ++ .deref :: Q₂ →
      BC.Ty.StructAt v.toBC Q₁ (.mutBorrow β p c) →
      ∃ (P₁ P₂ : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
        (τ_p_0 τ_p : BC.Ty) (w : Value),
        P = P₁ ++ .deref :: P₂ ∧ PathElems.toBCS P₁ = Q₁ ∧
          Read v P₁ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) := by
  intro P
  induction P with
  | nil =>
      intro v Q₁ Q₂ β p c _ hP _
      simp [PathElems.toBCS] at hP
  | cons r P ih =>
      intro v Q₁ Q₂ β p c hs hP hX
      cases Q₁ with
      | nil =>
          generalize hvt : v.toBC = t at hX
          cases hX
          cases v with
          | mutBorrow ℓ α₀ α τ_p_0 τ_p d =>
              cases r with
              | deref => exact ⟨[], P, ℓ, α₀, α, τ_p_0, τ_p, d, rfl, rfl, .base rfl rfl⟩
              | _ => exact (show False from hs).elim
          | adt T n cons αs τs vs ηs ζ φ =>
              cases cons with
              | true => simp [Value.toBC] at hvt
              | false => simp [Value.StructAlong] at hs
          | tuple vs => simp [Value.toBC] at hvt
          | box d => simp [Value.toBC] at hvt
          | _ => simp [Value.StructAlong] at hs
      | cons q Q₁ =>
          cases v with
          | tuple vs =>
              cases r with
              | field i =>
                  obtain ⟨c', hc, hs'⟩ := hs
                  simp only [PathElems.toBCS, List.cons_append, List.cons.injEq] at hP
                  obtain ⟨rfl, hP⟩ := hP
                  simp only [Value.toBC] at hX
                  cases hX with
                  | tuple hget hX =>
                      rw [List.getElem?_map, hc] at hget
                      cases hget
                      obtain ⟨P₁, P₂, ℓ, α₀, α, τ_p_0, τ_p, w, rfl, rfl, hr⟩ := ih hs' hP hX
                      exact ⟨.field i :: P₁, P₂, ℓ, α₀, α, τ_p_0, τ_p, w, rfl, rfl,
                        Read.cons_iff.mpr ⟨c', by simp [Value.childAt, hc], hr⟩⟩
              | _ => exact (show False from hs).elim
          | box d =>
              cases r with
              | deref =>
                  simp only [PathElems.toBCS, List.cons_append, List.cons.injEq] at hP
                  obtain ⟨rfl, hP⟩ := hP
                  simp only [Value.toBC] at hX
                  cases hX with
                  | box hX =>
                      obtain ⟨P₁, P₂, ℓ, α₀, α, τ_p_0, τ_p, w, rfl, rfl, hr⟩ := ih hs hP hX
                      exact ⟨.deref :: P₁, P₂, ℓ, α₀, α, τ_p_0, τ_p, w, rfl, rfl,
                        Read.cons_iff.mpr ⟨d, rfl, hr⟩⟩
              | _ => exact (show False from hs).elim
          | mutBorrow ℓ' α₀' α' τ_p_0' τ_p' d =>
              cases r with
              | deref =>
                  simp only [PathElems.toBCS, List.cons_append, List.cons.injEq] at hP
                  obtain ⟨rfl, hP⟩ := hP
                  simp only [Value.toBC] at hX
                  cases hX with
                  | mutBorrow hX =>
                      obtain ⟨P₁, P₂, ℓ, α₀, α, τ_p_0, τ_p, w, rfl, rfl, hr⟩ := ih hs hP hX
                      exact ⟨.deref :: P₁, P₂, ℓ, α₀, α, τ_p_0, τ_p, w, rfl, rfl,
                        Read.cons_iff.mpr ⟨d, rfl, hr⟩⟩
              | _ => exact (show False from hs).elim
          | adt T n cons αs τs vs ηs ζ φ =>
              cases cons with
              | true =>
                  cases r with
                  | field i =>
                      obtain ⟨c', hc, hs'⟩ := hs
                      simp only [PathElems.toBCS, List.cons_append, List.cons.injEq] at hP
                      obtain ⟨rfl, hP⟩ := hP
                      simp only [Value.toBC] at hX
                      cases hX with
                      | cons hget hX =>
                          rw [List.getElem?_map, hc] at hget
                          cases hget
                          obtain ⟨P₁, P₂, ℓ, α₀, α, τ_p_0, τ_p, w, rfl, rfl, hr⟩ := ih hs' hP hX
                          exact ⟨.field i :: P₁, P₂, ℓ, α₀, α, τ_p_0, τ_p, w, rfl, rfl,
                            Read.cons_iff.mpr ⟨c', by simp [Value.childAt, hc], hr⟩⟩
                  | _ => exact (show False from hs).elim
              | false => simp [Value.StructAlong] at hs
          | _ => simp [Value.StructAlong] at hs

/-- **No Dead-Right crossing when no mutable borrow is crossed**: Subtype-Bot at any node
    when the source crosses no mutable-borrow type strictly above the `⊥`'s position (round m4: the
    callers of #17 that exclude crossed borrows). -/
theorem BC.SubtypeTF.at_bot_alpha_noCross {D : BC.DeclCtx} {Δ : BC.TyVarCtx}
    {Γ : BC.LftCtx} {Α : BC.LftSet} {σ τ u A : BC.Ty} {Q : BC.PathElems}
    (hσ : BC.Ty.StructAt σ Q u) (hwf : σ.WellFormed D Δ) (h : BC.SubtypeTF D Δ Γ Α σ τ)
    (hτ : BC.Ty.StructAt τ Q (.bot A))
    (hnc : ∀ (Q₁ Q₂ : BC.PathElems) (β : Option BC.LftVar) (p c : BC.Ty),
      Q = Q₁ ++ .deref :: Q₂ → ¬ BC.Ty.StructAt σ Q₁ (.mutBorrow β p c)) :
    BC.SubtypeTF D Δ Γ (BC.Ty.alphaS Γ Α σ Q) u (.bot A) := by
  rcases BC.SubtypeTF.at_bot_alpha_or_deadRight hσ hwf h hτ with hb | hdr
  · exact hb
  · obtain ⟨Q₁, Q₂, α, -, τ_p, τ_c, -, -, hQ, hσ₁, -, -⟩ := hdr
    exact (hnc Q₁ Q₂ α τ_p τ_c hQ hσ₁).elim

/-- The value form of `BC.SubtypeTF.at_bot_alpha_noCross`'s premise: the image of a structural
    path of a value crossing no mutable borrow (above a `deref`) crosses no mutable-borrow type. -/
theorem Value.StructAlong.noCross_toBC {v : Value} {R : PathElems} {Q Q' : BC.PathElems}
    (hR : v.StructAlong R) (hRQ : PathElems.toBCS R = Q ++ Q')
    (hnc : ∀ (P₁ P₂ : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
      (τ_p_0 τ_p : BC.Ty) (w : Value), R = P₁ ++ .deref :: P₂ →
      ¬ Read v P₁ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) :
    ∀ (Q₁ Q₂ : BC.PathElems) (β : Option BC.LftVar) (p c : BC.Ty),
      Q = Q₁ ++ .deref :: Q₂ → ¬ BC.Ty.StructAt v.toBC Q₁ (.mutBorrow β p c) := by
  intro Q₁ Q₂ β p c hQ hX
  rw [hQ, List.append_assoc, List.cons_append] at hRQ
  obtain ⟨P₁, P₂, ℓ, α₀, α, τ_p_0, τ_p, w, hP, -, hr⟩ := hR.mutBorrow_of_toBC_wdr hRQ hX
  exact hnc P₁ P₂ ℓ α₀ α τ_p_0 τ_p w hP hr

/-! ### Paths through a `⊥` -/

/-- The spine of a write below folded values enters no `⊥` (as
    `Value.FoldedSpineAlong.bot_not_mem`, `ExitCascade.lean`, which this file is below). -/
theorem Value.FoldedSpineAlong.bot_not_mem' : ∀ {v : Value} {P : PathElems},
    v.FoldedSpineAlong P → PathElem.bot ∉ P
  | _, [], _ => by simp
  | .box _, .deref :: _, h | .mutBorrow _ _ _ _ _ _, .deref :: _, h
  | .fakeMutLoan _ _, .loan :: _, h | .shrLoan _ _ _ _, .loan :: _, h
  | .resLoan true _ _ _ _ _ _ _ _ _ _, .loan :: _, h
  | .activatedResLoan _ _ _ _ _ _, .loan :: _, h
  | .activatedResBorrow _ _ _ _ _, .loan :: _, h
  | .ifThenElse _ _ _ _ _, .ifThenElse :: _, h => by
      simp only [List.mem_cons, reduceCtorEq, false_or]
      exact Value.FoldedSpineAlong.bot_not_mem' (v := _) h
  | .tuple _, .field _ :: _, h | .adt _ _ _ _ _ _ _ _ _, .field _ :: _, h
  | .variants _ _ _ _ _, .field _ :: _, h => by
      obtain ⟨w, -, hw⟩ := h
      simp only [List.mem_cons, reduceCtorEq, false_or]
      exact Value.FoldedSpineAlong.bot_not_mem' hw

/-- A visible path never enters a `⊥`. -/
theorem Value.VisibleAlong.bot_not_mem' : ∀ {v : Value} {P : PathElems},
    v.VisibleAlong P → PathElem.bot ∉ P
  | _, [], _ => by simp
  | .box _, .deref :: _, h | .mutBorrow _ _ _ _ _ _, .deref :: _, h
  | .fakeMutLoan _ _, .loan :: _, h | .shrLoan _ _ _ _, .loan :: _, h
  | .resLoan true _ _ _ _ _ _ _ _ _ _, .loan :: _, h
  | .ifThenElse _ _ _ _ _, .ifThenElse :: _, h => by
      simp only [List.mem_cons, reduceCtorEq, false_or]
      exact Value.VisibleAlong.bot_not_mem' (v := _) h
  | .tuple _, .field _ :: _, h | .adt _ _ true _ _ _ _ _ _, .field _ :: _, h => by
      obtain ⟨w, -, hw⟩ := h
      simp only [List.mem_cons, reduceCtorEq, false_or]
      exact Value.VisibleAlong.bot_not_mem' hw
  | .variants _ _ _ _ _, .field _ :: _, h => by
      obtain ⟨-, w, -, hw⟩ := h
      simp only [List.mem_cons, reduceCtorEq, false_or]
      exact Value.VisibleAlong.bot_not_mem' hw

/-- A path visible up to folded values never enters a `⊥`. -/
theorem Value.VisibleAlongUpToFolded.bot_not_mem : ∀ {v : Value} {P : PathElems},
    v.VisibleAlongUpToFolded P → PathElem.bot ∉ P
  | _, [], _ => by simp
  | .box _, .deref :: _, h | .mutBorrow _ _ _ _ _ _, .deref :: _, h
  | .fakeMutLoan _ _, .loan :: _, h | .shrLoan _ _ _ _, .loan :: _, h
  | .resLoan true _ _ _ _ _ _ _ _ _ _, .loan :: _, h
  | .ifThenElse _ _ _ _ _, .ifThenElse :: _, h => by
      simp only [List.mem_cons, reduceCtorEq, false_or]
      exact Value.VisibleAlongUpToFolded.bot_not_mem (v := _) h
  | .tuple _, .field _ :: _, h | .adt _ _ _ _ _ _ _ _ _, .field _ :: _, h
  | .variants _ _ _ _ _, .field _ :: _, h => by
      obtain ⟨w, -, hw⟩ := h
      simp only [List.mem_cons, reduceCtorEq, false_or]
      exact Value.VisibleAlongUpToFolded.bot_not_mem hw

/-- A `⊥` on a path split at a field lies before or after the field. -/
theorem PathElems.bot_mem_split {π₁ S P : PathElems} {k : Nat}
    (h : P = π₁ ++ .field k :: S) (hb : PathElem.bot ∈ P) :
    PathElem.bot ∈ π₁ ∨ PathElem.bot ∈ S := by
  subst h
  simp only [List.mem_append, List.mem_cons, reduceCtorEq, false_or] at hb
  exact hb

/-- **A position below a `⊥` has no BC header** (`Env.BCHeaderAt`, R27.10 F7): it is not visible,
    and the folded case asks the rest of the path to be visible from a field visible up to folded
    values. -/
theorem Env.BCHeaderless.of_bot_mem {D : BC.DeclCtx} {Ω : Env} {π : Path}
    (hb : PathElem.bot ∈ π.projs) : ∀ β P C, ¬ Ω.BCHeaderAt D π β P C := by
  intro β P C h
  cases h with
  | visible hvp _ _ =>
      obtain ⟨x, v, -, hv⟩ := hvp
      exact hv.bot_not_mem' hb
  | folded _ hpr hvf _ _ hvis =>
      obtain ⟨x, v, -, hv⟩ := hvf
      rcases PathElems.bot_mem_split hpr hb with h | h
      · exact hv.bot_not_mem h
      · exact hvis.bot_not_mem' h

/-- **A position below a `⊥` is not inside a folded value not hiding any lifetime**
    (`Env.InsideFoldedNotHiding`): the fold must be visible up to folded values and the rest of
    the path visible from its field. -/
theorem Env.not_insideFoldedNotHiding_of_bot_mem {Ω : Env} {π : Path} {α₀ : Lifetime}
    (hb : PathElem.bot ∈ π.projs) : ¬ Ω.InsideFoldedNotHiding π α₀ := by
  rintro ⟨π_f, k, S, T, n, αs, τs, υs, ηs, ζ, φ, υ, -, hpr, ⟨x, v, -, hv⟩, -, -, -, hvis⟩
  rcases PathElems.bot_mem_split hpr hb with h | h
  · exact hv.bot_not_mem h
  · exact hvis.bot_not_mem' h

/-- **A position strictly below a `⊥` node of a named root is not pinnable** for any lifetimes
    (`Value.PinBlocks` holds at the `⊥`). -/
theorem Value.not_pinnableAlong_of_bot {H : Lifetime → Prop} {root : Value} {P S : PathElems}
    {o : Option Value} {τ_b : BC.Ty} (hr : Read root P (.bot o τ_b)) :
    ¬ root.PinnableAlong H (P ++ .bot :: S) :=
  fun h => h P .bot S _ rfl hr (by simp [Value.PinBlocks])

/-- `Env.PinnablePath` at a position strictly below a `⊥` node of its named root fails. -/
theorem Env.not_pinnablePath_of_wrap {Ω : Env} {α₀ : Lifetime} {i : Nat} {x : String}
    {root : Value} {P S : PathElems} {o : Option Value} {τ_b : BC.Ty}
    (hget : Ω.bindings[i]? = some (.named x, root)) (hr : Read root P (.bot o τ_b)) :
    ¬ Ω.PinnablePath α₀ ⟨i, P ++ .bot :: S⟩ := by
  rintro ⟨x', root', hget', hal⟩
  rw [hget] at hget'
  cases hget'
  exact Value.not_pinnableAlong_of_bot hr hal

/-- **The killed form of a wrapped mutable borrow** (R27.13 §1 item 1): the well-formedness of
    `⊥(some M) τ_b` carries LLBCα's Forgettable-MutableBorrow for `M`, whose premise is `M`'s
    killed form `kill(Γ, α) ⊢ w : τ_p`. -/
theorem Value.WellFormed.botSome_mutBorrow_killForm {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Α : BC.LftSet} {ad : Bool} {ℓ : LoanId} {α₀ : Lifetime}
    {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value} {τ_b : BC.Ty}
    (h : (Value.bot (some (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) τ_b).WellFormed D Δ Γ Α ad) :
    HasType D Δ (Γ.killOpt α) ∅ w τ_p := by
  obtain ⟨hf, -, -, -⟩ := h
  cases hf with
  | mutBorrow hv hsub _ =>
      simp only [Value.mutBorrow.injEq] at hv
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hv
      exact hsub
  | _ => simp_all

/-! ### The activated WRAP step -/

/-- **WRAP through an activated reserved node** (R27.13 §1 item 1; `reports/bc3-inv-exitlive-arl.md`
    §5, R-W): in the named binding `i`, the activated reserved borrow or loan `u` is read at `Q`
    along a folded spine; inside its content `c`, the node `n` at the loan spine `P` (crossing no
    further activated node) is wrapped as `⊥(some n) τ_b` (LLBCα Subtype-Bot: `n` forgettable at
    the index of its position, compatible with `τ_b`). `u`'s header is kept
    (Subtype-ActivatedReservedBorrow / -Loan with `BC.Subtype.refl` on the header), so its BC view
    is unchanged; the re-check of the new content against `u`'s stored type is the premise (at a
    `⊥` of `τ_f` at `n`'s image it holds by Subtype-Bot-Bot). -/
def Env.ActWrapStep (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (i : Nat)
    (Ω Ω' : Env) : Prop :=
  ∃ (x : String) (root out : Value) (Q : PathElems) (u c c' : Value) (τ_s : BC.Ty)
    (P : PathElems) (n : Value) (τ_b : BC.Ty),
    Ω.bindings[i]? = some (.named x, root) ∧
    root.FoldedSpineAlong Q ∧ Read root Q u ∧ Write root Q (u.actSet c') out ∧
    u.actStored = some τ_s ∧ u.childAt .loan = some c ∧
    u.WellFormed D Δ (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) ∧
    c.LoanSpineAlong false P ∧
    Read c P n ∧ Write c P (.bot (some n) τ_b) c' ∧
    n.WellFormed D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) c P) ∧
    Forgettable D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) c P) false n ∧
    CompatType D n τ_b ∧ BC.Ty.WellFormed D Δ.toBC τ_b ∧
    BC.Subtype D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) c'.toBC τ_s ∧
    Ω' = Ω.update i out

/-- The read and the write of an activated WRAP, through the activated node. -/
theorem Env.ActWrapStep.readWrite {root out u c c' n : Value} {Q P : PathElems}
    {τ_s τ_b : BC.Ty} (hrK : Read root Q u) (hwK : Write root Q (u.actSet c') out)
    (hs : u.actStored = some τ_s) (hc : u.childAt .loan = some c) (hrc : Read c P n)
    (hwP : Write c P (.bot (some n) τ_b) c') :
    Read root (Q ++ .loan :: P) n ∧ Write root (Q ++ .loan :: P) (.bot (some n) τ_b) out ∧
      Read u (.loan :: P) n ∧ Write u (.loan :: P) (.bot (some n) τ_b) (u.actSet c') ∧
      Write root (Q ++ [.loan]) c' out :=
  Env.ActNormStep.readWrite hrK hwK hs hc hrc hwP

/-- **One activated WRAP is a `Reorg-Subtype`** keeping the structural invariants and the BC
    view (as `Env.ActNormStep.reorg`, with the leaf of `Env.WrapStepAtDepthF.reorg`). -/
theorem Env.ActWrapStep.reorg {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {i : Nat}
    {Ω Ω' : Env}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hhw : Env.HiddenWf Γ Ω) (hacyc : Ω.BorrowDepAcyclic)
    (hcc : Ω.ClosedCycles)
    (h : Env.ActWrapStep D Δ Γ i Ω Ω') :
    Reorg D Δ Γ Ω Γ Ω' ∧ Env.WellFormedAndLive D Δ Γ Ω' ∧ Ω'.BorrowDepAcyclic ∧
      Ω'.ClosedCycles ∧ Ω'.toBC = Ω.toBC ∧
      RetargetedBindings D Δ Γ Ω Ω.loanSet Ω.bindings Ω'.bindings ∧
      Ω'.hidden = Ω.hidden ∧ Ω'.anchors = Ω.anchors := by
  obtain ⟨x, root, out, Q, u, c, c', τ_s, P, n, τ_b, hget, hQ, hrK, hwK, hs, hc, hwfK, hP, hrc,
    hwP, hnwf, hforg, hcomp, hτb, hre, rfl⟩ := h
  obtain ⟨hrAll, hwAll, -, -, -⟩ := Env.ActWrapStep.readWrite hrK hwK hs hc hrc hwP
  have hD : D.WellFormed := hwf.declsWf
  set Γh := Env.hctx Γ Ω
  set ΑK := Value.alphaAt Γh ∅ root Q
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hrootRead : EnvRead Ω ⟨i, []⟩ root := .base hl (.base rfl rfl)
  have hwfRoot := hwf.bindingsWf _ hmem
  have halRoot : root.AllValidLifetimes Γh := hwf.allLive_read_hctx hrootRead
  have hHL : root.HiddenLive Γh := fun η hη =>
    (Env.hctx_live_mem_iff Γ Ω η).mpr (.inr (hrootRead.hidden_subset η hη))
  have hrf : EnvRead Ω ⟨i, Q ++ [.loan]⟩ c :=
    EnvRead.append (EnvRead.base (π := ⟨i, Q⟩) hl hrK) (Read.cons_iff.mpr ⟨c, hc, .base rfl rfl⟩)
  have hHLf : c.HiddenLive Γh := fun η hη =>
    (Env.hctx_live_mem_iff Γ Ω η).mpr (.inr (hrf.hidden_subset η hη))
  have hwff : c.WellFormed D Δ Γh ΑK := Value.actStored_wellFormed hs hc hwfK
  -- the content: LLBCα subtyping (Subtype-Bot at the leaf) and well-formedness
  have hsubf : ∀ Λ', Ω.loanSet ⊆ Λ' → Subtype D Δ Γh ΑK Λ' c c' := fun Λ' hΛ' =>
    Subtype.write_spine hD P hP (fun h => by cases h) hwff hrc hwP
      (hrf.loanSet_subset.trans hΛ') fun Λ'' _ => Subtype.bot_wrap hforg hcomp Λ''
  have hbwf : (Value.bot (some n) τ_b).WellFormed D Δ Γh (Value.alphaAt Γh ΑK c P) := by
    unfold Value.WellFormed
    exact ⟨hforg, hcomp, hnwf, hτb⟩
  have hwff' : c'.WellFormed D Δ Γh ΑK :=
    hwP.wellFormed_strict hwff (hwff.subtype (hHL := hHLf) hD (hsubf _ subset_rfl)) hbwf
  have hwfK' : (u.actSet c').WellFormed D Δ Γh ΑK := Value.WellFormed.actSet hs hwfK hwff' hre
  -- the root
  have hto : (u.actSet c').toBC = u.toBC := Value.actStored_toBC hs c'
  have hs' : Subtype D Δ Γh ∅ Ω.loanSet root out :=
    Subtype.congr_of_toBC_eq hD Q hQ hrK hwK hto hwfRoot.to_allowDead (fun Λ' hΛ' =>
      Subtype.actSet hs hc hwfK (hsubf Λ' hΛ') hre) _ subset_rfl
  have hwfOut := hwK.wellFormed_strict hwfRoot (hwfRoot.subtype (hHL := hHL) hD hs') hwfK'
  have halOut := halRoot.write hwAll (by
    simp only [Value.AllValidLifetimes]
    exact halRoot.read hrAll)
  -- linkage
  have hrnE : EnvRead Ω ⟨i, Q ++ .loan :: P⟩ n := .base hl hrAll
  have hmbn : n.MutBorrowLinked D Δ Γh Ω := hwf.mutBorrowLinked_hctx_of_envRead hrnE
  have hsbn : n.SharedBorrowLinked D Δ Γh Ω := hwf.sharedBorrowLinked_hctx_of_envRead hrnE
  have hmbOut : out.MutBorrowLinked D Δ Γh Ω :=
    hwAll.mutBorrowLinked (hwf.mutBorrowLinked_hctx_of_envRead hrootRead) fun hr => by
      obtain ⟨R, hR⟩ := Read.of_botSome hr (fun _ _ h => by cases h)
      exact hmbn hR
  have hsbOut : out.SharedBorrowLinked D Δ Γh Ω :=
    hwAll.sharedBorrowLinked (hwf.sharedBorrowLinked_hctx_of_envRead hrootRead) fun hr => by
      obtain ⟨R, hR⟩ := Read.of_botSome hr (fun _ _ h => by cases h)
      exact hsbn hR
  have hb := RetargetedBindings.updateNamed hwf hget rfl hs' halOut hwfOut hmbOut hsbOut
    (Value.ACKept.of_anchors (hwAll.anchors_of_anchors hrAll ⟨fun _ => trivial, id⟩))
  have hwf' := hb.wellFormedAndLive_of_hidden_eq hD (hwf.mono_allowDead)
  have hvv := Env.VariantsValid.update_of_hiddenWf_m637 hwf'.allLive hhw hget hb.hidden_eq
    (hwK.toBC_congr hrK hto)
  exact ⟨Reorg.single (DirectReorg.subtype rfl (hb.envSubtype (Env.frames_update _ _ _).symm)
      hwf'.allLive hvv),
    hwf', hb.borrowDepAcyclic hD hwf.toWellFormed hwf'.toWellFormed hacyc,
    hcc.update_subtype hl hs', Env.toBC_update_of_toBC hl (hwK.toBC_congr hrK hto),
    hb, hb.hidden_eq, hb.anchors_eq⟩

/-- **The wrapped node and everything below it** (R27.13 §1 item 1): after an activated WRAP, the
    binding `i` reads `⊥(some n) τ_b` at `Q ++ loan :: P`, so `n` is read at
    `Q ++ loan :: P ++ [⊥]`, and every position strictly below the `⊥` (`n` itself and its
    descendants) is header-less, not inside a folded value not hiding any `α₀`, and not pinnable
    for any `α₀`. -/
theorem Env.ActWrapStep.wrapped {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {i : Nat}
    {Ω Ω' : Env} (h : Env.ActWrapStep D Δ Γ i Ω Ω') :
    ∃ (x : String) (out : Value) (Q P : PathElems) (n : Value) (τ_b : BC.Ty),
      Ω'.bindings[i]? = some (.named x, out) ∧ Read out (Q ++ .loan :: P) (.bot (some n) τ_b) ∧
      EnvRead Ω' ⟨i, Q ++ .loan :: P ++ [.bot]⟩ n ∧
      ∀ (S : PathElems),
        (∀ β P' C, ¬ Ω'.BCHeaderAt D ⟨i, Q ++ .loan :: P ++ .bot :: S⟩ β P' C) ∧
        (∀ α₀, ¬ Ω'.InsideFoldedNotHiding ⟨i, Q ++ .loan :: P ++ .bot :: S⟩ α₀) ∧
        (∀ α₀, ¬ Ω'.PinnablePath α₀ ⟨i, Q ++ .loan :: P ++ .bot :: S⟩) := by
  obtain ⟨x, root, out, Q, u, c, c', τ_s, P, n, τ_b, hget, -, hrK, hwK, hs, hc, -, -, hrc,
    hwP, -, -, -, -, -, rfl⟩ := h
  obtain ⟨-, hwAll, -, -, -⟩ := Env.ActWrapStep.readWrite hrK hwK hs hc hrc hwP
  have hget' : (Ω.update i out).bindings[i]? = some (.named x, out) := by
    rw [Env.bindings_update Ω i out hget]
    exact List.getElem?_set_self (List.getElem?_eq_some_iff.mp hget).1
  have hro : Read out (Q ++ .loan :: P) (.bot (some n) τ_b) := Write.readback hwAll
  have hl' : (Ω.update i out).lookup i = some out := by simp [Env.lookup, hget']
  have hrn : Read out (Q ++ .loan :: P ++ [.bot]) n :=
    hro.append (Read.cons_iff.mpr ⟨n, rfl, .base rfl rfl⟩)
  refine ⟨x, out, Q, P, n, τ_b, hget', hro, .base hl' hrn, fun S => ⟨?_, ?_, ?_⟩⟩
  · exact Env.BCHeaderless.of_bot_mem (by simp)
  · exact fun α₀ => Env.not_insideFoldedNotHiding_of_bot_mem (by simp)
  · intro α₀
    have := Env.not_pinnablePath_of_wrap (α₀ := α₀) (S := S) hget' hro
    simpa using this

/-- **The wrapped borrow keeps its killed form** (R27.13 §1 item 1): when the wrapped node is a
    mutable borrow `MB(ℓ, α₀, α, τ_p_0, τ_p, w)`, the step's Forgettable premise
    (Forgettable-MutableBorrow) is its killed form `kill(Γ^Ω', α) ⊢ w : τ_p`; the same form is
    recorded in the well-formedness of the new `⊥` node
    (`Value.WellFormed.botSome_mutBorrow_killForm`). -/
theorem Env.ActWrapStep.killForm {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {i : Nat}
    {Ω Ω' : Env} (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hhw : Env.HiddenWf Γ Ω)
    (hacyc : Ω.BorrowDepAcyclic) (hcc : Ω.ClosedCycles) (h : Env.ActWrapStep D Δ Γ i Ω Ω') :
    ∃ (x : String) (out : Value) (Q P : PathElems) (n : Value) (τ_b : BC.Ty),
      Ω'.bindings[i]? = some (.named x, out) ∧ Read out (Q ++ .loan :: P) (.bot (some n) τ_b) ∧
      ∀ (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
        n = .mutBorrow ℓ α₀ α τ_p_0 τ_p w → HasType D Δ ((Env.hctx Γ Ω').killOpt α) ∅ w τ_p := by
  obtain ⟨-, -, -, -, -, hb, -, -⟩ := h.reorg hwf hhw hacyc hcc
  obtain ⟨x, root, out, Q, u, c, c', τ_s, P, n, τ_b, hget, -, hrK, hwK, hs, hc, -, -, hrc,
    hwP, -, hforg, -, -, -, rfl⟩ := h
  have hΓ := hb.hctx_eq
  obtain ⟨-, hwAll, -, -, -⟩ := Env.ActWrapStep.readWrite hrK hwK hs hc hrc hwP
  have hget' : (Ω.update i out).bindings[i]? = some (.named x, out) := by
    rw [Env.bindings_update Ω i out hget]
    exact List.getElem?_set_self (List.getElem?_eq_some_iff.mp hget).1
  refine ⟨x, out, Q, P, n, τ_b, hget', Write.readback hwAll, ?_⟩
  intro ℓ α₀ α τ_p_0 τ_p w hn
  subst hn
  rw [hΓ]
  cases hforg with
  | mutBorrow hv hsub _ =>
      simp only [Value.mutBorrow.injEq] at hv
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hv
      exact hsub
  | _ => simp_all

/-- **An activated WRAP of a node holding an open mutable borrow decreases the measure**: the
    wrapped node's open mutable borrows go below the `⊥` (`Write.openMbCount_wrap_lt`). -/
theorem Env.ActWrapStep.openMbCount_lt {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {i : Nat}
    {Ω Ω' : Env} (h : Env.ActWrapStep D Δ Γ i Ω Ω')
    (hmb : ∀ (x : String) (root : Value) (Q P : PathElems) (u c n : Value),
      Ω.bindings[i]? = some (.named x, root) → Read root Q u → u.childAt .loan = some c →
      Read c P n → root.FoldedSpineAlong Q → c.LoanSpineAlong false P →
      ∃ (R : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
        (τ_p_0 τ_p : BC.Ty) (v : Value),
        Read n R (.mutBorrow ℓ α₀ α τ_p_0 τ_p v) ∧ PathElem.bot ∉ R ∧ n.NoVmlAlong R) :
    Ω'.openMbCount < Ω.openMbCount := by
  obtain ⟨x, root, out, Q, u, c, c', τ_s, P, n, τ_b, hget, hQ, hrK, hwK, hs, hc, -, hP, hrc,
    hwP, -, -, -, -, -, rfl⟩ := h
  obtain ⟨hrAll, hwAll, -, -, -⟩ := Env.ActWrapStep.readWrite hrK hwK hs hc hrc hwP
  obtain ⟨R, ℓ, α₀, α, τ_p_0, τ_p, v, hR, hbR, hvR⟩ := hmb x root Q P u c n hget hrK hc hrc hQ hP
  have hb : PathElem.bot ∉ Q ++ .loan :: P := by
    simp only [List.mem_append, List.mem_cons, reduceCtorEq, false_or, not_or]
    exact ⟨hQ.bot_not_mem', (Value.LoanSpineAlong.foldedSpine P hP).bot_not_mem'⟩
  have hvQ : root.NoVmlAlong (Q ++ .loan :: P) :=
    (Value.FoldedSpineAlong.noVml hQ).append hrK
      (Value.NoVmlAlong.cons (fun _ _ _ _ _ he => by subst he; simp [Value.actStored] at hs) hc
        (Value.FoldedSpineAlong.noVml (Value.LoanSpineAlong.foldedSpine P hP)))
  exact Env.openMbCount_update_lt hget (Write.openMbCount_wrap_lt hwAll hrAll hb hvQ hR hbR hvR)

/-- **An activated WRAP in the current frame keeps the FKS-free part of `sim_inv`** (as
    `Env.WrapStepAtDepthF.simInvariantCore`): the BC view of the binding is kept (`u`'s header),
    and so are the unreserved loans (`⊥(some n)` has those of `n`, `Write.resKept_wrap`). -/
theorem Env.ActWrapStep.simInvariantCore {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {i : Nat} {Ω Ω' : Env} (hinv : Env.SimInvariantCore D Δ Γ Ω)
    (h : Env.ActWrapStep D Δ Γ i Ω Ω') (hi : i < Ω.curFrame.bindings.length) :
    Reorg D Δ Γ Ω Γ Ω' ∧ Env.SimInvariantCore D Δ Γ Ω' ∧ Ω'.toBC = Ω.toBC ∧
      Ω'.hidden = Ω.hidden ∧ Ω'.anchors = Ω.anchors := by
  obtain ⟨hr, -, -, -, hto, hb, hh, ha⟩ := h.reorg
    (by simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive)
    hinv.hiddenWf hinv.borrowDepAcyclic hinv.closedCycles
  obtain ⟨x, root, out, Q, u, c, c', τ_s, P, n, τ_b, hget, -, hrK, hwK, hs, hc, -, -, hrc,
    hwP, -, -, -, -, -, rfl⟩ := h
  obtain ⟨-, -, hru, hwu, -⟩ := Env.ActWrapStep.readWrite hrK hwK hs hc hrc hwP
  have hto' : out.toBC = root.toBC := hwK.toBC_congr hrK (Value.actStored_toBC hs c')
  have hres : root.ResKept out := hwK.resKept_of fun r hr' => by
    obtain rfl := hr'.det hrK
    exact Write.resKept_wrap hwu hru
  exact ⟨hr, (Env.RetargetFacts.updateCur hinv.hiddenWf hinv.outerRevealedCovered hget hi hb hh
    hto' hres).simInvariantCore hinv, hto, hh, ha⟩

end BorrowCheck.LLBCA

end
