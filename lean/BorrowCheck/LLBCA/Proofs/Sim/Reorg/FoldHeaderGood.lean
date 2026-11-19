module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldPass
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldDeadRight

/-!
# Kill-good headers of a fold below a stored `⊥` (round m192B, HDR-GOOD)

m187I's lemma (G) (`reports/bc3-wI-m187.md` cp. 4.2: a forgettable ADT type has kill-good headers at
every structural borrow image of every field) and its use by the fold pass's WRAP inside a fold of
activated content (`Env.WrapGuardA_m182B`, branch `hactF`):

* `BC.Forgettable.adt_field_structAt_kill_m187I` — (G), from `BC.Forgettable.forgetHead` and
  `BC.Forgettable.structAt_kill` (BC lemmas, unchanged; this file is LLBCα-side).
* `Value.foldForgettable_of_actBot_m192B` — a fold below the stored `⊥` of an enclosing activated
  node is forgettable NOW: inversion of the activated node's re-check at the `⊥` and descent along
  the forget-recursion path (`BC.Forgettable.forgetAt_descend_m192B`).
* `Value.hdrGood_killTyped_m192B`, `Env.crossKilledKept_of_hdr_m192B`,
  `Env.crossKilledKept_of_actBot_m192B` — (K′) (`Env.CrossKilledKept_m179C`) DERIVED at a crossing
  related by the congruence, live, with a non-hidden initial lifetime.

Proof-only; no rule, invariant conjunct or BC file is changed.
-/

@[expose] public section

namespace BorrowCheck.BC

/-- **(G) (m187I, kernel-checked in `Tests/M187IHeaderGoodScratch.lean`; ported in round m192B)**:
    in a forgettable ADT type, a mutable-borrow type `&β mut (p | c)` read along a structural path
    of a field type (any constructor, any instance `γs` of the existential lifetimes) passes the
    first premise of Forgettable-MutableBorrow: `kill(Γ, β) ⊢ c ≤ p`. From
    `BC.Forgettable.forgetHead` and `BC.Forgettable.structAt_kill`; no BC change. -/
theorem Forgettable.adt_field_structAt_kill_m187I {D : DeclCtx} {Δ : TyVarCtx} (hD : D.WellFormed)
    {Γ : LftCtx} {Α : LftSet} {inside : Bool} {T : String} {αs : List (Option LftVar)}
    {τs : List Ty} (hw : (Ty.adt T αs τs).WellFormed D Δ)
    (hf : Forgettable D Δ Γ Α inside (.adt T αs τs))
    {T_d : TypeDecl} (hT : D.HasTypeDecl T T_d) {n : Nat} {γs : List (Option Lifetime)}
    {τf : Ty} (hτf : τf ∈ T_d.fieldTypesExists n (αs.map LftVar.toFree?) τs γs)
    (hwf : τf.WellFormed D Δ) {R : PathElems} {β : Option LftVar} {p c : Ty}
    (hst : Ty.StructAt τf R (.mutBorrow β p c)) :
    Subtype D Δ (Γ.killOpt (LftVar.toFree? β)) ∅ c p := by
  have hh := hf.forgetHead hD hw
  simp only [ForgetHead] at hh
  exact Forgettable.structAt_kill hD hst rfl hwf (hh T_d hT n γs τf hτf)

/-- Forgettability descends along `Ty.ForgetAt` (each step by `BC.Forgettable.forgetHead`; the
    index and the `inside` flag change on the way). -/
theorem Forgettable.forgetAt_descend_m192B {D : DeclCtx} {Δ : TyVarCtx} (hD : D.WellFormed) :
    ∀ {u m}, Ty.ForgetAt u m → ∀ {Γ : LftCtx} {Α : LftSet} {inside : Bool},
      u.WellFormed D Δ → Forgettable D Δ Γ Α inside u →
      m.WellFormed D Δ ∧ ∃ Α' inside', Forgettable D Δ Γ Α' inside' m := by
  intro u m h
  induction h with
  | nil =>
      intro Γ Α inside hw hf
      exact ⟨hw, Α, inside, hf⟩
  | box _ ih =>
      intro Γ Α inside hw hf
      have hh := hf.forgetHead hD hw
      simp only [ForgetHead] at hh
      exact ih (Ty.WellFormed.box_iff.mp hw) hh
  | tuple hmem _ ih =>
      intro Γ Α inside hw hf
      have hh := hf.forgetHead hD hw
      simp only [ForgetHead] at hh
      exact ih (Ty.WellFormed.tuple_iff.mp hw _ hmem) (hh _ hmem)
  | cons hmem _ ih =>
      intro Γ Α inside hw hf
      have hh := hf.forgetHead hD hw
      simp only [ForgetHead] at hh
      exact ih ((Ty.WellFormed.cons_iff.mp hw).2.2 _ hmem) (hh _ hmem)
  | mutBorrow _ ih =>
      intro Γ Α inside hw hf
      have hh := hf.forgetHead hD hw
      simp only [ForgetHead] at hh
      exact ih (And.left (And.right (And.right (Ty.WellFormed.mutBorrow_iff.mp hw)))) (And.right hh)
  | mutLoan _ ih =>
      intro Γ Α inside hw hf
      have hh := hf.forgetHead hD hw
      simp only [ForgetHead] at hh
      exact ih (And.left (Ty.WellFormed.mutLoan_iff.mp hw)) (And.left (And.right hh))
  | shrLoan _ ih =>
      intro Γ Α inside hw hf
      have hh := hf.forgetHead hD hw
      simp only [ForgetHead] at hh
      exact ih (And.left (Ty.WellFormed.shrLoan_iff.mp hw)) (And.left (And.right hh))

/-- Killing a shorter lifetime is weaker than killing a longer one: `β ≤ a` gives
    `kill(Γ, β) ≤ kill(Γ, a)` (in `kill(Γ, a)` the lifetime `β` is already dead). -/
theorem Ctx.Le.killOpt_of_le_m192B {Γ : LftCtx} {β : Option Lifetime} {a : Lifetime}
    (h : LftLe Γ β (some a)) : Ctx.Le (Γ.killOpt β) (Γ.killOpt (some a)) := by
  have hdead : LftDead (Γ.killOpt (some a)) β :=
    LftDead.leDead (LftDead.killed Γ (some a)) (h.kill_mono (some a))
  have h₁ := (Ctx.Le.kill_self Γ (some a)).kill β
  rw [LftCtx.kill_eq_of_dead hdead] at h₁
  exact h₁

/-- A lifetime below a killed one is dead. -/
theorem LftDead.of_le_killed_m192B {Γ : LftCtx} {x : Option Lifetime} {a : Lifetime}
    (h : LftLe Γ x (some a)) : LftDead (Γ.killOpt (some a)) x :=
  LftDead.leDead (LftDead.killed Γ (some a)) (h.kill_mono (some a))

end BorrowCheck.BC

namespace BorrowCheck.LLBCA

/-- `PathElems.toBCS` distributes over `++` (copy of `PathElems.toBCS_append_fpn`, which is not
    upstream of the fold pass's WRAP). -/
theorem PathElems.toBCS_append_m192B :
    ∀ (P R : PathElems), PathElems.toBCS (P ++ R) = PathElems.toBCS P ++ PathElems.toBCS R
  | [], _ => rfl
  | e :: P, R => by
      cases e with
      | field i => simp only [List.cons_append, PathElems.toBCS, PathElems.toBCS_append_m192B P R]
      | var | deref | loan | cycle | bot | ifThenElse =>
          simp only [List.cons_append, PathElems.toBCS, PathElems.toBCS_append_m192B P R]


/-- **The new content of a crossed borrow at a kill-good image** (round m192B; the kill-context
    variant of `Value.DrCrossGood_m19w3.hasType`): a mutable borrow of the new field `f'` read at
    the structural `P₁`, related to the field type `τf` by the congruence (no Dead-Right crossing;
    the type is structural one step below it, `hext`), whose image `&β mut (Pt | Cc)` is kill-good
    (`hG`, from (G)), has its content typed at its promise in every context killed at a lifetime
    `c` above its view `a`: `β ≤ a ≤ c`, so `kill(β) ≤ kill(c)`, and the index of the content's
    re-check (lifetimes below `a`) is dead in `kill(c)`. -/
theorem Value.hdrGood_killTyped_m192B {D : BC.DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Θ : BC.LftCtx} {Α : BC.LftSet} {f' : Value} {τf : BC.Ty}
    (hwf : f'.toBC.WellFormed D Δ.toBC) (hre : BC.Subtype D Δ.toBC Θ Α f'.toBC τf)
    {P₁ : PathElems} {ℓ : LoanId} {α₀ a : Lifetime} {τ_p_0 τ_p : BC.Ty} {w' : Value}
    (hr : Read f' P₁ (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w')) (hS : f'.StructAlong P₁)
    (hext : ∃ (R : BC.PathElems) (m : BC.Ty),
      BC.Ty.StructAt τf (PathElems.toBCS P₁ ++ .deref :: R) m)
    (hnDR : ¬ BC.SubtypeTF.DeadRightAlong D Δ.toBC Θ Α f'.toBC τf
      (PathElems.toBCS P₁ ++ [.deref]))
    (hG : ∀ (β : Option Lifetime) (Pt Cc : BC.Ty),
      BC.Ty.StructAt τf (PathElems.toBCS P₁) (.mutBorrow β Pt Cc) →
      BC.Subtype D Δ.toBC (Θ.killOpt β) ∅ Cc Pt)
    {c : Lifetime} (hac : BC.LftLe Θ (some a) (some c)) :
    HasType D Δ (Θ.killOpt (some c)) ∅ w' τ_p := by
  have hu := Read.structAt_toBC hr hS
  simp only [Value.toBC] at hu
  have htf := BC.Subtype.toTransFree hD hwf hre
  have hnode : ∃ (β : Option Lifetime) (Pt Cc : BC.Ty),
      BC.Ty.StructAt τf (PathElems.toBCS P₁) (.mutBorrow β Pt Cc) ∧
      BC.LftLe Θ β (some a) ∧ BC.SubtypeTF D Δ.toBC Θ ∅ Pt τ_p ∧
      BC.SubtypeTF D Δ.toBC Θ (BC.LftSet.filterLe Θ (some a)
        (BC.Ty.alphaS Θ Α f'.toBC (PathElems.toBCS P₁))) w'.toBC Cc := by
    rcases BC.SubtypeTF.structPath_inv hu hwf htf with ⟨τu, hst', hsub, -⟩ |
        ⟨Q₁, e, Q₂, τ₁, hQ, hst₁, hn⟩ | hdr
    · have hhead : τu.StructHead := by
        obtain ⟨R, m, hm⟩ := hext
        exact hm.prefix_structHead hst'
      cases hsub with
      | refl he =>
          subst he
          exact ⟨some a, τ_p, w'.toBC, hst', .refl, .refl rfl, .refl rfl⟩
      | mutBorrow h0 h1 hge hp hc _ =>
          simp only [BC.Ty.mutBorrow.injEq, BC.LftVar.monadLift_eq_ofOpt,
            BC.LftVar.ofOpt_inj] at h0
          obtain ⟨rfl, rfl, rfl⟩ := h0
          subst h1
          exact ⟨_, _, _, hst', hge, hp, hc⟩
      | mutBorrowDeadRight h1 hd _ _ _ =>
          subst h1
          by_cases hcg : ∃ (β : Option Lifetime) (Pt Cc : BC.Ty),
              BC.Ty.StructAt τf (PathElems.toBCS P₁) (.mutBorrow β Pt Cc) ∧
              (BC.LftGe Θ (some a) β ∧ BC.SubtypeTF D Δ.toBC Θ ∅ Pt τ_p ∧
                BC.SubtypeTF D Δ.toBC Θ (BC.LftSet.filterLe Θ (some a)
                  (BC.Ty.alphaS Θ Α f'.toBC (PathElems.toBCS P₁))) w'.toBC Cc ∧
                BC.Ty.WellFormed D Δ.toBC Pt)
          · obtain ⟨β, Pt, Cc, h₁, h₂, h₃, h₄, -⟩ := hcg
            exact ⟨β, Pt, Cc, h₁, h₂, h₃, h₄⟩
          · exact absurd ⟨PathElems.toBCS P₁, [], some a, _, τ_p, w'.toBC, _, _, rfl, hu, hst',
              hd, fun h => hcg ⟨_, _, _, hst', h⟩⟩ hnDR
      | _ => simp_all [BC.Ty.StructHead]
    · obtain ⟨R, m, hm⟩ := hext
      rw [hQ, List.append_assoc] at hm
      exact absurd (hm.prefix_structHead hst₁) hn
    · exact absurd (BC.SubtypeTF.DeadRightAlong.snoc_m19w3 hdr) hnDR
  obtain ⟨β, Pt, Cc, hst, hβa, hp, hc⟩ := hnode
  have hle : BC.Ctx.Le Θ (Θ.killOpt (some c)) := BC.Ctx.Le.kill_self Θ (some c)
  have hkill : BC.Ctx.Le (Θ.killOpt β) (Θ.killOpt (some c)) :=
    BC.Ctx.Le.killOpt_of_le_m192B (.trans hβa hac)
  have h₁ := (hc.toSubtype).mono hle
  have h₂ : BC.Subtype D Δ.toBC (Θ.killOpt (some c)) ∅ Cc τ_p :=
    .trans ((hG β Pt Cc hst).mono hkill) ((hp.toSubtype).mono hle)
  refine (BC.SubtypeM.trans h₁ (h₂.mono_alpha (Finset.empty_subset _))).change_alpha
    fun x hx => .inr ?_
  simp only [BC.LftSet.filterLe, Finset.mem_image, Finset.mem_filter] at hx
  obtain ⟨γ, ⟨-, hγa, -⟩, rfl⟩ := hx
  exact BC.LftDead.of_le_killed_m192B (.trans hγa hac)

/-- An activated node's content re-checks against its stored type (its well-formedness). -/
theorem Value.WellFormed.actStored_m192B {D : BC.DeclCtx} {Δ : TyVarCtx} {Θ : BC.LftCtx}
    {Α : BC.LftSet} {ad : Bool} {u c : Value} {τ_s : BC.Ty} (hw : u.WellFormed D Δ Θ Α ad)
    (hs : u.actStored = some τ_s) (hc : u.childAt .loan = some c) :
    c.WellFormed D Δ Θ Α ad ∧ BC.Subtype D Δ.toBC Θ Α c.toBC τ_s := by
  cases u with
  | activatedResBorrow α τ_p β τ_f v =>
      simp only [Value.actStored, Option.some.injEq] at hs
      simp only [Value.childAt, Option.some.injEq] at hc
      subst hs hc
      obtain ⟨-, hwc, hty⟩ := hw
      exact ⟨hwc, hty⟩
  | activatedResLoan α τ_p τ_c β τ_f v =>
      simp only [Value.actStored, Option.some.injEq] at hs
      simp only [Value.childAt, Option.some.injEq] at hc
      subst hs hc
      obtain ⟨-, -, hwc, hty⟩ := hw
      exact ⟨hwc, hty⟩
  | _ => simp [Value.actStored] at hs

/-- **(iii) A fold below the stored `⊥` of an enclosing activated node is forgettable** (its BC
    view, in `Θ`): inversion of the activated node's re-check at the `⊥`
    (`BC.SubtypeTF.at_bot_alpha_or_deadRight`, `BC.SubtypeTF.forgettable_of_forgetAt_m169A`) and
    descent along the forget-recursion path (`BC.Forgettable.forgetAt_descend_m192B`). -/
theorem Value.foldForgettable_of_actBot_m192B {D : BC.DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Θ : BC.LftCtx} {root : Value} (hwfR : root.WellFormed D Δ Θ ∅)
    {Q_a R₁ R₂ : PathElems} {u_a c_a σ K : Value} {τ_s A : BC.Ty}
    (hsp : root.FoldedSpineAlong Q_a) (hra : Read root Q_a u_a)
    (hs : u_a.actStored = some τ_s) (hc : u_a.childAt .loan = some c_a)
    (hsR : c_a.StructAlong R₁) (hrσ : Read c_a R₁ σ) (hfR : σ.ForgetRecAlong R₂)
    (hrK : Read σ R₂ K)
    (hK : ∃ T n h τs vs ηs ζ φ, K = .adt T n false h τs vs ηs ζ φ)
    (hbot : BC.Ty.StructAt τ_s (PathElems.toBCS R₁) (.bot A))
    (hnd : ¬ BC.SubtypeTF.DeadRightAlong D Δ.toBC Θ (Value.alphaAt Θ ∅ root Q_a) c_a.toBC τ_s
      (PathElems.toBCS R₁)) :
    K.toBC.WellFormed D Δ.toBC ∧ ∃ Α' ins, BC.Forgettable D Δ.toBC Θ Α' ins K.toBC := by
  have hwa := Value.WellFormed.read_at_spine hra hwfR hsp
  obtain ⟨hwc, hsub⟩ := hwa.actStored_m192B hs hc
  have hcwf : c_a.toBC.WellFormed D Δ.toBC := (hwc.weak hD).toBCWF
  have hσ := Read.structAt_toBC hrσ hsR
  have htf : BC.SubtypeTF D Δ.toBC Θ
      (BC.Ty.alphaS Θ (Value.alphaAt Θ ∅ root Q_a) c_a.toBC (PathElems.toBCS R₁)) σ.toBC
      (.bot A) := by
    rcases BC.SubtypeTF.at_bot_alpha_or_deadRight hσ hcwf (hsub.toTransFree hD hcwf) hbot with
      h | hdr
    · exact h
    · exact absurd hdr hnd
  have hfa := Read.forgetAt_toBC hrK hfR
  have hshape : (∃ β p c, K.toBC = .mutBorrow β p c) ∨ ∃ T' αs' τs', K.toBC = .adt T' αs' τs' := by
    obtain ⟨T, n, h, τs, vs, ηs, ζ, φ, rfl⟩ := hK
    cases h with
    | none => exact .inr ⟨_, _, _, by rw [Value.toBC]⟩
    | some hd =>
        obtain ⟨a₁, a₂⟩ := hd
        exact .inr ⟨_, _, _, by rw [Value.toBC]⟩
  have hforgσ := BC.SubtypeTF.forgettable_of_forgetAt_m169A hfa hshape htf
  exact BC.Forgettable.forgetAt_descend_m192B hD hfa (hσ.wellFormed hcwf) hforgσ

/-- A write keeps the structural nodes along its own path. -/
theorem Write.structAlong_m192B {v : Value} {P : PathElems} {x v' : Value}
    (h : Write v P x v') : v.StructAlong P → v'.StructAlong P := by
  induction h with
  | base hP _ =>
      intro _
      subst hP
      trivial
  | derefBox hv hP ho _ ih =>
      intro hs
      subst hv hP ho
      exact ih hs
  | derefMutBorrow hv hP ho _ ih =>
      intro hs
      subst hv hP ho
      exact ih hs
  | fieldTuple hv hi hP ho hw ih =>
      intro hs
      subst hv hP ho
      obtain ⟨u, hu, hsu⟩ := hs
      rw [hi] at hu
      cases hu
      exact ⟨_, List.getElem?_set_self (Exists.fst (List.getElem?_eq_some_iff.mp hi)), ih hsu⟩
  | @fieldAdt _ _ _ _ _ _ _ cons _ _ _ _ _ _ _ _ _ hv hi hP ho hw ih =>
      intro hs
      subst hv hP ho
      cases cons with
      | false => exact (show False from hs).elim
      | true =>
          obtain ⟨u, hu, hsu⟩ := hs
          rw [hi] at hu
          cases hu
          exact ⟨_, List.getElem?_set_self (Exists.fst (List.getElem?_eq_some_iff.mp hi)), ih hsu⟩
  | _ =>
      intro hs
      subst_vars
      simp [Value.StructAlong] at hs

/-- **(K′) from a kill-good header** (round m192B, (ii) of m187I's HDR-GOOD): for a `⊥`-wrap at
    `Q` in the field `k` of a folded value `K` whose BC view is forgettable, every crossed borrow
    that is live, with a non-hidden `α₀`, and crossed by the congruence (no Dead-Right crossing of
    the new field's re-check at it) keeps its two kill-step typings: (G)
    (`BC.Forgettable.adt_field_structAt_kill_m187I`) makes its image kill-good, and the new
    content is typed at its promise in both killed contexts (`Value.hdrGood_killTyped_m192B`). -/
theorem Env.crossKilledKept_of_hdr_m192B {D : BC.DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ₀ : BC.LftCtx} {Ω : Env} {Α : BC.LftSet} {T : String} {n : Nat}
    {αs : List (Option Lifetime)} {τs : List BC.Ty} {ηs : List Lifetime} {T_d : BC.TypeDecl}
    {k : Nat} (hT : D.HasTypeDecl T T_d)
    (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length)
    (hwK : (BC.Ty.adt T (αs.map BC.LftVar.ofOpt) τs).WellFormed D Δ.toBC)
    (hfK : ∃ Α' ins, BC.Forgettable D Δ.toBC (Env.hctx Γ₀ Ω) Α' ins
      (.adt T (αs.map BC.LftVar.ofOpt) τs))
    (hτkwf : (T_d.fieldTypesExists n αs τs (ηs.map some))[k].WellFormed D Δ.toBC)
    {f f' u : Value} {Q : PathElems} {τ_b A : BC.Ty}
    (hwf : f.WellFormed D Δ (Env.hctx Γ₀ Ω) Α) (hsQ : f.StructAlong Q)
    (hwP : Write f Q (.bot (some u) τ_b) f')
    (hbot : BC.Ty.StructAt (T_d.fieldTypesExists n αs τs (ηs.map some))[k] (PathElems.toBCS Q)
      (.bot A))
    (hwf' : f'.toBC.WellFormed D Δ.toBC)
    (hre : BC.Subtype D Δ.toBC (Env.hctx Γ₀ Ω) Α f'.toBC
      (T_d.fieldTypesExists n αs τs (ηs.map some))[k])
    (htest : ∀ (P₁ P₂ : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
      (τ_p_0 τ_p : BC.Ty) (w : Value), Q = P₁ ++ .deref :: P₂ →
      Read f P₁ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
      α₀ ∉ Ω.hidden ∧ (∃ a, α = some a) ∧
        ¬ BC.SubtypeTF.DeadRightAlong D Δ.toBC (Env.hctx Γ₀ Ω) Α f'.toBC
          (T_d.fieldTypesExists n αs τs (ηs.map some))[k] (PathElems.toBCS P₁ ++ [.deref])) :
    Env.CrossKilledKept_m179C D Δ Γ₀ Ω f f' Q := by
  intro P₁ P₂ ℓ α₀ α τ_p_0 τ_p w w' hPe h₁ h₂
  obtain ⟨hh, ⟨a, rfl⟩, hnDR⟩ := htest P₁ P₂ ℓ α₀ α τ_p_0 τ_p w hPe h₁
  subst hPe
  have hs₁ : f.StructAlong P₁ := Value.StructAlong.prefix_fdr hsQ h₁
  obtain ⟨v₁, v₁', -, -, hwo⟩ := Write.split hwP
  have hs₁' : f'.StructAlong P₁ := Write.structAlong_m192B hwo hs₁
  /- the borrow's local well-formedness: its view is below its initial lifetime -/
  have hwb := Value.WellFormed.read_at_spine h₁ hwf (Value.StructAlong.foldedSpine P₁ hs₁)
  have hle : BC.LftLe (Env.hctx Γ₀ Ω) (some a) (some α₀) := And.left hwb
  /- (G) at the field type -/
  have hG : ∀ (β : Option Lifetime) (Pt Cc : BC.Ty),
      BC.Ty.StructAt (T_d.fieldTypesExists n αs τs (ηs.map some))[k] (PathElems.toBCS P₁)
        (.mutBorrow β Pt Cc) →
      BC.Subtype D Δ.toBC ((Env.hctx Γ₀ Ω).killOpt β) ∅ Cc Pt := by
    intro β Pt Cc hst
    obtain ⟨Α', ins, hf⟩ := hfK
    have hmem : (T_d.fieldTypesExists n αs τs (ηs.map some))[k] ∈
        T_d.fieldTypesExists n ((αs.map BC.LftVar.ofOpt).map BC.LftVar.toFree?) τs
          (ηs.map some) := by
      simp only [List.map_map, Function.comp_def, BC.LftVar.toFree?_ofOpt, List.map_id']
      exact List.getElem_mem hk'
    have h := BC.Forgettable.adt_field_structAt_kill_m187I hD hwK hf hT hmem hτkwf hst
    simpa only [BC.LftVar.monadLift_eq_ofOpt, BC.LftVar.toFree?_ofOpt] using h
  have hext : ∃ (R : BC.PathElems) (m : BC.Ty),
      BC.Ty.StructAt (T_d.fieldTypesExists n αs τs (ηs.map some))[k]
        (PathElems.toBCS P₁ ++ .deref :: R) m := by
    refine ⟨PathElems.toBCS P₂, .bot A, ?_⟩
    have h := hbot
    rw [PathElems.toBCS_append_m192B] at h
    exact h
  refine ⟨hh, ⟨a, rfl⟩, fun _ => Value.hdrGood_killTyped_m192B hD hwf' hre h₂ hs₁' hext hnDR hG hle,
    fun a' ha' _ => ?_⟩
  cases ha'
  exact Value.hdrGood_killTyped_m192B hD hwf' hre h₂ hs₁' hext hnDR hG .refl

/-- The BC view of an unanchored folded value (copy of `Value.toBC_folded`, which is downstream). -/
theorem Value.toBC_folded_m192B {T : String} {n : Nat} {αs : List (Option Lifetime)} {θ : BC.Ty}
    {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {φ : Bool} :
    (Value.adt T n false (some (αs, θ)) τs vs ηs none φ).toBC =
      BC.Ty.adt T (αs.map BC.LftVar.ofOpt) τs := by
  simp only [Value.toBC, BC.Ty.adt.injEq, true_and, and_true]
  induction αs with
  | nil => rfl
  | cons a l ih =>
      simp only [List.map_cons] at ih ⊢
      rw [← ih]
      simp

/-- **(K′) derived for the WRAP inside a fold of activated content, below the stored `⊥` of the
    enclosing activated node** (round m192B, HDR-GOOD (iii) of `reports/bc3-wI-m187.md`): the fold's
    BC view is forgettable by the activated node's re-check (`Value.foldForgettable_of_actBot_m192B`,
    the chain m187I argued and left unassembled), and then (G) gives (K′) at every crossing that
    passes the shape tests (`Env.crossKilledKept_of_hdr_m192B`). -/
theorem Env.crossKilledKept_of_actBot_m192B {D : BC.DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ₀ : BC.LftCtx} {Ω : Env} {root : Value} (hwfR : root.WellFormed D Δ (Env.hctx Γ₀ Ω) ∅)
    {Q₀ : PathElems} (hspine : root.FoldedSpineAlong Q₀) {T : String} {n : Nat}
    {αs : List (Option Lifetime)} {θ₀ : BC.Ty} {τs : List BC.Ty} {vs : List Value}
    {ηs : List Lifetime} {φ : Bool}
    (hK : Read root Q₀ (.adt T n false (some (αs, θ₀)) τs vs ηs none φ))
    (hwK : (Value.adt T n false (some (αs, θ₀)) τs vs ηs none φ).WellFormed D Δ
      (Env.hctx Γ₀ Ω) (Value.alphaAt (Env.hctx Γ₀ Ω) ∅ root Q₀))
    {T_d : BC.TypeDecl} {k : Nat} (hT : D.HasTypeDecl T T_d) (hk : k < vs.length)
    (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length)
    (hτkwf : (T_d.fieldTypesExists n αs τs (ηs.map some))[k].WellFormed D Δ.toBC)
    {f' u : Value} {Q : PathElems} {τ_b A : BC.Ty} (hsQ : vs[k].StructAlong Q)
    (hwP : Write vs[k] Q (.bot (some u) τ_b) f')
    (hbot : BC.Ty.StructAt (T_d.fieldTypesExists n αs τs (ηs.map some))[k] (PathElems.toBCS Q)
      (.bot A))
    (hwf' : f'.toBC.WellFormed D Δ.toBC)
    (hre : BC.Subtype D Δ.toBC (Env.hctx Γ₀ Ω) (Value.alphaAt (Env.hctx Γ₀ Ω) ∅ root Q₀) f'.toBC
      (T_d.fieldTypesExists n αs τs (ηs.map some))[k])
    (hab : Env.ActBotAbove_m192B D Δ (Env.hctx Γ₀ Ω) root Q₀)
    (htest : Env.CrossHdrTest_m192B D Δ (Env.hctx Γ₀ Ω) (Value.alphaAt (Env.hctx Γ₀ Ω) ∅ root Q₀)
      Ω vs[k] f' (T_d.fieldTypesExists n αs τs (ηs.map some))[k] Q) :
    Env.CrossKilledKept_m179C D Δ Γ₀ Ω vs[k] f' Q := by
  obtain ⟨Q_a, R₁, R₂, u_a, c_a, σ, τ_s, A', rfl, hra, hs, hc, hsR, hrσ, hfR, hbotS, hnd⟩ := hab
  have hsp : root.FoldedSpineAlong Q_a := Value.FoldedSpineAlong.of_append_m21 hspine
  /- the fold is read at `R₂` below `σ` -/
  have hrK : Read σ R₂ (.adt T n false (some (αs, θ₀)) τs vs ηs none φ) := by
    obtain ⟨u', hu', hrest⟩ := Read.split hK
    cases Read.det hu' hra
    obtain ⟨c', hc', hcr⟩ := Read.cons_iff.mp hrest
    rw [hc] at hc'
    cases hc'
    obtain ⟨σ', hσ', hσr⟩ := Read.split hcr
    cases Read.det hσ' hrσ
    exact hσr
  obtain ⟨hwKbc, hfK⟩ := Value.foldForgettable_of_actBot_m192B hD hwfR hsp hra hs hc hsR hrσ hfR
    hrK ⟨_, _, _, _, _, _, _, _, rfl⟩ hbotS hnd
  rw [Value.toBC_folded_m192B] at hwKbc hfK
  exact Env.crossKilledKept_of_hdr_m192B hD hT hk' hwKbc hfK hτkwf (hwK.foldedField hk).1 hsQ hwP
    hbot hwf' hre htest

end BorrowCheck.LLBCA

end
