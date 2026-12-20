module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldHval
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldAnchorPath
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.FoldPassBad
public import BorrowCheck.LLBCA.Proofs.Sim.Call.FnPtrCollapseHctx
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.AnchorFree
public import BorrowCheck.BC.Proofs.EndableFolded

/-!
# NORM of the fold pass at the folded value's own index (#15, cases (a)/(b))

`reports/bc3-inv-fp1326-residues.md` §1.3 (*index collapse*), R27.13 §1 item 2. The pass's NORM of
`M = MB(ℓ, α₀, some a, …)` below the field `k` of a folded value `K`, along a structural path,
re-checks the field against `K`'s field type **at `K`'s own well-formedness index**, with no
`∅`-typing of the fields (`Env.FoldedFieldsAtEmpty` is not needed): it suffices that

* the target region `β` at `M`'s position in the field type is not `NormBad` for `a`, which makes
  `&∅ mut ≤ &β mut` hold (`β ≤ a` and `β` not bad: `β` dead), and
* no member of the index is `NormBad` for `a`, which makes the filter below `a` of the content's
  index dead, so the content re-checks at `filterLe(∅, ·) = ∅`.

Proof-only; no rule or invariant changes.
-/

@[expose] public section

namespace BorrowCheck.BC

/-- `NormIdxOK` is kept along a structural path (the index only shrinks, `NormIdxOK.filterLe`). -/
theorem NormIdxOK.alphaS {Θ₀ Θ : LftCtx} {a : Lifetime} (hΘ : CtxBelow Θ₀ Θ) :
    ∀ {σ Q u}, Ty.StructAt σ Q u → ∀ {Α : LftSet}, NormIdxOK Θ₀ a Α →
      NormIdxOK Θ₀ a (Ty.alphaS Θ Α σ Q) := by
  intro σ Q u hσ
  induction hσ with
  | nil => intro Α h; simpa only [Ty.alphaS] using h
  | box _ ih => intro Α h; simpa only [Ty.alphaS] using ih h
  | tuple hget _ ih => intro Α h; simpa only [Ty.alphaS, hget] using ih h
  | cons hget _ ih => intro Α h; simpa only [Ty.alphaS, hget] using ih h
  | mutBorrow _ ih => intro Α h; simpa only [Ty.alphaS] using ih (h.filterLe hΘ _)


/-- **NORM's leaf with a safe target region and a safe index**: `&a mut (τ_p | τ_c) ≤ &β mut …`
    gives `&∅ mut (τ_p | τ_c) ≤ &β mut …` when `β` is not bad (so dead, as `β ≤ a`) and the index
    has no bad member (so the filter below `a` is dead) — unless the two borrows are related only by
    Subtype-MutableBorrow-Dead-Right (`OnlyDeadRight`, second outcome; round m4). That outcome is
    not a NORM: `&∅ mut (τ_p | τ_c)` need not be forgettable (F-NORM, CEX-N of
    `reports/bc3-atk-fnorm.md`), and the pass rewrites the borrow into a dead borrow instead
    (DEAD-RIGHT-F, `Reorg/FoldDeadRight.lean`). -/
theorem SubtypeTF.mutBorrow_none_of_normOK {D : DeclCtx} {Δ : TyVarCtx} {Θ₀ Θ : LftCtx}
    {Α : LftSet} {a : Lifetime} {β : Option Lifetime} {τ_p τ_c τ'_p τ'_c : Ty}
    (h : SubtypeTF D Δ Θ Α (.mutBorrow (some a : Option Lifetime) τ_p τ_c)
      (.mutBorrow β τ'_p τ'_c))
    (hΘ : CtxBelow Θ₀ Θ) (hβ : ∀ x, β = some x → ¬ NormBad Θ₀ a (some x))
    (hΑ : NormIdxOK Θ₀ a Α) (hwf : τ_p.WellFormed D Δ) :
    SubtypeTF D Δ Θ Α (.mutBorrow (none : Option Lifetime) τ_p τ_c) (.mutBorrow β τ'_p τ'_c) ∨
      SubtypeTF.OnlyDeadRight D Δ Θ Α (some a) β τ_p τ_c τ'_p τ'_c := by
  cases h with
  | refl he =>
      simp only [Ty.mutBorrow.injEq] at he
      obtain ⟨e, rfl, rfl⟩ := he
      have e' := congrArg LftVar.toFree? e
      simp only [LftVar.monadLift_eq_ofOpt, LftVar.toFree?_ofOpt] at e'
      subst e'
      exact .inl (.mutBorrow rfl rfl (.deadLe (hΘ.dead_of_tgt (.reflOld rfl) hβ)) (.refl rfl)
        (.refl rfl) hwf)
  | mutBorrow h0 h1 hge hp hc hwfp =>
      simp only [Ty.mutBorrow.injEq] at h0 h1
      obtain ⟨e0, rfl, rfl⟩ := h0
      obtain ⟨e1, rfl, rfl⟩ := h1
      have e0' := congrArg LftVar.toFree? e0
      simp only [LftVar.monadLift_eq_ofOpt, LftVar.toFree?_ofOpt] at e0'
      subst e0'
      have e1' := congrArg LftVar.toFree? e1
      simp only [LftVar.monadLift_eq_ofOpt, LftVar.toFree?_ofOpt] at e1'
      subst e1'
      exact .inl (.mutBorrow rfl rfl (.deadLe (hΘ.dead_of_tgt hge hβ)) hp
        (hc.retarget_alpha fun γ hγ => .inl (hΑ.filterLe_a hΘ γ hγ)) hwfp)
  | mutBorrowDeadRight h1 hd _ _ _ =>
      simp only [Ty.mutBorrow.injEq] at h1
      obtain ⟨e1, rfl, rfl⟩ := h1
      have e1' := congrArg LftVar.toFree? e1
      simp only [LftVar.monadLift_eq_ofOpt, LftVar.toFree?_ofOpt] at e1'
      subst e1'
      by_cases hcg : LftGe Θ (some a) β ∧ SubtypeTF D Δ Θ ∅ τ'_p τ_p ∧
          SubtypeTF D Δ Θ (LftSet.filterLe Θ (some a) Α) τ_c τ'_c ∧ τ'_p.WellFormed D Δ
      · obtain ⟨hge, hp, hc, hwfp⟩ := hcg
        exact .inl (.mutBorrow rfl rfl (.deadLe (hΘ.dead_of_tgt hge hβ)) hp
          (hc.retarget_alpha fun γ hγ => .inl (hΑ.filterLe_a hΘ γ hγ)) hwfp)
      · exact .inr ⟨hd, hcg⟩
  | _ => simp only [reduceCtorEq] at *

/-- **NORM below a structural path with a safe target region and a safe index** (index
    collapse, `reports/bc3-inv-fp1326-residues.md` §1.3): the re-check holds at the original index
    `Α`, in every context `Θ` below `Θ₀` — or (round m4) the field typing crosses, at the borrow
    itself or above it, a mutable borrow related to the target only by
    Subtype-MutableBorrow-Dead-Right (`DeadRightAlong` at `Q ++ [deref]`), where NORM is not a
    re-check (#30/#31 of `reports/bc3-inv-deadright.md`, FALSE by CEX-N) and the pass uses
    DEAD-RIGHT-F instead. -/
theorem SubtypeTF.replace_norm_struct_ok {D : DeclCtx} {Δ : TyVarCtx} {Θ₀ Θ : LftCtx}
    {Α : LftSet} {a : Lifetime} {σ σ' τ τ_p τ_c τ'_p τ'_c : Ty} {Q : PathElems}
    {β : Option Lifetime}
    (hσQ : Ty.StructAt σ Q (.mutBorrow (some a : Option Lifetime) τ_p τ_c))
    (hwfσ : σ.WellFormed D Δ) (h : SubtypeTF D Δ Θ Α σ τ)
    (hτQ : Ty.StructAt τ Q (.mutBorrow β τ'_p τ'_c)) (hΘ : CtxBelow Θ₀ Θ)
    (hβ : ∀ x, β = some x → ¬ NormBad Θ₀ a (some x)) (hΑ : NormIdxOK Θ₀ a Α)
    (hrep : Ty.ReplaceAt σ Q (.mutBorrow (some a : Option Lifetime) τ_p τ_c)
      (.mutBorrow (none : Option Lifetime) τ_p τ_c) σ') :
    SubtypeTF D Δ Θ Α σ' τ ∨ SubtypeTF.DeadRightAlong D Δ Θ Α σ τ (Q ++ [.deref]) := by
  have hwfu := hσQ.wellFormed hwfσ
  rcases SubtypeTF.structPath_inv hσQ hwfσ h with ⟨τu, hst, hsub, hc⟩ |
      ⟨Q₁, e, Q₂, τ₁, hQ, hst, hn⟩ | hdr
  · cases hst.det hτQ
    rcases mutBorrow_none_of_normOK hsub hΘ hβ (NormIdxOK.alphaS hΘ hσQ hΑ)
        (Ty.WellFormed.mutBorrow_iff.mp hwfu).2.1 with hleaf | hodr
    · exact .inl (hc _ _ hrep hleaf)
    · exact .inr ⟨Q, [], some a, β, τ_p, τ_c, τ'_p, τ'_c, rfl, hσQ, hτQ, hodr⟩
  · subst hQ
    exact absurd (hτQ.prefix_structHead hst) hn
  · obtain ⟨Q₁, Q₂, α', β', p, c, p', c', rfl, h₁, h₂, h₃⟩ := hdr
    exact .inr ⟨Q₁, Q₂ ++ [.deref], α', β', p, c, p', c', by simp, h₁, h₂, h₃⟩

end BorrowCheck.BC

namespace BorrowCheck.LLBCA

/-- The BC image of a path is taken element-wise. -/
theorem PathElems.toBCS_append_fpn :
    ∀ (P R : PathElems), PathElems.toBCS (P ++ R) = PathElems.toBCS P ++ PathElems.toBCS R
  | [], _ => rfl
  | e :: P, R => by
      cases e with
      | field i => simp only [List.cons_append, PathElems.toBCS, PathElems.toBCS_append_fpn P R]
      | var | deref | loan | cycle | bot | ifThenElse =>
          simp only [List.cons_append, PathElems.toBCS, PathElems.toBCS_append_fpn P R]

/-- **NORM applies directly at a safe target region, at the folded value's own index**
    (`reports/bc3-inv-fp1326-residues.md` §1.3, cases (a)/(b) of #15): the field with the borrow at
    `∅` re-checks against the field type at the index of the field typing (`Value.alphaAt Γh ∅ root
    Q₀`), given that this index has no member bad for the view `a` and that the field type's region
    at the borrow is not bad (`BC.SubtypeTF.replace_norm_struct_ok`) — or (round m4) the field
    typing crosses, at the borrow or above it, a mutable borrow related to the field type only by
    Subtype-MutableBorrow-Dead-Right (the borrow's path extended by `deref`; the pass then uses
    DEAD-RIGHT-F, `Env.FoldDeadRightStep.of_deadRightAlong`). -/
theorem Value.normReadyAlong_of_normOK {D : BC.DeclCtx} {Δ : TyVarCtx} {Γh : BC.LftCtx}
    (hD : D.WellFormed) {root : Value} {P Q₀ Q : PathElems} {k : Nat} {T : String} {n : Nat}
    {αs : List (Option Lifetime)} {θ₀ : BC.Ty} {τs : List BC.Ty} {vs : List Value}
    {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool} {f : Value} {ℓ : LoanId}
    {α₀ a : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hwfRoot : root.WellFormed D Δ Γh ∅) (hpa : root.PinAlong P)
    (hrr : Read root P (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w)) (hP : P = Q₀ ++ .field k :: Q)
    (hK : Read root Q₀ (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ)) (hf : vs[k]? = some f)
    {H : Lifetime → Prop} (hsQ : f.StructAlong Q)
    (hΑ : BC.NormIdxOK Γh a (Value.alphaAt Γh ∅ root Q₀))
    (hreg : ∀ T_d, D.HasTypeDecl T T_d →
      ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
        ∃ (β : Option Lifetime) (τ'_p τ'_c : BC.Ty),
          BC.Ty.StructAt (T_d.fieldTypesExists n αs τs (ηs.map some))[k] (PathElems.toBCS Q)
            (.mutBorrow β τ'_p τ'_c) ∧ ∀ x, β = some x → ¬ BC.NormBad Γh a (some x)) :
    root.NormReadyAlong D Δ Γh H P (.mutBorrow ℓ α₀ none τ_p_0 τ_p w) ∨
      f.StructAlong (Q ++ [.deref]) ∧ ∃ T_d, D.HasTypeDecl T T_d ∧
        ∃ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
          BC.SubtypeTF.DeadRightAlong D Δ.toBC (Γh.killOpt ζ) (Value.alphaAt Γh ∅ root Q₀)
            f.toBC (T_d.fieldTypesExists n αs τs (ηs.map some))[k]
            (PathElems.toBCS (Q ++ [.deref])) := by
  obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.mp hf
  subst hP
  have hspine : root.FoldedSpineAlong Q₀ :=
    Value.PinAlong.foldedSpine Q₀ (Value.PinAlong.prefix_of_append Q₀ hpa)
  have hwfK := Value.WellFormed.read_at_spine hK hwfRoot hspine
  obtain ⟨K', hK', hrc⟩ := Read.split hrr
  cases Read.det hK' hK
  obtain ⟨f₀, hf₀, hrc'⟩ := Read.cons_iff.mp hrc
  simp only [Value.childAt, List.getElem?_eq_getElem hk, Option.some.injEq] at hf₀
  subst hf₀
  by_cases hdr : ∃ T_d, D.HasTypeDecl T T_d ∧
      ∃ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
        BC.SubtypeTF.DeadRightAlong D Δ.toBC (Γh.killOpt ζ) (Value.alphaAt Γh ∅ root Q₀)
          vs[k].toBC (T_d.fieldTypesExists n αs τs (ηs.map some))[k]
          (PathElems.toBCS (Q ++ [.deref]))
  · exact .inr ⟨Value.StructAlong.append hrc' hsQ trivial, hdr⟩
  refine .inl ?_
  obtain ⟨f', hwP⟩ := read_write_exists hrc' (.mutBorrow ℓ α₀ none τ_p_0 τ_p w)
  have hH : ∀ P' S x, Q = P' ++ S → S ≠ [] → Read vs[k] P' x → vs[k].ForgetFreeAlong P' →
      ∀ a ∈ x.hardInitLfts, H a := fun P' S x hPS hS hx _ a ha => by
    rw [Value.StructAlong.hardInit_strict P' (hPS ▸ hsQ) hS hx] at ha
    exact absurd ha (Finset.notMem_empty a)
  refine ⟨Q₀, k, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, vs[k], f', false, rfl, hK,
    List.getElem?_eq_getElem hk, Value.StructAlong.loanSpine Q hsQ, (fun h => by cases h), hH, hwP,
    fun T_d hT hk' => ?_⟩
  obtain ⟨hwff, hfield⟩ := hwfK.foldedField hk
  obtain ⟨-, hold⟩ := hfield T_d hT hk'
  obtain ⟨β, τ'_p, τ'_c, hτQ, hb⟩ := hreg T_d hT hk'
  have hwfσ : vs[k].toBC.WellFormed D Δ.toBC := (hwff.weak hD).toBCWF
  have hrep := Write.toBC_replaceAt_struct Q hsQ hrc' hwP
  have hσQ := Read.structAt_toBC hrc' hsQ
  simp only [Value.toBC] at hrep hσQ
  rcases BC.SubtypeTF.replace_norm_struct_ok hσQ hwfσ (hold.toTransFree hD hwfσ) hτQ
      ((BC.CtxBelow.refl Γh).kill ζ) hb hΑ hrep with hok | hdr'
  · exact hok.toSubtype
  · refine absurd ⟨T_d, hT, hk', ?_⟩ hdr
    rw [PathElems.toBCS_append_fpn]
    exact hdr'


/-! ### The index of a visible folded value has no bad member -/

/-- **`NormIdxOK` along a visible path**: the index only grows by the lifetimes of the visible
    shared loans (lifetimes of the BC view), and shrinks at the borrows; so if every lifetime of
    the BC view is live in `Ξ` and no lifetime live in `Ξ` is bad, the index stays safe. -/
theorem Value.alphaAt_normIdxOK_visible {Θ₀ Ξ : BC.LftCtx} {a : Lifetime}
    (hlive : ∀ x ∈ Ξ.live, ¬ BC.NormBad Θ₀ a (some x)) :
    ∀ (Q : PathElems) {v : Value} {Α : BC.LftSet}, v.VisibleAlong Q →
      (∀ y ∈ v.toBC.lifetimes, y ∈ Ξ.live) → BC.NormIdxOK Θ₀ a Α →
      BC.NormIdxOK Θ₀ a (Value.alphaAt Θ₀ Α v Q)
  | [], v, Α, _, _, h => by
      cases v with
      | _ => simpa only [Value.alphaAt] using h
  | e :: Q, v, Α, hvis, hlf, h => by
      obtain ⟨c, hc, hcQ⟩ := Value.visibleAlong_cons.mp hvis
      have hcl : ∀ y ∈ c.toBC.lifetimes, y ∈ Ξ.live := fun y hy =>
        hlf y (Value.toBC_lifetimes_visibleChildAt hc hy)
      cases v with
      | tuple vs =>
          cases e with
          | field i =>
              simp only [Value.visibleChildAt] at hc
              simpa only [Value.alphaAt, hc] using Value.alphaAt_normIdxOK_visible hlive Q hcQ hcl h
          | _ => simp [Value.visibleChildAt] at hc
      | mutBorrow ℓ α₀ α τ_p_0 τ_p w =>
          cases e with
          | deref =>
              simp only [Value.visibleChildAt, Option.some.injEq] at hc
              subst hc
              simpa only [Value.alphaAt] using Value.alphaAt_normIdxOK_visible hlive Q hcQ hcl
                (h.filterLe (BC.CtxBelow.refl Θ₀) (some α₀))
          | _ => simp [Value.visibleChildAt] at hc
      | fakeMutLoan ℓ u =>
          cases e with
          | loan =>
              simp only [Value.visibleChildAt, Option.some.injEq] at hc
              subst hc
              simpa only [Value.alphaAt] using Value.alphaAt_normIdxOK_visible hlive Q hcQ hcl h
          | _ => simp [Value.visibleChildAt] at hc
      | shrLoan vis ℓ α u =>
          cases e with
          | loan =>
              simp only [Value.visibleChildAt, Option.some.injEq] at hc
              subst hc
              cases vis with
              | false =>
                  simpa only [Value.alphaAt, Bool.false_eq_true, if_false] using
                    Value.alphaAt_normIdxOK_visible hlive Q hcQ hcl h
              | true =>
                  have hα : ¬ BC.NormBad Θ₀ a α := by
                    cases α with
                    | none => exact BC.NormBad.not_none
                    | some x =>
                        refine hlive x (hlf x ?_)
                        simp only [Value.toBC, BC.Ty.lifetimes]
                        exact Finset.mem_union_left _ BC.mem_freeLifetimes_some
                  simpa only [Value.alphaAt, if_true] using
                    Value.alphaAt_normIdxOK_visible hlive Q hcQ hcl (h.insert hα)
          | _ => simp [Value.visibleChildAt] at hc
      | resLoan res ℓ α₀ α τ_p u vis' β₀ β τ_f τs_f =>
          cases e with
          | loan =>
              cases res with
              | true =>
                  simp only [Value.visibleChildAt, Option.some.injEq] at hc
                  subst hc
                  simpa only [Value.alphaAt] using Value.alphaAt_normIdxOK_visible hlive Q hcQ hcl
                    (h.filterLe (BC.CtxBelow.refl Θ₀) (some α₀))
              | false => simp [Value.visibleChildAt] at hc
          | _ => simp [Value.visibleChildAt] at hc
      | box u =>
          cases e with
          | deref =>
              simp only [Value.visibleChildAt, Option.some.injEq] at hc
              subst hc
              simpa only [Value.alphaAt] using Value.alphaAt_normIdxOK_visible hlive Q hcQ hcl h
          | _ => simp [Value.visibleChildAt] at hc
      | adt T n cons hdr τs vs ηs ζ φ =>
          cases e with
          | field i =>
              cases cons with
              | true =>
                  simp only [Value.visibleChildAt] at hc
                  simpa only [Value.alphaAt, hc] using
                    Value.alphaAt_normIdxOK_visible hlive Q hcQ hcl h
              | false => simp [Value.visibleChildAt] at hc
          | _ => simp [Value.visibleChildAt] at hc
      | variants T n τs vs V =>
          cases e with
          | field i =>
              by_cases hn : n < V.length
              · simp only [Value.visibleChildAt, hn, if_true] at hc
                simpa only [Value.alphaAt, hc] using
                  Value.alphaAt_normIdxOK_visible hlive Q hcQ hcl h
              · simp [Value.visibleChildAt, hn] at hc
          | _ => simp [Value.visibleChildAt] at hc
      | ifThenElse s b u ϕ ψ =>
          cases e with
          | ifThenElse =>
              simp only [Value.visibleChildAt, Option.some.injEq] at hc
              subst hc
              simpa only [Value.alphaAt] using Value.alphaAt_normIdxOK_visible hlive Q hcQ hcl h
          | _ => simp [Value.visibleChildAt] at hc
      | _ =>
          cases e with
          | _ => simp [Value.visibleChildAt] at hc

/-- **Item 3 (ii)**: every lifetime BC sees in a named binding of an outer frame is live in
    `kill(Γ, γ⃗)`, by the stored `outer_frozen` (a `SimInvariant` field) and `hidden_wf`
    (`reports/bc3-inv-fp1326-residues.md` §6.3). -/
theorem Env.outer_toBC_live {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {γs : List Lifetime}
    {Ω : Env} (hh : HideCtx Γ γs) (hinv : Env.SimInvariant D Δ (hideBase Γ γs) [] Ω)
    {x : String} {v : Value} (hm : (BC.Binder.named x, v) ∈ Ω.outFrames.bindings)
    {a : Lifetime} (ha : a ∈ v.toBC.lifetimes) : a ∈ (Γ.kill γs.toFinset).live := by
  have hcons : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
  have hof : Env.OuterFrozen (hideBase Γ γs) Ω := hcons ▸ hinv.core.outerFrozen
  have hhw : Env.HiddenWf (hideBase Γ γs) Ω := hcons ▸ hinv.hiddenWf
  have hfr := hof x v hm (Finset.mem_union_left _ ha)
  rcases Finset.mem_union.mp hfr with hf | hf
  · rw [hh.base_frozen] at hf
    exact hh.mem_kill_live_of_frozen hf
  · exfalso
    have hhid := Env.frz_subset_hidden _ _ hf
    have hmΩ := Env.mem_bindings_of_mem_outFrames hm
    have h0 := hhw.2.2.1 x v hmΩ
    have : a ∈ Ω.hidden.toFinset ∩ v.toBC.lifetimes := Finset.mem_inter.mpr ⟨hhid, ha⟩
    rw [h0] at this
    exact Finset.notMem_empty a this

/-! ### The existentials of an unanchored fold are not bad for the pass's NORM (item 4) -/

section Existential

variable {Γ : BC.LftCtx} {γs : List Lifetime} {Ω : Env}

/-- **From `γs ∪ hidden` to an unprotected member of `γs ∪ hidden`, the order of
    `(hideBase Γ γs)^Ω` follows anchor pairs** (stepping backward from `y ∈ γs ∪ hidden`
    cannot cross a base constraint, an upward constraint, or a non-`γs` live anchor without
    making `y` protected after the hide). -/
theorem Env.foldHidden_le_anchorChain (hh : HideCtx Γ γs) (hhw : Env.HiddenWf (hideBase Γ γs) Ω)
    (hup : Env.UpWf (hideBase Γ γs) Ω) (hγ_up : ∀ c ∈ Ω.upConstraints, c.longer ∉ γs)
    {γ y : Lifetime} (hγ : Env.FoldHidden γs Ω γ) (hy : Env.FoldHidden γs Ω y)
    (hnp : ¬ Ω.ProtAfterHide Γ γs y)
    (hle : BC.LftLe (Env.hctx (hideBase Γ γs) Ω) (some γ) (some y)) :
    Relation.ReflTransGen (fun u v => (u, v) ∈ Ω.anchors) γ y := by
  have hnh := Env.hideBase_notHidden hhw
  let St : Lifetime → Lifetime → Prop :=
    fun ζ η => (ζ, η) ∈ Ω.anchors ∧ (η ∈ Ω.hidden ∨ η ∈ γs)
  let P : Option Lifetime → Prop := fun a =>
    BC.LftDead (Env.hctx (hideBase Γ γs) Ω) a ∨ Ω.ProtAfterHide Γ γs y ∨
      ∃ ζ, a = some ζ ∧ Env.FoldHidden γs Ω ζ ∧ Relation.ReflTransGen St ζ y
  have key : ∀ {a b : Option Lifetime}, BC.LftLe (Env.hctx (hideBase Γ γs) Ω) a b → P b →
      P a := by
    intro a b h
    induction h with
    | refl he => exact fun hb => he ▸ hb
    | @assum c₁ c₂ hc =>
        intro hb
        rcases hb with hd | hp | ⟨ζ, hζ, hζh, hr⟩
        · exact .inl (hd.leDead (.assum hc))
        · exact .inr (.inl hp)
        · cases hζ
          rcases Finset.mem_union.mp hc with hc | hc
          · rcases Finset.mem_union.mp hc with hc | hc
            · exfalso
              rcases hζh with hγ' | hhid
              · exact (hh.mem_base_constraints.mp hc).2 hγ'
              · exact hnh _ (Finset.mem_union_left _ ((hideBase Γ γs).liveValid _ hc).2) hhid
            · simp only [Env.hctxAnchors, Finset.mem_filter, List.mem_toFinset, List.mem_map] at hc
              obtain ⟨⟨p, hp, hpe⟩, hs⟩ := hc
              have hanc : (c₁, c₂) ∈ Ω.anchors := by
                have := (List.mem_filter.mp hp).1
                cases hpe
                exact this
              have hst : St c₁ c₂ := ⟨hanc, .inl (Env.mem_hidden_of_mem_anchors hanc)⟩
              rcases hs with hs | hs
              · by_cases hγ' : c₁ ∈ γs
                · exact .inr (.inr ⟨c₁, rfl, .inl hγ', .head hst hr⟩)
                · exact .inr (.inl ⟨c₁, hh.mem_kill_live.mpr ⟨hh.base_live.mp hs, hγ'⟩,
                    Relation.TransGen.head' hst hr⟩)
              · exact .inr (.inr ⟨c₁, rfl, .inr hs, .head hst hr⟩)
          · exfalso
            have hc_up := (Env.mem_hctxUp.mp hc).1
            rcases hζh with hγ' | hhid
            · exact hγ_up ⟨c₁, c₂⟩ hc_up hγ'
            · exact hnh _ (Finset.mem_union_left _ (hup.1 ⟨c₁, c₂⟩ hc_up).2) hhid
    | trans _ _ ih₁ ih₂ => exact fun hb => ih₁ (ih₂ hb)
    | deadLe hd => exact fun _ => .inl hd
  rcases key hle (.inr (.inr ⟨y, rfl, hy, .refl⟩)) with hd | hp | ⟨ζ, hζ, -, hr⟩
  · exfalso
    cases hd with
    | emptyDead hα_eq => cases hα_eq
    | dead hα_eq hn =>
        cases hα_eq
        apply hn
        rcases hγ with hγ' | hhid
        · exact (Env.hctx_live_mem_iff _ Ω γ).mpr
            (.inl (hh.base_live.mpr (hh.live (List.mem_toFinset.mpr hγ'))))
        · exact (Env.hctx_live_mem_iff _ Ω γ).mpr (.inr hhid)
  · exact absurd hp hnp
  · cases hζ
    exact Relation.ReflTransGen.mono (fun _ _ h => h.1) _ _ hr

/-- The backward anchor chain is deterministic: a lifetime `η` with no anchor and a root `γ` that
    is not hidden cannot both reach the same `y` (`reports/bc3-inv-fp1326-residues.md` §6.1). -/
theorem Env.anchorChain_root_contra (hnd : Ω.hidden.Nodup) {η γ : Lifetime}
    (hηn : ∀ z, (z, η) ∉ Ω.anchors) (hηh : η ∈ Ω.hidden) (hγ : γ ∉ Ω.hidden) {y : Lifetime}
    (hη : Relation.ReflTransGen (fun u v => (u, v) ∈ Ω.anchors) η y) :
    ¬ Relation.TransGen (fun u v => (u, v) ∈ Ω.anchors) γ y := by
  induction hη with
  | refl =>
      intro h
      cases h with
      | single h => exact hηn _ h
      | tail _ h => exact hηn _ h
  | @tail m y hm hmy ih =>
      intro h
      cases h with
      | single h =>
          have := Env.anchor_unique hnd h hmy
          subst this
          cases hm with
          | refl => exact hγ hηh
          | tail _ h' => exact hγ (Env.mem_hidden_of_mem_anchors h')
      | tail h₁ h₂ =>
          have := Env.anchor_unique hnd h₂ hmy
          subst this
          exact ih h₁

theorem Env.anchorChain_transGen_fst {P : Lifetime → Lifetime → Prop} {a b : Lifetime}
    (hc : Relation.TransGen (fun x y => (x, y) ∈ Ω.anchors ∧ P x y) a b) :
    Relation.TransGen (fun u v => (u, v) ∈ Ω.anchors) a b := by
  induction hc with
  | single h => exact .single h.1
  | tail _ h ih => exact .tail ih h.1

/-- **An existential of an unanchored fold is not bad for the pass's NORM**
    (`reports/bc3-inv-fp1326-residues.md` item 4): a live `γ` below the view `a ≤ α₀` lies in
    `γs ∪ hidden` (`Env.foldPass_liveLe_cases`; `α₀` is not protected after the hide); from there
    the order follows anchor pairs, and `η` has no anchor, so `γ = η`; then `η ≤ α₀`, while the
    backward anchor chain of `α₀ ∈ A` ends at a member of `γs` (`hAr`), not at `η`. -/
theorem Env.foldPass_existential_not_normBad (hh : HideCtx Γ γs)
    (hhw : Env.HiddenWf (hideBase Γ γs) Ω) (hup : Env.UpWf (hideBase Γ γs) Ω)
    (hγ_up : ∀ c ∈ Ω.upConstraints, c.longer ∉ γs) {α₀ a : Lifetime}
    (hAr : α₀ ∈ γs ∨ ∃ γ ∈ γs, Relation.TransGen
      (fun x y => (x, y) ∈ Ω.anchors ∧ (x ∈ Ω.hidden ∨ x ∈ γs)) γ α₀)
    (hnp : ¬ Ω.ProtAfterHide Γ γs α₀)
    (haα : BC.LftLe (Env.hctx (hideBase Γ γs) Ω) (some a) (some α₀))
    {ηs : List Lifetime} (hf : (ηs, none) ∈ Ω.folds) {η : Lifetime} (hη : η ∈ ηs) :
    ¬ BC.NormBad (Env.hctx (hideBase Γ γs) Ω) a (some η) := by
  rintro ⟨γ, hγl, hγa, hγη⟩
  have hnd : Ω.hidden.Nodup := hhw.1
  have hhl : ∀ x ∈ Ω.hidden, x ∉ Γ.live := fun x hx hl => hhw.not_live x hx (hh.base_live.mpr hl)
  have hηh : η ∈ Ω.hidden := by
    rw [Env.hidden_eq_folds]
    exact List.mem_flatMap.mpr ⟨_, hf, hη⟩
  have hα₀ : Env.FoldHidden γs Ω α₀ := by
    rcases hAr with h | ⟨_, -, hc⟩
    · exact .inl h
    · cases hc with
      | single h => exact .inr (Env.mem_hidden_of_mem_anchors h.1)
      | tail _ h => exact .inr (Env.mem_hidden_of_mem_anchors h.1)
  rcases Env.foldPass_liveLe_cases hh hhw hup hγ_up hα₀ (hγa.trans haα) with hd | hp | ⟨ζ, hζ, hζh⟩
  · cases hd with
    | emptyDead hα_eq => cases hα_eq
    | dead hα_eq hn => cases hα_eq; exact hn hγl
  · exact hnp hp
  · cases hζ
    have hηn : ∀ z, (z, η) ∉ Ω.anchors := fun z hz =>
      absurd (Env.anchor_source_eq_of_fold hnd hf hη hz) (by simp)
    have hηnp : ¬ Ω.ProtAfterHide Γ γs η := by
      rintro ⟨z, -, htr⟩
      cases htr with
      | single h => exact hηn z h.1
      | tail _ h => exact hηn _ h.1
    have hr := Env.foldHidden_le_anchorChain hh hhw hup hγ_up hζh (.inr hηh) hηnp hγη
    have hγη' : γ = η := by
      cases hr with
      | refl => rfl
      | tail _ h => exact (hηn _ h).elim
    subst hγη'
    have hr' := Env.foldHidden_le_anchorChain hh hhw hup hγ_up (.inr hηh) hα₀ hnp (hγa.trans haα)
    rcases hAr with hγ' | ⟨γ', hγ', hc⟩
    · exact hhl α₀ (by
        cases hr' with
        | refl => exact hηh
        | tail _ h => exact Env.mem_hidden_of_mem_anchors h)
        (hh.base_live.mp (hh.base_live.mpr (hh.live (List.mem_toFinset.mpr hγ'))))
    · have hγh : γ' ∉ Ω.hidden := fun h => hhl γ' h (hh.live (List.mem_toFinset.mpr hγ'))
      exact Env.anchorChain_root_contra hnd hηn hηh hγh hr' (Env.anchorChain_transGen_fst hc)

end Existential

end BorrowCheck.LLBCA

end
