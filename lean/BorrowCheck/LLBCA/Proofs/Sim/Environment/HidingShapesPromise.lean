module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HidingShapesRoundTrip

@[expose] public section

/-! # The promise half of REAL (round m79C; design, not adopted)

`reports/bc3-wC-m79.md`. Design LL-HS/EC (`reports/bc3-wD-m65.md`): before a call, a block-level
`Reorg` of the current frame reaches a state where `Env.HiddenRealized_m65D` and
`Env.PromiseRealized_m65D` hold. Rounds m68D–m75D built the hidden half. This file states what
the promise half is and proves the parts that do not depend on the descent. Additive; nothing
here is used by the build.

* **What is left of the promise half once a subject is landed**
  (`Env.promiseUnrealized_m79C`): an exposed borrow of a named binding with a hidden content
  subject that is not promise-landed has the subject on the folded spine of the root, out of
  activated content, outside every fold hiding it; the promise does not cover it and no anchor
  inside the content puts it below `⊥`; if the subject is landed at all, it is deep below a `⊥`
  reached **from an anchor above the borrow** (the case of crate PAB2); and the field typing of
  some fold on the root path drops it (`Value.FoldDrop_m70D`), which is where the descent of
  round m73D starts.
* **One pass, not two** (`Env.callRealizeEC_of_joint_m79C`): REAL from a single coverage
  hypothesis on the states missing `HiddenRealized ∧ PromiseRealized`, with one well-founded
  measure. No step has to keep the other half: the goal is tested again after every step. The
  two-phase form asked every promise step to keep `Env.HiddenRealized_m65D`, which the neutral
  rewrites (header retarget, in-place unfold) are not known to do.
* **Any spine-stopping node on the root path realizes the pair**
  (`Value.promiseLanded_of_stop_m79C`, and its instances for the `⊥` wrap, the dead borrow and
  the virtual loan): above or at the borrow it un-exposes the borrow, below it puts the subject
  off the spine of the content. So every wrap row of the hidden half is a promise row, wherever
  on the path it applies, and Subtype-Bot at a node of the path is a row (the `⊥` wrap) instead
  of a contradiction.
* **A measure the `⊥` wrap lowers** (`Env.realLt3P_m79C`): `openMbCount`, `rlTrueCount`, then
  the nodes not below a wrapper where a `⊥(some _)` node is a wrapper too
  (`Value.openNodesP_m79C`). Round m72D's third component counts `⊥(some v)` as `v + 1`, so the
  `⊥` wrap raises it. `Env.botRow_m79C`: the `⊥` wrap of `Env.realBotWrap_m69D` at an open site is
  a step of the restricted class `Env.RealStepClass_m75D.rewriteK` lowering the new measure. -/

namespace BorrowCheck.LLBCA

open BorrowCheck.LLBCA.HidingShapes

variable {D : BC.DeclCtx}

/-! ## What an unrealized promise pair looks like -/

/-- **The promise clause, unpacked at a failing pair.** -/
theorem Env.exists_unrealizedPair_m79C {Ω : Env} (h : ¬ Env.PromiseRealized_m65D D Ω) :
    ∃ (i : Nat) (x : String) (root : Value) (S : PathElems) (ℓ : LoanId) (α₀ : Lifetime)
      (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value) (X : PathElems) (a : Lifetime),
      Ω.bindings[i]? = some (.named x, root) ∧ Read root S (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) ∧
      i < Ω.curFrame.bindings.length ∧ (α₀ ∈ Ω.hidden ∨ ∃ b, α = some b ∧ b ∈ Ω.hidden) ∧
      root.ExposedMB D S ∧ w.LandSubjectAt X a ∧ a ∈ Ω.hidden ∧
      ¬ Value.PromiseLanded D Ω root S w τ_p X a := by
  by_contra hn
  exact h fun i x root S ℓ α₀ α τ_p_0 τ_p w X a hb hr hi hs hx hl ha => by
    by_contra hp
    exact hn ⟨i, x, root, S, ℓ, α₀, α, τ_p_0, τ_p, w, X, a, hb, hr, hi, hs, hx, hl, ha, hp⟩

/-- **The shape of an unrealized promise pair** (round m79C). In a well-formed environment with
    `hidden_wf`, let the exposed borrow at `S` of a named binding hold the content subject of
    hidden lifetime `a` at `X`, not promise-landed. Then, for the root path
    `S ++ deref :: X` of the subject:
    * it is a landing subject of the root, on its folded spine, out of activated content, in no
      fold hiding `a` or a lifetime of its chain;
    * the promise does not cover `X` and no anchor inside the content puts `X` below `⊥`;
    * if the root lands the subject, it does so by a `⊥` reached from an anchor of the root
      (necessarily above the borrow: not inside the content, and the borrow is exposed);
    * the field typing of a fold on the root path drops the subject (`Value.FoldDrop_m70D`).
    No hypothesis on the frame or on the borrow's lifetimes is needed. -/
theorem Env.promiseUnrealized_m79C {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {ad : Bool}
    (hwf : Env.WellFormed D Δ Γ Ω ad) (hhw : Env.HiddenWf Γ Ω) (hup : Env.UpWf Γ Ω)
    {i : Nat} {x : String} {root : Value} {S : PathElems} {ℓ : LoanId} {α₀ : Lifetime}
    {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value} {X : PathElems} {a : Lifetime}
    (hb : Ω.bindings[i]? = some (.named x, root))
    (hrS : Read root S (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) (hexp : root.ExposedMB D S)
    (hlX : w.LandSubjectAt X a) (ha : a ∈ Ω.hidden)
    (hnp : ¬ Value.PromiseLanded D Ω root S w τ_p X a) :
    root.LandSubjectAt (S ++ .deref :: X) a ∧
    root.FoldedSpineAlong (S ++ .deref :: X) ∧ ¬ root.InArlArbContent (S ++ .deref :: X) ∧
    ¬ root.InsideFoldedHidingChainAlong Ω (S ++ .deref :: X) a ∧
    ¬ Value.PromiseCovers D w τ_p X ∧ ¬ w.BelowBotD D X ∧
    (root.LandedAt D Ω (S ++ .deref :: X) a → root.BelowBotD D (S ++ .deref :: X)) ∧
    ∃ u, u.LandNode_m62D a ∧
      Value.FoldDrop_m70D D Δ (Env.hctx Γ Ω) (Env.hctx Γ Ω) root (S ++ .deref :: X) u a := by
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hb
  have hlr : root.LandSubjectAt (S ++ .deref :: X) a := by
    obtain ⟨y, hy, hyn⟩ := Value.LandSubjectAt.split_tuD hlX
    exact Value.LandSubjectAt.of_read_tuD (by simpa using (Read.mb_content_m20 hrS).append hy) hyn
  have hsp : root.FoldedSpineAlong (S ++ .deref :: X) := by
    by_contra hns
    exact hnp (Value.PromiseLanded.of_lite_m20 hrS hexp (.inl hns))
  have harl : ¬ root.InArlArbContent (S ++ .deref :: X) := fun h =>
    hnp (Value.PromiseLanded.of_lite_m20 hrS hexp (.inr h))
  have hnc : ¬ root.InsideFoldedHidingChainAlong Ω (S ++ .deref :: X) a := fun h =>
    hnp (.inr (.inr (.inr (.inr h))))
  have hnw : ¬ w.BelowBotD D X := fun h => hnp (.inr (.inr (.inl h)))
  have hah : root.AnchorsHidden := hhw.2.2.2 _ root hmem
  obtain ⟨u, hr, hn⟩ := hlr.node_m62D
  obtain ⟨π, hπ⟩ := SpineTo_m62D.of_spine hr hsp harl hah
  refine ⟨hlr, hsp, harl, hnc, fun h => hnp (.inl h), hnw, fun hL => ?_, u, hn, ?_⟩
  · rcases hL with h | h | h | h
    · exact absurd hsp h
    · exact h
    · exact absurd h harl
    · exact absurd h hnc
  · rcases hπ.seesOrDrop_m70D hwf.declsWf hn (hwf.bindingsWf _ hmem) hah (BC.Ctx.Le.refl _) with
      hs | hdrop
    · exact absurd (Env.seesHiddenLanded_m67D (D := D) hhw hup i x root u _ π a hb hπ hn ha hs) hnc
    · exact hdrop

/-- **After the hidden half, an unrealized promise pair is the case "`⊥` from an anchor above
    the borrow"** (crate PAB2 of `reports/bc3-atk-ec.md`): the subject is deep below a `⊥` of
    the root, not of the content, and a fold on the root path drops it. -/
theorem Env.promiseUnrealized_of_hidden_m79C {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    {ad : Bool} (hwf : Env.WellFormed D Δ Γ Ω ad) (hhw : Env.HiddenWf Γ Ω)
    (hup : Env.UpWf Γ Ω) (hH : Env.HiddenRealized_m65D D Ω)
    {i : Nat} {x : String} {root : Value} {S : PathElems} {ℓ : LoanId} {α₀ : Lifetime}
    {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value} {X : PathElems} {a : Lifetime}
    (hb : Ω.bindings[i]? = some (.named x, root)) (hi : i < Ω.curFrame.bindings.length)
    (hrS : Read root S (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) (hexp : root.ExposedMB D S)
    (hlX : w.LandSubjectAt X a) (ha : a ∈ Ω.hidden)
    (hnp : ¬ Value.PromiseLanded D Ω root S w τ_p X a) :
    root.BelowBotD D (S ++ .deref :: X) ∧ ¬ w.BelowBotD D X ∧
    ¬ Value.PromiseCovers D w τ_p X ∧
    ∃ u, u.LandNode_m62D a ∧
      Value.FoldDrop_m70D D Δ (Env.hctx Γ Ω) (Env.hctx Γ Ω) root (S ++ .deref :: X) u a := by
  obtain ⟨hlr, -, -, -, hncov, hnw, hbb, hdrop⟩ :=
    Env.promiseUnrealized_m79C hwf hhw hup hb hrS hexp hlX ha hnp
  exact ⟨hbb (hH i x root _ a hb hlr hi ha), hnw, hncov, hdrop⟩

/-! ## A spine-stopping node on the root path realizes the pair -/

/-- No folded spine passes strictly below a `⊥` node (wrapped or not). -/
theorem Value.not_foldedSpine_below_bot_m79C {v : Value} {N R : PathElems} {e : PathElem}
    {o : Option Value} {A : BC.Ty} (hr : Read v N (.bot o A)) :
    ¬ v.FoldedSpineAlong (N ++ e :: R) := by
  intro h
  have hs := Value.FoldedSpineAlong.suffix_m68D h hr
  cases e with
  | var | deref | loan | cycle | bot | field | ifThenElse =>
      simp [Value.FoldedSpineAlong] at hs

/-- **A node of the root path that stops the folded spine realizes the pair** (round m79C): if no
    folded spine of the root follows the subject's root path, the subject is promise-landed
    (the borrow being exposed, the spine stops inside the content). When the spine stops above
    or at the borrow, the borrow is not exposed and the clause asks nothing. -/
theorem Value.promiseLanded_of_stop_m79C {E : Env} {root w : Value} {S X : PathElems}
    {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {a : Lifetime}
    (hrS : Read root S (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) (hexp : root.ExposedMB D S)
    (hns : ¬ root.FoldedSpineAlong (S ++ .deref :: X)) :
    Value.PromiseLanded D E root S w τ_p X a :=
  Value.PromiseLanded.of_lite_m20 hrS hexp (.inl hns)

/-- The `⊥` wrap: every pair whose root path passes strictly through a `⊥` node is realized. -/
theorem Value.promiseLanded_through_bot_m79C {E : Env} {root w : Value} {S X π R : PathElems}
    {e : PathElem} {o : Option Value} {A : BC.Ty}
    {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {a : Lifetime}
    (hrπ : Read root π (.bot o A)) (hP : S ++ .deref :: X = π ++ e :: R)
    (hrS : Read root S (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) (hexp : root.ExposedMB D S) :
    Value.PromiseLanded D E root S w τ_p X a :=
  Value.promiseLanded_of_stop_m79C hrS hexp (hP ▸ Value.not_foldedSpine_below_bot_m79C hrπ)

/-- The dead-borrow wrap (DEAD-RIGHT-F): likewise. -/
theorem Value.promiseLanded_through_deadMut_m79C {E : Env} {root w : Value}
    {S X π R : PathElems} {e : PathElem} {β : Option Lifetime} {τ₁ τ₂ τ₃ τ₄ : BC.Ty}
    {o : Option Value}
    {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {a : Lifetime}
    (hrπ : Read root π (.deadMutBorrow β τ₁ τ₂ τ₃ τ₄ o)) (hP : S ++ .deref :: X = π ++ e :: R)
    (hrS : Read root S (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) (hexp : root.ExposedMB D S) :
    Value.PromiseLanded D E root S w τ_p X a :=
  Value.promiseLanded_of_stop_m79C hrS hexp (hP ▸ Value.not_foldedSpine_below_deadMut_m68D hrπ)

/-- The virtual-loan wrap (WRAP-V-F): likewise. -/
theorem Value.promiseLanded_through_vml_m79C {E : Env} {root w : Value} {S X π R : PathElems}
    {e : PathElem} {ρ₀ ρ : Lifetime} {N : Value} {τ_N : BC.Ty} {τs : List BC.Ty}
    {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {a : Lifetime}
    (hrπ : Read root π (.virtualMutLoan ρ₀ ρ N τ_N τs)) (hP : S ++ .deref :: X = π ++ e :: R)
    (hrS : Read root S (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) (hexp : root.ExposedMB D S) :
    Value.PromiseLanded D E root S w τ_p X a :=
  Value.promiseLanded_of_stop_m79C hrS hexp (hP ▸ Value.not_foldedSpine_below_vml_m71D hrπ)

/-! ## One pass for both halves -/

/-- **REAL from one coverage hypothesis** (round m79C; `Env.callRealizeEC_of_cover_m70D` without
    the split in two phases). `Step` is any step relation whose steps are `Reorg`s keeping the EC
    `sim_inv` and the relation to the start (`hkeep`); `hcov`: at every EC state of the run that
    misses `HiddenRealized ∧ PromiseRealized`, a step lowers the well-founded `lt`. No step is
    asked to keep either half. -/
theorem Env.callRealizeEC_of_joint_m79C {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω₀ : Env}
    (Step : Env → Env → Prop) (lt : Env → Env → Prop) (hlt : WellFounded lt)
    (hkeep : ∀ Ω Ω', Env.SimInvariantEC_m68D D Δ Γ [] Ω → Step Ω Ω' →
      Reorg D Δ Γ Ω Γ Ω' ∧ Env.SimInvariantEC_m68D D Δ Γ [] Ω' ∧ Env.RealRel_m68D Ω Ω')
    (hcov : ∀ Ω, Env.SimInvariantEC_m68D D Δ Γ [] Ω → Env.RealRel_m68D Ω₀ Ω →
      ¬ (Env.HiddenRealized_m65D D Ω ∧ Env.PromiseRealized_m65D D Ω) →
      ∃ Ω', Step Ω Ω' ∧ lt Ω' Ω) :
    Env.CallRealizeEC_m68D D Δ Γ Ω₀ := by
  intro hinv
  obtain ⟨Ω', hr, ⟨hinv', hrel⟩, hh, hp⟩ := reorgPassWf_m70D (Δ := Δ) (Γ := Γ)
    (fun Ω => Env.HiddenRealized_m65D D Ω ∧ Env.PromiseRealized_m65D D Ω)
    (fun Ω => Env.SimInvariantEC_m68D D Δ Γ [] Ω ∧ Env.RealRel_m68D Ω₀ Ω) lt hlt
    (fun Ω hI hn => by
      obtain ⟨Ω', hst, hl⟩ := hcov Ω hI.1 hI.2 hn
      obtain ⟨hr, hs', hrel'⟩ := hkeep Ω Ω' hI.1 hst
      exact ⟨Ω', hr, ⟨hs', hI.2.trans hrel'⟩, hl⟩)
    Ω₀ ⟨hinv, Env.RealRel_m68D.refl Ω₀⟩
  obtain ⟨hto, hhid, hanc, hout, -⟩ := hrel
  exact ⟨Ω', hr, hinv', hh, hp, hto, hhid, hanc, hout,
    fun _ _ hP3 => hP3.of_outFrames_eq hout
      (Env.ChainSubTuD.of_perm (fun a => by rw [hhid]) fun q => by rw [hanc]),
    fun _ _ hX => hX.of_outFrames_eq hout⟩

/-- **The joint coverage from a hidden coverage and a promise coverage** over the same step
    relation and measure. The promise coverage may assume the hidden half (it is only used at
    states where the hidden half holds); it does not have to keep it. -/
theorem Env.jointCover_of_halves_m79C {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω₀ : Env}
    {Step : Env → Env → Prop} {lt : Env → Env → Prop}
    (hL : ∀ Ω, Env.SimInvariantEC_m68D D Δ Γ [] Ω → Env.RealRel_m68D Ω₀ Ω →
      ¬ Env.HiddenRealized_m65D D Ω → ∃ Ω', Step Ω Ω' ∧ lt Ω' Ω)
    (hP : ∀ Ω, Env.SimInvariantEC_m68D D Δ Γ [] Ω → Env.RealRel_m68D Ω₀ Ω →
      Env.HiddenRealized_m65D D Ω → ¬ Env.PromiseRealized_m65D D Ω →
      ∃ Ω', Step Ω Ω' ∧ lt Ω' Ω) :
    ∀ Ω, Env.SimInvariantEC_m68D D Δ Γ [] Ω → Env.RealRel_m68D Ω₀ Ω →
      ¬ (Env.HiddenRealized_m65D D Ω ∧ Env.PromiseRealized_m65D D Ω) →
      ∃ Ω', Step Ω Ω' ∧ lt Ω' Ω := by
  intro Ω hinv hrel hn
  by_cases hh : Env.HiddenRealized_m65D D Ω
  · exact hP Ω hinv hrel hh fun hp => hn ⟨hh, hp⟩
  · exact hL Ω hinv hrel hh

/-! ## A measure the `⊥` wrap lowers -/

/-- Proof-only (round m79C): **a wrapper, the `⊥` wrap included**: a virtual mutable loan, an
    activated reserved loan, or a `⊥` node retaining a value. -/
def Value.IsWrapP_m79C : Value → Prop
  | .virtualMutLoan .. | .activatedResLoan .. | .bot (some _) _ => True
  | _ => False

mutual
/-- Proof-only (round m79C): **the nodes of a value not strictly below a wrapper**
    (`Value.IsWrapP_m79C`); a wrapper counts `0`, every other node `1` plus its children. Differs
    from `Value.openNodes_m72D` at `⊥(some v)` only (`0` instead of `v + 1`). -/
def Value.openNodesP_m79C : Value → Nat
  | .virtualMutLoan .. | .activatedResLoan .. | .bot (some _) _ => 0
  | .resLoan _ _ _ _ _ v _ _ _ _ _ | .mutBorrow _ _ _ _ _ v | .ifThenElse _ _ v _ _ | .var _ v
  | .pinnedMutBorrow _ _ _ _ _ _ v | .cyclicMutBorrow _ _ _ _ _ _ _ v | .fakeMutLoan _ v
  | .shrLoan _ _ _ v | .activatedResBorrow _ _ _ _ v | .cyclicResLoan _ _ _ _ _ _ _ v | .box v
  | .deadMutBorrow _ _ _ _ _ (some v) | .deadShrBorrow _ _ _ (some v) =>
      v.openNodesP_m79C + 1
  | .tuple vs | .adt _ _ _ _ _ vs _ _ _ | .variants _ _ _ vs _ => Values.openNodesP_m79C vs + 1
  | .lit _ _ | .mutLoan .. | .deadMutBorrow _ _ _ _ _ none | .cyclicMutLoan .. | .shrBorrow ..
  | .deadShrBorrow _ _ _ none | .resBorrow .. | .cyclicResBorrow .. | .bot none _
  | .fnPtr .. => 1

/-- The count of a list of values. -/
def Values.openNodesP_m79C : List Value → Nat
  | [] => 0
  | v :: vs => v.openNodesP_m79C + Values.openNodesP_m79C vs
end

theorem Values.openNodesP_set_m79C :
    ∀ {vs : List Value} {i : Nat} {x y : Value}, vs[i]? = some y →
      Values.openNodesP_m79C (vs.set i x) + y.openNodesP_m79C =
        Values.openNodesP_m79C vs + x.openNodesP_m79C
  | [], _, _, _, h => by simp at h
  | v :: vs, 0, x, y, h => by
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      simp only [List.set_cons_zero, Values.openNodesP_m79C]
      omega
  | v :: vs, i + 1, x, y, h => by
      simp only [List.getElem?_cons_succ] at h
      have ih := Values.openNodesP_set_m79C (x := x) h
      simp only [List.set_cons_succ, Values.openNodesP_m79C]
      omega

/-- A node that is not a wrapper counts at least `1`. -/
theorem Value.openNodesP_pos_m79C {v : Value} (h : ¬ v.IsWrapP_m79C) :
    0 < v.openNodesP_m79C := by
  cases v with
  | virtualMutLoan | activatedResLoan => exact absurd trivial h
  | lit | var | tuple | variants | mutLoan | mutBorrow | cyclicMutLoan | cyclicMutBorrow | pinnedMutBorrow
  | fakeMutLoan | shrLoan | shrBorrow | resBorrow | activatedResBorrow | cyclicResBorrow
  | resLoan | cyclicResLoan | box | adt | fnPtr | ifThenElse =>
      simp [Value.openNodesP_m79C]
  | deadMutBorrow _ _ _ _ _ o =>
      cases o with
      | none => simp [Value.openNodesP_m79C]
      | some w => simp [Value.openNodesP_m79C]
  | deadShrBorrow _ _ _ o =>
      cases o with
      | none => simp [Value.openNodesP_m79C]
      | some w => simp [Value.openNodesP_m79C]
  | bot o _ =>
      cases o with
      | none => simp [Value.openNodesP_m79C]
      | some w => exact absurd trivial h

/-- **A write at a path crossing no wrapper replaces the count of the old node by the new
    one's.** The path crosses no virtual loan and no activated reserved loan
    (`Value.NoWrapAlong_m72D`) and has no `.bot` step, so it enters no `⊥` wrap either. -/
theorem Write.openNodesP_add_m79C {w w' nv : Value} {P : PathElems} (hw : Write w P nv w') :
    ∀ {old : Value}, Read w P old → w.NoWrapAlong_m72D P → PathElem.bot ∉ P →
      w'.openNodesP_m79C + old.openNodesP_m79C = w.openNodesP_m79C + nv.openNodesP_m79C := by
  induction hw with
  | base hP hout =>
      intro old hr _ _
      subst hP hout
      cases Read.det hr (.base rfl rfl)
      omega
  | virtualMutLoan hv hP _ _ _ =>
      intro _ _ hnw _
      subst hv hP
      exact (hnw.head trivial).elim
  | activatedResLoan hv hP _ _ _ =>
      intro _ _ hnw _
      subst hv hP
      exact (hnw.head trivial).elim
  | bot hv hP _ _ _ =>
      intro _ _ _ hb
      subst hP
      exact absurd List.mem_cons_self hb
  | deadMutBorrow hv hP _ _ _ =>
      intro _ _ _ hb
      subst hP
      exact absurd List.mem_cons_self hb
  | deadShrBorrow hv hP _ _ _ =>
      intro _ _ _ hb
      subst hP
      exact absurd List.mem_cons_self hb
  | var hv hP hout _ ih | derefBox hv hP hout _ ih | derefMutBorrow hv hP hout _ ih
  | cyclicMutBorrow hv hP hout _ ih | pinnedMutBorrow hv hP hout _ ih
  | fakeMutLoan hv hP hout _ ih | shrLoan hv hP hout _ ih | activatedResBorrow hv hP hout _ ih
  | resLoan hv hP hout _ ih | cyclicResLoan hv hP hout _ ih | ifThenElse hv hP hout _ ih =>
      intro old hr hnw hb
      subst hv hP hout
      obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
      have ht := hnw.tail hc
      simp only [Value.childAt, Option.some.injEq] at hc
      subst hc
      have := ih hrc ht (fun h => hb (List.mem_cons_of_mem _ h))
      simp only [Value.openNodesP_m79C]
      omega
  | @fieldTuple v₀ v_n out₀ v_i v_i' vs i projs Pi hv hi hP hout _ ih =>
      intro old hr hnw hb
      subst hv hP hout
      obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
      have ht := hnw.tail hc
      simp only [Value.childAt] at hc
      rw [hi] at hc
      cases hc
      have := ih hrc ht (fun h => hb (List.mem_cons_of_mem _ h))
      have hs := Values.openNodesP_set_m79C (x := v_i') hi
      simp only [Value.openNodesP_m79C]
      omega
  | @fieldAdt v₀ v_n out₀ υ_f υ' T n cons αs? τs υs ηs ζ φ f projs Pi hv hf hP hout _ ih =>
      intro old hr hnw hb
      subst hv hP hout
      obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
      have ht := hnw.tail hc
      simp only [Value.childAt] at hc
      rw [hf] at hc
      cases hc
      have := ih hrc ht (fun h => hb (List.mem_cons_of_mem _ h))
      have hs := Values.openNodesP_set_m79C (x := υ') hf
      simp only [Value.openNodesP_m79C]
      omega
  | @fieldVariants v₀ v_n out₀ υ_f υ' T n τs υs V f projs Pi hv hf hP hout _ ih =>
      intro old hr hnw hb
      subst hv hP hout
      obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
      have ht := hnw.tail hc
      simp only [Value.childAt] at hc
      rw [hf] at hc
      cases hc
      have := ih hrc ht (fun h => hb (List.mem_cons_of_mem _ h))
      have hs := Values.openNodesP_set_m79C (x := υ') hf
      simp only [Value.openNodesP_m79C]
      omega

/-- Proof-only (round m79C): the count of an environment. -/
def Env.openNodesP_m79C (Ω : Env) : Nat :=
  (Ω.bindings.map fun q => q.2.openNodesP_m79C).sum

private theorem sum_map_set_m79C {f : BC.Binder × Value → Nat} :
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
      have ih := sum_map_set_m79C (f := f) (x := x) h
      simp only [List.set_cons_succ, List.map_cons, List.sum_cons]
      omega

theorem Env.openNodesP_update_m79C {Ω : Env} {i : Nat} {b : BC.Binder} {root out : Value}
    (hget : Ω.bindings[i]? = some (b, root)) :
    Env.openNodesP_m79C (Ω.update i out) + root.openNodesP_m79C =
      Env.openNodesP_m79C Ω + out.openNodesP_m79C := by
  unfold Env.openNodesP_m79C
  rw [Env.bindings_update Ω i out hget]
  exact sum_map_set_m79C (f := fun q : BC.Binder × Value => q.2.openNodesP_m79C) hget

/-- Proof-only (round m79C): **the REAL measure for both halves**: `openMbCount`, then
    `rlTrueCount`, then `Env.openNodesP_m79C`, lexicographically. -/
def Env.realLt3P_m79C (Ω' Ω : Env) : Prop :=
  Prod.Lex (· < ·) (Prod.Lex (· < ·) (· < ·))
    (Ω'.openMbCount, Ω'.rlTrueCount, Env.openNodesP_m79C Ω')
    (Ω.openMbCount, Ω.rlTrueCount, Env.openNodesP_m79C Ω)

/-- The measure is well founded. -/
theorem Env.realLt3P_m79C.wf : WellFounded Env.realLt3P_m79C := by
  have hw : WellFounded (fun (p q : Nat × Nat × Nat) =>
      Prod.Lex (· < ·) (Prod.Lex (· < ·) (· < ·)) p q) :=
    (Prod.lex Nat.lt_wfRel (Prod.lex Nat.lt_wfRel Nat.lt_wfRel)).wf
  exact InvImage.wf (fun Ω => (Ω.openMbCount, Ω.rlTrueCount, Env.openNodesP_m79C Ω)) hw

theorem Env.realLt3P_m79C.iff {Ω' Ω : Env} :
    Env.realLt3P_m79C Ω' Ω ↔ Ω'.openMbCount < Ω.openMbCount ∨
      (Ω'.openMbCount = Ω.openMbCount ∧ (Ω'.rlTrueCount < Ω.rlTrueCount ∨
        (Ω'.rlTrueCount = Ω.rlTrueCount ∧ Env.openNodesP_m79C Ω' < Env.openNodesP_m79C Ω))) := by
  simp only [Env.realLt3P_m79C, Prod.lex_def]

/-- The first two components going down lower the measure (DEAD-RIGHT-F, D-RES and every row of
    round m72D that lowers `openMbCount` or `rlTrueCount`). -/
theorem Env.realLt3P_m79C.of_openMb {Ω' Ω : Env} (h : Ω'.openMbCount < Ω.openMbCount) :
    Env.realLt3P_m79C Ω' Ω :=
  Env.realLt3P_m79C.iff.mpr (.inl h)

theorem Env.realLt3P_m79C.of_rlTrue {Ω' Ω : Env} (he : Ω'.openMbCount = Ω.openMbCount)
    (h : Ω'.rlTrueCount < Ω.rlTrueCount) : Env.realLt3P_m79C Ω' Ω :=
  Env.realLt3P_m79C.iff.mpr (.inr ⟨he, .inl h⟩)

/-- **A wrap at an open site lowers the measure** (the computation of
    `Env.realLt3_update_m72D` for the new count): replacing the node `N` of the binding `i` at
    `π` by `u` with `openMbCount u ≤ openMbCount N`, `rlTrueCount u = rlTrueCount N` and
    `openNodesP u < openNodesP N`. -/
theorem Env.realLt3P_update_m79C {Ω : Env} {i : Nat} {b : BC.Binder} {root out N u : Value}
    {π : PathElems} (hget : Ω.bindings[i]? = some (b, root)) (hr : Read root π N)
    (hw : Write root π u out) (hb : PathElem.bot ∉ π) (hnw : root.NoWrapAlong_m72D π)
    (hmb : u.openMbCount ≤ N.openMbCount) (hrl : u.rlTrueCount = N.rlTrueCount)
    (hon : u.openNodesP_m79C < N.openNodesP_m79C) :
    Env.realLt3P_m79C (Ω.update i out) Ω := by
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have h1 := hw.openMbCount_add hr hb hnw.noVml
  have h2 : (Ω.update i out).rlTrueCount + N.rlTrueCount = Ω.rlTrueCount + u.rlTrueCount :=
    EnvWrite.rlTrueCount_add (π := ⟨i, π⟩) (.base hl hr) (.base hl hw rfl)
  have h3 := hw.openNodesP_add_m79C hr hnw hb
  have h4 := Env.openNodesP_update_m79C (out := out) hget
  rw [Env.realLt3P_m79C.iff]
  by_cases hlt : u.openMbCount < N.openMbCount
  · exact .inl (Env.openMbCount_update_lt hget (by omega))
  · exact .inr ⟨Env.openMbCount_update_eq hget (by omega), .inr ⟨by omega, by omega⟩⟩

/-! ## The `⊥` wrap, located, as a row -/

/-- Proof-only (round m79C): **the `⊥` wrap, located** at the binding `i` and the path
    `π = Q ++ .field k :: P` of the wrapped node `N` (the data of the `Env.FoldFieldRewrite` with
    `u = ⊥(some N) A`, and the rewrite itself). -/
def Env.BotWrapAt_m79C (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω Ω' : Env) (i : Nat)
    (π : PathElems) : Prop :=
  ∃ (x : String) (root out : Value) (Q : PathElems) (T : String) (n : Nat)
    (αs : List (Option Lifetime)) (θ₀ : BC.Ty) (τs : List BC.Ty) (vs : List Value)
    (ηs : List Lifetime) (φ : Bool) (k : Nat) (hk : k < vs.length) (P : PathElems) (f' N : Value)
    (A : BC.Ty),
    π = Q ++ .field k :: P ∧ Ω.bindings[i]? = some (.named x, root) ∧
    root.FoldedSpineAlong Q ∧ Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs none φ) ∧
    Write root Q (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs none φ) out ∧
    vs[k].LoanSpineAlong false P ∧ Read vs[k] P N ∧ Write vs[k] P (.bot (some N) A) f' ∧
    ¬ N.IsWrapP_m79C ∧ Env.FoldFieldRewrite D Δ Γ N (.bot (some N) A) Ω Ω' ∧ Ω' = Ω.update i out

/-- **The located `⊥` wrap at an open site lowers the measure**, and afterwards the binding
    reads the wrapper at `π`. -/
theorem Env.BotWrapAt_m79C.realLt3P {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env} {i : Nat}
    {π : PathElems} (h : Env.BotWrapAt_m79C D Δ Γ Ω Ω' i π)
    (hop : Env.WrapSiteOpen_m72D Ω i π) :
    Env.realLt3P_m79C Ω' Ω ∧
      ∃ (x : String) (root' N : Value) (A : BC.Ty),
        Ω'.bindings[i]? = some (.named x, root') ∧ Read root' π (.bot (some N) A) := by
  obtain ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, φ, k, hk, P, f', N, A, rfl, hget, hQ, hrK,
    hwK, hP, hrN, hwP, hNw, -, rfl⟩ := h
  obtain ⟨x', root', hget', hnw, -⟩ := hop
  rw [hget] at hget'
  cases hget'
  have hrAll : Read root (Q ++ .field k :: P) N :=
    hrK.append (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl hrN)
  have hwAll : Write root (Q ++ .field k :: P) (.bot (some N) A) out :=
    Write.append hrK (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl rfl hwP) hwK
  have hPf := Value.LoanSpineAlong.foldedSpine P hP
  have hbot : PathElem.bot ∉ Q ++ .field k :: P := by
    simp only [List.mem_append, List.mem_cons, reduceCtorEq, false_or, not_or]
    exact ⟨hQ.var_bot_not_mem.2, hPf.var_bot_not_mem.2⟩
  refine ⟨Env.realLt3P_update_m79C hget hrAll hwAll hbot hnw (by simp [Value.openMbCount])
    (by simp [Value.rlTrueCount])
    (by simpa [Value.openNodesP_m79C] using Value.openNodesP_pos_m79C hNw),
    x, out, N, A, ?_, hwAll.readback⟩
  rw [Env.bindings_update Ω i out hget]
  simp [List.getElem?_set_self (List.getElem?_eq_some_iff.mp hget).1]

/-- **The `⊥` wrap exists, located** (round m79C; the construction of `Env.realBotWrap_m69D`
    with its location kept). Hypotheses as there: the node `N` at the loan path `Q` of the field
    `k` of a folded value of the current binding `i`, its view forgettable at its own index and
    compatible with `A`, and the field re-checked with `N`'s view replaced by `⊥A`; in addition
    `N` is not a wrapper. The step is a `Reorg` keeping `Env.RealState_m68D` and the relation.
    Round m493B: the step carries its R10.3 data under R10.3 once the field re-checks at `∅`
    (last conjunct; the consumer gives the `∅` re-check). -/
theorem Env.botWrapAt_m79C {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hs : Env.RealState_m68D D Δ Γ Ω)
    {i : Nat} {x : String} {root : Value} {Q₀ : PathElems} {T : String} {n : Nat}
    {αs : List (Option Lifetime)} {θ₀ : BC.Ty} {τs : List BC.Ty} {vs : List Value}
    {ηs : List Lifetime} {φ : Bool} {k : Nat} {Q : PathElems} {Q' : BC.PathElems}
    {N : Value} {A : BC.Ty}
    (hcur : i < Ω.curFrame.bindings.length) (hget : Ω.bindings[i]? = some (.named x, root))
    (hQ₀ : root.FoldedSpineAlong Q₀)
    (hrK : Read root Q₀ (.adt T n false (some (αs, θ₀)) τs vs ηs none φ)) (hk : k < vs.length)
    (hsQ : vs[k].SLPathFP Q Q') (hrN : Read vs[k] Q N) (hNw : ¬ N.IsWrapP_m79C)
    (hfB : BC.Forgettable D Δ.toBC (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q₀) vs[k] Q) false N.toBC)
    (hcomp : BC.Compat D N.toBC A) (hA : A.WellFormed D Δ.toBC)
    (hre : ∀ σ', BC.Ty.LoanReplaceFP vs[k].toBC Q' N.toBC (.bot A) σ' →
      ∀ T_d, D.HasTypeDecl T T_d →
        ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
          BC.Subtype D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q₀) σ'
            (T_d.fieldTypesExists n αs τs (ηs.map some))[k]) :
    ∃ Ω', Env.BotWrapAt_m79C D Δ Γ Ω Ω' i (Q₀ ++ .field k :: Q) ∧ Reorg D Δ Γ Ω Γ Ω' ∧
      Env.RealState_m68D D Δ Γ Ω' ∧ Env.RealRel_m68D Ω Ω' ∧
      ((∀ σ', BC.Ty.LoanReplaceFP vs[k].toBC Q' N.toBC (.bot A) σ' →
        ∀ T_d, D.HasTypeDecl T T_d →
          ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
            BC.Subtype D Δ.toBC (Env.hctx Γ Ω) ∅ σ'
              (T_d.fieldTypesExists n αs τs (ηs.map some))[k]) →
        Env.FoldedFieldsAtEmpty D Δ Γ [] Ω → Env.StepFF_m490B D Δ Γ Ω Ω') := by
  have hwf := hs.1
  have hhw := hs.2.1
  have hD : D.WellFormed := hwf.declsWf
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  set Γh := Env.hctx Γ Ω
  have hwfK := Value.WellFormed.read_at_spine hrK (hwf.bindingsWf _ hmem) hQ₀
  have hKspine : (Value.adt T n false (some (αs, θ₀)) τs vs ηs none φ).FoldedSpineAlong
      (.field k :: Q) :=
    ⟨vs[k], List.getElem?_eq_getElem hk, Value.LoanSpineAlong.foldedSpine Q hsQ.loanSpine⟩
  have hnwf := Value.WellFormed.read_at_spine
    (Read.cons_iff.mpr ⟨vs[k], by simp [Value.childAt, hk], hrN⟩) hwfK hKspine
  simp only [Value.alphaAt, List.getElem?_eq_getElem hk] at hnwf
  have hrAll : Read root (Q₀ ++ .field k :: Q) N :=
    hrK.append (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl hrN)
  have hEN : EnvRead Ω ⟨i, Q₀ ++ .field k :: Q⟩ N := .base hl hrAll
  have halN : N.AllValidLifetimes Γh :=
    (hwf.allLive_read_hctx (EnvRead.base (π := ⟨i, []⟩) hl (.base rfl rfl))).read hrAll
  have hHLN : N.HiddenLive Γh := fun η hη =>
    (Env.hctx_live_mem_iff Γ Ω η).mpr (.inr (hEN.hidden_subset η hη))
  have hPf := Value.LoanSpineAlong.foldedSpine Q hsQ.loanSpine
  have hbot : PathElem.bot ∉ Q₀ ++ .field k :: Q := by
    simp only [List.mem_append, List.mem_cons, reduceCtorEq, false_or, not_or]
    exact ⟨hQ₀.var_bot_not_mem.2, hPf.var_bot_not_mem.2⟩
  have hancN : N.AnchorsDead Γh := Read.anchorsDead_of_binding hhw hmem hrAll hbot
  have hforg := Forgettable.of_toBC hD hnwf halN rfl hfB hHLN hancN
  have hcompT : CompatType D N A := by
    unfold CompatType
    exact hcomp
  have hxwf : (Value.bot (some N) A).WellFormed D Δ Γh
      (Value.alphaAt Γh (Value.alphaAt Γh ∅ root Q₀) vs[k] Q) := by
    unfold Value.WellFormed
    exact ⟨hforg, hcompT, hnwf, hA⟩
  have hxal : (Value.bot (some N) A).AllValidLifetimes Γh := by
    unfold Value.AllValidLifetimes
    exact halN
  obtain ⟨f', hwP⟩ := read_write_exists hrN (.bot (some N) A)
  obtain ⟨out, hwK⟩ := read_write_exists hrK
    (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs none φ)
  have hrep := hsQ.write_toBC hrN hwP
  have hFR : Env.FoldFieldRewrite D Δ Γ N (.bot (some N) A) Ω (Ω.update i out) :=
    ⟨i, x, root, out, Q₀, T, n, αs, θ₀, τs, vs, ηs, φ, k, hk, Q, f', hcur, hget, hQ₀, hrK, hwK,
      hsQ.loanSpine, hrN, hwP, fun _ => .bot rfl rfl (.refl rfl) hforg hcompT, hxwf, hxal,
      hre _ (by simpa only [Value.toBC] using hrep), rfl⟩
  have hre' := hFR.reorg hwf hhw hs.2.2.1 hs.2.2.2.1 (fun hr => Value.read_botSome_m69D hr)
    fun {Γa} => ⟨fun _ => by simp [Value.AnchorsDead], fun h => by
      simpa [Value.AnchorsContained] using h⟩
  obtain ⟨hr, hs', hrel⟩ := hFR.realStep_m68D hs hre'
    fun r hr => by simpa [Value.resFalseLoans] using hr
  exact ⟨_, ⟨x, root, out, Q₀, T, n, αs, θ₀, τs, vs, ηs, φ, k, hk, Q, f', N, A, rfl, hget, hQ₀,
    hrK, hwK, hsQ.loanSpine, hrN, hwP, hNw, hFR, rfl⟩, hr, hs', hrel, fun h0 _ =>
    Env.stepFF_of_write_m493B hk hget hrK hsQ.loanSpine hrN
      (Write.append hrK (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl rfl hwP) hwK) rfl
      (fun hN => by simpa only [Value.FFAR] using hN) fun f'' hwP'' T_d hT hk' =>
        h0 _ (by simpa only [Value.toBC] using hsQ.write_toBC hrN hwP'') T_d hT hk'⟩

/-- **The `⊥` row**: under the hypotheses of `Env.botWrapAt_m79C` at an open site, a REAL step
    (class `rewriteK` of `Env.RealStepClass_m75D`: the wrapper has no borrow and no fold anchor
    of its own and keeps the unreserved loans) lowering `Env.realLt3P_m79C`, after which the
    binding reads a `⊥` wrapper at
    the site, so every promise pair whose root path passes strictly through the site is realized
    (`Value.promiseLanded_through_bot_m79C`) and every subject strictly below it is landed.
    Round m493B: with the field's re-check at `∅` under R10.3 (`hre0`; no caller). -/
theorem Env.botRow_m79C {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hs : Env.RealState_m68D D Δ Γ Ω)
    {i : Nat} {x : String} {root : Value} {Q₀ : PathElems} {T : String} {n : Nat}
    {αs : List (Option Lifetime)} {θ₀ : BC.Ty} {τs : List BC.Ty} {vs : List Value}
    {ηs : List Lifetime} {φ : Bool} {k : Nat} {Q : PathElems} {Q' : BC.PathElems}
    {N : Value} {A : BC.Ty}
    (hcur : i < Ω.curFrame.bindings.length) (hget : Ω.bindings[i]? = some (.named x, root))
    (hQ₀ : root.FoldedSpineAlong Q₀)
    (hrK : Read root Q₀ (.adt T n false (some (αs, θ₀)) τs vs ηs none φ)) (hk : k < vs.length)
    (hsQ : vs[k].SLPathFP Q Q') (hrN : Read vs[k] Q N) (hNw : ¬ N.IsWrapP_m79C)
    (hop : Env.WrapSiteOpen_m72D Ω i (Q₀ ++ .field k :: Q))
    (hfB : BC.Forgettable D Δ.toBC (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q₀) vs[k] Q) false N.toBC)
    (hcomp : BC.Compat D N.toBC A) (hA : A.WellFormed D Δ.toBC)
    (hre : ∀ σ', BC.Ty.LoanReplaceFP vs[k].toBC Q' N.toBC (.bot A) σ' →
      ∀ T_d, D.HasTypeDecl T T_d →
        ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
          BC.Subtype D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q₀) σ'
            (T_d.fieldTypesExists n αs τs (ηs.map some))[k])
    (hre0 : Env.FoldedFieldsAtEmpty D Δ Γ [] Ω →
      ∀ σ', BC.Ty.LoanReplaceFP vs[k].toBC Q' N.toBC (.bot A) σ' →
        ∀ T_d, D.HasTypeDecl T T_d →
          ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
            BC.Subtype D Δ.toBC (Env.hctx Γ Ω) ∅ σ'
              (T_d.fieldTypesExists n αs τs (ηs.map some))[k]) :
    ∃ Ω', Env.RealStepClass_m75D D Δ Γ Ω Ω' ∧ Reorg D Δ Γ Ω Γ Ω' ∧
      Env.RealState_m68D D Δ Γ Ω' ∧ Env.RealRel_m68D Ω Ω' ∧ Env.realLt3P_m79C Ω' Ω ∧
      ∃ (x' : String) (root' N' : Value) (A' : BC.Ty),
        Ω'.bindings[i]? = some (.named x', root') ∧
        Read root' (Q₀ ++ .field k :: Q) (.bot (some N') A') := by
  obtain ⟨Ω', hat, hr, hs', hrel, hFF⟩ := Env.botWrapAt_m79C hs hcur hget hQ₀ hrK hk hsQ hrN hNw
    hfB hcomp hA hre
  obtain ⟨hlt, hread⟩ := hat.realLt3P hop
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, N₁, A₁, -, -, -, -, -, -, -, -, -,
    hFR, -⟩ := hat
  exact ⟨Ω', .rewriteK (N := N₁) (u := .bot (some N₁) A₁) hFR
    (fun hr => Value.read_botSome_m69D hr)
    (fun {Γa} => ⟨fun _ => by simp [Value.AnchorsDead], fun h => by
      simpa [Value.AnchorsContained] using h⟩)
    (fun r hr => by simpa [Value.resFalseLoans] using hr) Value.MbFoldBack_m119D.botWrap_m119D
    (fun hff => hFF (hre0 hff) hff), hr, hs', hrel, hlt, hread⟩

end BorrowCheck.LLBCA

end
