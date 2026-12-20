module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldPassActRaise282
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldNoAnchSubject183
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldDeadImage
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.MembersUnexposed

/-!
# The fold pass's residue, round m326A: the outer subjects (X7-P) and the current-frame `⊥`-wrap (X6)

`reports/bc3-wA-m326.md`; plan #4 of `reports/bc3-wI-m317.md`.

* **X7-P** — port of investigator m246C's kernel-checked lemmas (`reports/bc3-wC-m246.md` cp. 2,
  scratch `w4/.../Tests/M246COuterSubjectScratch.lean`; conditional there on the conjunct
  `outer_unexposed`, now the stored field `Env.SimInvariant.outerUnexposed`): the initial lifetime
  of a subject of the fold pass is a MEMBER lifetime of the pass's context
  (`Env.foldPass_subject_memLfts_m246C`), so every OUTER subject is unexposed, i.e. deep below a
  `⊥` on its pin path or inside activated content (`Env.foldPass_outerSubject_belowBot_m246C`,
  and its `sim_inv` form `Env.SimInvariant.foldPass_outerBB_m326A`). The minimal landing witness
  (`Value.BelowBotD.exists_minimal_m246C`) and the exposed borrows' non-membership
  (`Env.MembersUnexposed_m210C.exposed_nonMember_m246C`) are the classification tools of
  OUTER-LAND (m246C cp. 2.4).
* **X6** — the current-frame `⊥`-wrap of a node of a folded field reached along a loan spine
  (`Env.FoldCurBotWrap_m326A`), a `cur` move (an `Env.FoldFieldRewrite`, so
  `fold_pass_fieldRewrite_m282B`), with no crossing test: in the current frame the carry is
  `of_outFrames_eq`. Producers from the field descent (`Value.fieldDesc_of_wf_fwv`): the descent
  reaching the subject `M` at a `⊥` (`Env.foldCurBotWrap_of_descBotM_m326A`), and Subtype-Bot
  ending the descent at a prefix whose node is forgettable at its own LLBCα index
  (`Env.foldCurBotWrap_of_descBotPre_m326A`; automatic at a mutable-borrow node,
  `Env.foldCurBotWrap_of_descBotPreMB_m326A`).
-/

@[expose] public section

namespace BorrowCheck.LLBCA
open BorrowCheck

/-! ## X7-P: the outer subjects of the pass are unexposed (m246C cp. 2, ported) -/

/-- **The initial lifetime of a subject of the fold pass is a member lifetime of the pass's
    context** (m246C, `reports/bc3-wC-m246.md` cp. 2): `α₀` is in `γ⃗` (live in `hideBase Γ γ⃗`) or
    hidden and anchor-reached from `γ⃗` (reached from a live lifetime), and it is neither frozen
    (`HideCtx.notFrozen`, `hidden_not_frozen`) nor frozen-reached (exactly `¬ ProtAfterHide`). -/
theorem Env.foldPass_subject_memLfts_m246C {Γ : BC.LftCtx} {γs : List Lifetime}
    (hh : HideCtx Γ γs) {Ω : Env} (hhw : Env.HiddenWf (hideBase Γ γs) Ω) {A : Lifetime → Prop}
    (hAh : ∀ a, A a → a ∈ γs ∨ a ∈ Ω.hidden)
    (hAr : ∀ a, A a → a ∈ γs ∨ ∃ γ ∈ γs, Relation.TransGen
      (fun x y => (x, y) ∈ Ω.anchors ∧ (x ∈ Ω.hidden ∨ x ∈ γs)) γ a)
    {α₀ : Lifetime} (hA : A α₀) (hnp : ¬ Ω.ProtAfterHide Γ γs α₀) :
    α₀ ∈ Env.memLfts_m210C (hideBase Γ γs) Ω := by
  unfold Env.memLfts_m210C
  refine Finset.mem_sdiff.mpr ⟨Finset.mem_union.mpr ?_, fun h => ?_⟩
  · rcases hAr α₀ hA with hγ | ⟨γ, hγ, ht⟩
    · exact .inl (hh.base_live.mpr (hh.live (List.mem_toFinset.mpr hγ)))
    · refine .inr (Env.mem_reach.mpr ⟨γ, hh.base_live.mpr (hh.live (List.mem_toFinset.mpr hγ)), ?_⟩)
      have key : ∀ {b}, Relation.TransGen
          (fun x y => (x, y) ∈ Ω.anchors ∧ (x ∈ Ω.hidden ∨ x ∈ γs)) γ b →
          Relation.TransGen (Env.AnchorStep Ω) γ b := by
        intro b hb
        induction hb with
        | single hs => exact .single ⟨hs.1, Env.mem_hidden_of_mem_anchors hs.1⟩
        | tail _ hs ih => exact .tail ih ⟨hs.1, Env.mem_hidden_of_mem_anchors hs.1⟩
      exact key ht
  · rcases Finset.mem_union.mp h with hf | hf
    · rcases hAh α₀ hA with hγ | hhid
      · rw [hh.base_frozen] at hf
        have : α₀ ∈ γs.toFinset ∩ Γ.frozen :=
          Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hγ, hf⟩
        rw [hh.notFrozen] at this
        simp at this
      · exact hhw.hidden_not_frozen_m147D α₀ hhid hf
    · obtain ⟨ζ, hζ, ht⟩ := Env.mem_reach.mp hf
      rw [hh.base_frozen] at hζ
      refine hnp ⟨ζ, hh.mem_kill_live_of_frozen hζ, ?_⟩
      have key : ∀ {b}, Relation.TransGen (Env.AnchorStep Ω) ζ b → Relation.TransGen
          (fun ζ η => (ζ, η) ∈ Ω.anchors ∧ (η ∈ Ω.hidden ∨ η ∈ γs)) ζ b := by
        intro b hb
        induction hb with
        | single hs => exact .single ⟨hs.1, .inl hs.2⟩
        | tail _ hs ih => exact .tail ih ⟨hs.1, .inl hs.2⟩
      exact key ht

/-- **Every outer subject of the fold pass is unexposed**, given `outer_unexposed` at the pass's
    context (m246C cp. 2). -/
theorem Env.foldPass_outerSubject_notExposed_m246C {D : BC.DeclCtx} {Γ : BC.LftCtx}
    {γs : List Lifetime} (hh : HideCtx Γ γs) {Ω : Env} (hhw : Env.HiddenWf (hideBase Γ γs) Ω)
    (hmu : Env.MembersUnexposed_m210C D (hideBase Γ γs) Ω) {A : Lifetime → Prop}
    (hAh : ∀ a, A a → a ∈ γs ∨ a ∈ Ω.hidden)
    (hAr : ∀ a, A a → a ∈ γs ∨ ∃ γ ∈ γs, Relation.TransGen
      (fun x y => (x, y) ∈ Ω.anchors ∧ (x ∈ Ω.hidden ∨ x ∈ γs)) γ a)
    {π_b : Path} {x : String} {root : Value} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
    {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hget : Ω.bindings[π_b.pos]? = some (.named x, root))
    (hrr : Read root π_b.projs (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    (hA : A α₀) (hnp : ¬ Ω.ProtAfterHide Γ γs α₀) (hout : Ω.OutsideCurFrame π_b) :
    ¬ root.ExposedMB D π_b.projs :=
  Env.membersUnexposed_iff_m210C.mp hmu π_b x root ℓ α₀ α τ_p_0 τ_p w hout hget hrr
    (.inl (Env.foldPass_subject_memLfts_m246C hh hhw hAh hAr hA hnp))

/-- **Every outer subject of the fold pass is deep below `⊥` or inside activated content**, given
    `outer_unexposed` at the pass's context (m246C cp. 2; the hypotheses are those of
    `fold_pass_residual_open_m172A` plus the conjunct). -/
theorem Env.foldPass_outerSubject_belowBot_m246C {D : BC.DeclCtx} {Γ : BC.LftCtx}
    {γs : List Lifetime} (hh : HideCtx Γ γs) {Ω : Env} (hhw : Env.HiddenWf (hideBase Γ γs) Ω)
    (hmu : Env.MembersUnexposed_m210C D (hideBase Γ γs) Ω) {A : Lifetime → Prop}
    (hAh : ∀ a, A a → a ∈ γs ∨ a ∈ Ω.hidden)
    (hAr : ∀ a, A a → a ∈ γs ∨ ∃ γ ∈ γs, Relation.TransGen
      (fun x y => (x, y) ∈ Ω.anchors ∧ (x ∈ Ω.hidden ∨ x ∈ γs)) γ a)
    {π_b : Path} {x : String} {root : Value} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
    {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hget : Ω.bindings[π_b.pos]? = some (.named x, root))
    (hrr : Read root π_b.projs (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) (hpa : root.PinAlong π_b.projs)
    (hA : A α₀) (hnp : ¬ Ω.ProtAfterHide Γ γs α₀) (hout : Ω.OutsideCurFrame π_b) :
    root.BelowBotD D π_b.projs ∨ root.InArlArbContent π_b.projs := by
  have hne := Env.foldPass_outerSubject_notExposed_m246C hh hhw hmu hAh hAr hget hrr hA hnp hout
  by_cases hb : root.BelowBotD D π_b.projs
  · exact .inl hb
  · by_cases hc : root.InArlArbContent π_b.projs
    · exact .inr hc
    · exact absurd ⟨Value.PinAlong.foldedSpine _ hpa, hb, hc⟩ hne

/-- **The outer subjects of the pass, from `sim_inv`** (round m326A): at a state of the pass
    (`Env.SimInvariant … (hideBase Γ γ⃗) [] Ω`, whose stored `outer_unexposed` is the member fact at
    the pass's context), a subject outside the current frame is deep below `⊥` on its pin path
    (`Value.BelowBotD`, the class OUTER-LAND of m246C) and outside activated content, or inside
    activated content (the class (D3-act)). -/
theorem Env.SimInvariant.foldPass_outerBB_m326A {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {γs : List Lifetime} (hh : HideCtx Γ γs) {Ω : Env}
    (hinv : Env.SimInvariant D Δ (hideBase Γ γs) [] Ω) {A : Lifetime → Prop}
    (hAh : ∀ a, A a → a ∈ γs ∨ a ∈ Ω.hidden)
    (hAr : ∀ a, A a → a ∈ γs ∨ ∃ γ ∈ γs, Relation.TransGen
      (fun x y => (x, y) ∈ Ω.anchors ∧ (x ∈ Ω.hidden ∨ x ∈ γs)) γ a)
    {π_b : Path} {x : String} {root : Value} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
    {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hget : Ω.bindings[π_b.pos]? = some (.named x, root))
    (hrr : Read root π_b.projs (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) (hpa : root.PinAlong π_b.projs)
    (hA : A α₀) (hnp : ¬ Ω.ProtAfterHide Γ γs α₀) :
    Ω.curFrame.bindings.length ≤ π_b.pos →
      (root.BelowBotD D π_b.projs ∧ ¬ root.InArlArbContent π_b.projs) ∨
        root.InArlArbContent π_b.projs := by
  intro hout
  have hcons : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
  have hhw : Env.HiddenWf (hideBase Γ γs) Ω := hcons ▸ hinv.hiddenWf
  rcases Env.foldPass_outerSubject_belowBot_m246C hh hhw hinv.outerUnexposed_nil_m258B hAh hAr
      hget hrr hpa hA hnp hout with hb | hc
  · by_cases hc : root.InArlArbContent π_b.projs
    · exact .inr hc
    · exact .inl ⟨hb, hc⟩
  · exact .inr hc

/-- **No subject of the pass lies in an outer frame, by the stored `outer_mb_syn`** (round m402A;
    the fold-pass form of `Env.WalkViolator.not_outer_m402A`; formerly
    `Env.SimInvariant.foldPass_outerArl_m398A`, the activated-content form of C2-FD's clause): a
    subject's initial lifetime is a member lifetime of the pass's context
    (`Env.foldPass_subject_memLfts_m246C`: neither frozen nor frozen-reached), its pin path is a
    folded spine and, being pinnable for `α₀`, lies inside no fold hiding `α₀`'s chain; V1's
    exemption-free clause `Env.OuterMbSyn_m353I` leaves no outer case. In particular OUTER-LAND
    (`Value.BelowBotD` outside activated content, the first disjunct of
    `Env.SimInvariant.foldPass_outerBB_m326A`) and its activated-content twin (D3-act) are empty. -/
theorem Env.SimInvariant.foldPass_cur_m402A {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {γs : List Lifetime} (hh : HideCtx Γ γs) {Ω : Env}
    (hinv : Env.SimInvariant D Δ (hideBase Γ γs) [] Ω) {A : Lifetime → Prop}
    (hAh : ∀ a, A a → a ∈ γs ∨ a ∈ Ω.hidden)
    (hAr : ∀ a, A a → a ∈ γs ∨ ∃ γ ∈ γs, Relation.TransGen
      (fun x y => (x, y) ∈ Ω.anchors ∧ (x ∈ Ω.hidden ∨ x ∈ γs)) γ a)
    {π_b : Path} {x : String} {root : Value} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
    {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hget : Ω.bindings[π_b.pos]? = some (.named x, root))
    (hrr : Read root π_b.projs (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) (hpa : root.PinAlong π_b.projs)
    (hA : A α₀) (hnp : ¬ Ω.ProtAfterHide Γ γs α₀) (hpin : Ω.PinnablePath α₀ π_b) :
    π_b.pos < Ω.curFrame.bindings.length := by
  refine Nat.lt_of_not_le fun hout => ?_
  have hcons : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
  have hhw : Env.HiddenWf (hideBase Γ γs) Ω := hcons ▸ hinv.hiddenWf
  have hmb : Env.OuterMbSyn_m353I (hideBase Γ γs) Ω := hcons ▸ hinv.outerMbSyn
  have hmem := Env.foldPass_subject_memLfts_m246C hh hhw hAh hAr hA hnp
  unfold Env.memLfts_m210C at hmem
  have hnfz : α₀ ∉ (hideBase Γ γs).frozen ∪ Env.frz (hideBase Γ γs) Ω :=
    (Finset.mem_sdiff.mp hmem).2
  rcases (hmb π_b.pos x root π_b.projs ℓ α₀ α τ_p_0 τ_p w hout hget hrr).1
      (fun h => hnfz (Finset.mem_union_left _ h)) (fun h => hnfz (Finset.mem_union_right _ h))
    with h | h
  · exact h (Value.PinAlong.foldedSpine _ hpa)
  · obtain ⟨x', root', hget', hal⟩ := hpin
    rw [hget] at hget'
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj hget')
    obtain ⟨Q, e, S, Tau, n, αs, τs, υs, ηs, ζ, φ, hP, hr, hη⟩ := h
    apply hal Q e S _ hP hr
    simp only [Value.PinBlocks, Value.ownHidden, Value.foldInfo]
    rcases hη with hη | ⟨η, hη, hc⟩
    · exact ⟨α₀, hη, .inl rfl⟩
    · exact ⟨η, hη, .inr hc⟩

/-- View-lifetime twin of `foldPass_cur_m402A`: a borrow `MB(ℓ, α₀, some a, ...)` whose current
    lifetime `a ∈ A` is unprotected after the hide and pinnable along `π_b` is in the current
    frame (from `Env.OuterMbSyn_m353I`'s second conjunct). -/
theorem Env.SimInvariant.foldPass_cur_view {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {γs : List Lifetime} (hh : HideCtx Γ γs) {Ω : Env}
    (hinv : Env.SimInvariant D Δ (hideBase Γ γs) [] Ω) {A : Lifetime → Prop}
    (hAh : ∀ a, A a → a ∈ γs ∨ a ∈ Ω.hidden)
    (hAr : ∀ a, A a → a ∈ γs ∨ ∃ γ ∈ γs, Relation.TransGen
      (fun x y => (x, y) ∈ Ω.anchors ∧ (x ∈ Ω.hidden ∨ x ∈ γs)) γ a)
    {π_b : Path} {x : String} {root : Value} {ℓ : LoanId} {α₀ a : Lifetime}
    {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hget : Ω.bindings[π_b.pos]? = some (.named x, root))
    (hrr : Read root π_b.projs (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w)) (hpa : root.PinAlong π_b.projs)
    (hA : A a) (hnp : ¬ Ω.ProtAfterHide Γ γs a) (hpin : Ω.PinnablePath a π_b) :
    π_b.pos < Ω.curFrame.bindings.length := by
  refine Nat.lt_of_not_le fun hout => ?_
  have hcons : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
  have hhw : Env.HiddenWf (hideBase Γ γs) Ω := hcons ▸ hinv.hiddenWf
  have hmb : Env.OuterMbSyn_m353I (hideBase Γ γs) Ω := hcons ▸ hinv.outerMbSyn
  have hmem := Env.foldPass_subject_memLfts_m246C hh hhw hAh hAr hA hnp
  unfold Env.memLfts_m210C at hmem
  have hnfz : a ∉ (hideBase Γ γs).frozen ∪ Env.frz (hideBase Γ γs) Ω :=
    (Finset.mem_sdiff.mp hmem).2
  rcases (hmb π_b.pos x root π_b.projs ℓ α₀ (some a) τ_p_0 τ_p w hout hget hrr).2 a rfl
      (fun h => hnfz (Finset.mem_union_left _ h)) (fun h => hnfz (Finset.mem_union_right _ h))
    with h | h
  · exact h (Value.PinAlong.foldedSpine _ hpa)
  · obtain ⟨x', root', hget', hal⟩ := hpin
    rw [hget] at hget'
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj hget')
    obtain ⟨Q, e, S, Tau, n, αs, τs, υs, ηs, ζ, φ, hP, hr, hη⟩ := h
    apply hal Q e S _ hP hr
    simp only [Value.PinBlocks, Value.ownHidden, Value.foldInfo]
    rcases hη with hη | ⟨η, hη, hc⟩
    · exact ⟨a, hη, .inl rfl⟩
    · exact ⟨η, hη, .inr hc⟩

/-- A landing witness of minimal depth: no strict prefix of the position of its `⊥` is deep below
    `⊥` (m246C cp. 2.4). -/
theorem Value.BelowBotD.exists_minimal_m246C {D : BC.DeclCtx} {root : Value} {S : PathElems}
    (h : root.BelowBotD D S) :
    ∃ (Q : PathElems) (v : Value) (τ : BC.Ty) (S₁ S₂ : PathElems) (A : BC.Ty),
      S = Q ++ S₁ ++ S₂ ∧ root.TypeAnchor D Q v τ ∧ Value.StructAtD D true v τ S₁ (.bot A) ∧
      ∀ S' S'', Q ++ S₁ = S' ++ S'' → S'' ≠ [] → ¬ root.BelowBotD D S' := by
  classical
  have hex : ∃ n, ∃ (Q : PathElems) (v : Value) (τ : BC.Ty) (S₁ S₂ : PathElems) (A : BC.Ty),
      S = Q ++ S₁ ++ S₂ ∧ root.TypeAnchor D Q v τ ∧ Value.StructAtD D true v τ S₁ (.bot A) ∧
      (Q ++ S₁).length = n := by
    obtain ⟨Q, v, τ, S₁, S₂, A, h1, h2, h3⟩ := h
    exact ⟨_, Q, v, τ, S₁, S₂, A, h1, h2, h3, rfl⟩
  obtain ⟨Q, v, τ, S₁, S₂, A, h1, h2, h3, h4⟩ := Nat.find_spec hex
  refine ⟨Q, v, τ, S₁, S₂, A, h1, h2, h3, ?_⟩
  rintro S' S'' hS hne ⟨Q', v', τ', S₁', S₂', A', g1, g2, g3⟩
  have hlen : (Q' ++ S₁').length < Nat.find hex := by
    have hl := congrArg List.length hS
    have hl' := congrArg List.length g1
    have hpos := List.length_pos_of_ne_nil hne
    simp only [List.length_append] at hl hl' h4 ⊢
    omega
  refine Nat.find_min hex hlen ⟨Q', v', τ', S₁', S₂' ++ S'' ++ S₂, A', ?_, g2, g3, rfl⟩
  rw [h1, hS, g1]
  simp [List.append_assoc]

/-- **An exposed outer borrow carries no member lifetime** (the contrapositive of
    `outer_unexposed`, m246C cp. 2.4): the crossed borrows of a minimal landing witness outside
    activated content are of this kind. -/
theorem Env.MembersUnexposed_m210C.exposed_nonMember_m246C {D : BC.DeclCtx} {Γ : BC.LftCtx}
    {Ω : Env} (hmu : Env.MembersUnexposed_m210C D Γ Ω) {q : Path} {x : String} {root : Value}
    {ℓ : LoanId} {β₀ : Lifetime} {β : Option Lifetime} {σ_0 σ : BC.Ty} {u : Value}
    (hout : Ω.OutsideCurFrame q) (hget : Ω.bindings[q.pos]? = some (.named x, root))
    (hr : Read root q.projs (.mutBorrow ℓ β₀ β σ_0 σ u)) (hex : root.ExposedMB D q.projs) :
    β₀ ∉ Env.memLfts_m210C Γ Ω ∧ ∀ b, β = some b → b ∉ Env.memLfts_m210C Γ Ω :=
  ⟨fun h => Env.membersUnexposed_iff_m210C.mp hmu q x root ℓ β₀ β σ_0 σ u hout hget hr (.inl h) hex,
    fun b hb h =>
      Env.membersUnexposed_iff_m210C.mp hmu q x root ℓ β₀ β σ_0 σ u hout hget hr
        (.inr ⟨b, hb, h⟩) hex⟩

/-- A path entering activated content keeps doing so when extended. -/
theorem Value.InArlArbContent.append_m326A {root : Value} {S : PathElems} (T : PathElems)
    (h : root.InArlArbContent S) : root.InArlArbContent (S ++ T) := by
  obtain ⟨Q₀, R, u, rfl, hr, hu⟩ := h
  exact ⟨Q₀, R ++ T, u, by simp, hr, hu⟩

/-- **OUTER-LAND, the crossed borrows of a minimal landing witness carry no member lifetime**
    (round m326A; m246C cp. 2.4, kernel-checked there as two separate lemmas, assembled here): an
    outer subject of the pass deep below `⊥` and outside activated content has a landing witness
    (anchor at `Q`, `⊥` reached along `S₁`) of minimal depth, and every mutable borrow read at a
    strict prefix `S'` of `Q ++ S₁` is EXPOSED (on the folded spine, not deep below `⊥` by
    minimality, not in activated content), so by `outer_unexposed` neither its initial lifetime
    nor its view is a member lifetime of the pass's context: each is frozen, frozen-reached, or
    neither live nor protected. This is the classification of OUTER-LAND's crossings (L0 / L1-fz /
    L1-dead / L2). -/
theorem Env.SimInvariant.foldPass_outerLandCross_m326A {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {γs : List Lifetime} {Ω : Env}
    (hinv : Env.SimInvariant D Δ (hideBase Γ γs) [] Ω)
    {π_b : Path} {x : String} {root : Value}
    (hget : Ω.bindings[π_b.pos]? = some (.named x, root)) (hpa : root.PinAlong π_b.projs)
    (hout : Ω.curFrame.bindings.length ≤ π_b.pos) (hbb : root.BelowBotD D π_b.projs)
    (hnc : ¬ root.InArlArbContent π_b.projs) :
    ∃ (Q : PathElems) (v : Value) (τ : BC.Ty) (S₁ S₂ : PathElems) (A : BC.Ty),
      π_b.projs = Q ++ S₁ ++ S₂ ∧ root.TypeAnchor D Q v τ ∧
      Value.StructAtD D true v τ S₁ (.bot A) ∧
      ∀ (S' S'' : PathElems) (ℓ : LoanId) (β₀ : Lifetime) (β : Option Lifetime) (σ_0 σ : BC.Ty)
        (u : Value), Q ++ S₁ = S' ++ S'' → S'' ≠ [] →
        Read root S' (.mutBorrow ℓ β₀ β σ_0 σ u) →
        β₀ ∉ Env.memLfts_m210C (hideBase Γ γs) Ω ∧
          ∀ b, β = some b → b ∉ Env.memLfts_m210C (hideBase Γ γs) Ω := by
  obtain ⟨Q, v, τ, S₁, S₂, A, hS, hanc, hst, hmin⟩ := Value.BelowBotD.exists_minimal_m246C hbb
  refine ⟨Q, v, τ, S₁, S₂, A, hS, hanc, hst, fun S' S'' ℓ β₀ β σ_0 σ u hQS hne hr => ?_⟩
  have hπ : π_b.projs = S' ++ (S'' ++ S₂) := by
    rw [hS, hQS]
    simp
  have hpa' : root.PinAlong (S' ++ (S'' ++ S₂)) := hπ ▸ hpa
  have hex : root.ExposedMB D S' :=
    ⟨Value.PinAlong.foldedSpine S' (Value.PinAlong.prefix_of_append S' hpa'),
      hmin S' S'' hQS hne,
      fun hc => hnc (hπ ▸ hc.append_m326A (S'' ++ S₂))⟩
  exact hinv.outerUnexposed_nil_m258B.exposed_nonMember_m246C (q := ⟨π_b.pos, S'⟩) hout hget hr hex

/-! ## X6: the current-frame `⊥`-wrap along a loan spine of a folded field -/

/-- Proof-only (round m326A, X6 of `reports/bc3-wI-m317.md`): **a current-frame `⊥`-wrap
    candidate on the subject's path** — the subject's path `π_b` (in the current frame) crosses the
    field `k` (value `f`) of an unanchored folded value read at `Q₀`, then a LOAN SPINE `W` of the
    field (`Value.LoanSpineAlong false`: structural heads, fake mutable / shared loans, reserved
    loans with a current, if-then-else nodes) to a node `c` above the subject (`S` the rest); the
    write `c ↦ ⊥(c) : τ_b` has `c` forgettable at its own LLBCα index and compatible with `τ_b`
    (`τ_b` well formed), and re-checks the field against `K`'s field type in `Γ^Ω`. Unlike
    `Env.WrapSelectL_m195B` (`hleaf`) the path need not be structural and no crossed borrow is
    tested: in the current frame the step is a `cur` move (the outer frames are kept). -/
def Env.FoldCurBotWrap_m326A (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env)
    (root : Value) (π_b : Path) : Prop :=
  ∃ (Q₀ W S : PathElems) (k : Nat) (T : String) (n : Nat) (αs : List (Option Lifetime))
    (θ₀ : BC.Ty) (τs : List BC.Ty) (vs : List Value) (ηs : List Lifetime) (φ : Bool)
    (f c : Value) (τ_b : BC.Ty) (f' : Value),
    π_b.pos < Ω.curFrame.bindings.length ∧ π_b.projs = Q₀ ++ .field k :: (W ++ S) ∧
    Read root Q₀ (.adt T n false (some (αs, θ₀)) τs vs ηs none φ) ∧ vs[k]? = some f ∧
    f.LoanSpineAlong false W ∧ Read f W c ∧ Write f W (.bot (some c) τ_b) f' ∧
    CompatType D c τ_b ∧ BC.Ty.WellFormed D Δ.toBC τ_b ∧
    Forgettable D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q₀) f W) false c ∧
    (∀ T_d, D.HasTypeDecl T T_d →
      ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
        BC.Subtype D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q₀) f'.toBC
          (T_d.fieldTypesExists n αs τs (ηs.map some))[k])

/-- A candidate is in the current frame. -/
theorem Env.FoldCurBotWrap_m326A.cur {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    {root : Value} {π_b : Path} (h : Env.FoldCurBotWrap_m326A D Δ Γ Ω root π_b) :
    π_b.pos < Ω.curFrame.bindings.length := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hcur, -⟩ := h
  exact hcur

/-- Proof-only (round m521B): **the located write of an X6 `⊥`-wrap** — the decomposition the step
    used (the body of `Env.FoldCurBotWrap_m326A`) with its target `Ω.update π_b.pos out` and the
    whole write, exported for the R10.3 carry at the dispatcher. -/
def Env.FoldCurBotWrapOut_m521B (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env)
    (root : Value) (π_b : Path) (Ω' : Env) : Prop :=
  ∃ (Q₀ W S : PathElems) (k : Nat) (T : String) (n : Nat) (αs : List (Option Lifetime))
    (θ₀ : BC.Ty) (τs : List BC.Ty) (vs : List Value) (ηs : List Lifetime) (φ : Bool)
    (f c : Value) (τ_b : BC.Ty) (f' out : Value),
    π_b.projs = Q₀ ++ .field k :: (W ++ S) ∧
    Read root Q₀ (.adt T n false (some (αs, θ₀)) τs vs ηs none φ) ∧ vs[k]? = some f ∧
    f.LoanSpineAlong false W ∧ Read f W c ∧ Write f W (.bot (some c) τ_b) f' ∧
    CompatType D c τ_b ∧ BC.Ty.WellFormed D Δ.toBC τ_b ∧
    (∀ T_d, D.HasTypeDecl T T_d →
      ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
        BC.Subtype D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q₀) f'.toBC
          (T_d.fieldTypesExists n αs τs (ηs.map some))[k]) ∧
    Ω' = Ω.update π_b.pos out ∧ Write root (Q₀ ++ .field k :: W) (.bot (some c) τ_b) out

/-- **The current-frame `⊥`-wrap is a step of the pass burying the subject** (round m326A, X6):
    an `Env.FoldFieldRewrite` of the node `c` into `⊥(some c) τ_b` (`fold_pass_fieldRewrite_m282B`,
    move `cur`); the wrapped node holds the subject, so one open mutable borrow fewer, and the
    reserved loans with a current are kept (the `⊥` retains `c`). -/
theorem fold_pass_curBotWrap_m326A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx}
    {A : Lifetime → Prop} {Ω : Env} (hinv : Env.SimInvariant D Δ Γ₀ [] Ω)
    (hdvp : Env.DeadVisiblePinnedP A Ω) {π_b : Path} {x : String} {root : Value} {ℓ : LoanId}
    {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hget : Ω.bindings[π_b.pos]? = some (.named x, root))
    (hrr : Read root π_b.projs (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) (hpa : root.PinAlong π_b.projs)
    (hc : Env.FoldCurBotWrap_m326A D Δ Γ₀ Ω root π_b) :
    ∃ Ω', Env.FoldPassStep D Δ Γ₀ A Ω Ω' ∧ Ω'.openMbCount < Ω.openMbCount ∧
      Ω'.rlTrueCount = Ω.rlTrueCount ∧ Env.FoldCurBotWrapOut_m521B D Δ Γ₀ Ω root π_b Ω' := by
  obtain ⟨Q₀, W, S, k, T, n, αs, θ₀, τs, vs, ηs, φ, f, c, τ_b, f', hcur, hπ, hrK, hf, hW, hrc,
    hwc, hcomp, hτb, hforg, hre⟩ := hc
  obtain ⟨hkv, rfl⟩ := List.getElem?_eq_some_iff.mp hf
  have hcons : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
  have hwf : Env.WellFormedAndLive D Δ Γ₀ Ω := hcons ▸ hinv.core.wellFormedAndLive
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hl : Ω.lookup π_b.pos = some root := by simp [Env.lookup, hget]
  have hproj : π_b.projs = (Q₀ ++ .field k :: W) ++ S := by
    rw [hπ]
    simp
  have hpa' : root.PinAlong ((Q₀ ++ .field k :: W) ++ S) := hproj ▸ hpa
  have hrr' : Read root ((Q₀ ++ .field k :: W) ++ S) (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) :=
    hproj ▸ hrr
  have hQ₀ : root.FoldedSpineAlong Q₀ :=
    Value.PinAlong.foldedSpine Q₀ (Value.PinAlong.prefix_of_append Q₀ (by
      simpa only [List.append_assoc, List.cons_append] using hpa'))
  have hwfK := Value.WellFormed.read_at_spine hrK (hwf.bindingsWf _ hmem) hQ₀
  have hKspine : (Value.adt T n false (some (αs, θ₀)) τs vs ηs none φ).FoldedSpineAlong
      (.field k :: W) :=
    ⟨vs[k], List.getElem?_eq_getElem hkv, Value.LoanSpineAlong.foldedSpine W hW⟩
  have hnwf := Value.WellFormed.read_at_spine
    (Read.cons_iff.mpr ⟨vs[k], by simp [Value.childAt, hkv], hrc⟩) hwfK hKspine
  simp only [Value.alphaAt, List.getElem?_eq_getElem hkv] at hnwf
  have hrA : Read root (Q₀ ++ .field k :: W) c :=
    hrK.append (.fieldAdt rfl (List.getElem?_eq_getElem hkv) rfl hrc)
  have halN : c.AllValidLifetimes (Env.hctx Γ₀ Ω) :=
    (hwf.allLive_read_hctx (EnvRead.base (π := ⟨π_b.pos, []⟩) hl (.base rfl rfl))).read hrA
  obtain ⟨out, hwK⟩ := read_write_exists hrK
    (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs none φ)
  have hxwf : (Value.bot (some c) τ_b).WellFormed D Δ (Env.hctx Γ₀ Ω)
      (Value.alphaAt (Env.hctx Γ₀ Ω) (Value.alphaAt (Env.hctx Γ₀ Ω) ∅ root Q₀) vs[k] W) := by
    unfold Value.WellFormed
    exact ⟨hforg, hcomp, hnwf, hτb⟩
  have hxal : (Value.bot (some c) τ_b).AllValidLifetimes (Env.hctx Γ₀ Ω) := by
    unfold Value.AllValidLifetimes
    exact halN
  have hFR : Env.FoldFieldRewrite D Δ Γ₀ c (.bot (some c) τ_b) Ω (Ω.update π_b.pos out) :=
    ⟨π_b.pos, x, root, out, Q₀, T, n, αs, θ₀, τs, vs, ηs, φ, k, hkv, W, f', hcur, hget, hQ₀, hrK,
      hwK, hW, hrc, hwc, fun _ => .bot rfl rfl (.refl rfl) hforg hcomp, hxwf, hxal, hre, rfl⟩
  obtain ⟨hstep, hrl, hmb, -⟩ := fold_pass_fieldRewrite_m282B hinv hdvp hFR
    (fun hr => Value.read_botSome_m69D hr)
    (fun {Γa} => ⟨fun _ => by simp [Value.AnchorsDead], fun h => by
      simpa [Value.AnchorsContained] using h⟩)
    (fun r hr => by simpa [Value.resFalseLoans] using hr)
    Value.MbFoldBack_m119D.botWrap_m119D
    (fun _ _ _ _ _ he => by cases he)
  have h4 := (Read.down_m18 hrA hrr').openMbCount_le
    (fun hb => hpa'.bot_not_mem (List.mem_append_right _ hb))
    ((Value.PinAlong.noVml hpa').drop hrA)
  simp only [Value.openMbCount, Value.rlTrueCount] at h4 hmb hrl
  exact ⟨_, hstep, by omega, by omega, ⟨Q₀, W, S, k, T, n, αs, θ₀, τs, vs, ηs, φ, vs[k], c, τ_b, f',
    out, hπ, hrK, List.getElem?_eq_getElem hkv, hW, hrc, hwc, hcomp, hτb, hre, rfl,
    Write.append hrK (.fieldAdt rfl (List.getElem?_eq_getElem hkv) rfl rfl hwc) hwK⟩⟩

/-- **A `⊥` reached by the field descent at a node of the subject's path is a candidate**
    (round m326A, X6; the producer from `Value.fieldDesc_of_wf_fwv`): in the current frame, inside
    the field `k` (value `f`) of an unanchored folded value at `Q₀`, the node `N` read at the
    `Value.SLPathFP` prefix `R₁` (BC image `P₁`) of the subject's path is typed `N ≤ ⊥A` at the
    descent's index `Α'`, with the descent's rebuild; if `N`'s view is forgettable at `N`'s own
    LLBCα index, the `⊥`-wrap of `N` is an `Env.FoldCurBotWrap_m326A`: `A`'s well-formedness and
    the compatibility from Subtype-Bot's premises (`BC.SubtypeTF.bot_premises`), the re-check from
    the rebuild with the reflexive leaf `⊥A ≤ ⊥A`. Both outcomes of the descent fit: the subject
    itself reached at a `⊥` (`R₂ = []`, `N = M`), and Subtype-Bot ending the descent at a prefix
    (`SubtypeTF.ArlPreJ`'s first disjunct). -/
theorem Env.foldCurBotWrap_of_desc_m326A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hhw : Env.HiddenWf Γ Ω) {π_b : Path}
    {x : String} {root : Value} {Q₀ R₁ R₂ : PathElems} {k : Nat} {T : String} {n : Nat}
    {αs : List (Option Lifetime)} {θ₀ : BC.Ty} {τs : List BC.Ty} {vs : List Value}
    {ηs : List Lifetime} {φ : Bool} {f N : Value} {P₁ : BC.PathElems} {T_d : BC.TypeDecl}
    {A : BC.Ty} {Α' : BC.LftSet}
    (hget : Ω.bindings[π_b.pos]? = some (.named x, root)) (hpa : root.PinAlong π_b.projs)
    (hcur : π_b.pos < Ω.curFrame.bindings.length)
    (hπ : π_b.projs = Q₀ ++ .field k :: (R₁ ++ R₂))
    (hrK : Read root Q₀ (.adt T n false (some (αs, θ₀)) τs vs ηs none φ))
    (hf : vs[k]? = some f) (hs₁ : f.SLPathFP R₁ P₁) (hrN : Read f R₁ N)
    (hT : D.HasTypeDecl T T_d) (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length)
    (hj : BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Α' N.toBC (.bot A))
    (hreb : ∀ w' σ', BC.Ty.LoanReplaceFP f.toBC P₁ N.toBC w' σ' →
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Α' w' (.bot A) →
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q₀) σ'
        (T_d.fieldTypesExists n αs τs (ηs.map some))[k])
    (hfN : BC.Forgettable D Δ.toBC (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q₀) f R₁) false
      N.toBC) :
    Env.FoldCurBotWrap_m326A D Δ Γ Ω root π_b := by
  obtain ⟨hkv, rfl⟩ := List.getElem?_eq_some_iff.mp hf
  have hD : D.WellFormed := hwf.declsWf
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hl : Ω.lookup π_b.pos = some root := by simp [Env.lookup, hget]
  set Γh := Env.hctx Γ Ω
  have hpa₀ : root.PinAlong (Q₀ ++ .field k :: (R₁ ++ R₂)) := hπ ▸ hpa
  have hQ₀ : root.FoldedSpineAlong Q₀ :=
    Value.PinAlong.foldedSpine Q₀ (Value.PinAlong.prefix_of_append Q₀ hpa₀)
  have hwfK := Value.WellFormed.read_at_spine hrK (hwf.bindingsWf _ hmem) hQ₀
  have hwfK₀ := hwfK
  obtain ⟨T_d', hT', -, -, -, -, -, -, -, -, -, hvs, -⟩ := hwfK₀
  cases hT.unique hT'
  have hfwf : vs[k].toBC.WellFormed D Δ.toBC :=
    ((Values.WellFormed.get hvs k hkv).weak hD).toBCWF
  have hwN : N.toBC.WellFormed D Δ.toBC := (hs₁.read_toBC hrN).wellFormed hfwf
  obtain ⟨-, hcA, hAwf⟩ := BC.SubtypeTF.bot_premises hD hwN hj
  have hKspine : (Value.adt T n false (some (αs, θ₀)) τs vs ηs none φ).FoldedSpineAlong
      (.field k :: R₁) :=
    ⟨vs[k], List.getElem?_eq_getElem hkv, Value.LoanSpineAlong.foldedSpine R₁ hs₁.loanSpine⟩
  have hnwf := Value.WellFormed.read_at_spine
    (Read.cons_iff.mpr ⟨vs[k], by simp [Value.childAt, hkv], hrN⟩) hwfK hKspine
  simp only [Value.alphaAt, List.getElem?_eq_getElem hkv] at hnwf
  have hrAll : Read root (Q₀ ++ .field k :: R₁) N :=
    hrK.append (.fieldAdt rfl (List.getElem?_eq_getElem hkv) rfl hrN)
  have hEN : EnvRead Ω ⟨π_b.pos, Q₀ ++ .field k :: R₁⟩ N := .base hl hrAll
  have halN : N.AllValidLifetimes Γh :=
    (hwf.allLive_read_hctx (EnvRead.base (π := ⟨π_b.pos, []⟩) hl (.base rfl rfl))).read hrAll
  have hHLN : N.HiddenLive Γh := fun η hη =>
    (Env.hctx_live_mem_iff Γ Ω η).mpr (.inr (hEN.hidden_subset η hη))
  have hbot : PathElem.bot ∉ Q₀ ++ .field k :: R₁ := by
    simp only [List.mem_append, List.mem_cons, reduceCtorEq, false_or, not_or]
    exact ⟨hQ₀.var_bot_not_mem.2,
      (Value.LoanSpineAlong.foldedSpine R₁ hs₁.loanSpine).var_bot_not_mem.2⟩
  have hancN : N.AnchorsDead Γh := Read.anchorsDead_of_binding hhw hmem hrAll hbot
  have hforg := Forgettable.of_toBC hD hnwf halN rfl hfN hHLN hancN
  have hcompT : CompatType D N A := by
    unfold CompatType
    exact hcA.symm
  obtain ⟨f', hwP⟩ := read_write_exists hrN (.bot (some N) A)
  have hrep := hs₁.write_toBC hrN hwP
  refine ⟨Q₀, R₁, R₂, k, T, n, αs, θ₀, τs, vs, ηs, φ, vs[k], N, A, f', hcur, hπ, hrK,
    List.getElem?_eq_getElem hkv, hs₁.loanSpine, hrN, hwP, hcompT, hAwf, hforg,
    fun T_d' hT' _ => ?_⟩
  cases hT.unique hT'
  exact (hreb _ _ hrep (.refl (by simp [Value.toBC]))).toSubtype

/-- **At a mutable-borrow node the forgettability of the producer is automatic** (round m326A):
    a mutable borrow type's forgettability is index-free (`BC.Forgettable.mutBorrow_inv`: its
    premises are a kill-context subtyping and the content's forgettability `inside`), so Subtype-Bot
    at the descent's index gives it at the node's own LLBCα index. Hence the descent reaching the
    subject `M` itself at a `⊥` (slice `restCur` (F′) "`⊥` at `M`"), or ending by Subtype-Bot at
    a crossed mutable borrow above `M` (part of (B)), is always a candidate. -/
theorem Env.foldCurBotWrap_of_descMB_m326A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hhw : Env.HiddenWf Γ Ω) {π_b : Path}
    {x : String} {root : Value} {Q₀ R₁ R₂ : PathElems} {k : Nat} {T : String} {n : Nat}
    {αs : List (Option Lifetime)} {θ₀ : BC.Ty} {τs : List BC.Ty} {vs : List Value}
    {ηs : List Lifetime} {φ : Bool} {f : Value} {P₁ : BC.PathElems} {T_d : BC.TypeDecl}
    {A : BC.Ty} {Α' : BC.LftSet} {ℓc : LoanId} {αc₀ : Lifetime} {αc : Option Lifetime}
    {τc_0 τc : BC.Ty} {wc : Value}
    (hget : Ω.bindings[π_b.pos]? = some (.named x, root)) (hpa : root.PinAlong π_b.projs)
    (hcur : π_b.pos < Ω.curFrame.bindings.length)
    (hπ : π_b.projs = Q₀ ++ .field k :: (R₁ ++ R₂))
    (hrK : Read root Q₀ (.adt T n false (some (αs, θ₀)) τs vs ηs none φ))
    (hf : vs[k]? = some f) (hs₁ : f.SLPathFP R₁ P₁)
    (hrN : Read f R₁ (.mutBorrow ℓc αc₀ αc τc_0 τc wc))
    (hT : D.HasTypeDecl T T_d) (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length)
    (hj : BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Α' (.mutBorrow αc τc wc.toBC) (.bot A))
    (hreb : ∀ w' σ', BC.Ty.LoanReplaceFP f.toBC P₁ (.mutBorrow αc τc wc.toBC) w' σ' →
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Α' w' (.bot A) →
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q₀) σ'
        (T_d.fieldTypesExists n αs τs (ηs.map some))[k]) :
    Env.FoldCurBotWrap_m326A D Δ Γ Ω root π_b := by
  have hD : D.WellFormed := hwf.declsWf
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hCto : (Value.mutBorrow ℓc αc₀ αc τc_0 τc wc).toBC = .mutBorrow αc τc wc.toBC := by
    rw [Value.toBC]
  have hpa₀ : root.PinAlong (Q₀ ++ .field k :: (R₁ ++ R₂)) := hπ ▸ hpa
  have hQ₀ : root.FoldedSpineAlong Q₀ :=
    Value.PinAlong.foldedSpine Q₀ (Value.PinAlong.prefix_of_append Q₀ hpa₀)
  obtain ⟨hkv, rfl⟩ := List.getElem?_eq_some_iff.mp hf
  have hwfK := Value.WellFormed.read_at_spine hrK (hwf.bindingsWf _ hmem) hQ₀
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hvs, -⟩ := hwfK
  have hfwf : vs[k].toBC.WellFormed D Δ.toBC :=
    ((Values.WellFormed.get hvs k hkv).weak hD).toBCWF
  have hσQ := hs₁.read_toBC hrN
  rw [hCto] at hσQ
  have hwN := hσQ.wellFormed hfwf
  obtain ⟨hfB, -, -⟩ := BC.SubtypeTF.bot_premises hD hwN hj
  obtain ⟨hkf, hcf⟩ := BC.Forgettable.mutBorrow_inv hD hwN hfB
  refine Env.foldCurBotWrap_of_desc_m326A hwf hhw hget hpa hcur hπ hrK
    (List.getElem?_eq_getElem hkv) hs₁ hrN hT hk' (hCto ▸ hj) (hCto ▸ hreb) ?_
  rw [hCto]
  exact .mutBorrow rfl hkf hcf.change_alpha_inside

/-! ## The Dead-Right arm at a crossed borrow of any view (item (DRx) of `restCur`) -/

/-- A path through loans of a type continues from any of its prefixes' nodes. -/
theorem _root_.BorrowCheck.BC.Ty.LoanAtFP.drop_m326A : ∀ {σ : BC.Ty} {P₁ P₂ : BC.PathElems} {u₁ x : BC.Ty},
    BC.Ty.LoanAtFP σ P₁ u₁ → BC.Ty.LoanAtFP σ (P₁ ++ P₂) x → BC.Ty.LoanAtFP u₁ P₂ x := by
  intro σ P₁ P₂ u₁ x h1 h
  induction h1 with
  | nil => exact h
  | box _ ih =>
      cases h with
      | box h' => exact ih h'
  | tuple hg _ ih =>
      cases h with
      | tuple hg' h' =>
          rw [hg] at hg'
          cases hg'
          exact ih h'
  | cons hg _ ih =>
      cases h with
      | cons hg' h' =>
          rw [hg] at hg'
          cases hg'
          exact ih h'
  | mutBorrow _ ih =>
      cases h with
      | mutBorrow h' => exact ih h'
  | mutLoan _ ih =>
      cases h with
      | mutLoan h' => exact ih h'
  | shrLoan _ ih =>
      cases h with
      | shrLoan h' => exact ih h'
  | ite0 _ ih =>
      cases h with
      | ite0 h' => exact ih h'
  | ite1 _ ih =>
      cases h with
      | ite1 h' => exact ih h'
  | variants hl hk _ ih =>
      cases h with
      | variants hl' hk' h' =>
          rw [hl] at hl'
          cases hl'
          rw [hk] at hk'
          cases hk'
          exact ih h'

/-- **The node of a path through loans leading to a non-shared-borrow shape has no shared-borrow
    shape** (loans and conditionals keep their content's shape, `BC.Ty.shape`; well-formedness
    makes both branches of a conditional of one shape). -/
theorem _root_.BorrowCheck.BC.Ty.LoanAtFP.shape_ne_shrBorrow_m326A {D : BC.DeclCtx} {Δ : BC.TyVarCtx} :
    ∀ {u : BC.Ty} {P : BC.PathElems} {x : BC.Ty}, BC.Ty.LoanAtFP u P x → u.WellFormed D Δ →
      (∀ s, x.shape ≠ .shrBorrow s) → ∀ s, u.shape ≠ .shrBorrow s := by
  intro u P x h
  induction h with
  | nil => exact fun _ hx => hx
  | box _ _ => exact fun _ _ s => by simp [BC.Ty.shape]
  | tuple _ _ _ => exact fun _ _ s => by simp [BC.Ty.shape]
  | cons _ _ _ => exact fun _ _ s => by simp [BC.Ty.shape]
  | mutBorrow _ _ => exact fun _ _ s => by simp [BC.Ty.shape]
  | mutLoan _ ih =>
      intro hw hx s
      simp only [BC.Ty.shape]
      exact ih (BC.Ty.WellFormed.mutLoan_iff.mp hw).1 hx s
  | shrLoan _ ih =>
      intro hw hx s
      simp only [BC.Ty.shape]
      exact ih (BC.Ty.WellFormed.shrLoan_iff.mp hw).1 hx s
  | ite0 _ ih =>
      intro hw hx s
      simp only [BC.Ty.shape]
      exact ih (BC.Ty.WellFormed.ifThenElse_iff.mp hw).2.1 hx s
  | ite1 _ ih =>
      intro hw hx s
      obtain ⟨hc, -, hw₁⟩ := BC.Ty.WellFormed.ifThenElse_iff.mp hw
      simp only [BC.Ty.shape]
      rw [hc.toShape]
      exact ih hw₁ hx s
  | variants _ _ _ => exact fun _ _ s => by simp [BC.Ty.shape]

/-- **The shared Dead-Right outcome of the field descent is vacuous on the subject's path**
    (round m326A; item (DRx) "a shared `C`" of slice `restCur`): the descent's node judgement
    Subtype-SharedBorrow-Dead-Right at a prefix `P₁` of the BC path `P₁ ++ P₂` of the subject (a
    mutable borrow type) needs the node `u₁` compatible with a shared-borrow type, i.e. of the
    shape of a shared borrow (`BC.Compat.toShape`); but a node through whose loans and
    conditionals a mutable borrow is reached has no such shape. -/
theorem _root_.BorrowCheck.BC.Ty.LoanAtFP.not_compat_shrBorrow_m326A {D : BC.DeclCtx} {Δ : BC.TyVarCtx}
    {σ u₁ : BC.Ty} {P₁ P₂ : BC.PathElems} {α : Option Lifetime} {p c : BC.Ty}
    {β : Option Lifetime} {τ' : BC.Ty} (hσ : σ.WellFormed D Δ)
    (h₁ : BC.Ty.LoanAtFP σ P₁ u₁)
    (h : BC.Ty.LoanAtFP σ (P₁ ++ P₂) (.mutBorrow (BC.LftVar.ofOpt α) p c))
    (hc : BC.Compat D u₁ (.shrBorrow β τ')) : False := by
  have hu := h₁.wellFormed hσ
  refine BC.Ty.LoanAtFP.shape_ne_shrBorrow_m326A (h₁.drop_m326A h) hu
    (fun s => by simp [BC.Ty.shape]) τ'.shape ?_
  rw [hc.toShape]
  simp [BC.Ty.shape]

/-- Proof-only (round m326A): **a DEAD-RIGHT-F candidate along the field descent, any view** — the
    premise of the branch `hdrt` of `fold_pass_residual` (round m186B / m250A) with the rewritten
    borrow `C`'s view `αc` any `Option Lifetime` (m186B's branch asks `some a`; a NORMED crossed
    borrow, view `none`, was left in item (DRx) of slice `restCur`): in the current frame, `C` read
    at an `SLPathFP` prefix `Q` of the subject's path in the field `k` of an unanchored folded
    value at `Q₀`, reached by the descent of the field typing below a dead mutable-borrow target
    node, forgettable and compatible with it. -/
def Env.FoldDescDRCandO_m326A (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env)
    (root : Value) (π_b : Path) : Prop :=
  ∃ (Q₀ Q S : PathElems) (k : Nat) (T : String) (n : Nat)
    (αs : List (Option Lifetime)) (θ₀ : BC.Ty) (τs : List BC.Ty) (vs : List Value)
    (ηs : List Lifetime) (φ : Bool) (f : Value) (Q' : BC.PathElems) (T_d : BC.TypeDecl)
    (ℓc : LoanId) (αc₀ : Lifetime) (αc : Option Lifetime) (τc_0 τc : BC.Ty) (wc : Value)
    (Α' : BC.LftSet) (β : Option Lifetime) (τ'_p τ'_c : BC.Ty),
    π_b.projs = Q₀ ++ .field k :: (Q ++ S) ∧ π_b.pos < Ω.curFrame.bindings.length ∧
    Read root Q₀ (.adt T n false (some (αs, θ₀)) τs vs ηs none φ) ∧ vs[k]? = some f ∧
    f.SLPathFP Q Q' ∧ Read f Q (.mutBorrow ℓc αc₀ αc τc_0 τc wc) ∧ D.HasTypeDecl T T_d ∧
    ∃ hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length,
      BC.SubtypeTF.DescTgt_m186B D Δ.toBC (T_d.fieldTypesExists n αs τs (ηs.map some))[k]
        (.mutBorrow β τ'_p τ'_c) ∧
      (∀ w' σ', BC.Ty.LoanReplaceFP f.toBC Q' (.mutBorrow αc τc wc.toBC) w' σ' →
        BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Α' w' (.mutBorrow β τ'_p τ'_c) →
        BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q₀) σ'
          (T_d.fieldTypesExists n αs τs (ηs.map some))[k]) ∧
      BC.LftDead (Env.hctx Γ Ω) β ∧
      BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Α' false (.mutBorrow αc τc wc.toBC) ∧
      BC.Compat D (.mutBorrow αc τc wc.toBC) (.mutBorrow β τ'_p τ'_c)

/-- **DEAD-RIGHT-F along the field descent, any view** (round m326A; `Env.FoldDeadRightAt.of_descLeaf_m186B`
    with the rewritten borrow's view `α` any `Option Lifetime`, so also a NORMED borrow, view
    `none`): the borrow `C = MB(ℓ, α₀, α, …)` at the loan path `Q` of the field `k` of a folded value,
    reached by the descent below a dead mutable-borrow target node `&β mut (τ'_p | τ'_c)` with `C`
    forgettable and compatible with it, is rewritten into `DMB(β, τ'_p, τ'_p, τ'_c, τ'_c, some C)`.
    The proof is m186B's: nothing in it reads that the view is a lifetime. -/
theorem Env.FoldDeadRightAt.of_descLeafO_m326A {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω : Env} (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hhw : Env.HiddenWf Γ Ω)
    {i : Nat} {x : String} {root : Value} {Q₀ : PathElems} {T : String} {n : Nat}
    {αs : List (Option Lifetime)} {θ₀ : BC.Ty} {τs : List BC.Ty} {vs : List Value}
    {ηs : List Lifetime} {φ : Bool} {k : Nat} {Q : PathElems} {Q' : BC.PathElems}
    {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hget : Ω.bindings[i]? = some (.named x, root))
    (hQ₀ : root.FoldedSpineAlong Q₀)
    (hrK : Read root Q₀ (.adt T n false (some (αs, θ₀)) τs vs ηs none φ)) (hk : k < vs.length)
    (hsQ : vs[k].SLPathFP Q Q') (hrM : Read vs[k] Q (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    {T_d : BC.TypeDecl} (hT : D.HasTypeDecl T T_d)
    (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length)
    {Α' : BC.LftSet} {β : Option Lifetime} {τ'_p τ'_c : BC.Ty}
    (htg : BC.SubtypeTF.DescTgt_m186B D Δ.toBC (T_d.fieldTypesExists n αs τs (ηs.map some))[k]
      (.mutBorrow β τ'_p τ'_c))
    (hreb : ∀ w' σ', BC.Ty.LoanReplaceFP vs[k].toBC Q' (.mutBorrow α τ_p w.toBC) w' σ' →
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Α' w' (.mutBorrow β τ'_p τ'_c) →
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q₀) σ'
        (T_d.fieldTypesExists n αs τs (ηs.map some))[k])
    (hβ : BC.LftDead (Env.hctx Γ Ω) β)
    (hfB : BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Α' false (.mutBorrow α τ_p w.toBC))
    (hcomp : BC.Compat D (.mutBorrow α τ_p w.toBC) (.mutBorrow β τ'_p τ'_c)) :
    ∃ out, Env.FoldDeadRightAt D Δ Γ i Ω (Ω.update i out) ∧ ∃ nv, Write root Q₀ nv out := by
  have hD : D.WellFormed := hwf.declsWf
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  set Γh := Env.hctx Γ Ω
  have hwfK := Value.WellFormed.read_at_spine hrK (hwf.bindingsWf _ hmem) hQ₀
  have hwfK₀ := hwfK
  obtain ⟨T_d', hT', -, -, hτs, -, -, -, -, -, -, hvs, hτwf⟩ := hwfK₀
  cases hT.unique hT'
  have hwfk := Values.WellFormed.get hvs k hk
  have hfwf : vs[k].toBC.WellFormed D Δ.toBC := (hwfk.weak hD).toBCWF
  have hτkwf : (T_d.fieldTypesExists n αs τs (ηs.map some))[k].WellFormed D Δ.toBC :=
    BC.TypeDecl.fieldTypesExists_wellFormed_of_args hD hT hτs.symm hτwf k hk'
  have hσQ := hsQ.read_toBC hrM
  have hCto : (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p w).toBC = .mutBorrow α τ_p w.toBC := by
    rw [Value.toBC]
  rw [hCto] at hσQ
  have hwN := hσQ.wellFormed hfwf
  obtain ⟨hkf, hcf⟩ := BC.Forgettable.mutBorrow_inv hD hwN hfB
  have hKspine : (Value.adt T n false (some (αs, θ₀)) τs vs ηs none φ).FoldedSpineAlong
      (.field k :: Q) :=
    ⟨vs[k], List.getElem?_eq_getElem hk, Value.LoanSpineAlong.foldedSpine Q hsQ.loanSpine⟩
  have hnwf := Value.WellFormed.read_at_spine
    (Read.cons_iff.mpr ⟨vs[k], by simp [Value.childAt, hk], hrM⟩) hwfK hKspine
  simp only [Value.alphaAt, List.getElem?_eq_getElem hk] at hnwf
  have hfB' : BC.Forgettable D Δ.toBC Γh (Value.alphaAt Γh (Value.alphaAt Γh ∅ root Q₀) vs[k] Q)
      false (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p w).toBC := by
    rw [hCto]
    exact .mutBorrow rfl hkf hcf.change_alpha_inside
  have hrAll : Read root (Q₀ ++ .field k :: Q) (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) :=
    hrK.append (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl hrM)
  have hEN : EnvRead Ω ⟨i, Q₀ ++ .field k :: Q⟩ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) :=
    .base hl hrAll
  have halN : (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p w).AllValidLifetimes Γh :=
    (hwf.allLive_read_hctx (EnvRead.base (π := ⟨i, []⟩) hl (.base rfl rfl))).read hrAll
  have hHLN : (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p w).HiddenLive Γh := fun η hη =>
    (Env.hctx_live_mem_iff Γ Ω η).mpr (.inr (hEN.hidden_subset η hη))
  have hbot : PathElem.bot ∉ Q₀ ++ .field k :: Q := by
    simp only [List.mem_append, List.mem_cons, reduceCtorEq, false_or, not_or]
    exact ⟨hQ₀.var_bot_not_mem.2,
      (Value.LoanSpineAlong.foldedSpine Q hsQ.loanSpine).var_bot_not_mem.2⟩
  have hancN : (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p w).AnchorsDead Γh :=
    Read.anchorsDead_of_binding hhw hmem hrAll hbot
  have hforg := Forgettable.of_toBC hD hnwf halN rfl hfB' hHLN hancN
  have hwτ₁ := htg.1 hD hτkwf
  obtain ⟨hpc, hwp, hwc, -⟩ := BC.Ty.WellFormed.mutBorrow_iff.mp hwτ₁
  have halK : (Value.adt T n false (some (αs, θ₀)) τs vs ηs none φ).AllValidLifetimes Γh :=
    (hwf.allLive_read_hctx (EnvRead.base (π := ⟨i, []⟩) hl (.base rfl rfl))).read hrK
  obtain ⟨hαs, hτsv, -, -, -⟩ := halK
  have hηs : ∀ γ ∈ ηs.map some, BC.LftLiveOpt Γh γ := by
    intro γ hγ
    obtain ⟨η, hη, rfl⟩ := List.mem_map.mp hγ
    exact (Env.hctx_live_mem_iff _ Ω η).mpr
      (.inr ((EnvRead.base (π := ⟨i, Q₀⟩) hl hrK).hidden_subset η (by simp [Value.hidden, hη])))
  have hτf := BC.TypeDecl.fieldTypesExists_allLive hαs hτsv n (fun γ hγ => (hηs γ hγ).valid)
    (List.getElem_mem hk')
  obtain ⟨hβv, hτ'pv, hτ'cv⟩ := BC.Ty.ValidLifetimes_mutBorrow.mp (htg.2 _ hτf)
  have hcompT : CompatType D (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) (.mutBorrow β τ'_p τ'_c) := by
    unfold CompatType
    rw [hCto]
    exact hcomp
  have hxwf : (Value.deadMutBorrow β τ'_p τ'_p τ'_c τ'_c
      (some (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))).WellFormed D Δ Γh
      (Value.alphaAt Γh (Value.alphaAt Γh ∅ root Q₀) vs[k] Q) := by
    unfold Value.WellFormed
    exact ⟨hpc, hβ, hwp, hwc, .reflOld rfl, .refl, hwc, hforg, hcompT, hnwf⟩
  obtain ⟨f', hwP⟩ := read_write_exists hrM (.deadMutBorrow β τ'_p τ'_p τ'_c τ'_c
    (some (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)))
  obtain ⟨out, hwK⟩ := read_write_exists hrK
    (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs none φ)
  have hrep := hsQ.write_toBC hrM hwP
  rw [hCto] at hrep
  have hre : ∀ T_d', D.HasTypeDecl T T_d' →
      ∀ (hk'' : k < (T_d'.fieldTypesExists n αs τs (ηs.map some)).length),
        BC.Subtype D Δ.toBC Γh (Value.alphaAt Γh ∅ root Q₀) f'.toBC
          (T_d'.fieldTypesExists n αs τs (ηs.map some))[k] := by
    intro T_d' hT' hk''
    cases hT.unique hT'
    exact (hreb _ _ hrep (.refl (by simp [Value.toBC]))).toSubtype
  have hhard : ∀ P' S y, Q = P' ++ S → Read vs[k] P' y → y.hardInitLfts = ∅ := by
    intro P' S y hPS hy
    by_cases hS : S = []
    · subst hS
      rw [List.append_nil] at hPS
      subst hPS
      cases Read.det hy hrM
      rfl
    · exact hsQ.hardInit_strict P' S hPS hS hy
  exact ⟨out, ⟨x, root, out, Q₀, T, n, αs, θ₀, τs, vs, ηs, φ, k, hk, Q, f', ℓ, α₀, α, τ_p_0,
    τ_p, w, β, τ'_p, τ'_c, hget, hQ₀, hrK, hwK, hsQ.loanSpine, hrM, hwP, hhard,
    fun _ => .mutBorrowDeadRight rfl hβ (.refl rfl) hforg hpc hcompT, hxwf,
    ⟨BC.LftValidV_ofOpt.mp (by simpa only [BC.LftVar.monadLift_eq_ofOpt] using hβv), hτ'pv,
      hτ'pv, hτ'cv, hτ'cv, halN⟩, hre, rfl⟩, _, hwK⟩

end BorrowCheck.LLBCA

end
