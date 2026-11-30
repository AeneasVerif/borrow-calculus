module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Entry.Entry
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.PinnedFormSteps
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.FormTransfer
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.AnonForms
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HiddenUnprotBlocked
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.CallChains
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.PromiseKit
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.MembersUnexposedBasic
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Entry.OuterMbSynEntry367B

@[expose] public section

namespace BorrowCheck.LLBCA.Call

/-- At the frozen context `Γ.freeze`, the protected hidden lifetimes are frozen-reached. -/
theorem Env.prot_freeze_subset_frz (Γ : BC.LftCtx) (Ω : Env) :
    Env.prot Γ.freeze Ω ⊆ Env.frz Γ.freeze Ω :=
  Env.reach_mono (fun _ h => Finset.mem_union_left _ h)

/-- **F-OUT2 is vacuous at `Γ.freeze`** (`reports/bc3-inv-held.md` §B): a protected `α₀` is
    frozen-reached. -/
theorem Env.OuterProtKillForms.freeze (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx)
    (Ω : Env) : Env.OuterProtKillForms D Δ Γ.freeze Ω :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ hp hn =>
    absurd (Finset.mem_union_right _ (Env.prot_freeze_subset_frz Γ Ω hp)) hn

/-- **P2-K-H is vacuous at `Γ.freeze`** (round m287A; m283C's
    `Env.OuterProtKillFormsH_m283C.freeze`, `reports/bc3-wC-m283.md` fact 1): a protected `α₀` is
    frozen-reached, so the push, which moves every caller binding to an outer frame, owes
    nothing. -/
theorem Env.OuterProtKillFormsH_m281I.freeze (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx)
    (Ω : Env) : Env.OuterProtKillFormsH_m281I D Δ Γ.freeze Ω :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ hp hn _ _ =>
    absurd (Finset.mem_union_right _ (Env.prot_freeze_subset_frz Γ Ω hp)) hn

/-- **The FKS gate G₂ is vacuous at `Γ.freeze`** in a well-formed state: the view of a mutable
    borrow is live in `Γ^Ω`, so it is hidden or live, hence frozen in `Γ.freeze` (P2-K-W since
    round m278B: the protection gate was never read; m274I's `FksViewKillProtW_m274I.freeze`). -/
theorem Env.FksViewKillProt.freeze {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    {allowDead : Bool} (hwf : Env.WellFormedAndLive D Δ Γ.freeze Ω allowDead) :
    Env.FksViewKillProt D Δ Γ.freeze Ω := by
  intro π_b ℓ α₀ a τ_p_0 τ_p w hr _ _ _ hah haf
  exfalso
  have hv := BC.LftValid_some.mp (hwf.allLive_read_hctx hr).2.1
  rcases (Env.hctx_live_mem_iff Γ.freeze Ω a).mp hv with hl | hh
  · exact haf (Finset.mem_union_left _ hl)
  · exact hah (List.mem_toFinset.mpr hh)

/-- **P3D's TU half is vacuous at `Γ.freeze`**: every live lifetime is frozen there. -/
theorem Env.TrackedUncrossableD.freeze (D : BC.DeclCtx) (Γ : BC.LftCtx) (Ω : Env) :
    Env.TrackedUncrossableD D (fun _ => Γ.freeze.live) (fun _ => Γ.freeze.frozen) Ω := by
  intro k π x root ℓ α₀ α τ_p_0 τ_p w _ _ _ htr
  exfalso
  rcases htr with ⟨hl, hn⟩ | ⟨a, -, hl, hn⟩
  · exact hn (Finset.mem_union_left _ hl)
  · exact hn (Finset.mem_union_left _ hl)

/-- The lifetime of a landing subject of a valid node is live. -/
theorem Value.LandSubjectAt.live_tuD {Γ : BC.LftCtx} {n : Value} {a : Lifetime}
    (h : n.LandSubjectAt [] a) (hv : n.AllValidLifetimes Γ) : BC.LftLive Γ a := by
  rcases h with ((⟨vis, ℓ, α, τ_f, τs, hr⟩ | ⟨α, v, τ_f, τs, hr⟩) |
      ⟨ℓ, α₀, α, τ_p, v_c, vis, β₀, β, τ_f, τs, hr, ha⟩) | hs
  · obtain rfl := Read.det hr (.base rfl rfl)
    exact hv.1
  · obtain rfl := Read.det hr (.base rfl rfl)
    exact hv.1
  · obtain rfl := Read.det hr (.base rfl rfl)
    rcases ha with rfl | rfl
    · exact hv.1
    · exact hv.2.2.1
  · obtain ⟨m, hm, hn⟩ := Value.softLoanAt_iff.mp hs
    obtain rfl := Read.det hm (.base rfl rfl)
    cases m with
    | resLoan res ℓ a' α τ_p v_c vis β₀ β τ_f τs =>
        cases res with
        | true => exact hn.elim
        | false =>
            obtain rfl : a' = a := hn
            exact hv.1
    | cyclicResLoan vis ℓ Α_c a' β τ_f τs v_c =>
        obtain rfl : a' = a := hn
        exact hv.1
    | _ => exact hn.elim

/-- **`loans_landed` at the entry of a call body** (`reports/bc3-w2-r47.md` §3.4): at `Γ.freeze`
    every loan subject is hidden (its initial lifetime is live in `Γ^Ω`, hence hidden or frozen);
    the parameters are the caller's held arguments (`held_loans_landed`), the locals and the output
    are `⊥`, and the outer bindings are the caller's (`loans_landed`); the chains are the caller's
    (`entry_folds_mem`). -/
theorem Env.LoansLanded.callEntry_tuD {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {f_d : BC.FunDecl} {σ : BC.Subst} {values : Nat → Value} {Ω : Env} {allowDead : Bool}
    (hwf : Env.WellFormedAndLive D Δ Γ.freeze
      ((FunDecl.envCall f_d σ values).pushCallFrame Ω) allowDead)
    (hL : Env.LoansLanded D Γ
      (Env.consAnonList ((List.range f_d.inputs.length).map values).reverse Ω))
    (hH : Env.HeldLoansLanded D ((List.range f_d.inputs.length).map values).reverse Ω) :
    Env.LoansLanded D Γ.freeze ((FunDecl.envCall f_d σ values).pushCallFrame Ω) := by
  have hC : Env.ChainSubTuD
      (Env.consAnonList ((List.range f_d.inputs.length).map values).reverse Ω)
      ((FunDecl.envCall f_d σ values).pushCallFrame Ω) :=
    Env.ChainSubTuD.of_folds_mem entry_folds_mem
  have hbs : ((FunDecl.envCall f_d σ values).pushCallFrame Ω).bindings =
      (FunDecl.envCall f_d σ values).bindings ++ Ω.bindings := by
    simp [Env.pushCallFrame, Env.bindings, List.filterMap_append]
  intro j x root P α₀ hb hl hc
  have hh : α₀ ∈ ((FunDecl.envCall f_d σ values).pushCallFrame Ω).hidden := by
    rcases hc with hc | ⟨-, hf⟩
    · exact hc
    · obtain ⟨n, hrn, hn⟩ := Value.LandSubjectAt.split_tuD hl
      have hv := hwf.allLive_read_hctx (π := ⟨j, P⟩) (.base (by simp [Env.lookup, hb]) hrn)
      rcases (Env.hctx_live_mem_iff _ _ α₀).mp (Value.LandSubjectAt.live_tuD hn hv) with hl' | hh'
      · exact absurd (Finset.mem_union_left _ hl') hf
      · exact hh'
  have hh₀ : α₀ ∈
      (Env.consAnonList ((List.range f_d.inputs.length).map values).reverse Ω).hidden := by
    simp only [Env.pushCallFrame, Env.hidden, Env.bindings, List.filterMap_append,
      List.filterMap_cons, List.flatMap_append, List.mem_append] at hh
    simp only [Env.hidden, Env.bindings_consAnonList, List.flatMap_append, List.mem_append]
    rcases hh with hh | hh
    · obtain ⟨k, hk, hak⟩ := FunDecl.envCall_hidden_mem (f_d := f_d) (σ := σ) (υs := values)
        (by simpa only [Env.hidden, Env.bindings] using hh)
      left
      simp only [List.mem_flatMap, List.mem_map, List.mem_reverse, List.mem_range]
      exact ⟨(.anon, values k), ⟨values k, ⟨k, hk, rfl⟩, rfl⟩, hak⟩
    · right
      simpa only [Env.bindings] using hh
  rw [hbs] at hb
  by_cases hj : j < (FunDecl.envCall f_d σ values).bindings.length
  · rw [List.getElem?_append_left hj] at hb
    have hm := List.mem_of_getElem? hb
    simp only [FunDecl.envCall, Env.bindings, List.filterMap_append, List.mem_append,
      List.filterMap_reverse, List.mem_reverse, List.filterMap_map, List.mem_filterMap,
      List.filterMap_cons, List.filterMap_nil, List.mem_singleton, Function.comp_apply] at hm
    rcases hm with (⟨q, -, hq⟩ | ⟨q, hq, he⟩) | he
    · simp only [Option.some.injEq, Prod.mk.injEq] at hq
      obtain ⟨-, rfl⟩ := hq
      exact absurd hl Value.bot_none_not_landSubjectAt_tuD
    · simp only [Option.some.injEq, Prod.mk.injEq] at he
      obtain ⟨-, rfl⟩ := he
      have hmem : values q.2 ∈ ((List.range f_d.inputs.length).map values).reverse := by
        simp only [List.mem_reverse, List.mem_map, List.mem_range]
        exact ⟨q.2, List.snd_lt_of_mem_zipIdx hq, rfl⟩
      obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hmem
      exact (hH i _ P α₀ hi hl hh₀).of_chain_kst (hC α₀)
    · simp only [Prod.mk.injEq] at he
      obtain ⟨-, rfl⟩ := he
      exact absurd hl Value.bot_none_not_landSubjectAt_tuD
  · rw [List.getElem?_append_right (by omega)] at hb
    refine (hL (j - (FunDecl.envCall f_d σ values).bindings.length +
      ((List.range f_d.inputs.length).map values).reverse.length) x root P α₀ ?_ hl
      (.inl hh₀)).of_chain_kst (hC α₀)
    rw [Env.bindings_consAnonList, List.getElem?_append_right (by simp)]
    simpa using hb

/-- A `⊥` with no content reads no mutable borrow. -/
theorem Read.bot_none_not_mutBorrow_pk {τ : BC.Ty} {S : PathElems} {ℓ : LoanId}
    {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value} :
    ¬ Read (Value.bot none τ) S (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) := by
  intro hr
  cases S with
  | nil => cases Read.det hr (.base rfl rfl)
  | cons e P =>
      obtain ⟨c, hc, -⟩ := Read.cons_iff.mp hr
      cases e with
      | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc

/-- The hidden lifetimes of the callee's entry environment are those of the caller with its held
    arguments. -/
theorem entry_hidden_sub_pk {f_d : BC.FunDecl} {σ : BC.Subst} {values : Nat → Value} {Ω : Env}
    {z : Lifetime} (hh : z ∈ ((FunDecl.envCall f_d σ values).pushCallFrame Ω).hidden) :
    z ∈ (Env.consAnonList ((List.range f_d.inputs.length).map values).reverse Ω).hidden := by
  simp only [Env.pushCallFrame, Env.hidden, Env.bindings, List.filterMap_append,
    List.filterMap_cons, List.flatMap_append, List.mem_append] at hh
  simp only [Env.hidden, Env.bindings_consAnonList, List.flatMap_append, List.mem_append]
  rcases hh with hh | hh
  · obtain ⟨k, hk, hak⟩ := FunDecl.envCall_hidden_mem (f_d := f_d) (σ := σ) (υs := values)
      (by simpa only [Env.hidden, Env.bindings] using hh)
    left
    simp only [List.mem_flatMap, List.mem_map, List.mem_reverse, List.mem_range]
    exact ⟨(.anon, values k), ⟨values k, ⟨k, hk, rfl⟩, rfl⟩, hak⟩
  · right
    simpa only [Env.bindings] using hh

/-- **`promise_landed` at the entry of a call body** (K11″ K-KIT, the twin of
    `Env.LoansLanded.callEntry_tuD`): at `Γ.freeze` no live lifetime is non-frozen, so every
    subject and every landing lifetime is hidden (a landing lifetime is live in `Γ^Ω`); the
    parameters are the caller's held arguments (`held_promise_landed`), the locals and the output
    are `⊥`, and the outer bindings are the caller's (`promise_landed`); the chains are the
    caller's (`entry_folds_mem`). -/
theorem Env.PromiseLandedInv.callEntry_pk {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {f_d : BC.FunDecl} {σ : BC.Subst} {values : Nat → Value} {Ω : Env} {allowDead : Bool}
    (hwf : Env.WellFormedAndLive D Δ Γ.freeze
      ((FunDecl.envCall f_d σ values).pushCallFrame Ω) allowDead)
    (hL : Env.PromiseLandedInv D Γ
      (Env.consAnonList ((List.range f_d.inputs.length).map values).reverse Ω))
    (hH : Env.HeldPromiseLanded D ((List.range f_d.inputs.length).map values).reverse Ω) :
    Env.PromiseLandedInv D Γ.freeze ((FunDecl.envCall f_d σ values).pushCallFrame Ω) := by
  have hC : Env.ChainSubTuD
      (Env.consAnonList ((List.range f_d.inputs.length).map values).reverse Ω)
      ((FunDecl.envCall f_d σ values).pushCallFrame Ω) :=
    Env.ChainSubTuD.of_folds_mem entry_folds_mem
  have hbs : ((FunDecl.envCall f_d σ values).pushCallFrame Ω).bindings =
      (FunDecl.envCall f_d σ values).bindings ++ Ω.bindings := by
    simp [Env.pushCallFrame, Env.bindings, List.filterMap_append]
  intro j x root S ℓ α₀ α τ_p_0 τ_p w X a hb hr hsub hexp hl ha
  have ha' : a ∈ ((FunDecl.envCall f_d σ values).pushCallFrame Ω).hidden := by
    rcases ha with ha | ⟨-, hf⟩
    · exact ha
    · obtain ⟨n, hrn, hn⟩ := Value.LandSubjectAt.split_tuD hl
      have hrw : Read root (S ++ .deref :: X) n :=
        hr.append (Read.cons_iff.mpr ⟨w, by simp [Value.childAt], hrn⟩)
      have hv := hwf.allLive_read_hctx (π := ⟨j, S ++ .deref :: X⟩)
        (.base (by simp [Env.lookup, hb]) hrw)
      rcases (Env.hctx_live_mem_iff _ _ a).mp (Value.LandSubjectAt.live_tuD hn hv) with
        hl' | hh'
      · exact absurd (Finset.mem_union_left _ hl') hf
      · exact hh'
  have hsub' : α₀ ∈
      (Env.consAnonList ((List.range f_d.inputs.length).map values).reverse Ω).hidden ∨
      ∃ b, α = some b ∧
        b ∈ (Env.consAnonList ((List.range f_d.inputs.length).map values).reverse Ω).hidden := by
    rcases hsub with (hh | ⟨b, hbα, hbh⟩) | ⟨-, ⟨hl', hf⟩ | ⟨b, -, hl', hf⟩⟩
    · exact .inl (entry_hidden_sub_pk hh)
    · exact .inr ⟨b, hbα, entry_hidden_sub_pk hbh⟩
    · exact absurd (Finset.mem_union_left _ hl') hf
    · exact absurd (Finset.mem_union_left _ hl') hf
  rw [hbs] at hb
  by_cases hj : j < (FunDecl.envCall f_d σ values).bindings.length
  · rw [List.getElem?_append_left hj] at hb
    have hm := List.mem_of_getElem? hb
    simp only [FunDecl.envCall, Env.bindings, List.filterMap_append, List.mem_append,
      List.filterMap_reverse, List.mem_reverse, List.filterMap_map, List.mem_filterMap,
      List.filterMap_cons, List.filterMap_nil, List.mem_singleton, Function.comp_apply] at hm
    rcases hm with (⟨q, -, hq⟩ | ⟨q, hq, he⟩) | he
    · simp only [Option.some.injEq, Prod.mk.injEq] at hq
      obtain ⟨-, rfl⟩ := hq
      exact absurd hr Read.bot_none_not_mutBorrow_pk
    · simp only [Option.some.injEq, Prod.mk.injEq] at he
      obtain ⟨-, rfl⟩ := he
      have hmem : values q.2 ∈ ((List.range f_d.inputs.length).map values).reverse := by
        simp only [List.mem_reverse, List.mem_map, List.mem_range]
        exact ⟨q.2, List.snd_lt_of_mem_zipIdx hq, rfl⟩
      obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hmem
      exact (hH i _ S ℓ α₀ α τ_p_0 τ_p w X a hi hr hsub' hexp hl
        (entry_hidden_sub_pk ha')).of_chain (hC a)
    · simp only [Prod.mk.injEq] at he
      obtain ⟨-, rfl⟩ := he
      exact absurd hr Read.bot_none_not_mutBorrow_pk
  · rw [List.getElem?_append_right (by omega)] at hb
    refine (hL (j - (FunDecl.envCall f_d σ values).bindings.length +
      ((List.range f_d.inputs.length).map values).reverse.length) x root S ℓ α₀ α τ_p_0 τ_p w X
      a ?_ hr (.inl hsub') hexp hl (.inl (entry_hidden_sub_pk ha'))).of_chain (hC a)
    rw [Env.bindings_consAnonList, List.getElem?_append_right (by simp)]
    simpa using hb

/-- The callee frame of a call entry is the current frame of the pushed environment. -/
theorem entry_curFrame_length_m90I {f_d : BC.FunDecl} {σ : BC.Subst} {values : Nat → Value}
    {Ω : Env} :
    ((FunDecl.envCall f_d σ values).pushCallFrame Ω).curFrame.bindings.length =
      (FunDecl.envCall f_d σ values).bindings.length := by
  rw [Env.curFrame_pushCallFrame _ _ (FunDecl.envCall_noFrame f_d σ values)]

/-- **The stored `loans_landed` at the entry of a call body** (round m90I, LL-HS/EC): the frames
    below the callee's are the caller's, whose named bindings are landed by the caller's `loans_landed`
    (`hL`; current frame included: this is what REAL must provide at a call). The callee frame (the
    parameters, locals and output) is the new current frame: its clause is derived, so the held
    clause `held_loans_landed` of the arguments is not needed (unlike `Env.LoansLanded.callEntry_tuD`). -/
theorem Env.LoansLandedOuter.callEntry_m90I {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {f_d : BC.FunDecl} {σ : BC.Subst} {values : Nat → Value} {Ω : Env} {allowDead : Bool}
    (hwf : Env.WellFormedAndLive D Δ Γ.freeze
      ((FunDecl.envCall f_d σ values).pushCallFrame Ω) allowDead)
    (hL : Env.LoansLanded D Γ
      (Env.consAnonList ((List.range f_d.inputs.length).map values).reverse Ω)) :
    Env.LoansLandedOuter D Γ.freeze ((FunDecl.envCall f_d σ values).pushCallFrame Ω) := by
  have hC : Env.ChainSubTuD
      (Env.consAnonList ((List.range f_d.inputs.length).map values).reverse Ω)
      ((FunDecl.envCall f_d σ values).pushCallFrame Ω) :=
    Env.ChainSubTuD.of_folds_mem entry_folds_mem
  have hbs : ((FunDecl.envCall f_d σ values).pushCallFrame Ω).bindings =
      (FunDecl.envCall f_d σ values).bindings ++ Ω.bindings := by
    simp [Env.pushCallFrame, Env.bindings, List.filterMap_append]
  intro j x root P α₀ hb hl hle hc
  rw [entry_curFrame_length_m90I] at hle
  have hh : α₀ ∈ ((FunDecl.envCall f_d σ values).pushCallFrame Ω).hidden := by
    rcases hc with hc | hf
    · exact hc
    · obtain ⟨n, hrn, hn⟩ := Value.LandSubjectAt.split_tuD hl
      have hv := hwf.allLive_read_hctx (π := ⟨j, P⟩) (.base (by simp [Env.lookup, hb]) hrn)
      rcases (Env.hctx_live_mem_iff _ _ α₀).mp (Value.LandSubjectAt.live_tuD hn hv) with hl' | hh'
      · exact absurd (Finset.mem_union_left _ hl') hf
      · exact hh'
  rw [hbs, List.getElem?_append_right hle] at hb
  refine (hL (j - (FunDecl.envCall f_d σ values).bindings.length +
    ((List.range f_d.inputs.length).map values).reverse.length) x root P α₀ ?_ hl
    (.inl (entry_hidden_sub_pk hh))).of_chain_kst (hC α₀)
  rw [Env.bindings_consAnonList, List.getElem?_append_right (by simp)]
  simpa using hb

/-- **The stored `promise_landed` at the entry of a call body** (round m90I; the twin of
    `Env.LoansLandedOuter.callEntry_m90I`, from the caller's `promise_landed`, without the held
    clause). -/
theorem Env.PromiseLandedOuter.callEntry_m90I {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {f_d : BC.FunDecl} {σ : BC.Subst} {values : Nat → Value} {Ω : Env} {allowDead : Bool}
    (hwf : Env.WellFormedAndLive D Δ Γ.freeze
      ((FunDecl.envCall f_d σ values).pushCallFrame Ω) allowDead)
    (hL : Env.PromiseLandedInv D Γ
      (Env.consAnonList ((List.range f_d.inputs.length).map values).reverse Ω)) :
    Env.PromiseLandedOuter D Γ.freeze ((FunDecl.envCall f_d σ values).pushCallFrame Ω) := by
  have hC : Env.ChainSubTuD
      (Env.consAnonList ((List.range f_d.inputs.length).map values).reverse Ω)
      ((FunDecl.envCall f_d σ values).pushCallFrame Ω) :=
    Env.ChainSubTuD.of_folds_mem entry_folds_mem
  have hbs : ((FunDecl.envCall f_d σ values).pushCallFrame Ω).bindings =
      (FunDecl.envCall f_d σ values).bindings ++ Ω.bindings := by
    simp [Env.pushCallFrame, Env.bindings, List.filterMap_append]
  intro j x root S ℓ α₀ α τ_p_0 τ_p w X a hb hr hle hsub hexp hl ha
  have ha' : a ∈ ((FunDecl.envCall f_d σ values).pushCallFrame Ω).hidden := by
    rcases ha with ha | hf
    · exact ha
    · obtain ⟨n, hrn, hn⟩ := Value.LandSubjectAt.split_tuD hl
      have hrw : Read root (S ++ .deref :: X) n :=
        hr.append (Read.cons_iff.mpr ⟨w, by simp [Value.childAt], hrn⟩)
      have hv := hwf.allLive_read_hctx (π := ⟨j, S ++ .deref :: X⟩)
        (.base (by simp [Env.lookup, hb]) hrw)
      rcases (Env.hctx_live_mem_iff _ _ a).mp (Value.LandSubjectAt.live_tuD hn hv) with
        hl' | hh'
      · exact absurd (Finset.mem_union_left _ hl') hf
      · exact hh'
  have hsub' : α₀ ∈
      (Env.consAnonList ((List.range f_d.inputs.length).map values).reverse Ω).hidden ∨
      ∃ b, α = some b ∧
        b ∈ (Env.consAnonList ((List.range f_d.inputs.length).map values).reverse Ω).hidden := by
    rcases hsub with (hh | ⟨b, hbα, hbh⟩) | ⟨-, ⟨hl', hf⟩ | ⟨b, -, hl', hf⟩⟩
    · exact .inl (entry_hidden_sub_pk hh)
    · exact .inr ⟨b, hbα, entry_hidden_sub_pk hbh⟩
    · exact absurd (Finset.mem_union_left _ hl') hf
    · exact absurd (Finset.mem_union_left _ hl') hf
  rw [entry_curFrame_length_m90I] at hle
  rw [hbs, List.getElem?_append_right hle] at hb
  refine (hL (j - (FunDecl.envCall f_d σ values).bindings.length +
    ((List.range f_d.inputs.length).map values).reverse.length) x root S ℓ α₀ α τ_p_0 τ_p w X
    a ?_ hr (.inl hsub') hexp hl (.inl (entry_hidden_sub_pk ha'))).of_chain (hC a)
  rw [Env.bindings_consAnonList, List.getElem?_append_right (by simp)]
  simpa using hb

/-- Direct callee framing from the full held-argument invariant (`callee_entry_parts`), with the
    whole invariant kit of the target and no bridge (`dead_forms` is derived; its derivation,
    unreached, was deleted in round m215B). Round m106I: the caller's **old** landing clauses at the
    post-operand state (`hL`, `hP`; current frame included: it becomes an outer frame of the callee)
    are hypotheses, carried from the realization pass before the statement
    (`Env.SimInvariant.callRealize_m106I`) through the argument chain
    (`arguments_sim_framed_namespace`, `Env.OldKits_m106I`); no bridge. -/
theorem callee_entry {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {f_d : BC.FunDecl} {σ : BC.Subst} {values : Nat → Value} {Ω : Env}
    (hinv : Env.SimInvariant D Δ Γ
      ((List.range f_d.inputs.length).map values).reverse Ω)
    (hL : Env.LoansLanded D Γ
      (Env.consAnonList ((List.range f_d.inputs.length).map values).reverse Ω))
    (hP : Env.PromiseLandedInv D Γ
      (Env.consAnonList ((List.range f_d.inputs.length).map values).reverse Ω))
    (htypes : ∀ τ ∈ (f_d.inputs ++ f_d.locals).map Prod.snd ++ [f_d.output],
      (τ.subst σ).WellFormed D Δ.toBC)
    (hargsBC : ∀ k < f_d.inputs.length, (values k).toBC.ValidLifetimes Γ)
    (hheld : Env.HeldPinned Γ ((List.range f_d.inputs.length).map values).reverse Ω)
    (hheld2 : Env.HeldPinned2 Γ ((List.range f_d.inputs.length).map values).reverse Ω) :
    Env.SimInvariant D Δ Γ.freeze []
      ((FunDecl.envCall f_d σ values).pushCallFrame Ω) := by
  obtain ⟨hpre, hvf, hk, ho, hfvh⟩ :=
    callee_entry_parts hinv htypes hargsBC hheld hheld2 hinv.deadFormsAnon
      fun hb hr hh hnifhc => hinv.hiddenUnprot_deadSource hb hr hh hnifhc
  exact hpre.toSimBO_m90I hvf hk ⟨hk.pmbAnchorsHidden, hk.phiFoldExists, .of_deadFormsOuter ho⟩
    (Env.HeldHiddenWf.nil _)
    (Env.LoansLandedOuter.callEntry_m90I hpre.core.wellFormedAndLive hL)
    (Env.PromiseLandedOuter.callEntry_m90I hpre.core.wellFormedAndLive hP)
    (hks := ⟨Env.OuterProtKillForms.freeze D Δ Γ _,
      Env.FksViewKillProt.freeze hpre.core.wellFormedAndLive,
      Env.OuterProtKillFormsH_m281I.freeze D Δ Γ _⟩)
    (hfva := hfvh)
    (hou := Env.MembersUnexposed_m210C.freeze_m238I)
    /- round m354A: `outer_nf_syn` at the callee's entry. TODO(m354A, H3 entry): the caller's frames
       below its current one from the caller's field (class shrinks, `Γ.frozen ⊆ Γ.freeze.frozen`), the
       caller's current frame from the call-time pass (`Env.NoHidDropCur_m349I.entry`) carried along the
       argument operands. BLOCKED (`reports/bc3-wA-m354.md` cp. 2): the pass runs only when the
       caller's old clauses fail (`Statement.lean`, `StmtNoPrefixAt_m106I`), so at the E3 family with
       the old clauses holding the instance read here is not established (FALSE-at-use risk); the fix
       adds the pass's target to the no-prefix test, a change of `statement_sim`'s contract and of the
       owner's wrapper. Until then, the temporary row -/
    (hnf := Env.CoreSimInvariant.outerNFSynTODO_m352A hpre.core)
    /- round m367B (round B2 entry of `reports/bc3-wI-m353.md`, D1; `reports/bc3-wB-m367.md`):
       `outer_mb_syn` at the callee's entry, with NO realization step: every binding of the caller
       (its current frame and the frames below it) becomes a binding below the callee's frame; a
       caller borrow on a folded spine outside every fold hiding its chain is pinnable, so by L7.2
       its initial lifetime is caller-live (frozen in the callee) or protected (frozen-reached in
       the callee); no row -/
    (hmb := by
      rw [Env.consAnonList_nil]
      have hwfE := hinv.core.wellFormedAndLive
      have hbs : ((FunDecl.envCall f_d σ values).pushCallFrame Ω).bindings =
          (FunDecl.envCall f_d σ values).bindings ++ Ω.bindings := by
        simp [Env.pushCallFrame, Env.bindings, List.filterMap_append]
      refine Env.OuterMbSyn_m353I.entry_m367B hinv.hiddenPinned2.real
        (fun k x root P ℓ α₀ α τ_p_0 τ_p w hb hr => by
          have hl : (Env.consAnonList ((List.range f_d.inputs.length).map values).reverse Ω).lookup
              k = some root := by unfold Env.lookup; rw [hb]; rfl
          have hv := hwfE.allLive_read_hctx (π := ⟨k, P⟩) (.base hl hr)
          simp only [Value.AllValidLifetimes] at hv
          exact (Env.hctx_live_mem_iff _ _ α₀).mp hv.1)
        (fun k x root P T n αs τs vs ηs ζ φ hb hr => by
          obtain ⟨_, hr'⟩ := (hwfE.toWellFormed.bindingsWf _ (List.mem_of_getElem? hb)).read hr
            hwfE.declsWf
          obtain ⟨_, -, -, -, -, -, hcons, -⟩ := hr'
          exact (hcons rfl).1)
        (fun a ha => Finset.mem_union_left _ ha)
        (Env.anchors_mem_of_folds entry_folds_mem) (Env.hidden_mem_of_folds entry_folds_mem)
        fun j hj => ⟨j - (FunDecl.envCall f_d σ values).bindings.length +
          ((List.range f_d.inputs.length).map values).reverse.length, ?_⟩
      rw [entry_curFrame_length_m90I] at hj
      rw [hbs, List.getElem?_append_right hj, Env.bindings_consAnonList,
        List.getElem?_append_right (by simp)]
      simp)

end BorrowCheck.LLBCA.Call

end
