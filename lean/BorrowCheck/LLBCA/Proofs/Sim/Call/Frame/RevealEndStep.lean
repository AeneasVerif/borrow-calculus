module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Return.CleanupFraming

/-!
# `RevealCarry.endStep`: the carried covers across a callee's cleanup run

`reports/bc3-hcs-design-v16.md` §5.10 and §11.4 stage 9 item 2 (P38): the newly obligated nodes
of given-back content are covered. `Env.KillCarry.reorgEndStep` proves it inside the whole carry;
here it is stated alone, so that its proof visibly rests on no residual: (i) the covers off the
written subtree survive; (ii) below a give-back, the receiving loan's cover in the callee's own
`outer_revealed_covered` of the run (`Env.OuterRevealedCoveredAt`, preserved rule by rule by
`DirectReorgEnd.outerRevealedCoveredAt`) covers the moved content; (iii) at the release of a
virtual mutable loan, the same run cover of the loan covers the released content. Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA.Call

/-- **The carried covers across a step of the cleanup run** (`reports/bc3-hcs-design-v16.md`
    §5.10, `RevealCarry.endStep` (i)–(iii)), alone: the `reveal` part of
    `Env.KillCarry.reorgEndStep`, free of its kill-step residuals. The covers of the moved
    content below a give-back (ii), and of the content released by a virtual mutable loan (iii),
    come from the run cover of the receiving loan (`horc`, `Env.RevealPayload.write_orc`). -/
theorem Env.RevealCarry.reorgEndStep {D : BC.DeclCtx} {Δ : TyVarCtx} {L : Nat → Finset Lifetime}
    {Ξ : BC.LftCtx} {Ω Ω' : Env}
    (hwf : Env.WellFormed D Δ (Env.hctx Ξ Ω) Ω true)
    (hstep : DirectReorgEnd D Δ (Env.hctx Ξ Ω) Ω Ω')
    {Γs : BC.LftCtx} {Alpha : Finset Lifetime} (hΞ : Ξ = Γs.kill Alpha)
    (hgroup : BC.NoOutliveFrozen Γs Alpha) {Γf : BC.LftCtx} (hF : Env.OuterFramesFrozen Γf Ω)
    (hfl : ∀ a ∈ Γf.frozen, a ∈ Γs.frozen ∨ a ∈ Ω.hidden)
    (hC : Ω.OuterCycleFree) (horc : Env.OuterRevealedCoveredAt D Δ Ξ Ω.hidden (Env.hctx Ξ Ω) Ω) :
    Env.RevealCarry D Δ L Ξ Ω Ξ Ω' := by
  have hD : D.WellFormed := hwf.declsWf
  have hext : (Env.hctx Ξ Ω).extend Ω.hidden [] = Env.hctx Ξ Ω :=
    BC.LftCtx.extend_nil_of_live fun x hx => (Env.hctx_live_mem_iff Ξ Ω x).2 (Or.inr hx)
  have hwfb := hwf.bindingsWf
  simp only [Env.hctx_idem] at hwfb
  have readV : ∀ {π : Path} {v : Value}, EnvRead Ω π v →
      ∃ Α : BC.LftSet, v.WellFormed D Δ (Env.hctx Ξ Ω) Α true := fun hr => by
    obtain ⟨Α, hv⟩ := hwf.readValue_hctx hr
    simp only [Env.hctx_idem] at hv
    exact ⟨Α, hv⟩
  have hdead : ∀ {α : Option Lifetime}, BC.LftDead (Env.hctx Ξ Ω) α →
      BC.LftDead (Env.hctx Ξ.thaw Ω) α :=
    fun hd => (Env.hctx_le_thaw Ξ Ω).lftDead hd
  have hK : Env.hctx Ξ Ω = Env.hctx Ξ Ω' :=
    (id (ReorgEnd.hctx_eq (D := D) (Δ := Δ) (Relation.ReflTransGen.single hstep))).symm
  have hth := Env.hctx_le_thaw Ξ Ω
  have hleW : BC.Ctx.Le (Env.hctx Ξ.thaw Ω) (Env.hctx Ξ.thaw Ω') := by
    simp only [ReorgEnd.hctx_eq (D := D) (Δ := Δ) (Relation.ReflTransGen.single hstep)]
    exact BC.Ctx.Le.refl _
  /- The covers below the moving sites come from the callee's own `outer_revealed_covered` of
     the run (`horc`): the loan given back into has a dying hard initial lifetime, or is an
     escaped cycle entry, at an invisible outer path (`hF`, `hC`). -/
  have hfnd : ∀ {a : Lifetime}, a ∈ Γf.frozen → BC.LftDead (Env.hctx Ξ Ω) (some a) →
      False := fun ha hd => by
    rcases hfl _ ha with ha | ha
    · subst hΞ
      exact frozen_not_dying hgroup ha (BC.LftDead.hctx_iff.mp hd)
    · cases hd with
      | dead hdeq hn => cases hdeq; exact hn ((Env.hctx_live_mem_iff Ξ Ω _).2 (Or.inr ha))
      | emptyDead hdeq => cases hdeq
  have hdnf : ∀ {a : Lifetime}, BC.LftDead (Env.hctx Ξ Ω) (some a) →
      a ∉ Ξ.frozen ∧ a ∉ Ω.hidden := fun hd => by
    subst hΞ
    exact dying_not_frozen_hidden hgroup (BC.LftDead.hctx_iff.mp hd)
  have dyingOb : ∀ {Ω₀ : Env} {P : PathElems} {n : Value} {a : Lifetime},
      Env.OuterFramesFrozen Γf Ω₀ → a ∈ n.initLfts → a ∈ n.hardInitLfts →
      BC.LftDead (Env.hctx Ξ Ω) (some a) →
      ∀ x root, (BC.Binder.named x, root) ∈ Ω₀.outFrames.bindings → Read root P n →
        ¬ root.VisibleAlong P ∧
          ((∃ a ∈ n.hardInitLfts, a ∉ Ξ.frozen ∧ a ∉ Ω.hidden) ∨ n.EscapedAt root P) :=
    fun hF₀ hai hah hd x root hm hrd => ⟨fun hvis => hfnd
      ((Finset.union_subset_union (hrd.toBC_lifetimes_subset hvis)
        (hrd.initLfts_subset hvis)).trans (hF₀ x root hm) (Finset.mem_union_right _ hai)) hd,
      .inl ⟨_, hah, hdnf hd⟩⟩
  /- a node with a dying initial lifetime lies at an invisible path of the frames below the
     current one (`outer_frozen`), at every depth -/
  have hinvis : ∀ {k : Nat} {π' : Path} {n : Value} {a : Lifetime}, a ∈ n.initLfts →
      BC.LftDead (Env.hctx Ξ Ω) (some a) → EnvRead (Env.outFrames^[k] Ω) π' n →
      ∀ x root, (Env.outFrames^[k] Ω).lookup π'.pos = some root →
        (BC.Binder.named x, root) ∈ (Env.outFrames^[k] Ω).outFrames.bindings →
        ¬ root.VisibleAlong π'.projs := by
    intro k π' n a hai hd hr x root hlk hm hvis
    obtain ⟨hl₀, hrd⟩ := hr
    rw [hlk] at hl₀
    cases hl₀
    exact hfnd ((Finset.union_subset_union (hrd.toBC_lifetimes_subset hvis)
      (hrd.initLfts_subset hvis)).trans (hF x root (Env.mem_outFrames_of_iterate k hm))
      (Finset.mem_union_right _ hai)) hd
  have giveR : ∀ {Ω₀ Ω₂ : Env} {π : Path} {n nv : Value},
      Env.OuterRevealedCoveredAt D Δ Ξ Ω.hidden (Env.hctx Ξ Ω) Ω₀ →
      (∀ Α, BC.Subtype D Δ.toBC (Env.hctx Ξ.thaw Ω) Α nv.toBC n.toBC) →
      (∀ ℓ α₀ α τ_p_0 τ_p w, n ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
      (∀ x root, (BC.Binder.named x, root) ∈ Ω₀.outFrames.bindings → Read root π.projs n →
        ¬ root.VisibleAlong π.projs ∧
          ((∃ a ∈ n.hardInitLfts, a ∉ Ξ.frozen ∧ a ∉ Ω.hidden) ∨ n.EscapedAt root π.projs)) →
      ∀ (k : Nat) (F : Finset Lifetime) (π' : Path), π'.projs = π.projs →
        EnvRead (Env.outFrames^[k] Ω₀) π' n →
        EnvWrite (Env.outFrames^[k] Ω₀) π' nv (Env.outFrames^[k] Ω₂) →
        Env.VariantsWf D Δ (Env.outFrames^[k] Ω₀) →
        Env.RevealPayload D Δ (Env.hctx Ξ.thaw Ω) F (Env.outFrames^[k] Ω₀) →
        Env.RevealPayload D Δ (Env.hctx Ξ.thaw Ω) F (Env.outFrames^[k] Ω₂) :=
    fun horc₀ hsub hn hob k F π' hq hr' hw' hv' h => Env.RevealPayload.envWrite hr' hw'
      fun root _ hl hrd hwr => h.write_orc hl hv' hrd hwr hsub
        (fun _ _ hm => Env.mem_outFrames_of_iterate k hm) horc₀ hth hn
        fun x hm => by rw [hq]; exact hob x root hm (by rw [← hq]; exact hrd)
  have leafR : ∀ {π : Path} {n nv : Value}, EnvRead Ω π n → EnvWrite Ω π nv Ω' →
      (∀ Α, BC.Subtype D Δ.toBC (Env.hctx Ξ Ω) Α nv.toBC n.toBC) →
      nv.HardIn n.hardInitLfts → (∀ ℓ α₀ α τ_p_0 τ_p w, n ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
      Env.RevealCarry D Δ L Ξ Ω Ξ Ω' :=
    fun hr hw hsub hin hmb => Env.RevealCarry.of_writeV hr hw hleW hwf.variantsWf
      fun _ _ _ _ _ _ hr' hw' hv' h => h.envWrite_hardIn hv' hr' hw' (fun Α => (hsub Α).mono hth) hin hmb
  have swapR : ∀ {π : Path} {n nv : Value}, EnvRead Ω π n → EnvWrite Ω π nv Ω' →
      (∀ e, nv.childAt e = n.childAt e) →
      (∀ e c, nv.visibleChildAt e = some c → n.visibleChildAt e = some c) →
      (nv.IsContentContainer → n.IsContentContainer) →
      (∀ e, nv.forgetSourceAt e = none → n.forgetSourceAt e = none) →
      nv.hardInitLfts ⊆ n.hardInitLfts →
      ((∀ ℓ α₀ α τ_p_0 τ_p w, nv ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
        ∀ ℓ α₀ α τ_p_0 τ_p w, n ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
      (∀ Α, BC.Subtype D Δ.toBC (Env.hctx Ξ Ω) Α nv.toBC n.toBC) →
      Env.RevealCarry D Δ L Ξ Ω Ξ Ω' :=
    fun hr hw hc hv hct hfs hh hm hsub => Env.RevealCarry.of_writeV hr hw hleW hwf.variantsWf
      fun _ _ _ _ _ _ hr' hw' hv' h => Env.RevealPayload.envWrite hr' hw' fun _ _ hl hrd hwr =>
        Env.RevealPayload.swap h hl hv' hrd hwr hc hv hct hfs
          (fun _ ha _ => hh ha) hm fun Α => (hsub Α).mono hth
  cases hstep with
  | deadMutBorrow hr hw =>
      rename_i α τ_p_0 τ_p τ_c_0 τ_c v?
      have hwr₀ := Env.wellFormed_read_at hwfb hr hwf.declsWf
      cases v? with
      | none =>
          have hd := hwr₀.2.1
          exact leafR hr hw (fun _ => by
              simp only [Value.toBC]
              exact .mutBorrow rfl rfl (.deadLe hd) (.reflOld rfl) (.reflOld rfl))
            (.of_leaf (by simp [Value.hardInitLfts]) (by simp [Value.IsContentContainer])
              (fun e => by cases e with | _ => rfl)) (fun _ _ _ _ _ _ h => by cases h)
      | some _ =>
          have hd := hwr₀.2.1
          exact swapR hr hw (fun e => by cases e with | _ => rfl)
            (fun e c => by cases e with | _ => simp [Value.visibleChildAt])
            (by simp [Value.IsContentContainer])
            (fun e => by cases e with | _ => simp [Value.forgetSourceAt])
            (by simp [Value.hardInitLfts]) (fun _ _ _ _ _ _ _ h => by cases h) fun _ => by
              simp only [Value.toBC]
              exact .mutBorrow rfl rfl (.deadLe hd) (.reflOld rfl) (.reflOld rfl)
  | deadShrBorrow hr hw =>
      rename_i α τ₀ τ v?
      have hwr₀ := Env.wellFormed_read_at hwfb hr hwf.declsWf
      cases v? with
      | none =>
          have hd := hwr₀.1
          exact leafR hr hw (fun _ => by
              simp only [Value.toBC]
              exact .shrBorrow rfl rfl (.deadLe hd) (.reflOld rfl))
            (.of_leaf (by simp [Value.hardInitLfts]) (by simp [Value.IsContentContainer])
              (fun e => by cases e with | _ => rfl)) (fun _ _ _ _ _ _ h => by cases h)
      | some _ =>
          have hd := hwr₀.1
          exact swapR hr hw (fun e => by cases e with | _ => rfl)
            (fun e c => by cases e with | _ => simp [Value.visibleChildAt])
            (by simp [Value.IsContentContainer])
            (fun e => by cases e with | _ => simp [Value.forgetSourceAt])
            (by simp [Value.hardInitLfts]) (fun _ _ _ _ _ _ _ h => by cases h) fun _ => by
              simp only [Value.toBC]
              exact .shrBorrow rfl rfl (.deadLe hd) (.reflOld rfl)
  | shrBorrowKeep hr hd _ hw =>
      exact leafR hr hw (fun _ => by
          simp only [Value.toBC]
          exact .shrBorrow rfl rfl (.deadLe hd) (.reflOld rfl))
        (.of_leaf (by simp [Value.hardInitLfts]) (by simp [Value.IsContentContainer])
          (fun e => by cases e with | deref | loan | cycle | bot | var | field | ifThenElse => rfl)) (fun _ _ _ _ _ _ h => by cases h)
  | shrBorrowKill hr hd hw =>
      have hle := (Env.wellFormed_read_at hwfb hr hwf.declsWf).1
      exact leafR hr hw (fun _ => by
          simp only [Value.toBC]
          exact .shrBorrow rfl rfl (.deadLe (BC.LftDead.leDead hd hle)) (.reflOld rfl))
        (.of_leaf (by simp [Value.hardInitLfts]) (by simp [Value.IsContentContainer])
          (fun e => by cases e with | deref | loan | cycle | bot | var | field | ifThenElse => rfl)) (fun _ _ _ _ _ _ h => by cases h)
  | @shrLoan π vis ℓ α v hr _ hw =>
      exact swapR hr hw (fun e => by cases e with | deref | loan | cycle | bot | var | field | ifThenElse => rfl)
            (fun e c => by cases e with | deref | loan | cycle | bot | var | field | ifThenElse => simp [Value.visibleChildAt])
          (by simp [Value.IsContentContainer])
          (fun e => by cases e with | deref | loan | cycle | bot | var | field | ifThenElse => simp [Value.forgetSourceAt])
          (by simp [Value.hardInitLfts]) (fun _ _ _ _ _ _ _ h => by cases h) fun _ => by
          cases vis with
          | true =>
              simp only [Value.toBC]
              exact .shrLoanOld rfl rfl (.deadLe (.emptyDead rfl)) (.reflOld rfl)
          | false => simp only [Value.toBC]; exact .reflOld rfl
  | mutBorrowKeep hr hd _ hw =>
      exact swapR hr hw (fun e => by cases e with | deref | loan | cycle | bot | var | field | ifThenElse => rfl)
          (fun e c => by cases e with | deref | loan | cycle | bot | var | field | ifThenElse => simp [Value.visibleChildAt])
        (by simp [Value.IsContentContainer])
          (fun e => by cases e with | deref | loan | cycle | bot | var | field | ifThenElse => simp [Value.forgetSourceAt])
        (by simp [Value.hardInitLfts]) (fun h => absurd rfl (h _ _ _ _ _ _)) fun _ => by
        simp only [Value.toBC]
        exact .mutBorrow rfl rfl (.deadLe hd) (.reflOld rfl) (.reflOld rfl)
  | @mutBorrowKill π_b π_l π_src vis_l ℓ α₀ α_l α α'_l τ_p_0 τ_p τ_f τs v_c v_f v_src Ω₁ Α_l
      P_src hb hl hdisj hα₀ hsplit hw₀ _ _ hseq hw₁ =>
      obtain ⟨Α, hv⟩ := readV hb
      have h₁ := horc.envWrite hF hC hb hw₀ fun root root' hlk hrd hwr _ hvisF =>
        horc.write_cover hlk hrd hwr (hwf.variantsWf.root hlk)
          (fun hvis => hfnd ((hvisF hvis).1 (Finset.mem_union_right _ (by simp [Value.initLfts])))
            hα₀)
          (fun Α => by
            simp only [Value.toBC]
            exact .mutBorrow rfl rfl (.deadLe (hα₀.leDead hv.1)) (.reflOld rfl) (.reflOld rfl))
          (hnew_of_empty (.of_leaf (by simp [Value.hardInitLfts]) rfl
            (fun e => by cases e with | deref | loan | cycle | bot | var | field | ifThenElse => rfl)))
      obtain ⟨hF₁, hC₁⟩ := hF.envWrite_cycleFree hC hb hw₀ fun _ _ hold _ =>
        (hfnd (hold (by simp [Value.initLfts])) hα₀).elim
      have hs₀ := EnvWrite.subtype_at (D := D) (Δ := Δ.toBC) (G := Env.hctx Ξ.thaw Ω)
          hb hw₀ fun _ _ _ => by
        simp only [Value.toBC]
        exact .mutBorrow rfl rfl (.deadLe (hdead (hα₀.leDead hv.1))) (.reflOld rfl) (.reflOld rfl)
      have hs₁ := EnvWrite.subtype_at (D := D) (Δ := Δ.toBC) (G := Env.hctx Ξ.thaw Ω)
        ((hw₀.read_disjoint hdisj).mpr hl) hw₁ fun _ _ =>
          Value.giveBack_mutLoan_le hseq.toBC_latest (hsplit.imp (·.2) (·.2))
      exact Env.RevealCarry.two_writes_step hb hw₀ (fun _ _ _ _ hr' hw' hv' h => h.envWrite_leaf hv' hr' hw' hs₀
          (fun e => by cases e with | deref | loan | cycle | bot | var | field | ifThenElse => rfl) (by simp [Value.IsContentContainer])
          (by simp [Value.hardInitLfts])) ((hw₀.read_disjoint hdisj).mpr hl) hw₁
          (giveR h₁ hs₁ (fun _ _ _ _ _ _ h => by cases h)
            (dyingOb hF₁ (by simp [Value.initLfts]) (by simp [Value.hardInitLfts]) hα₀))
          hleW hwf.variantsWf (.of_leaf (fun _ _ _ _ _ => nofun) (fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl))
  | @pinnedMutBorrowKill π_b π_l π_src vis_l ℓ α₀ α_l β α'_l τ_p_0 τ_p τ_c τ_f τs v_c v_f v_src
      Ω₁ Α_l P_src hb hl hdisj hd hsplit hw₀ _ _ hseq hw₁ =>
      obtain ⟨Α, hv⟩ := readV hb
      have h₁ := horc.envWrite hF hC hb hw₀ fun root root' hlk hrd hwr _ _ => by
        by_cases hvis : root.VisibleAlong π_b.projs
        · exact horc.write_visibleLeaf hlk hrd hwr hvis
            ⟨by simp [Value.IsContentContainer], fun e => by cases e with | deref | loan | cycle | bot | var | field | ifThenElse => rfl⟩
        · exact horc.write_cover hlk hrd hwr (hwf.variantsWf.root hlk) hvis (fun Α => by
              simp only [Value.toBC]
              exact .mutBorrow rfl rfl (.deadLe hv.2.2.2.2.2.2) (.reflOld rfl) (.reflOld rfl))
            (hnew_of_empty (.of_leaf (by simp [Value.hardInitLfts]) rfl
              (fun e => by cases e with | deref | loan | cycle | bot | var | field | ifThenElse => rfl)))
      obtain ⟨hF₁, hC₁⟩ := hF.envWrite_cycleFree hC hb hw₀ fun _ _ hold _ =>
        ⟨fun x hx => hold (by
          simp [Value.toBC, Value.initLfts, BC.Ty.lifetimes, BC.LftVar.freeLifetimes] at hx ⊢
          tauto), .of_leaf rfl fun e => by
          cases e with
          | var | deref | loan | cycle | bot | field | ifThenElse => rfl⟩
      have hs₀ := EnvWrite.subtype_at (D := D) (Δ := Δ.toBC) (G := Env.hctx Ξ.thaw Ω)
          hb hw₀ fun _ _ _ => by
        simp only [Value.toBC]
        exact .mutBorrow rfl rfl (.deadLe (hdead hv.2.2.2.2.2.2)) (.reflOld rfl) (.reflOld rfl)
      have hs₁ := EnvWrite.subtype_at (D := D) (Δ := Δ.toBC) (G := Env.hctx Ξ.thaw Ω)
        ((hw₀.read_disjoint hdisj).mpr hl) hw₁ fun _ _ =>
          Value.giveBack_mutLoan_le hseq.toBC_latest (hsplit.imp (·.2) (·.2))
      exact Env.RevealCarry.two_writes_step hb hw₀ (fun _ _ _ _ hr' hw' hv' h => h.envWrite_leaf hv' hr' hw' hs₀
          (fun e => by cases e with | deref | loan | cycle | bot | var | field | ifThenElse => rfl) (by simp [Value.IsContentContainer])
          (by simp [Value.hardInitLfts])) ((hw₀.read_disjoint hdisj).mpr hl) hw₁
          (giveR h₁ hs₁ (fun _ _ _ _ _ _ h => by cases h)
            (dyingOb hF₁ (by simp [Value.initLfts]) (by simp [Value.hardInitLfts]) hd))
          hleW hwf.variantsWf (.of_leaf (fun _ _ _ _ _ => nofun) (fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl))
  | @cyclicMutBorrow π_b π_l π_src vis_l ℓ Α_c α_l β τ_p_0 τ_p τ_c_0 τ_c τ_f τs v_c v_f v_src Ω₁
      Α_l P_src hb hl hdisj hw₀ _ _ hseq hw₁ =>
      obtain ⟨Α, hv⟩ := readV hb
      have h₁ := horc.envWrite hF hC hb hw₀ fun root root' hlk hrd hwr _ _ => by
        by_cases hvis : root.VisibleAlong π_b.projs
        · exact horc.write_visibleLeaf hlk hrd hwr hvis
            ⟨by simp [Value.IsContentContainer], fun e => by cases e with | deref | loan | cycle | bot | var | field | ifThenElse => rfl⟩
        · exact horc.write_cover hlk hrd hwr (hwf.variantsWf.root hlk) hvis (fun Α => by
            simp only [Value.toBC]
            exact .mutBorrow rfl rfl (.deadLe hv.2.1) (.reflOld rfl) (.reflOld rfl))
            (hnew_of_empty (.of_leaf (by simp [Value.hardInitLfts]) rfl
              (fun e => by cases e with | deref | loan | cycle | bot | var | field | ifThenElse => rfl)))
      obtain ⟨hF₁, hC₁⟩ := hF.envWrite_cycleFree hC hb hw₀ fun _ _ hold _ =>
        ⟨fun x hx => hold (by
          simp [Value.toBC, Value.initLfts, BC.Ty.lifetimes, BC.LftVar.freeLifetimes] at hx ⊢
          tauto), .of_leaf rfl fun e => by
          cases e with
          | var | deref | loan | cycle | bot | field | ifThenElse => rfl⟩
      /- the cyclic mutable loan given back into is an escaped cycle entry at an invisible
         outer path: its borrow, at the disjoint `π_b`, is the only one of identifier `ℓ` -/
      have hobC : ∀ x root, (BC.Binder.named x, root) ∈ Ω₁.outFrames.bindings →
          Read root π_l.projs (.cyclicMutLoan vis_l ℓ Α_c α_l τ_f τs) →
          ¬ root.VisibleAlong π_l.projs ∧
            ((∃ a ∈ (Value.cyclicMutLoan vis_l ℓ Α_c α_l τ_f τs).hardInitLfts,
              a ∉ Ξ.frozen ∧ a ∉ Ω.hidden) ∨
              (Value.cyclicMutLoan vis_l ℓ Α_c α_l τ_f τs).EscapedAt root π_l.projs) := by
        intro x root hm hrd
        obtain ⟨j, hj, hgj⟩ := Env.mem_outFrames_bindings_iff.mp hm
        have hlk : Ω₁.lookup j = some root := by simp [Env.lookup, hgj]
        refine ⟨fun hvis => ?_, .inr (.inr ⟨ℓ, rfl, fun S T y hPS hT hy hid => ?_⟩)⟩
        · have := hC₁.read (π := ⟨j, π_l.projs⟩) (.base hlk hrd) ⟨x, root, hgj, hvis⟩
            (by unfold Env.OutsideCurFrame; omega) [] _ (.base rfl rfl) (Value.visibleAlong_nil _)
          simp [Value.isCycleEntry] at this
        · have hq : EnvRead Ω₁ ⟨j, S⟩ y := .base hlk hy
          rcases EnvWrite.read_cases hw₀ hq with ⟨hd, hq₀⟩ | ⟨S', hqe, hS'⟩ |
              ⟨S', hpe, hS'ne, old, hold, hwo⟩
          · have he := hwf.borrowUnique hb hq₀ (by simp [Value.mutBorrowId]) hid
            subst he
            exact hd.1 ⟨rfl, List.prefix_refl _⟩
          · cases S' with
            | nil =>
                obtain rfl : y = _ := Read.det hS' (.base rfl rfl)
                simp [Value.mutBorrowId] at hid
            | cons e S' =>
                obtain ⟨d, hd, -⟩ := Read.cons_iff.mp hS'
                cases e with | deref | loan | cycle | bot | var | field | ifThenElse => simp [Value.childAt] at hd
          · cases S' with
            | nil => exact hS'ne rfl
            | cons e₁ S' =>
                have he := hwf.borrowUnique hb hold (by simp [Value.mutBorrowId])
                  (hwo.mutBorrowId_cons ▸ hid)
                rw [he] at hpe
                have := congrArg (fun p : Path => p.projs.length) hpe
                simp at this
      have hs₀ := EnvWrite.subtype_at (D := D) (Δ := Δ.toBC) (G := Env.hctx Ξ.thaw Ω)
          hb hw₀ fun _ _ _ => by
        simp only [Value.toBC]
        exact .mutBorrow rfl rfl (.deadLe (hdead hv.2.1)) (.reflOld rfl) (.reflOld rfl)
      have hs₁ := EnvWrite.subtype_at (D := D) (Δ := Δ.toBC) (G := Env.hctx Ξ.thaw Ω)
        ((hw₀.read_disjoint hdisj).mpr hl) hw₁ fun _ _ =>
          Value.giveBack_cyclicMutLoan_le hseq.toBC_latest
      exact Env.RevealCarry.two_writes_step hb hw₀ (fun _ _ _ _ hr' hw' hv' h => h.envWrite_leaf hv' hr' hw' hs₀
          (fun e => by cases e with | deref | loan | cycle | bot | var | field | ifThenElse => rfl) (by simp [Value.IsContentContainer])
          (by simp [Value.hardInitLfts])) ((hw₀.read_disjoint hdisj).mpr hl) hw₁
          (giveR h₁ hs₁ (fun _ _ _ _ _ _ h => by cases h) hobC) hleW hwf.variantsWf
          (.of_leaf (fun _ _ _ _ _ => nofun) (fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl))
  | virtualMutLoan hl hd hsplit _ _ hseq hw =>
      have hs := EnvWrite.subtype_at (D := D) (Δ := Δ.toBC) (G := Env.hctx Ξ.thaw Ω)
          hl hw fun _ _ =>
        Value.giveBack_virtualMutLoan_le hseq.toBC_latest (hsplit.imp (·.2) (·.2))
      exact Env.RevealCarry.of_writeV hl hw hleW hwf.variantsWf fun k F π' _ _ hq hr' hw' hv' h =>
          giveR horc hs (fun _ _ _ _ _ _ h => by cases h)
            (dyingOb hF (by simp [Value.initLfts]) (by simp [Value.hardInitLfts]) hd) k F π' hq hr'
            hw' hv' h
  | @mutBorrowCyclic π_b π_l vis_l ℓ Α_c α₀ α_l α α'_l τ_p_0 τ_p τ_f τs v_c v'_c hb hl hα₀ hsplit
      hwi hw =>
      obtain ⟨Α, hv⟩ := readV hb
      have hle := hwi.subtype_back_le (D := D) (Δ := Δ) (Γ := Env.hctx Ξ.thaw Ω)
        (hb.child_read rfl hl) (Value.cyclicMutLoan_le_mutLoan (hsplit.imp (·.2) (·.2)))
        ((hwf.variantsWf _ _ hb).child (e := .deref) rfl)
      have hs := EnvWrite.subtype_at (D := D) (Δ := Δ.toBC) (G := Env.hctx Ξ.thaw Ω)
          hb hw fun _ _ _ => by
        simp only [Value.toBC]
        exact .mutBorrow rfl rfl (.deadLe (hdead (hα₀.leDead hv.1))) (.reflOld rfl) (hle _)
      have hcv := hb.child_read rfl hl
      refine Env.RevealCarry.of_writeV hb hw hleW hwf.variantsWf fun k F π' _ _ hq hr' hw' hv' h =>
          Env.RevealPayload.envWrite hr' hw' fun root root' hlk hrd hwr => ?_
      rw [hq] at hrd hwr
      refine h.cyclicConvert hlk hv' hrd hwr (.inl fun x r hm hr'' hvis => ?_)
        (hrd.append (Read.cons_iff.mpr ⟨v_c, rfl, hcv⟩)) hwi
        (hth.lftLe (lftLe_of_live_or_dead hsplit)) (.derefMutBorrow rfl rfl rfl (.base rfl rfl))
        rfl rfl (fun e d hd' => by
          cases e with
          | cycle =>
              simp [Value.childAt] at hd' ⊢
              exact hd'.symm
          | deref | loan | bot | var | field | ifThenElse => simp [Value.childAt] at hd' ⊢) rfl
        (by simp [Value.hardInitLfts]) (fun Α => by
          simp only [Value.toBC]
          exact .mutBorrow rfl rfl (.deadLe (hdead (hα₀.leDead hv.1))) (.reflOld rfl) (.reflOld rfl))
      have hm₀ := Env.mem_outFrames_of_iterate k hm
      rcases hr'' with hr'' | hr''
      · exact hfnd ((Finset.union_subset_union (hr''.toBC_lifetimes_subset hvis)
          (hr''.initLfts_subset hvis)).trans (hF x r hm₀)
          (Finset.mem_union_right _ (by simp [Value.initLfts]))) hα₀
      · exact hfnd ((Finset.union_subset_union (hr''.toBC_lifetimes_subset hvis)
          (hr''.initLfts_subset hvis)).trans (hF x r hm₀)
          (Finset.mem_union_right _ (by simp [Value.initLfts]))) hα₀
  | @pinnedMutBorrowCyclic π_b π_l vis_l ℓ Α_c α₀ α_l β α'_l τ_p_0 τ_p τ_c τ_f τs v_c v'_c hb hl
      _ hsplit hwi hw =>
      obtain ⟨Α, hv⟩ := readV hb
      have hs := EnvWrite.subtype_at (D := D) (Δ := Δ.toBC) (G := Env.hctx Ξ.thaw Ω)
          hb hw fun _ _ _ => by
        simp only [Value.toBC]
        exact .mutBorrow rfl rfl (.deadLe (hdead hv.2.2.2.2.2.2)) (.reflOld rfl) (.reflOld rfl)
      have hcv := hb.child_read rfl hl
      refine Env.RevealCarry.of_writeV hb hw hleW hwf.variantsWf fun k F π' _ _ hq hr' hw' hv' h =>
          Env.RevealPayload.envWrite hr' hw' fun root root' hlk hrd hwr => ?_
      rw [hq] at hrd hwr
      exact h.cyclicConvert hlk hv' hrd hwr
        (.inr ⟨by simp [Value.IsContentContainer], by simp [Value.IsContentContainer]⟩)
        (hrd.append (Read.cons_iff.mpr ⟨v_c, rfl, hcv⟩)) hwi
        (hth.lftLe (lftLe_of_live_or_dead hsplit)) (.pinnedMutBorrow rfl rfl rfl (.base rfl rfl))
        rfl rfl (fun e d hd' => by
          cases e with
          | cycle =>
              simp [Value.childAt] at hd' ⊢
              exact hd'.symm
          | deref | loan | bot | var | field | ifThenElse => simp [Value.childAt] at hd' ⊢) rfl
        (by simp [Value.hardInitLfts]) (fun Α => by
          simp only [Value.toBC]
          exact .mutBorrow rfl rfl (.deadLe (hdead hv.2.2.2.2.2.2)) (.reflOld rfl) (.reflOld rfl))
  | fakeMutLoan hr _ hw =>
      exact swapR hr hw (fun e => by cases e with | deref | loan | cycle | bot | var | field | ifThenElse => rfl)
            (fun e c => by cases e with | deref | loan | cycle | bot | var | field | ifThenElse => simp [Value.visibleChildAt])
          (by simp [Value.IsContentContainer])
          (fun e => by cases e with | deref | loan | cycle | bot | var | field | ifThenElse => simp [Value.forgetSourceAt])
          (by simp [Value.hardInitLfts]) (fun _ _ _ _ _ _ _ h => by cases h) fun _ => by
          simp only [Value.toBC]
          exact .mutLoan rfl rfl (.deadLe (.emptyDead rfl)) (.reflOld rfl)
  | cyclicMutBorrowKeep hr hw =>
      have hd := (Env.wellFormed_read_at hwfb hr hwf.declsWf).2.1
      exact swapR hr hw (fun e => by cases e with | deref | loan | cycle | bot | var | field | ifThenElse => rfl)
            (fun e c => by cases e with | deref | loan | cycle | bot | var | field | ifThenElse => simp [Value.visibleChildAt])
          (by simp [Value.IsContentContainer])
          (fun e => by cases e with | deref | loan | cycle | bot | var | field | ifThenElse => simp [Value.forgetSourceAt])
          (by simp [Value.hardInitLfts]) (fun _ _ _ _ _ _ _ h => by cases h) fun _ => by
          simp only [Value.toBC]
          exact .mutBorrow rfl rfl (.deadLe hd) (.reflOld rfl) (.reflOld rfl)
  | pinnedMutBorrowReset hr _ hw =>
      have hd := (Env.wellFormed_read_at hwfb hr hwf.declsWf).2.2.2.2.2.2
      exact swapR hr hw (fun e => by cases e with | deref | loan | cycle | bot | var | field | ifThenElse => rfl)
            (fun e c => by cases e with | deref | loan | cycle | bot | var | field | ifThenElse => simp [Value.visibleChildAt])
          (by simp [Value.IsContentContainer])
          (fun e => by cases e with | deref | loan | cycle | bot | var | field | ifThenElse => simp [Value.forgetSourceAt])
          (by simp [Value.hardInitLfts]) (fun _ _ _ _ _ _ _ h => by cases h) fun _ => by
          simp only [Value.toBC]
          exact .mutBorrow rfl rfl (.deadLe hd) (.reflOld rfl) (.reflOld rfl)
  | @cyclicMutLoan π vis ℓ Α_c α τ_f τs hr _ hw =>
      exact leafR hr hw (fun _ => by
          cases vis with
          | true =>
              simp only [Value.toBC]
              exact .mutLoan rfl rfl (.deadLe (.emptyDead rfl)) (.reflOld rfl)
          | false => simp only [Value.toBC]; exact .reflOld rfl)
        (.of_leaf (by simp [Value.hardInitLfts]) (by simp [Value.IsContentContainer])
          (fun e => by cases e with | deref | loan | cycle | bot | var | field | ifThenElse => rfl)) (fun _ _ _ _ _ _ h => by cases h)
  | @resBorrowKeep π res ℓ α₀ α β₀ β τ_p τ_f_0 τ_f τs hr hd _ hw =>
      exact leafR hr hw (fun _ => by
          cases res with
          | true =>
              simp only [Value.toBC]
              exact .resBorrow (α := some α) (α' := some α) (β := none) (β' := β)
                (τ_p := latestFuture τ_p τs) (τ'_p := latestFuture τ_p τs) (τ_f := τ_f)
                (τ'_f := τ_f) rfl (by cases β with | none | some => rfl) (.reflOld rfl) (.deadLe hd)
                (.reflOld rfl) (.reflOld rfl)
          | false =>
              simp only [Value.toBC]
              exact .mutBorrow rfl rfl (.deadLe hd) (.reflOld rfl) (.reflOld rfl))
          (.of_leaf (fun a ha => by simpa [Value.hardInitLfts] using ha)
            (by simp [Value.IsContentContainer])
            (fun e => by cases e with | deref | loan | cycle | bot | var | field | ifThenElse => rfl)) (fun _ _ _ _ _ _ h => by cases h)
  | @resBorrowActivate π_l π_b π_src res_l res_b vis vis' ℓ α₀ α_b β₀ β'_l α_l β_b β_l τ_p_l τ_f_l
      τ_p_b τ_f_b_0 τ_f_b τ_s_l τ_s_b v_c v_p v_b v'_b v_l v'_l v''_l v_src Ω₁ P_src Α_b
      hl hb hd hdisj _ _ hseq hvb hv'b hβ' hvis' hvl hv'l hv''l hw₀ hw₁ =>
      subst hvb hv'b hβ' hvis' hvl hv'l hv''l
      have h₁ := horc.envWrite hF hC hl hw₀ fun root root' hlk hrd hwr _ hvisF => by
        have hP : ¬ root.VisibleAlong π_l.projs := fun hvis => hfnd
          ((hvisF hvis).1 (Finset.mem_union_right _ (by simp [Value.initLfts]))) hd
        refine horc.write_cover hlk hrd hwr (hwf.variantsWf.root hlk) hP (fun Α => ?_) ?_
        · cases res_l with
          | false | true =>
              cases vis with
              | false | true =>
                  cases β_l with
                  | none | some =>
                      simp [Value.toBC]
                      exact .reflOld rfl
        · cases res_l with
          | true =>
              exact hnew_of_qualified (fun _ _ _ _ _ _ hne => by cases hne)
                (by simp [Value.hardInitLfts]) (hdnf hd)
          | false =>
              refine hnew_of_hardWithin (fun _ _ _ _ _ _ hne => by cases hne) ?_
              cases vis with
              | false =>
                  cases β_l with
                  | none | some =>
                      simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_true, Bool.and_false,
                        Option.isNone_none, Option.isSome_none, Option.isNone_some,
                        Option.isSome_some, Option.getD_none, Option.getD_some]
                      exact .of_children (by simp [Value.hardInitLfts]) rfl fun e c hc _ => by
                        cases e with
                        | deref | loan | cycle | bot | var | field | ifThenElse =>
                            simp [Value.childAt] at hc
              | true =>
                  cases β_l with
                  | none =>
                      simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_true, Bool.and_false,
                        Option.isNone_none, Option.isSome_none, Option.getD_none]
                      exact .of_children (by simp [Value.hardInitLfts]) rfl fun e c hc _ => by
                        cases e with
                        | loan =>
                            simp only [Value.childAt, Option.some.injEq] at hc
                            subst hc
                            exact .of_children (by simp [Value.hardInitLfts]) rfl
                              fun e c hc _ => by
                                cases e with
                                | deref | loan | cycle | bot | var | field | ifThenElse =>
                                    simp [Value.childAt] at hc
                        | deref | cycle | bot | var | field | ifThenElse =>
                            simp [Value.childAt] at hc
                  | some =>
                      simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_true, Bool.and_false,
                        Option.isNone_some, Option.isSome_some, Option.getD_some]
                      exact .of_children (by simp [Value.hardInitLfts]) rfl fun e c hc _ => by
                        cases e with
                        | deref | loan | cycle | bot | var | field | ifThenElse =>
                            simp [Value.childAt] at hc
      obtain ⟨hF₁, hC₁⟩ := hF.envWrite_cycleFree hC hl hw₀ fun _ _ hold _ =>
        (hfnd (hold (by simp [Value.initLfts])) hd).elim
      obtain ⟨heq₀, hno₀⟩ := Value.resActivate_loan
      have hs₁ := EnvWrite.subtype_at (D := D) (Δ := Δ.toBC) (G := Env.hctx Ξ.thaw Ω)
        ((hw₀.read_disjoint hdisj).mpr hb) hw₁ fun _ _ _ =>
          .reflOld (Value.resActivate_borrow hseq.toBC_latest)
      exact Env.RevealCarry.two_writes_step hl hw₀ (fun _ _ _ _ hr' hw' hv' h =>
          h.envWrite_hardAll hv' hr' hw' (fun _ => .reflOld heq₀) Value.resActivate_loan_hardAll
            (fun _ _ _ _ _ _ h => by cases h)
            (hinvis (by simp [Value.initLfts]) hd hr'))
          ((hw₀.read_disjoint hdisj).mpr hb) hw₁
          (giveR h₁ hs₁ (fun _ _ _ _ _ _ h => by cases h)
            (dyingOb hF₁ (by simp [Value.initLfts]) (by simp [Value.hardInitLfts]) hd))
          hleW hwf.variantsWf Value.resBorrowActivate_loan_variantsWf
  | @resBorrowCyclic π_l Pi_b res_l res_b vis vis' ℓ Α_c α₀ α_b β₀ β'_l α_l β_b β_l τ_p_l τ_f_l
      τ_p_b τ_f_b_0 τ_f_b τ_s_l τ_s_b v_c v'_c v_b v'_b v_l v'_l v''_l
      hl hrb hdc hvb hv'b hwi hβ' hvis' hvl hv'l hv''l hw =>
      subst hvb hv'b hβ' hvis' hvl hv'l hv''l
      have hle := hwi.subtype_back_le (D := D) (Δ := Δ) (Γ := Env.hctx Ξ.thaw Ω) hrb
        (fun _ => .reflOld Value.resCyclic_borrow) ((hwf.variantsWf _ _ hl).child (e := .loan) rfl)
      exact Env.RevealCarry.of_writeV hl hw hleW hwf.variantsWf fun _ _ _ _ _ _ hr' hw' hv' h =>
          h.envWrite_within hv' hr' hw' (Value.resCyclic_loan_le hle)
            (fun _ _ _ _ _ => hinvis (by simp [Value.initLfts]) hdc hr')
            fun S u hS hf _ ⟨a, ha, haF⟩ => ⟨(fun _ _ _ _ _ _ h => by cases h), a,
              (Value.resCyclic_loan_hardInFree (α₀ := α₀) (v_c := v_c) S u hS hf) ha, haF⟩
  | @cyclicResBorrow π_l π_b π_src vis ℓ Α_c β₀ β β_b τ_f τ_b_0 τ_b τ_p τs τs' v_c v_p v_src Ω₁
      P_src Α_b hl hb hdisj _ _ hseq hw₀ hw₁ =>
      have h₁ := horc.envWrite hF hC hl hw₀ fun root root' hlk hrd hwr _ _ => by
        by_cases hvis : root.VisibleAlong π_l.projs
        · exact horc.write_visibleLeaf hlk hrd hwr hvis
            ⟨by simp [Value.IsContentContainer], fun e => by cases e with | deref | loan | cycle | bot | var | field | ifThenElse => rfl⟩
        · exact horc.write_cover hlk hrd hwr (hwf.variantsWf.root hlk) hvis
            (fun Α => by
              cases vis with
              | false | true =>
                  simp only [Value.toBC]
                  exact .reflOld rfl)
            (hnew_of_hardWithin (fun _ _ _ _ _ _ hne => by cases hne)
              (.of_leaf (by simp [Value.hardInitLfts]) rfl (fun e => by cases e with | deref | loan | cycle | bot | var | field | ifThenElse => rfl)))
      obtain ⟨hF₁, hC₁⟩ := hF.envWrite_cycleFree hC hl hw₀ fun _ _ hold _ =>
        ⟨fun x hx => hold (by
          cases vis with
          | false => simpa [Value.toBC, Value.initLfts] using hx
          | true =>
              simp [Value.toBC, Value.initLfts, BC.Ty.lifetimes, BC.LftVar.freeLifetimes]
                at hx ⊢
              tauto), .of_leaf rfl fun e => by
          cases e with
          | var | deref | loan | cycle | bot | field | ifThenElse => rfl⟩
      /- the cyclic reserved borrow, an escaped cycle entry at an invisible outer path -/
      have hobB : ∀ x root, (BC.Binder.named x, root) ∈ Ω₁.outFrames.bindings →
          Read root π_b.projs (.cyclicResBorrow ℓ Α_c β₀ β_b τ_b_0 τ_b τ_p τs') →
          ¬ root.VisibleAlong π_b.projs ∧
            ((∃ a ∈ (Value.cyclicResBorrow ℓ Α_c β₀ β_b τ_b_0 τ_b τ_p τs').hardInitLfts,
              a ∉ Ξ.frozen ∧ a ∉ Ω.hidden) ∨
              (Value.cyclicResBorrow ℓ Α_c β₀ β_b τ_b_0 τ_b τ_p τs').EscapedAt root
                π_b.projs) := by
        intro x root hm hrd
        obtain ⟨j, hj, hgj⟩ := Env.mem_outFrames_bindings_iff.mp hm
        have hlk : Ω₁.lookup j = some root := by simp [Env.lookup, hgj]
        refine ⟨fun hvis => ?_, .inr (.inl rfl)⟩
        have := hC₁.read (π := ⟨j, π_b.projs⟩) (.base hlk hrd) ⟨x, root, hgj, hvis⟩
          (by unfold Env.OutsideCurFrame; omega) [] _ (.base rfl rfl) (Value.visibleAlong_nil _)
        simp [Value.isCycleEntry] at this
      have hs₁ := EnvWrite.subtype_at (D := D) (Δ := Δ.toBC) (G := Env.hctx Ξ.thaw Ω)
        ((hw₀.read_disjoint hdisj).mpr hb) hw₁ fun _ _ _ =>
          .reflOld (Value.cyclicResBorrow_mutBorrow hseq.toBC_latest)
      exact Env.RevealCarry.two_writes_step hl hw₀ (fun _ _ _ _ hr' hw' hv' h =>
          h.envWrite_hardIn hv' hr' hw' (fun _ => .reflOld Value.cyclicResLoan_mutLoan)
            (.of_leaf (fun a ha => by simpa [Value.hardInitLfts] using ha)
              (by simp [Value.IsContentContainer]) (fun e => by cases e with | deref | loan | cycle | bot | var | field | ifThenElse => rfl))
            (fun _ _ _ _ _ _ h => by cases h))
          ((hw₀.read_disjoint hdisj).mpr hb) hw₁
          (giveR h₁ hs₁ (fun _ _ _ _ _ _ h => by cases h) hobB) hleW hwf.variantsWf
          Value.VariantsWf.mutLoan
  | cyclicResBorrowMutReturn hl _ hd _ _ _ _ hseq hβ hv hw =>
      subst hβ hv
      have hs := EnvWrite.subtype_at (D := D) (Δ := Δ.toBC) (G := Env.hctx Ξ.thaw Ω)
          hl hw fun _ _ =>
        Value.mutReturn_le hseq.toBC_latest (BC.LftLe.endLft_le _ hth).1
      exact Env.RevealCarry.of_writeV hl hw hleW hwf.variantsWf fun k F π' _ _ hq hr' hw' hv' h =>
          giveR horc hs (fun _ _ _ _ _ _ h => by cases h)
            (dyingOb hF (by simp [Value.initLfts]) (by simp [Value.hardInitLfts]) hd) k F π' hq hr'
            hw' hv' h
  | cyclicResBorrowKeep hr hd _ hw =>
      exact leafR hr hw (fun _ => by
          simp only [Value.toBC]
          exact .mutBorrow rfl rfl (.deadLe hd) (.reflOld rfl) (.reflOld rfl))
          (.of_leaf (fun a ha => by simpa [Value.hardInitLfts] using ha)
            (by simp [Value.IsContentContainer])
            (fun e => by cases e with | deref | loan | cycle | bot | var | field | ifThenElse => rfl)) (fun _ _ _ _ _ _ h => by cases h)
  | activatedResBorrow hr hα hβ hw =>
      subst hα hβ
      exact swapR hr hw (fun e => by cases e with | deref | loan | cycle | bot | var | field | ifThenElse => rfl)
            (fun e c => by cases e with | deref | loan | cycle | bot | var | field | ifThenElse => simp [Value.visibleChildAt])
          (by simp [Value.IsContentContainer])
          (fun e => by cases e with | deref | loan | cycle | bot | var | field | ifThenElse => simp [Value.forgetSourceAt])
          (by simp [Value.hardInitLfts]) (fun _ _ _ _ _ _ _ h => by cases h) fun _ => by
          simp only [Value.toBC]
          exact .resBorrow rfl rfl (BC.LftLe.endLft_le _ (BC.Ctx.Le.refl _)).1
            (BC.LftLe.endLft_le _ (BC.Ctx.Le.refl _)).2
            (.reflOld rfl) (.reflOld rfl)
  | @resLoanKeep π res vis ℓ α₀ β₀ α β τ_p τ_f τs v_c hr hd _ hw =>
      exact swapR hr hw (fun e => by cases e with | deref | loan | cycle | bot | var | field | ifThenElse => rfl)
            (fun e c => by cases e with | deref | loan | cycle | bot | var | field | ifThenElse => cases res with | false | true => simp [Value.visibleChildAt])
          (by simp [Value.IsContentContainer])
          (fun e => by cases e with | deref | loan | cycle | bot | var | field | ifThenElse => cases res with | false | true => simp [Value.forgetSourceAt])
          (by simp [Value.hardInitLfts]) (fun _ _ _ _ _ _ _ h => by cases h) fun _ => by
          cases res with
          | false =>
              cases vis with
              | false | true =>
                  simp only [Value.toBC]
                  exact .reflOld rfl
          | true =>
              simp only [Value.toBC]
              exact .resLoan rfl rfl (.deadLe hd) (.reflOld rfl) (.reflOld rfl) (.reflOld rfl)
                (.reflOld rfl)
  | activatedResLoan hr hα hβ hw =>
      subst hα hβ
      exact swapR hr hw (fun e => by cases e with | deref | loan | cycle | bot | var | field | ifThenElse => rfl)
            (fun e c => by cases e with | deref | loan | cycle | bot | var | field | ifThenElse => simp [Value.visibleChildAt])
          (by simp [Value.IsContentContainer])
          (fun e => by cases e with | deref | loan | cycle | bot | var | field | ifThenElse => simp [Value.forgetSourceAt])
          (by simp [Value.hardInitLfts]) (fun _ _ _ _ _ _ _ h => by cases h) fun _ => by
          simp only [Value.toBC]
          exact .resLoan rfl rfl (BC.LftLe.endLft_le _ (BC.Ctx.Le.refl _)).2
            (BC.LftLe.endLft_le _ (BC.Ctx.Le.refl _)).1
            (.reflOld rfl) (.reflOld rfl) (.reflOld rfl)
  | enlargeCyclicSets he =>
      exact (Env.KillCarry.of_cyclicSetsEq (D := D) (Δ := Δ) (L := L) (Φ := fun _ => ∅) (Ξ := Ξ)
        he.cyclicSetsEq).reveal.mono fun _ a ha => Finset.mem_sdiff.mpr ⟨ha, Finset.notMem_empty a⟩

/-- **The carried covers across a checked cleanup run** (`RevealCarry.endStep` over the run), in
    the run's context `Env.hctx (Γs.killSet Alpha) Ω`: the run cover of each step is the previous
    one carried by `DirectReorgEnd.outerRevealedCoveredAt`. -/
theorem Env.RevealCarry.reorgEndChecked {D : BC.DeclCtx} {Δ : TyVarCtx} {L : Nat → Finset Lifetime}
    {Γs : BC.LftCtx} {Alpha : Finset Lifetime} {Ω Ω' : Env}
    (hsteps : ReorgEnd.Checked D Δ (Env.hctx (Γs.kill Alpha) Ω) Ω Ω')
    (hgroup : BC.NoOutliveFrozen Γs Alpha) {Γf : BC.LftCtx} (hF : Env.OuterFramesFrozen Γf Ω)
    (hfl : ∀ a ∈ Γf.frozen, a ∈ Γs.frozen ∨ a ∈ Ω.hidden)
    (hC : Ω.OuterCycleFree)
    (horc : Env.OuterRevealedCoveredAt D Δ (Γs.kill Alpha) Ω.hidden
      (Env.hctx (Γs.kill Alpha) Ω) Ω) :
    Env.RevealCarry D Δ L (Γs.kill Alpha) Ω (Γs.kill Alpha) Ω' := by
  suffices key : ∀ s, ReorgEnd.Checked D Δ (Env.hctx (Γs.kill Alpha) Ω) s Ω' →
      Env.hctx (Γs.kill Alpha) s = Env.hctx (Γs.kill Alpha) Ω →
      (∀ a, a ∈ s.hidden ↔ a ∈ Ω.hidden) → Env.OuterFramesFrozen Γf s → s.OuterCycleFree →
      Env.OuterRevealedCoveredAt D Δ (Γs.kill Alpha) Ω.hidden
        (Env.hctx (Γs.kill Alpha) Ω) s →
      Env.RevealCarry D Δ L (Γs.kill Alpha) s (Γs.kill Alpha) Ω' from
    key Ω hsteps rfl (fun _ => Iff.rfl) hF hC horc
  intro s hs
  induction hs using Relation.ReflTransGen.head_induction_on with
  | refl => exact fun _ _ _ _ _ => Env.RevealCarry.refl _ _
  | @head s t hlast hrest ih =>
      intro hKs hh hFs hCs horcs
      obtain ⟨hwf, -, hstep, -⟩ := hlast
      obtain ⟨hFt, hCt⟩ := hstep.outerFramesFrozen_of_live hFs hCs fun a ha =>
        (Env.hctx_live_mem_iff _ _ a).2 ((hfl a ha).imp (hgroup a) id)
      have horct := hstep.outerRevealedCoveredAt hgroup hwf hFs hCs hh horcs (hfl := hfl)
      have hhs : ∀ a, a ∈ t.hidden ↔ a ∈ s.hidden :=
        fun a => (DirectReorgEnd.hidden_perm hstep).mem_iff
      have hKt : Env.hctx (Γs.kill Alpha) t = Env.hctx (Γs.kill Alpha) Ω :=
        (id (ReorgEnd.hctx_eq (D := D) (Δ := Δ)
          (Relation.ReflTransGen.single hstep))).trans hKs
      rw [← hKs] at hwf hstep
      have horcs' : Env.OuterRevealedCoveredAt D Δ (Γs.kill Alpha) s.hidden
          (Env.hctx (Γs.kill Alpha) s) s := by
        rw [hKs]
        exact horcs.congrX hh
      exact (Env.RevealCarry.reorgEndStep hwf hstep rfl hgroup hFs
        (fun a ha => (hfl a ha).imp id fun h => (hh a).mpr h) hCs horcs').trans
        (ih hKt (fun a => (hhs a).trans (hh a)) hFt hCt horct)

end BorrowCheck.LLBCA.Call

end
