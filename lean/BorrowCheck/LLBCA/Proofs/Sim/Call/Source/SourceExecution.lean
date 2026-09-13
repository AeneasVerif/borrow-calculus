module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Source.SourceCalls
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Framing.Operations.FreeFraming
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Framing.Statements.LoopFraming
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Framing.Refinement.RefineFraming
import BorrowCheck.Tactics.Termination

@[expose] public section

namespace BorrowCheck.LLBCA.Call

mutual

/-- Construct source statement executions with complete caller evidence.
The CALL interface can recurse only on strictly smaller runtime fuel. -/
private theorem source_statement_step
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ Γ Ξ : BC.LftCtx}
    {f_d : BC.FunDecl} {σ : BC.Subst} {saved E : Env}
    {Ω_s : BC.Env} {s : BC.Statement} {Out : Set BC.Outcome} {n : Nat}
    (hD : D.WellFormed) (hcall : CallFrozenInductionStep D Δ Γ₀)
    (hLower : ∀ m, m < n → SourceStatementAt D Δ Γ₀ m ∧ SourceBlockAt D Δ Γ₀ m)
    (ht : SourceTransport D Δ Γ₀ Γ f_d σ saved)
    (hty : TyVarCtx.WellFormed D Δ Γ₀)
    (hf₀ : Γ₀.frozen ⊆ Γ.live) (hcs₀ : Γ₀.constraints ⊆ Γ.constraints)
    (hsig : ∀ α ∈ f_d.lifetimes, α ∈ Ξ.frozen)
    (hw : ∀ p ∈ Ω_s.bindings, p.2.WellFormed D f_d.tyVarCtx)
    (hinv : Env.SimInvariant D Δ (liftContext Γ Ξ σ.applyLft) [] E)
    (ha : E.BorrowDepAcyclic) (hb : E.toBC = substEnv σ Ω_s)
    (hv : ∀ q ∈ E.bindings, ∀ {P name w}, Read q.2 P (.var name w) → w.Frozen Γ₀)
    (hsaved : FrameTransport saved E.outFrames)
    (hbc : BC.EvalStmt D f_d.tyVarCtx Ξ Ω_s s Out) :
    ∃ out, EvalStmt D Δ (liftContext Γ Ξ σ.applyLft) E n (s.subst σ) out ∧
      SourceResult D Δ Γ₀ Γ f_d σ E Out out := by
  have hf : Γ₀.frozen ⊆ (liftContext Γ Ξ σ.applyLft).frozen :=
    fun α hα => liftContext_caller_frozen Γ Ξ σ.applyLft (hf₀ hα)
  have hcs : ∀ c ∈ Γ₀.constraints,
      BC.LftLe (liftContext Γ Ξ σ.applyLft) (some c.shorter) (some c.longer) :=
    fun c hc => liftContext_caller_constraint (hcs₀ hc)
  have hsource := hbc
  cases hbc with
  | assign he heval hacc hdrop hcompat hwrite hOut =>
      subst s
      obtain ⟨C, htarget, hC⟩ := ht.statement _ _ _ _ hsource hsig hw
      simp only [BC.Statement.subst] at htarget ⊢
      rw [← hb] at htarget
      obtain ⟨E', he, hi, hout, hv'⟩ :=
        assign_sim_framed hf hcs hty hinv ha hv htarget
      refine ⟨_, he, SourceResult.of_sim hi hC ⟨?_, hv'⟩⟩
      rw [hout]
      exact FrameTransport.refl _
  | abort he hOut =>
      subst s; subst Out
      exact ⟨.abort, .abort rfl rfl, ⟨SourceOutcome.abort (Set.mem_singleton _) , trivial⟩⟩
  | nop he hOut =>
      subst s; subst Out
      exact ⟨_, .nop rfl rfl,
        source_state_result hinv ha hb hv (Set.mem_singleton _) hsig hw⟩
  | «return» he hOut =>
      subst s; subst Out
      exact ⟨_, .return rfl rfl,
        source_state_result hinv ha hb hv (Set.mem_singleton _) hsig hw⟩
  | «break» he hOut =>
      subst s; subst Out
      exact ⟨_, .break rfl rfl,
        source_state_result hinv ha hb hv (Set.mem_singleton _) hsig hw⟩
  | «continue» he hOut =>
      subst s; subst Out
      exact ⟨_, .continue rfl rfl,
        source_state_result hinv ha hb hv (Set.mem_singleton _) hsig hw⟩
  | free he hacc hdrop hcompat hwrite hOut =>
      subst s
      obtain ⟨C, htarget, hC⟩ := ht.statement _ _ _ _ hsource hsig hw
      simp only [BC.Statement.subst] at htarget ⊢
      rw [← hb] at htarget
      cases htarget with
      | free he ha' hd hc hw' hCeq =>
          injection he with hp
          cases hp
          obtain ⟨E', he', hi', ha'', hb', hout, hv'⟩ :=
            free_realization (n := n) hinv ha hv ha' hd hc hw'
          have hi : Outcome.Sim D Δ C
              (.state .unit (liftContext Γ Ξ σ.applyLft) E') := by
            refine ⟨hi', ha'', ?_⟩
            rw [hCeq, hb']
            rfl
          refine ⟨_, he', SourceResult.of_sim hi hC ⟨?_, hv'⟩⟩
          rw [hout]
          exact FrameTransport.refl _
      | assign he => cases he
      | abort he => cases he
      | nop he => cases he
      | «return» he => cases he
      | «break» he => cases he
      | «continue» he => cases he
      | switch he => cases he
      | matchCons he => cases he
      | matchAdt he => cases he
      | loop he => cases he
      | call he => cases he
  | @switch Ξ Ω_s s Out op τ Ω_s' branches fallback outs out_other
      he hop hlit hcover hbranches hsubsets hfallback hfsubset =>
      subst s
      obtain ⟨hop', hτ, hw'⟩ := ht.operand _ _ _ _ _ hsig hw hop
      rw [← hb] at hop'
      obtain ⟨E', v, heop, hi', ha', hb', hvtype, hout, hv'⟩ :=
        operand_sim_held_framed hf hcs hty hop' hinv ha hv
      obtain ⟨lty, rfl⟩ := BC.Value.IsLitType.exists_lit hlit
      simp only [BC.Value.subst] at hvtype
      obtain ⟨lv, rfl, hlv⟩ :=
        (toBC_lit_inv hvtype).resolve_right (Env.SimInvariant.head_hiddenMutLoan_elim hi')
      have hi₁ := simInvariant_tail_lit hi'
      have ha₁ : E'.BorrowDepAcyclic := Env.BorrowDepAcyclic.tail_consAnonList ha'
      have hv₁ := tail_var_frozen hv'
      have hf₁ : FrameTransport saved E'.outFrames := by rw [hout]; exact hsaved
      have hfpre : FrameTransport E.outFrames E'.outFrames := by
        rw [hout]
        exact FrameTransport.refl _
      by_cases hex : ∃ (i : Nat) (b_i : BC.Block), branches[i]? = some (lv, b_i)
      · obtain ⟨i, b_i, hget⟩ := hex
        obtain ⟨out, heval, hresult⟩ :=
          source_block_step hD hcall hLower ht hty hf₀ hcs₀ hsig hw'
            hi₁ ha₁ hb' hv₁ hf₁ (hbranches i (lv, b_i) hget)
        refine ⟨out, .switchBranch (i := i) rfl heop ?_ heval,
          (hresult.mono (hsubsets i (lv, b_i) hget)).prepend hfpre⟩
        rw [substLitBranches_eq_map, List.getElem?_map, hget]
        rfl
      · have hne : ∀ br ∈ branches, br.1 ≠ lv := by
          intro br hm he
          obtain ⟨i, hi⟩ := List.getElem?_of_mem hm
          exact hex ⟨i, br.2, by rw [hi, ← he]⟩
        obtain ⟨b_other, rfl⟩ : ∃ b_other, fallback = some b_other := by
          cases fallback with
          | none =>
              obtain ⟨br, hm, he⟩ := hcover rfl lv hlv
              exact (hne br hm he).elim
          | some b => exact ⟨b, rfl⟩
        obtain ⟨out, heval, hresult⟩ :=
          source_block_step hD hcall hLower ht hty hf₀ hcs₀ hsig hw'
            hi₁ ha₁ hb' hv₁ hf₁ (hfallback b_other rfl)
        refine ⟨out, .switchFallback rfl heop ?_ heval,
          (hresult.mono (hfsubset b_other rfl)).prepend hfpre⟩
        intro br hm
        rw [substLitBranches_eq_map] at hm
        obtain ⟨br₀, hm₀, rfl⟩ := List.mem_map.mp hm
        exact hne br₀ hm₀
  | @matchCons Ξ Ω_s s Out p π T c αs τs υs branches b_l l Out_l
      he hacc hget hbody hsubset =>
      subst s
      have hacc' := envAccess_subst (ht.morph Ξ hsig) hacc
      simp only [substCapa, BC.Value.subst] at hacc'
      rw [← hb] at hacc'
      obtain ⟨out, heval, hresult⟩ :=
        source_block_step hD hcall hLower ht hty hf₀ hcs₀ hsig hw
          hinv ha hb hv hsaved hbody
      refine ⟨out, .matchCons (l := l) rfl hacc' ?_ heval, hresult.mono hsubset⟩
      rw [substCtorBranches_eq_map, List.getElem?_map, hget]
      rfl
  | @matchAdt Ξ Ω_s s Out p π T αs τs T_d branches Ωs outs
      he hacc hT hbounds hcover hwrites hbranches hsubsets =>
      subst s
      have hL : σ.lft = σ.applyLft := rfl
      have hacc' := envAccess_subst (ht.morph Ξ hsig) hacc
      simp only [substCapa, BC.Value.subst, hL] at hacc'
      rw [← hb] at hacc'
      have hwadt := envAccess_wellFormed hw hacc
      have hlen : T_d.typeVars.length = τs.length := by
        obtain ⟨⟨U_d, hu, hα, hτ⟩, hargs⟩ := BC.Value.WellFormed.adt_iff.mp hwadt
        have he := hu.unique hT
        subst U_d
        exact hτ
      obtain ⟨c, cons, αs₀, τs₀, vs, π_v, hclt, hpl⟩ :=
        matchPlace_adt hinv ha hacc' hT
      obtain ⟨br, hm, he⟩ := hcover c hclt
      obtain ⟨l, hget⟩ := List.getElem?_of_mem hm
      obtain ⟨n_l, b_l⟩ := br
      change n_l = c at he
      subst n_l
      have hwrite := envWrite_subst (σ := σ) (hwrites l (c, b_l) hget)
      simp only [BC.Value.subst, hL] at hwrite
      rw [fieldTypes_subst hD hT (Nat.le_of_eq hlen), ← hb] at hwrite
      have hw_l : ∀ q ∈ (Ωs l).bindings, q.2.WellFormed D f_d.tyVarCtx :=
        envWrite_wellFormed hD (hwrites l (c, b_l) hget) (envAccess_read hacc) hw
          (.consAdt rfl rfl hT (.refl rfl) (hbounds _ (List.mem_of_getElem? hget))
            rfl rfl (fun _ _ => .refl rfl))
      have hshared := matchPlace_constructor_view hinv ha hacc' hT hpl
      obtain ⟨E_l, href, hi_l, ha_l, hb_l, hv_l, hf_l⟩ :=
        refinePlace_frameTransport hD hinv ha hv hacc' hT hpl hwrite
      obtain ⟨out, heval, hresult⟩ :=
        source_block_step hD hcall hLower ht hty hf₀ hcs₀ hsig hw_l
          hi_l ha_l hb_l hv_l (hsaved.trans hf_l) (hbranches l (c, b_l) hget)
      refine ⟨out, .matchAdt (l := l) rfl hacc' hpl hT ?_ hshared hwrite href.toRaw hb_l heval,
        (hresult.mono (hsubsets l (c, b_l) hget)).prepend hf_l⟩
      rw [substCtorBranches_eq_map, List.getElem?_map, hget]
      rfl
  | @loop Ξ Ω_s s Out b Ξ_f Ω_f Out_b he hctx hsub hall hbody hnonunit hback hOut =>
      subst s; subst Out
      cases n with
      | zero => exact ⟨.outOfFuel, .loopOutOfFuel rfl rfl rfl, trivial, trivial⟩
      | succ n' =>
          have hctx' := ht.context Ξ Ξ_f hsig hctx
          have hsub' := ht.subtype Ξ Ω_s Ω_f hsig hw hsub
          rw [← hb] at hsub'
          obtain ⟨E₁, hstep, hi₁, ha₁, hb₁, hout, hv₁⟩ :=
            loop_entry_realization hinv ha hv hctx' hsub' (ht.valid Ξ_f Ω_f hall)
          have hfpre : FrameTransport E.outFrames E₁.outFrames := by
            rw [hout]
            exact FrameTransport.refl _
          have hsig_f : ∀ α ∈ f_d.lifetimes, α ∈ Ξ_f.frozen :=
            fun α hα => hctx.2.1 α (hsig α hα)
          have hw_f := envSubtype_wellFormed hD hsub hw
          obtain ⟨o, heval, hresult⟩ :=
            (hLower n' (Nat.lt_succ_self _)).2 ht hty hf₀ hcs₀ hsig_f hw_f
              hi₁ ha₁ hb₁ hv₁ (hsaved.trans hfpre) hbody
          have hexit : ∀ o o',
              EvalBlock D Δ (liftContext Γ Ξ_f σ.applyLft) E₁ n' (BC.Block.subst σ b) o →
              SourceResult D Δ Γ₀ Γ f_d σ E₁ Out_b o →
              o.lift = some o' →
              ∃ out, EvalStmt D Δ (liftContext Γ Ξ σ.applyLft) E (n' + 1)
                (BC.Statement.subst σ (.loop b)) out ∧
                SourceResult D Δ Γ₀ Γ f_d σ E
                  {q | ∃ p ∈ Out_b, p.lift = some q} out := by
            intro o o' he hr hl
            exact ⟨o', .loopExit rfl rfl hctx' hstep hi₁.core.wellFormedAndLive.allLive he hl,
              (hr.lift hl).prepend hfpre⟩
          cases o with
          | outOfFuel => exact hexit _ _ heval hresult rfl
          | abort => exact hexit _ _ heval hresult rfl
          | state r Ξ_r E_r =>
              obtain ⟨⟨hi_r, ha_r, hsource_r⟩, hf_r, hv_r⟩ := hresult
              obtain ⟨Ξ_s, Ω_r, hm, hΞ, hb_r, hs_r, hw_r⟩ := hsource_r.preimage
              cases r with
              | unit => exact (hnonunit _ hm _ _ _ rfl rfl).elim
              | «return» =>
                  exact hexit _ _ heval ⟨⟨hi_r, ha_r, hsource_r⟩, hf_r, hv_r⟩ rfl
              | «break» m =>
                  cases m with
                  | zero => exact hexit _ _ heval ⟨⟨hi_r, ha_r, hsource_r⟩, hf_r, hv_r⟩ rfl
                  | succ m => exact hexit _ _ heval ⟨⟨hi_r, ha_r, hsource_r⟩, hf_r, hv_r⟩ rfl
              | «continue» m =>
                  cases m with
                  | zero =>
                      obtain ⟨hc_r, hs_r'⟩ := hback _ hm _ _ rfl
                      subst Ξ_r
                      have hloop : BC.EvalStmt D f_d.tyVarCtx Ξ_s Ω_r (.loop b)
                          {q | ∃ p ∈ Out_b, p.lift = some q} :=
                        .loop rfl hc_r hs_r' hall hbody hnonunit hback rfl
                      obtain ⟨out, hloop', hr⟩ :=
                        (hLower n' (Nat.lt_succ_self _)).1 ht hty hf₀ hcs₀
                          hs_r hw_r hi_r ha_r hb_r hv_r ((hsaved.trans hfpre).trans hf_r) hloop
                      exact ⟨out, .loopContinue rfl rfl hctx' hstep
                        hi₁.core.wellFormedAndLive.allLive heval hloop',
                        hr.prepend (hfpre.trans hf_r)⟩
                  | succ m =>
                      exact hexit _ _ heval ⟨⟨hi_r, ha_r, hsource_r⟩, hf_r, hv_r⟩ rfl
  | call he =>
      subst s
      obtain ⟨C, htarget, hC⟩ := ht.statement _ _ _ _ hsource hsig hw
      simp only [BC.Statement.subst] at htarget ⊢
      rw [← hb] at htarget
      have hcSub : Γ₀.constraints ⊆ (liftContext Γ Ξ σ.applyLft).constraints :=
        fun c hc => Finset.mem_union_left _ (hcs₀ hc)
      obtain ⟨out, he, hi, hframe⟩ :=
        hcall (fun m hm => (hLower m hm).2) hty hf hcSub hinv ha hv htarget
      exact ⟨out, he, SourceResult.of_sim hi hC hframe⟩
termination_by sizeOf s
decreasing_by
  all_goals
    remove_invImage_assumptions
    subst_vars
    first
      | decreasing_tactic
      | (have hmem := List.sizeOf_lt_of_mem (List.mem_of_getElem? hget)
         simp only [BC.Statement.switch.sizeOf_spec, BC.Statement.«match».sizeOf_spec,
           Prod.mk.sizeOf_spec] at hmem ⊢
         omega)

/-- The actual source block recursion selects its reorganization, head and
continuation, threading the complete saved caller through each choice. -/
private theorem source_block_step
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ Γ Ξ : BC.LftCtx}
    {f_d : BC.FunDecl} {σ : BC.Subst} {saved E : Env}
    {Ω_s : BC.Env} {b : BC.Block} {Out : Set BC.Outcome} {n : Nat}
    (hD : D.WellFormed) (hcall : CallFrozenInductionStep D Δ Γ₀)
    (hLower : ∀ m, m < n → SourceStatementAt D Δ Γ₀ m ∧ SourceBlockAt D Δ Γ₀ m)
    (ht : SourceTransport D Δ Γ₀ Γ f_d σ saved)
    (hty : TyVarCtx.WellFormed D Δ Γ₀)
    (hf₀ : Γ₀.frozen ⊆ Γ.live) (hcs₀ : Γ₀.constraints ⊆ Γ.constraints)
    (hsig : ∀ α ∈ f_d.lifetimes, α ∈ Ξ.frozen)
    (hw : ∀ p ∈ Ω_s.bindings, p.2.WellFormed D f_d.tyVarCtx)
    (hinv : Env.SimInvariant D Δ (liftContext Γ Ξ σ.applyLft) [] E)
    (ha : E.BorrowDepAcyclic) (hb : E.toBC = substEnv σ Ω_s)
    (hv : ∀ q ∈ E.bindings, ∀ {P name w}, Read q.2 P (.var name w) → w.Frozen Γ₀)
    (hsaved : FrameTransport saved E.outFrames)
    (hbc : BC.EvalBlock D f_d.tyVarCtx Ξ Ω_s b Out) :
    ∃ out, EvalBlock D Δ (liftContext Γ Ξ σ.applyLft) E n (BC.Block.subst σ b) out ∧
      SourceResult D Δ Γ₀ Γ f_d σ E Out out := by
  cases hbc with
  | empty he hreorg hOut =>
      subst b; subst Out
      obtain ⟨⟨E', hr, hi', hb', hv', hf'⟩, hs', hw'⟩ :=
        ht.reorg _ _ _ _ E hsig hw hinv hb hv hsaved hreorg
      have ha' : E'.BorrowDepAcyclic := Reorg.borrowDepAcyclic ha hr
      exact ⟨_, .empty rfl hr rfl,
        (source_state_result hi' ha' hb' hv' (Set.mem_singleton _) hs' hw').prepend hf'⟩
  | @seq Ξ Ω_s b Out s b_tail Ξ₁ Ω₁ Out_s cont he hreorg hstmt hcont hstop hOut =>
      subst b; subst Out
      obtain ⟨⟨E₁, hr, hi₁, hb₁, hv₁, hf₁⟩, hs₁, hw₁⟩ :=
        ht.reorg _ _ _ _ E hsig hw hinv hb hv hsaved hreorg
      have ha₁ : E₁.BorrowDepAcyclic := Reorg.borrowDepAcyclic ha hr
      obtain ⟨out_s, he_s, hs_s⟩ :=
        source_statement_step hD hcall hLower ht hty hf₀ hcs₀ hs₁ hw₁
          hi₁ ha₁ hb₁ hv₁ (hsaved.trans hf₁) hstmt
      cases out_s with
      | outOfFuel =>
          exact ⟨.outOfFuel, .seqExit rfl hr he_s (by simp [Outcome.isUnit]), trivial, trivial⟩
      | abort =>
          exact ⟨.abort, .seqExit rfl hr he_s (by simp [Outcome.isUnit]),
            (hs_s.1.sequence_exit (by simp) hstop), trivial⟩
      | state r Ξ_r E_r =>
          obtain ⟨⟨hi_r, ha_r, hsource_r⟩, hf_r, hv_r⟩ := hs_s
          cases r with
          | unit =>
              obtain ⟨Ξ_s, Ω_r, hm, hΞ, hb_r, hs_r, hw_r⟩ := hsource_r.preimage
              subst Ξ_r
              obtain ⟨out, he_b, hs_b⟩ :=
                source_block_step hD hcall hLower ht hty hf₀ hcs₀ hs_r hw_r hi_r ha_r
                  hb_r hv_r ((hsaved.trans hf₁).trans hf_r) (hcont _ hm _ _ rfl)
              exact ⟨out, .seqContinue rfl hr he_s he_b,
                (hs_b.mono (Out' := {q | ∃ p ∈ Out_s, q ∈ cont p})
                  (fun o ho => ⟨_, hm, ho⟩)).prepend (hf₁.trans hf_r)⟩
          | «return» =>
              exact ⟨_, .seqExit rfl hr he_s (by simp [Outcome.isUnit]),
                ⟨hi_r, ha_r, hsource_r.sequence_exit (by simp) hstop⟩,
                hf₁.trans hf_r, hv_r⟩
          | «break» m =>
              exact ⟨_, .seqExit rfl hr he_s (by simp [Outcome.isUnit]),
                ⟨hi_r, ha_r, hsource_r.sequence_exit (by simp) hstop⟩,
                hf₁.trans hf_r, hv_r⟩
          | «continue» m =>
              exact ⟨_, .seqExit rfl hr he_s (by simp [Outcome.isUnit]),
                ⟨hi_r, ha_r, hsource_r.sequence_exit (by simp) hstop⟩,
                hf₁.trans hf_r, hv_r⟩
termination_by sizeOf b

end

private theorem source_at_with_calls {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx}
    (hD : D.WellFormed) (hcall : CallFrozenInductionStep D Δ Γ₀) (n : Nat) :
    SourceStatementAt D Δ Γ₀ n ∧ SourceBlockAt D Δ Γ₀ n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
      constructor
      · intro Γ Ξ f_d σ saved E Ω_s s Out ht hty hf₀ hcs₀ hsig hw hi ha hb hv hframe hbc
        exact source_statement_step hD hcall ih ht hty hf₀ hcs₀ hsig hw hi ha hb hv hframe hbc
      · intro Γ Ξ f_d σ saved E Ω_s b Out ht hty hf₀ hcs₀ hsig hw hi ha hb hv hframe hbc
        exact source_block_step hD hcall ih ht hty hf₀ hcs₀ hsig hw hi ha hb hv hframe hbc

theorem source_statement_with_calls
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ Γ Ξ : BC.LftCtx}
    {f_d : BC.FunDecl} {σ : BC.Subst} {saved E : Env}
    {Ω_s : BC.Env} {s : BC.Statement} {Out : Set BC.Outcome} {n : Nat}
    (hD : D.WellFormed) (hcall : CallInductionStep D Δ Γ₀)
    (ht : SourceTransport D Δ Γ₀ Γ f_d σ saved)
    (hty : TyVarCtx.WellFormed D Δ Γ₀)
    (hf₀ : Γ₀.frozen ⊆ Γ.live) (hcs₀ : Γ₀.constraints ⊆ Γ.constraints)
    (hsig : ∀ α ∈ f_d.lifetimes, α ∈ Ξ.frozen)
    (hw : ∀ p ∈ Ω_s.bindings, p.2.WellFormed D f_d.tyVarCtx)
    (hinv : Env.SimInvariant D Δ (liftContext Γ Ξ σ.applyLft) [] E)
    (ha : E.BorrowDepAcyclic) (hb : E.toBC = substEnv σ Ω_s)
    (hv : ∀ q ∈ E.bindings, ∀ {P name w}, Read q.2 P (.var name w) → w.Frozen Γ₀)
    (hsaved : FrameTransport saved E.outFrames)
    (hbc : BC.EvalStmt D f_d.tyVarCtx Ξ Ω_s s Out) :
    ∃ out, EvalStmt D Δ (liftContext Γ Ξ σ.applyLft) E n (s.subst σ) out ∧
      SourceResult D Δ Γ₀ Γ f_d σ E Out out :=
  (source_at_with_calls hD hcall.frozen n).1 ht hty hf₀ hcs₀ hsig hw hinv ha hb hv hsaved hbc

theorem source_block_with_calls
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ Γ Ξ : BC.LftCtx}
    {f_d : BC.FunDecl} {σ : BC.Subst} {saved E : Env}
    {Ω_s : BC.Env} {b : BC.Block} {Out : Set BC.Outcome} {n : Nat}
    (hD : D.WellFormed) (hcall : CallInductionStep D Δ Γ₀)
    (ht : SourceTransport D Δ Γ₀ Γ f_d σ saved)
    (hty : TyVarCtx.WellFormed D Δ Γ₀)
    (hf₀ : Γ₀.frozen ⊆ Γ.live) (hcs₀ : Γ₀.constraints ⊆ Γ.constraints)
    (hsig : ∀ α ∈ f_d.lifetimes, α ∈ Ξ.frozen)
    (hw : ∀ p ∈ Ω_s.bindings, p.2.WellFormed D f_d.tyVarCtx)
    (hinv : Env.SimInvariant D Δ (liftContext Γ Ξ σ.applyLft) [] E)
    (ha : E.BorrowDepAcyclic) (hb : E.toBC = substEnv σ Ω_s)
    (hv : ∀ q ∈ E.bindings, ∀ {P name w}, Read q.2 P (.var name w) → w.Frozen Γ₀)
    (hsaved : FrameTransport saved E.outFrames)
    (hbc : BC.EvalBlock D f_d.tyVarCtx Ξ Ω_s b Out) :
    ∃ out, EvalBlock D Δ (liftContext Γ Ξ σ.applyLft) E n (BC.Block.subst σ b) out ∧
      SourceResult D Δ Γ₀ Γ f_d σ E Out out :=
  (source_at_with_calls hD hcall.frozen n).2 ht hty hf₀ hcs₀ hsig hw hinv ha hb hv hsaved hbc

theorem source_block_with_frozen_calls {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx}
    (hD : D.WellFormed) (hcall : CallFrozenInductionStep D Δ Γ₀) (n : Nat) :
    SourceBlockAt D Δ Γ₀ n :=
  (source_at_with_calls hD hcall n).2

end BorrowCheck.LLBCA.Call
