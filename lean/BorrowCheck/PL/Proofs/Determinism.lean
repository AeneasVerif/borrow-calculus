module

public import BorrowCheck.PL.Renaming
public import BorrowCheck.PL.Proofs.Comparison

@[expose] public section

namespace BorrowCheck.PL

/-- Statement determinism modulo block renaming, in the form consumed by the
mutual induction on `EvalStmt` and `EvalBlock`. -/
def StmtDeterministic (D : BC.DeclCtx) (S : State) (n : Nat)
    (s : BC.Statement) (o : Outcome) : Prop :=
  S.Closed → ∀ o', EvalStmt D S n s o' →
    ∃ σ : BlockRenaming, (∀ id_block ∈ S.heap.dom, σ id_block = id_block) ∧
      o' = o.rename σ

/-- Block counterpart of `StmtDeterministic`. -/
def BlockDeterministic (D : BC.DeclCtx) (S : State) (n : Nat) (b : BC.Block)
    (o : Outcome) : Prop :=
  S.Closed → ∀ o', EvalBlock D S n b o' →
    ∃ σ : BlockRenaming, (∀ id_block ∈ S.heap.dom, σ id_block = id_block) ∧
      o' = o.rename σ

theorem EvalStmt.deterministic_aux {D : BC.DeclCtx} {S : State} {n : Nat}
    {s : BC.Statement} {o : Outcome} (h : EvalStmt D S n s o) :
    StmtDeterministic D S n s o := by
  induction h using EvalStmt.rec
    (motive_2 := fun S n b o (_ : EvalBlock D S n b o) =>
      BlockDeterministic D S n b o) with
  | abort hs ho =>
      intro _ o' h'
      cases h' with
      | abort hs₂ ho₂ =>
          refine ⟨1, BlockRenaming.one_fixes _, ?_⟩
          rw [Outcome.rename_one, ho, ho₂]
      | «return» hs₂ | «break» hs₂ | «continue» hs₂ | assign hs₂
      | free hs₂ | nop hs₂ | switchBranch hs₂ | switchFallback hs₂
      | «match» hs₂ | loopOutOfFuel hs₂ | loopExit hs₂
      | loopContinue hs₂ | callOutOfFuel hs₂ | callBodyReturn hs₂
      | callBodyStop hs₂ =>
          rw [hs] at hs₂
          exact absurd hs₂ (by simp)
  | «return» hs ho =>
      intro _ o' h'
      cases h' with
      | «return» hs₂ ho₂ =>
          refine ⟨1, BlockRenaming.one_fixes _, ?_⟩
          rw [Outcome.rename_one, ho, ho₂]
      | abort hs₂ | «break» hs₂ | «continue» hs₂ | assign hs₂
      | free hs₂ | nop hs₂ | switchBranch hs₂ | switchFallback hs₂
      | «match» hs₂ | loopOutOfFuel hs₂ | loopExit hs₂
      | loopContinue hs₂ | callOutOfFuel hs₂ | callBodyReturn hs₂
      | callBodyStop hs₂ =>
          rw [hs] at hs₂
          exact absurd hs₂ (by simp)
  | «break» hs ho =>
      intro _ o' h'
      cases h' with
      | «break» hs₂ ho₂ =>
          rw [hs] at hs₂
          injection hs₂ with hm
          subst hm
          refine ⟨1, BlockRenaming.one_fixes _, ?_⟩
          rw [Outcome.rename_one, ho, ho₂]
      | abort hs₂ | «return» hs₂ | «continue» hs₂ | assign hs₂
      | free hs₂ | nop hs₂ | switchBranch hs₂ | switchFallback hs₂
      | «match» hs₂ | loopOutOfFuel hs₂ | loopExit hs₂
      | loopContinue hs₂ | callOutOfFuel hs₂ | callBodyReturn hs₂
      | callBodyStop hs₂ =>
          rw [hs] at hs₂
          exact absurd hs₂ (by simp)
  | «continue» hs ho =>
      intro _ o' h'
      cases h' with
      | «continue» hs₂ ho₂ =>
          rw [hs] at hs₂
          injection hs₂ with hm
          subst hm
          refine ⟨1, BlockRenaming.one_fixes _, ?_⟩
          rw [Outcome.rename_one, ho, ho₂]
      | abort hs₂ | «return» hs₂ | «break» hs₂ | assign hs₂ | free hs₂
      | nop hs₂ | switchBranch hs₂ | switchFallback hs₂ | «match» hs₂
      | loopOutOfFuel hs₂ | loopExit hs₂ | loopContinue hs₂
      | callOutOfFuel hs₂ | callBodyReturn hs₂ | callBodyStop hs₂ =>
          rw [hs] at hs₂
          exact absurd hs₂ (by simp)
  | assign hs hrv hplace hcompat hwrite ho =>
      intro hclosed o' h'
      cases h' with
      | assign hs₂ hrv₂ hplace₂ hcompat₂ hwrite₂ ho₂ =>
          rw [hs] at hs₂
          injection hs₂ with hp hrvEq
          subst hp
          subst hrvEq
          obtain ⟨σ₁, hfix, hvEq, hSEq⟩ := EvalRv.comparable hclosed hrv hrv₂
          refine ⟨σ₁, hfix, ?_⟩
          have hpl := Place.rename σ₁ hplace
          rw [← hSEq] at hpl
          obtain ⟨hvd, hπ⟩ := Place.deterministic hpl hplace₂
          have hw := StateWrite.rename σ₁ hwrite
          rw [← hSEq, hπ, ← hvEq] at hw
          have hS₂ := StateWrite.deterministic hw hwrite₂
          rw [ho, ho₂, Outcome.rename_state, hS₂]
      | abort hs₂ | «return» hs₂ | «break» hs₂ | «continue» hs₂
      | free hs₂ | nop hs₂ | switchBranch hs₂ | switchFallback hs₂
      | «match» hs₂ | loopOutOfFuel hs₂ | loopExit hs₂
      | loopContinue hs₂ | callOutOfFuel hs₂ | callBodyReturn hs₂
      | callBodyStop hs₂ =>
          rw [hs] at hs₂
          exact absurd hs₂ (by simp)
  | free hs hplace hlookup hnotin hS' ho =>
      intro hclosed o' h'
      cases h' with
      | free hs₂ hplace₂ hlookup₂ hnotin₂ hS'₂ ho₂ =>
          rw [hs] at hs₂
          injection hs₂ with hp
          subst hp
          obtain ⟨hvEq, _⟩ := Place.deterministic hplace hplace₂
          injection hvEq with hpath hτ
          injection hpath with hid
          subst hid
          refine ⟨1, BlockRenaming.one_fixes _, ?_⟩
          rw [Outcome.rename_one, ho, ho₂, hS', hS'₂]
      | abort hs₂ | «return» hs₂ | «break» hs₂ | «continue» hs₂
      | assign hs₂ | nop hs₂ | switchBranch hs₂ | switchFallback hs₂
      | «match» hs₂ | loopOutOfFuel hs₂ | loopExit hs₂
      | loopContinue hs₂ | callOutOfFuel hs₂ | callBodyReturn hs₂
      | callBodyStop hs₂ =>
          rw [hs] at hs₂
          exact absurd hs₂ (by simp)
  | nop hs ho =>
      intro _ o' h'
      cases h' with
      | nop hs₂ ho₂ =>
          refine ⟨1, BlockRenaming.one_fixes _, ?_⟩
          rw [Outcome.rename_one, ho, ho₂]
      | abort hs₂ | «return» hs₂ | «break» hs₂ | «continue» hs₂
      | assign hs₂ | free hs₂ | switchBranch hs₂ | switchFallback hs₂
      | «match» hs₂ | loopOutOfFuel hs₂ | loopExit hs₂
      | loopContinue hs₂ | callOutOfFuel hs₂ | callBodyReturn hs₂
      | callBodyStop hs₂ =>
          rw [hs] at hs₂
          exact absurd hs₂ (by simp)
  | @switchBranch S n s o op lv b_i i branches fallback hs hop hbr hblock
      ih =>
      intro hclosed o' h'
      cases h' with
      | @switchBranch _ _ _ _ op₂ lv₂ b_j j branches₂ fallback₂ hs₂ hop₂
          hbr₂ hblock₂ =>
          rw [hs] at hs₂
          injection hs₂ with hopEq hbrEq hfbEq
          subst hopEq
          subst hbrEq
          subst hfbEq
          have hlit := EvalOp.deterministic hop _ hop₂
          injection hlit with hlv
          subst hlv
          have hbranch : b_j = b_i := by
            /- TODO(PL determinism, duplicate branch selection): this is the
               only admitted step of the development. `hbr` and `hbr₂` select
               the branches `branches[i]` and `branches[j]`, which carry the
               *same* label `lv`; `Eval-Switch-Branch` as currently stated
               admits any matching index, so nothing forces `i = j` and the two
               blocks may differ. Under the intended first-matching-branch
               rule, minimality of both `i` and `j` among the matching indices
               gives `i = j`, hence `b_j = b_i` by injectivity of
               `branches[·]? = some (lv, ·)`. The owner has expressly deferred
               that rule change. -/
            sorry
          rw [hbranch] at hblock₂
          exact ih hclosed o' hblock₂
      | switchFallback hs₂ hop₂ hnotin₂ hblock₂ =>
          rw [hs] at hs₂
          injection hs₂ with hopEq hbrEq hfbEq
          subst hopEq
          subst hbrEq
          have hlit := EvalOp.deterministic hop _ hop₂
          injection hlit with hlv
          subst hlv
          exact absurd rfl (hnotin₂ _ (List.mem_of_getElem? hbr))
      | abort hs₂ | «return» hs₂ | «break» hs₂ | «continue» hs₂
      | assign hs₂ | free hs₂ | nop hs₂ | «match» hs₂
      | loopOutOfFuel hs₂ | loopExit hs₂ | loopContinue hs₂
      | callOutOfFuel hs₂ | callBodyReturn hs₂ | callBodyStop hs₂ =>
          rw [hs] at hs₂
          exact absurd hs₂ (by simp)
  | switchFallback hs hop hnotin hblock ih =>
      intro hclosed o' h'
      cases h' with
      | switchBranch hs₂ hop₂ hbr₂ hblock₂ =>
          rw [hs] at hs₂
          injection hs₂ with hopEq hbrEq hfbEq
          subst hopEq
          subst hbrEq
          have hlit := EvalOp.deterministic hop _ hop₂
          injection hlit with hlv
          subst hlv
          exact absurd rfl (hnotin _ (List.mem_of_getElem? hbr₂))
      | switchFallback hs₂ hop₂ hnotin₂ hblock₂ =>
          rw [hs] at hs₂
          injection hs₂ with hopEq hbrEq hfbEq
          subst hopEq
          subst hbrEq
          injection hfbEq with hother
          subst hother
          exact ih hclosed o' hblock₂
      | abort hs₂ | «return» hs₂ | «break» hs₂ | «continue» hs₂
      | assign hs₂ | free hs₂ | nop hs₂ | «match» hs₂
      | loopOutOfFuel hs₂ | loopExit hs₂ | loopContinue hs₂
      | callOutOfFuel hs₂ | callBodyReturn hs₂ | callBodyStop hs₂ =>
          rw [hs] at hs₂
          exact absurd hs₂ (by simp)
  | @«match» S n c l s o p T τs vs π b_l branches hs hplace hbr hblock
      ih =>
      intro hclosed o' h'
      cases h' with
      | @«match» _ _ c₂ k _ _ p₂ T₂ τs₂ vs₂ π₂ b_k branches₂ hs₂ hplace₂
          hbr₂ hblock₂ =>
          rw [hs] at hs₂
          injection hs₂ with hp hbrEq
          subst hp
          subst hbrEq
          obtain ⟨hvEq, _⟩ := Place.deterministic hplace hplace₂
          injection hvEq with hT hc hτs hvs
          subst hc
          have hbranch : b_k = b_l := by
            /- TODO(PL determinism, duplicate branch selection): this is the
               only admitted step of the development. `hbr` and `hbr₂` select
               the branches `branches[l]` and `branches[k]`, which carry the
               *same* constructor index `c`; `Eval-Match` as currently stated
               admits any matching index, so nothing forces `l = k` and the two
               blocks may differ. Under the intended first-matching-branch
               rule, minimality of both `l` and `k` among the matching indices
               gives `l = k`, hence `b_k = b_l` by injectivity of
               `branches[·]? = some (c, ·)`. The owner has expressly deferred
               that rule change. -/
            sorry
          rw [hbranch] at hblock₂
          exact ih hclosed o' hblock₂
      | abort hs₂ | «return» hs₂ | «break» hs₂ | «continue» hs₂
      | assign hs₂ | free hs₂ | nop hs₂ | switchBranch hs₂
      | switchFallback hs₂ | loopOutOfFuel hs₂ | loopExit hs₂
      | loopContinue hs₂ | callOutOfFuel hs₂ | callBodyReturn hs₂
      | callBodyStop hs₂ =>
          rw [hs] at hs₂
          exact absurd hs₂ (by simp)
  | loopOutOfFuel hs hn ho =>
      intro _ o' h'
      cases h' with
      | loopOutOfFuel hs₂ hn₂ ho₂ =>
          refine ⟨1, BlockRenaming.one_fixes _, ?_⟩
          rw [Outcome.rename_one, ho, ho₂]
      | loopExit hs₂ hn₂ hblock₂ hlift₂ =>
          rw [hn] at hn₂
          exact absurd hn₂ (by omega)
      | loopContinue hs₂ hn₂ hblock₂ hstmt₂ =>
          rw [hn] at hn₂
          exact absurd hn₂ (by omega)
      | abort hs₂ | «return» hs₂ | «break» hs₂ | «continue» hs₂
      | assign hs₂ | free hs₂ | nop hs₂ | switchBranch hs₂
      | switchFallback hs₂ | «match» hs₂ | callOutOfFuel hs₂
      | callBodyReturn hs₂ | callBodyStop hs₂ =>
          rw [hs] at hs₂
          exact absurd hs₂ (by simp)
  | loopExit hs hn hblock hlift ih =>
      intro hclosed o' h'
      cases h' with
      | loopOutOfFuel hs₂ hn₂ ho₂ =>
          rw [hn] at hn₂
          exact absurd hn₂ (by omega)
      | loopExit hs₂ hn₂ hblock₂ hlift₂ =>
          rw [hs] at hs₂
          injection hs₂ with hbEq
          subst hbEq
          rw [hn] at hn₂
          have hnEq : _ := Nat.succ_injective hn₂
          subst hnEq
          obtain ⟨σ, hfix, hEq⟩ := ih hclosed _ hblock₂
          refine ⟨σ, hfix, ?_⟩
          rw [hEq, Outcome.lift_rename, hlift, Option.map_some] at hlift₂
          exact (Option.some.inj hlift₂).symm
      | loopContinue hs₂ hn₂ hblock₂ hstmt₂ =>
          rw [hs] at hs₂
          injection hs₂ with hbEq
          subst hbEq
          rw [hn] at hn₂
          have hnEq : _ := Nat.succ_injective hn₂
          subst hnEq
          obtain ⟨σ, hfix, hEq⟩ := ih hclosed _ hblock₂
          obtain ⟨S₀, hS₀⟩ := Outcome.eq_state_of_rename hEq.symm
          rw [hS₀] at hlift
          exact absurd hlift (by simp [Outcome.lift])
      | abort hs₂ | «return» hs₂ | «break» hs₂ | «continue» hs₂
      | assign hs₂ | free hs₂ | nop hs₂ | switchBranch hs₂
      | switchFallback hs₂ | «match» hs₂ | callOutOfFuel hs₂
      | callBodyReturn hs₂ | callBodyStop hs₂ =>
          rw [hs] at hs₂
          exact absurd hs₂ (by simp)
  | loopContinue hs hn hblock hstmt ih₁ ih₂ =>
      intro hclosed o' h'
      cases h' with
      | loopOutOfFuel hs₂ hn₂ ho₂ =>
          rw [hn] at hn₂
          exact absurd hn₂ (by omega)
      | loopExit hs₂ hn₂ hblock₂ hlift₂ =>
          rw [hs] at hs₂
          injection hs₂ with hbEq
          subst hbEq
          rw [hn] at hn₂
          have hnEq : _ := Nat.succ_injective hn₂
          subst hnEq
          obtain ⟨σ, hfix, hEq⟩ := ih₁ hclosed _ hblock₂
          rw [Outcome.rename_state] at hEq
          rw [hEq] at hlift₂
          exact absurd hlift₂ (by simp [Outcome.lift])
      | loopContinue hs₂ hn₂ hblock₂ hstmt₂ =>
          rw [hs] at hs₂
          injection hs₂ with hbEq
          subst hbEq
          rw [hn] at hn₂
          have hnEq : _ := Nat.succ_injective hn₂
          subst hnEq
          obtain ⟨σ₁, hfix₁, hEq₁⟩ := ih₁ hclosed _ hblock₂
          rw [Outcome.rename_state] at hEq₁
          injection hEq₁ with _ hSEq
          obtain ⟨hclosed', hdom'⟩ := (EvalBlock.closed hblock) hclosed _ _ rfl
          have hstmt₂' := EvalStmt.rename σ₁⁻¹ hstmt₂
          rw [hSEq, State.rename_symm] at hstmt₂'
          obtain ⟨σ₂, hfix₂, hEq₂⟩ := ih₂ hclosed' _ hstmt₂'
          refine ⟨σ₁ * σ₂,
            BlockRenaming.mul_fixes hfix₁ (fun j hj => hfix₂ j (hdom' hj)), ?_⟩
          rw [← Outcome.rename_rename]
          exact Outcome.eq_rename_of_rename_inv hEq₂
      | abort hs₂ | «return» hs₂ | «break» hs₂ | «continue» hs₂
      | assign hs₂ | free hs₂ | nop hs₂ | switchBranch hs₂
      | switchFallback hs₂ | «match» hs₂ | callOutOfFuel hs₂
      | callBodyReturn hs₂ | callBodyStop hs₂ =>
          rw [hs] at hs₂
          exact absurd hs₂ (by simp)
  | callOutOfFuel hs hn ho =>
      intro _ o' h'
      cases h' with
      | callOutOfFuel hs₂ hn₂ ho₂ =>
          refine ⟨1, BlockRenaming.one_fixes _, ?_⟩
          rw [Outcome.rename_one, ho, ho₂]
      | callBodyReturn hs₂ hn₂ =>
          rw [hn] at hn₂
          exact absurd hn₂ (by omega)
      | callBodyStop hs₂ hn₂ =>
          rw [hn] at hn₂
          exact absurd hn₂ (by omega)
      | abort hs₂ | «return» hs₂ | «break» hs₂ | «continue» hs₂
      | assign hs₂ | free hs₂ | nop hs₂ | switchBranch hs₂
      | switchFallback hs₂ | «match» hs₂ | loopOutOfFuel hs₂
      | loopExit hs₂ | loopContinue hs₂ =>
          rw [hs] at hs₂
          exact absurd hs₂ (by simp)
  | callBodyReturn hs hn hinit hbody hout hpop hplace hcompat hwrite ho ih =>
      intro hclosed o' h'
      cases h' with
      | callOutOfFuel hs₂ hn₂ ho₂ =>
          rw [hn] at hn₂
          exact absurd hn₂ (by omega)
      | callBodyReturn hs₂ hn₂ hinit₂ hbody₂ hout₂ hpop₂ hplace₂ hcompat₂
          hwrite₂ ho₂ =>
          rw [hs] at hs₂
          injection hs₂ with hp hf hαs hτs hops
          subst hp
          subst hf
          subst hαs
          subst hτs
          subst hops
          rw [hn] at hn₂
          have hnEq : _ := Nat.succ_injective hn₂
          subst hnEq
          obtain ⟨hbEq, σ₁, hfix₁, hSeEq⟩ :=
            CallInit.comparable hclosed hinit hinit₂
          subst hbEq
          obtain ⟨hclosedE, hdomE⟩ := CallInit.closed hclosed hinit
          have hbody₂' := EvalBlock.rename σ₁⁻¹ hbody₂
          rw [hSeEq, State.rename_symm] at hbody₂'
          rw [Outcome.rename_state] at hbody₂'
          obtain ⟨σ₂, hfix₂, hEq₂⟩ := ih hclosedE _ hbody₂'
          rw [Outcome.rename_state] at hEq₂
          injection hEq₂ with _ hS₁Eq
          have hS₁' : _ = _ := State.eq_rename_of_rename_inv hS₁Eq
          rw [State.rename_rename] at hS₁'
          refine ⟨σ₁ * σ₂,
            BlockRenaming.mul_fixes hfix₁ (fun j hj => hfix₂ j (hdomE hj)), ?_⟩
          have hou := EvalOp.rename (σ₁ * σ₂) hout
          rw [← hS₁'] at hou
          have hvout := EvalOp.deterministic hou _ hout₂
          have hpo := PopFrame.rename (σ₁ * σ₂) hpop
          rw [← hS₁'] at hpo
          have hS₂Eq := PopFrame.deterministic hpo _ hpop₂
          have hpl := Place.rename (σ₁ * σ₂) hplace
          rw [hS₂Eq] at hpl
          obtain ⟨hvd, hπ⟩ := Place.deterministic hpl hplace₂
          have hw := StateWrite.rename (σ₁ * σ₂) hwrite
          rw [hS₂Eq, hπ, hvout] at hw
          have hS₃Eq := StateWrite.deterministic hw hwrite₂
          rw [ho, ho₂, Outcome.rename_state, hS₃Eq]
      | callBodyStop hs₂ hn₂ hinit₂ hbody₂ hstop₂ =>
          rw [hs] at hs₂
          injection hs₂ with hp hf hαs hτs hops
          subst hp
          subst hf
          subst hαs
          subst hτs
          subst hops
          rw [hn] at hn₂
          have hnEq : _ := Nat.succ_injective hn₂
          subst hnEq
          obtain ⟨hbEq, σ₁, hfix₁, hSeEq⟩ :=
            CallInit.comparable hclosed hinit hinit₂
          subst hbEq
          obtain ⟨hclosedE, hdomE⟩ := CallInit.closed hclosed hinit
          have hbody₂' := EvalBlock.rename σ₁⁻¹ hbody₂
          rw [hSeEq, State.rename_symm] at hbody₂'
          obtain ⟨σ₂, hfix₂, hEq₂⟩ := ih hclosedE _ hbody₂'
          rcases hstop₂ with hstop₂ | hstop₂
          · rw [hstop₂] at hEq₂
            exact absurd hEq₂ (by simp)
          · rw [hstop₂] at hEq₂
            exact absurd hEq₂ (by simp)
      | abort hs₂ | «return» hs₂ | «break» hs₂ | «continue» hs₂
      | assign hs₂ | free hs₂ | nop hs₂ | switchBranch hs₂
      | switchFallback hs₂ | «match» hs₂ | loopOutOfFuel hs₂
      | loopExit hs₂ | loopContinue hs₂ =>
          rw [hs] at hs₂
          exact absurd hs₂ (by simp)
  | callBodyStop hs hn hinit hbody hstop ih =>
      intro hclosed o' h'
      cases h' with
      | callOutOfFuel hs₂ hn₂ ho₂ =>
          rw [hn] at hn₂
          exact absurd hn₂ (by omega)
      | callBodyReturn hs₂ hn₂ hinit₂ hbody₂ hout₂ hpop₂ hplace₂ hcompat₂
          hwrite₂ ho₂ =>
          rw [hs] at hs₂
          injection hs₂ with hp hf hαs hτs hops
          subst hp
          subst hf
          subst hαs
          subst hτs
          subst hops
          rw [hn] at hn₂
          have hnEq : _ := Nat.succ_injective hn₂
          subst hnEq
          obtain ⟨hbEq, σ₁, hfix₁, hSeEq⟩ :=
            CallInit.comparable hclosed hinit hinit₂
          subst hbEq
          obtain ⟨hclosedE, hdomE⟩ := CallInit.closed hclosed hinit
          have hbody₂' := EvalBlock.rename σ₁⁻¹ hbody₂
          rw [hSeEq, State.rename_symm] at hbody₂'
          rw [Outcome.rename_state] at hbody₂'
          obtain ⟨σ₂, hfix₂, hEq₂⟩ := ih hclosedE _ hbody₂'
          rcases hstop with hstop | hstop
          · rw [hstop] at hEq₂
            exact absurd hEq₂ (by simp)
          · rw [hstop] at hEq₂
            exact absurd hEq₂ (by simp)
      | callBodyStop hs₂ hn₂ hinit₂ hbody₂ hstop₂ =>
          rw [hs] at hs₂
          injection hs₂ with hp hf hαs hτs hops
          subst hp
          subst hf
          subst hαs
          subst hτs
          subst hops
          rw [hn] at hn₂
          have hnEq : _ := Nat.succ_injective hn₂
          subst hnEq
          obtain ⟨hbEq, σ₁, hfix₁, hSeEq⟩ :=
            CallInit.comparable hclosed hinit hinit₂
          subst hbEq
          obtain ⟨hclosedE, hdomE⟩ := CallInit.closed hclosed hinit
          have hbody₂' := EvalBlock.rename σ₁⁻¹ hbody₂
          rw [hSeEq, State.rename_symm] at hbody₂'
          obtain ⟨σ₂, hfix₂, hEq₂⟩ := ih hclosedE _ hbody₂'
          refine ⟨σ₁ * σ₂,
            BlockRenaming.mul_fixes hfix₁ (fun j hj => hfix₂ j (hdomE hj)), ?_⟩
          rw [← Outcome.rename_rename]
          exact Outcome.eq_rename_of_rename_inv hEq₂
      | abort hs₂ | «return» hs₂ | «break» hs₂ | «continue» hs₂
      | assign hs₂ | free hs₂ | nop hs₂ | switchBranch hs₂
      | switchFallback hs₂ | «match» hs₂ | loopOutOfFuel hs₂
      | loopExit hs₂ | loopContinue hs₂ =>
          rw [hs] at hs₂
          exact absurd hs₂ (by simp)
  | empty hb ho =>
      intro _ o' h'
      cases h' with
      | empty hb₂ ho₂ =>
          refine ⟨1, BlockRenaming.one_fixes _, ?_⟩
          rw [Outcome.rename_one, ho, ho₂]
      | seqContinue hb₂ | seqExit hb₂ =>
          rw [hb] at hb₂
          exact absurd hb₂ (by simp)
  | seqContinue hb hstmt hblock ih₁ ih₂ =>
      intro hclosed o' h'
      cases h' with
      | empty hb₂ ho₂ =>
          rw [hb] at hb₂
          exact absurd hb₂ (by simp)
      | seqContinue hb₂ hstmt₂ hblock₂ =>
          rw [hb] at hb₂
          injection hb₂ with hsEq hbEq
          subst hsEq
          subst hbEq
          obtain ⟨σ₁, hfix₁, hEq₁⟩ := ih₁ hclosed _ hstmt₂
          rw [Outcome.rename_state] at hEq₁
          injection hEq₁ with _ hSEq
          obtain ⟨hclosed₁, hdom₁⟩ := (EvalStmt.closed hstmt) hclosed _ _ rfl
          have hblock₂' := EvalBlock.rename σ₁⁻¹ hblock₂
          rw [hSEq, State.rename_symm] at hblock₂'
          obtain ⟨σ₂, hfix₂, hEq₂⟩ := ih₂ hclosed₁ _ hblock₂'
          refine ⟨σ₁ * σ₂,
            BlockRenaming.mul_fixes hfix₁ (fun j hj => hfix₂ j (hdom₁ hj)), ?_⟩
          rw [← Outcome.rename_rename]
          exact Outcome.eq_rename_of_rename_inv hEq₂
      | seqExit hb₂ hstmt₂ hnotunit₂ =>
          rw [hb] at hb₂
          injection hb₂ with hsEq hbEq
          subst hsEq
          subst hbEq
          obtain ⟨σ₁, hfix₁, hEq₁⟩ := ih₁ hclosed _ hstmt₂
          rw [Outcome.rename_state] at hEq₁
          exact absurd ⟨_, hEq₁⟩ hnotunit₂
  | seqExit hb hstmt hnotunit ih =>
      intro hclosed o' h'
      cases h' with
      | empty hb₂ ho₂ =>
          rw [hb] at hb₂
          exact absurd hb₂ (by simp)
      | seqContinue hb₂ hstmt₂ hblock₂ =>
          rw [hb] at hb₂
          injection hb₂ with hsEq hbEq
          subst hsEq
          subst hbEq
          obtain ⟨σ₁, hfix₁, hEq₁⟩ := ih hclosed _ hstmt₂
          obtain ⟨S₀, hS₀⟩ := Outcome.eq_state_of_rename hEq₁.symm
          exact absurd ⟨S₀, hS₀⟩ hnotunit
      | seqExit hb₂ hstmt₂ hnotunit₂ =>
          rw [hb] at hb₂
          injection hb₂ with hsEq hbEq
          subst hsEq
          subst hbEq
          exact ih hclosed _ hstmt₂

theorem EvalBlock.deterministic_aux {D : BC.DeclCtx} {S : State} {n : Nat}
    {b : BC.Block} {o : Outcome} (h : EvalBlock D S n b o) :
    BlockDeterministic D S n b o := by
  induction h using EvalBlock.rec
    (motive_1 := fun S n s o (_ : EvalStmt D S n s o) =>
      StmtDeterministic D S n s o) with
  | abort hs ho =>
      intro _ o' h'
      cases h' with
      | abort hs₂ ho₂ =>
          refine ⟨1, BlockRenaming.one_fixes _, ?_⟩
          rw [Outcome.rename_one, ho, ho₂]
      | «return» hs₂ | «break» hs₂ | «continue» hs₂ | assign hs₂
      | free hs₂ | nop hs₂ | switchBranch hs₂ | switchFallback hs₂
      | «match» hs₂ | loopOutOfFuel hs₂ | loopExit hs₂
      | loopContinue hs₂ | callOutOfFuel hs₂ | callBodyReturn hs₂
      | callBodyStop hs₂ =>
          rw [hs] at hs₂
          exact absurd hs₂ (by simp)
  | «return» hs ho =>
      intro _ o' h'
      cases h' with
      | «return» hs₂ ho₂ =>
          refine ⟨1, BlockRenaming.one_fixes _, ?_⟩
          rw [Outcome.rename_one, ho, ho₂]
      | abort hs₂ | «break» hs₂ | «continue» hs₂ | assign hs₂
      | free hs₂ | nop hs₂ | switchBranch hs₂ | switchFallback hs₂
      | «match» hs₂ | loopOutOfFuel hs₂ | loopExit hs₂
      | loopContinue hs₂ | callOutOfFuel hs₂ | callBodyReturn hs₂
      | callBodyStop hs₂ =>
          rw [hs] at hs₂
          exact absurd hs₂ (by simp)
  | «break» hs ho =>
      intro _ o' h'
      cases h' with
      | «break» hs₂ ho₂ =>
          rw [hs] at hs₂
          injection hs₂ with hm
          subst hm
          refine ⟨1, BlockRenaming.one_fixes _, ?_⟩
          rw [Outcome.rename_one, ho, ho₂]
      | abort hs₂ | «return» hs₂ | «continue» hs₂ | assign hs₂
      | free hs₂ | nop hs₂ | switchBranch hs₂ | switchFallback hs₂
      | «match» hs₂ | loopOutOfFuel hs₂ | loopExit hs₂
      | loopContinue hs₂ | callOutOfFuel hs₂ | callBodyReturn hs₂
      | callBodyStop hs₂ =>
          rw [hs] at hs₂
          exact absurd hs₂ (by simp)
  | «continue» hs ho =>
      intro _ o' h'
      cases h' with
      | «continue» hs₂ ho₂ =>
          rw [hs] at hs₂
          injection hs₂ with hm
          subst hm
          refine ⟨1, BlockRenaming.one_fixes _, ?_⟩
          rw [Outcome.rename_one, ho, ho₂]
      | abort hs₂ | «return» hs₂ | «break» hs₂ | assign hs₂ | free hs₂
      | nop hs₂ | switchBranch hs₂ | switchFallback hs₂ | «match» hs₂
      | loopOutOfFuel hs₂ | loopExit hs₂ | loopContinue hs₂
      | callOutOfFuel hs₂ | callBodyReturn hs₂ | callBodyStop hs₂ =>
          rw [hs] at hs₂
          exact absurd hs₂ (by simp)
  | assign hs hrv hplace hcompat hwrite ho =>
      intro hclosed o' h'
      cases h' with
      | assign hs₂ hrv₂ hplace₂ hcompat₂ hwrite₂ ho₂ =>
          rw [hs] at hs₂
          injection hs₂ with hp hrvEq
          subst hp
          subst hrvEq
          obtain ⟨σ₁, hfix, hvEq, hSEq⟩ := EvalRv.comparable hclosed hrv hrv₂
          refine ⟨σ₁, hfix, ?_⟩
          have hpl := Place.rename σ₁ hplace
          rw [← hSEq] at hpl
          obtain ⟨hvd, hπ⟩ := Place.deterministic hpl hplace₂
          have hw := StateWrite.rename σ₁ hwrite
          rw [← hSEq, hπ, ← hvEq] at hw
          have hS₂ := StateWrite.deterministic hw hwrite₂
          rw [ho, ho₂, Outcome.rename_state, hS₂]
      | abort hs₂ | «return» hs₂ | «break» hs₂ | «continue» hs₂
      | free hs₂ | nop hs₂ | switchBranch hs₂ | switchFallback hs₂
      | «match» hs₂ | loopOutOfFuel hs₂ | loopExit hs₂
      | loopContinue hs₂ | callOutOfFuel hs₂ | callBodyReturn hs₂
      | callBodyStop hs₂ =>
          rw [hs] at hs₂
          exact absurd hs₂ (by simp)
  | free hs hplace hlookup hnotin hS' ho =>
      intro hclosed o' h'
      cases h' with
      | free hs₂ hplace₂ hlookup₂ hnotin₂ hS'₂ ho₂ =>
          rw [hs] at hs₂
          injection hs₂ with hp
          subst hp
          obtain ⟨hvEq, _⟩ := Place.deterministic hplace hplace₂
          injection hvEq with hpath hτ
          injection hpath with hid
          subst hid
          refine ⟨1, BlockRenaming.one_fixes _, ?_⟩
          rw [Outcome.rename_one, ho, ho₂, hS', hS'₂]
      | abort hs₂ | «return» hs₂ | «break» hs₂ | «continue» hs₂
      | assign hs₂ | nop hs₂ | switchBranch hs₂ | switchFallback hs₂
      | «match» hs₂ | loopOutOfFuel hs₂ | loopExit hs₂
      | loopContinue hs₂ | callOutOfFuel hs₂ | callBodyReturn hs₂
      | callBodyStop hs₂ =>
          rw [hs] at hs₂
          exact absurd hs₂ (by simp)
  | nop hs ho =>
      intro _ o' h'
      cases h' with
      | nop hs₂ ho₂ =>
          refine ⟨1, BlockRenaming.one_fixes _, ?_⟩
          rw [Outcome.rename_one, ho, ho₂]
      | abort hs₂ | «return» hs₂ | «break» hs₂ | «continue» hs₂
      | assign hs₂ | free hs₂ | switchBranch hs₂ | switchFallback hs₂
      | «match» hs₂ | loopOutOfFuel hs₂ | loopExit hs₂
      | loopContinue hs₂ | callOutOfFuel hs₂ | callBodyReturn hs₂
      | callBodyStop hs₂ =>
          rw [hs] at hs₂
          exact absurd hs₂ (by simp)
  | @switchBranch S n s o op lv b_i i branches fallback hs hop hbr hblock
      ih =>
      intro hclosed o' h'
      cases h' with
      | @switchBranch _ _ _ _ op₂ lv₂ b_j j branches₂ fallback₂ hs₂ hop₂
          hbr₂ hblock₂ =>
          rw [hs] at hs₂
          injection hs₂ with hopEq hbrEq hfbEq
          subst hopEq
          subst hbrEq
          subst hfbEq
          have hlit := EvalOp.deterministic hop _ hop₂
          injection hlit with hlv
          subst hlv
          have hbranch : b_j = b_i := by
            /- TODO(PL determinism, duplicate branch selection): this is the
               only admitted step of the development. `hbr` and `hbr₂` select
               the branches `branches[i]` and `branches[j]`, which carry the
               *same* label `lv`; `Eval-Switch-Branch` as currently stated
               admits any matching index, so nothing forces `i = j` and the two
               blocks may differ. Under the intended first-matching-branch
               rule, minimality of both `i` and `j` among the matching indices
               gives `i = j`, hence `b_j = b_i` by injectivity of
               `branches[·]? = some (lv, ·)`. The owner has expressly deferred
               that rule change. -/
            sorry
          rw [hbranch] at hblock₂
          exact ih hclosed o' hblock₂
      | switchFallback hs₂ hop₂ hnotin₂ hblock₂ =>
          rw [hs] at hs₂
          injection hs₂ with hopEq hbrEq hfbEq
          subst hopEq
          subst hbrEq
          have hlit := EvalOp.deterministic hop _ hop₂
          injection hlit with hlv
          subst hlv
          exact absurd rfl (hnotin₂ _ (List.mem_of_getElem? hbr))
      | abort hs₂ | «return» hs₂ | «break» hs₂ | «continue» hs₂
      | assign hs₂ | free hs₂ | nop hs₂ | «match» hs₂
      | loopOutOfFuel hs₂ | loopExit hs₂ | loopContinue hs₂
      | callOutOfFuel hs₂ | callBodyReturn hs₂ | callBodyStop hs₂ =>
          rw [hs] at hs₂
          exact absurd hs₂ (by simp)
  | switchFallback hs hop hnotin hblock ih =>
      intro hclosed o' h'
      cases h' with
      | switchBranch hs₂ hop₂ hbr₂ hblock₂ =>
          rw [hs] at hs₂
          injection hs₂ with hopEq hbrEq hfbEq
          subst hopEq
          subst hbrEq
          have hlit := EvalOp.deterministic hop _ hop₂
          injection hlit with hlv
          subst hlv
          exact absurd rfl (hnotin _ (List.mem_of_getElem? hbr₂))
      | switchFallback hs₂ hop₂ hnotin₂ hblock₂ =>
          rw [hs] at hs₂
          injection hs₂ with hopEq hbrEq hfbEq
          subst hopEq
          subst hbrEq
          injection hfbEq with hother
          subst hother
          exact ih hclosed o' hblock₂
      | abort hs₂ | «return» hs₂ | «break» hs₂ | «continue» hs₂
      | assign hs₂ | free hs₂ | nop hs₂ | «match» hs₂
      | loopOutOfFuel hs₂ | loopExit hs₂ | loopContinue hs₂
      | callOutOfFuel hs₂ | callBodyReturn hs₂ | callBodyStop hs₂ =>
          rw [hs] at hs₂
          exact absurd hs₂ (by simp)
  | @«match» S n c l s o p T τs vs π b_l branches hs hplace hbr hblock
      ih =>
      intro hclosed o' h'
      cases h' with
      | @«match» _ _ c₂ k _ _ p₂ T₂ τs₂ vs₂ π₂ b_k branches₂ hs₂ hplace₂
          hbr₂ hblock₂ =>
          rw [hs] at hs₂
          injection hs₂ with hp hbrEq
          subst hp
          subst hbrEq
          obtain ⟨hvEq, _⟩ := Place.deterministic hplace hplace₂
          injection hvEq with hT hc hτs hvs
          subst hc
          have hbranch : b_k = b_l := by
            /- TODO(PL determinism, duplicate branch selection): this is the
               only admitted step of the development. `hbr` and `hbr₂` select
               the branches `branches[l]` and `branches[k]`, which carry the
               *same* constructor index `c`; `Eval-Match` as currently stated
               admits any matching index, so nothing forces `l = k` and the two
               blocks may differ. Under the intended first-matching-branch
               rule, minimality of both `l` and `k` among the matching indices
               gives `l = k`, hence `b_k = b_l` by injectivity of
               `branches[·]? = some (c, ·)`. The owner has expressly deferred
               that rule change. -/
            sorry
          rw [hbranch] at hblock₂
          exact ih hclosed o' hblock₂
      | abort hs₂ | «return» hs₂ | «break» hs₂ | «continue» hs₂
      | assign hs₂ | free hs₂ | nop hs₂ | switchBranch hs₂
      | switchFallback hs₂ | loopOutOfFuel hs₂ | loopExit hs₂
      | loopContinue hs₂ | callOutOfFuel hs₂ | callBodyReturn hs₂
      | callBodyStop hs₂ =>
          rw [hs] at hs₂
          exact absurd hs₂ (by simp)
  | loopOutOfFuel hs hn ho =>
      intro _ o' h'
      cases h' with
      | loopOutOfFuel hs₂ hn₂ ho₂ =>
          refine ⟨1, BlockRenaming.one_fixes _, ?_⟩
          rw [Outcome.rename_one, ho, ho₂]
      | loopExit hs₂ hn₂ hblock₂ hlift₂ =>
          rw [hn] at hn₂
          exact absurd hn₂ (by omega)
      | loopContinue hs₂ hn₂ hblock₂ hstmt₂ =>
          rw [hn] at hn₂
          exact absurd hn₂ (by omega)
      | abort hs₂ | «return» hs₂ | «break» hs₂ | «continue» hs₂
      | assign hs₂ | free hs₂ | nop hs₂ | switchBranch hs₂
      | switchFallback hs₂ | «match» hs₂ | callOutOfFuel hs₂
      | callBodyReturn hs₂ | callBodyStop hs₂ =>
          rw [hs] at hs₂
          exact absurd hs₂ (by simp)
  | loopExit hs hn hblock hlift ih =>
      intro hclosed o' h'
      cases h' with
      | loopOutOfFuel hs₂ hn₂ ho₂ =>
          rw [hn] at hn₂
          exact absurd hn₂ (by omega)
      | loopExit hs₂ hn₂ hblock₂ hlift₂ =>
          rw [hs] at hs₂
          injection hs₂ with hbEq
          subst hbEq
          rw [hn] at hn₂
          have hnEq : _ := Nat.succ_injective hn₂
          subst hnEq
          obtain ⟨σ, hfix, hEq⟩ := ih hclosed _ hblock₂
          refine ⟨σ, hfix, ?_⟩
          rw [hEq, Outcome.lift_rename, hlift, Option.map_some] at hlift₂
          exact (Option.some.inj hlift₂).symm
      | loopContinue hs₂ hn₂ hblock₂ hstmt₂ =>
          rw [hs] at hs₂
          injection hs₂ with hbEq
          subst hbEq
          rw [hn] at hn₂
          have hnEq : _ := Nat.succ_injective hn₂
          subst hnEq
          obtain ⟨σ, hfix, hEq⟩ := ih hclosed _ hblock₂
          obtain ⟨S₀, hS₀⟩ := Outcome.eq_state_of_rename hEq.symm
          rw [hS₀] at hlift
          exact absurd hlift (by simp [Outcome.lift])
      | abort hs₂ | «return» hs₂ | «break» hs₂ | «continue» hs₂
      | assign hs₂ | free hs₂ | nop hs₂ | switchBranch hs₂
      | switchFallback hs₂ | «match» hs₂ | callOutOfFuel hs₂
      | callBodyReturn hs₂ | callBodyStop hs₂ =>
          rw [hs] at hs₂
          exact absurd hs₂ (by simp)
  | loopContinue hs hn hblock hstmt ih₁ ih₂ =>
      intro hclosed o' h'
      cases h' with
      | loopOutOfFuel hs₂ hn₂ ho₂ =>
          rw [hn] at hn₂
          exact absurd hn₂ (by omega)
      | loopExit hs₂ hn₂ hblock₂ hlift₂ =>
          rw [hs] at hs₂
          injection hs₂ with hbEq
          subst hbEq
          rw [hn] at hn₂
          have hnEq : _ := Nat.succ_injective hn₂
          subst hnEq
          obtain ⟨σ, hfix, hEq⟩ := ih₁ hclosed _ hblock₂
          rw [Outcome.rename_state] at hEq
          rw [hEq] at hlift₂
          exact absurd hlift₂ (by simp [Outcome.lift])
      | loopContinue hs₂ hn₂ hblock₂ hstmt₂ =>
          rw [hs] at hs₂
          injection hs₂ with hbEq
          subst hbEq
          rw [hn] at hn₂
          have hnEq : _ := Nat.succ_injective hn₂
          subst hnEq
          obtain ⟨σ₁, hfix₁, hEq₁⟩ := ih₁ hclosed _ hblock₂
          rw [Outcome.rename_state] at hEq₁
          injection hEq₁ with _ hSEq
          obtain ⟨hclosed', hdom'⟩ := (EvalBlock.closed hblock) hclosed _ _ rfl
          have hstmt₂' := EvalStmt.rename σ₁⁻¹ hstmt₂
          rw [hSEq, State.rename_symm] at hstmt₂'
          obtain ⟨σ₂, hfix₂, hEq₂⟩ := ih₂ hclosed' _ hstmt₂'
          refine ⟨σ₁ * σ₂,
            BlockRenaming.mul_fixes hfix₁ (fun j hj => hfix₂ j (hdom' hj)), ?_⟩
          rw [← Outcome.rename_rename]
          exact Outcome.eq_rename_of_rename_inv hEq₂
      | abort hs₂ | «return» hs₂ | «break» hs₂ | «continue» hs₂
      | assign hs₂ | free hs₂ | nop hs₂ | switchBranch hs₂
      | switchFallback hs₂ | «match» hs₂ | callOutOfFuel hs₂
      | callBodyReturn hs₂ | callBodyStop hs₂ =>
          rw [hs] at hs₂
          exact absurd hs₂ (by simp)
  | callOutOfFuel hs hn ho =>
      intro _ o' h'
      cases h' with
      | callOutOfFuel hs₂ hn₂ ho₂ =>
          refine ⟨1, BlockRenaming.one_fixes _, ?_⟩
          rw [Outcome.rename_one, ho, ho₂]
      | callBodyReturn hs₂ hn₂ =>
          rw [hn] at hn₂
          exact absurd hn₂ (by omega)
      | callBodyStop hs₂ hn₂ =>
          rw [hn] at hn₂
          exact absurd hn₂ (by omega)
      | abort hs₂ | «return» hs₂ | «break» hs₂ | «continue» hs₂
      | assign hs₂ | free hs₂ | nop hs₂ | switchBranch hs₂
      | switchFallback hs₂ | «match» hs₂ | loopOutOfFuel hs₂
      | loopExit hs₂ | loopContinue hs₂ =>
          rw [hs] at hs₂
          exact absurd hs₂ (by simp)
  | callBodyReturn hs hn hinit hbody hout hpop hplace hcompat hwrite ho ih =>
      intro hclosed o' h'
      cases h' with
      | callOutOfFuel hs₂ hn₂ ho₂ =>
          rw [hn] at hn₂
          exact absurd hn₂ (by omega)
      | callBodyReturn hs₂ hn₂ hinit₂ hbody₂ hout₂ hpop₂ hplace₂ hcompat₂
          hwrite₂ ho₂ =>
          rw [hs] at hs₂
          injection hs₂ with hp hf hαs hτs hops
          subst hp
          subst hf
          subst hαs
          subst hτs
          subst hops
          rw [hn] at hn₂
          have hnEq : _ := Nat.succ_injective hn₂
          subst hnEq
          obtain ⟨hbEq, σ₁, hfix₁, hSeEq⟩ :=
            CallInit.comparable hclosed hinit hinit₂
          subst hbEq
          obtain ⟨hclosedE, hdomE⟩ := CallInit.closed hclosed hinit
          have hbody₂' := EvalBlock.rename σ₁⁻¹ hbody₂
          rw [hSeEq, State.rename_symm] at hbody₂'
          rw [Outcome.rename_state] at hbody₂'
          obtain ⟨σ₂, hfix₂, hEq₂⟩ := ih hclosedE _ hbody₂'
          rw [Outcome.rename_state] at hEq₂
          injection hEq₂ with _ hS₁Eq
          have hS₁' : _ = _ := State.eq_rename_of_rename_inv hS₁Eq
          rw [State.rename_rename] at hS₁'
          refine ⟨σ₁ * σ₂,
            BlockRenaming.mul_fixes hfix₁ (fun j hj => hfix₂ j (hdomE hj)), ?_⟩
          have hou := EvalOp.rename (σ₁ * σ₂) hout
          rw [← hS₁'] at hou
          have hvout := EvalOp.deterministic hou _ hout₂
          have hpo := PopFrame.rename (σ₁ * σ₂) hpop
          rw [← hS₁'] at hpo
          have hS₂Eq := PopFrame.deterministic hpo _ hpop₂
          have hpl := Place.rename (σ₁ * σ₂) hplace
          rw [hS₂Eq] at hpl
          obtain ⟨hvd, hπ⟩ := Place.deterministic hpl hplace₂
          have hw := StateWrite.rename (σ₁ * σ₂) hwrite
          rw [hS₂Eq, hπ, hvout] at hw
          have hS₃Eq := StateWrite.deterministic hw hwrite₂
          rw [ho, ho₂, Outcome.rename_state, hS₃Eq]
      | callBodyStop hs₂ hn₂ hinit₂ hbody₂ hstop₂ =>
          rw [hs] at hs₂
          injection hs₂ with hp hf hαs hτs hops
          subst hp
          subst hf
          subst hαs
          subst hτs
          subst hops
          rw [hn] at hn₂
          have hnEq : _ := Nat.succ_injective hn₂
          subst hnEq
          obtain ⟨hbEq, σ₁, hfix₁, hSeEq⟩ :=
            CallInit.comparable hclosed hinit hinit₂
          subst hbEq
          obtain ⟨hclosedE, hdomE⟩ := CallInit.closed hclosed hinit
          have hbody₂' := EvalBlock.rename σ₁⁻¹ hbody₂
          rw [hSeEq, State.rename_symm] at hbody₂'
          obtain ⟨σ₂, hfix₂, hEq₂⟩ := ih hclosedE _ hbody₂'
          rcases hstop₂ with hstop₂ | hstop₂
          · rw [hstop₂] at hEq₂
            exact absurd hEq₂ (by simp)
          · rw [hstop₂] at hEq₂
            exact absurd hEq₂ (by simp)
      | abort hs₂ | «return» hs₂ | «break» hs₂ | «continue» hs₂
      | assign hs₂ | free hs₂ | nop hs₂ | switchBranch hs₂
      | switchFallback hs₂ | «match» hs₂ | loopOutOfFuel hs₂
      | loopExit hs₂ | loopContinue hs₂ =>
          rw [hs] at hs₂
          exact absurd hs₂ (by simp)
  | callBodyStop hs hn hinit hbody hstop ih =>
      intro hclosed o' h'
      cases h' with
      | callOutOfFuel hs₂ hn₂ ho₂ =>
          rw [hn] at hn₂
          exact absurd hn₂ (by omega)
      | callBodyReturn hs₂ hn₂ hinit₂ hbody₂ hout₂ hpop₂ hplace₂ hcompat₂
          hwrite₂ ho₂ =>
          rw [hs] at hs₂
          injection hs₂ with hp hf hαs hτs hops
          subst hp
          subst hf
          subst hαs
          subst hτs
          subst hops
          rw [hn] at hn₂
          have hnEq : _ := Nat.succ_injective hn₂
          subst hnEq
          obtain ⟨hbEq, σ₁, hfix₁, hSeEq⟩ :=
            CallInit.comparable hclosed hinit hinit₂
          subst hbEq
          obtain ⟨hclosedE, hdomE⟩ := CallInit.closed hclosed hinit
          have hbody₂' := EvalBlock.rename σ₁⁻¹ hbody₂
          rw [hSeEq, State.rename_symm] at hbody₂'
          rw [Outcome.rename_state] at hbody₂'
          obtain ⟨σ₂, hfix₂, hEq₂⟩ := ih hclosedE _ hbody₂'
          rcases hstop with hstop | hstop
          · rw [hstop] at hEq₂
            exact absurd hEq₂ (by simp)
          · rw [hstop] at hEq₂
            exact absurd hEq₂ (by simp)
      | callBodyStop hs₂ hn₂ hinit₂ hbody₂ hstop₂ =>
          rw [hs] at hs₂
          injection hs₂ with hp hf hαs hτs hops
          subst hp
          subst hf
          subst hαs
          subst hτs
          subst hops
          rw [hn] at hn₂
          have hnEq : _ := Nat.succ_injective hn₂
          subst hnEq
          obtain ⟨hbEq, σ₁, hfix₁, hSeEq⟩ :=
            CallInit.comparable hclosed hinit hinit₂
          subst hbEq
          obtain ⟨hclosedE, hdomE⟩ := CallInit.closed hclosed hinit
          have hbody₂' := EvalBlock.rename σ₁⁻¹ hbody₂
          rw [hSeEq, State.rename_symm] at hbody₂'
          obtain ⟨σ₂, hfix₂, hEq₂⟩ := ih hclosedE _ hbody₂'
          refine ⟨σ₁ * σ₂,
            BlockRenaming.mul_fixes hfix₁ (fun j hj => hfix₂ j (hdomE hj)), ?_⟩
          rw [← Outcome.rename_rename]
          exact Outcome.eq_rename_of_rename_inv hEq₂
      | abort hs₂ | «return» hs₂ | «break» hs₂ | «continue» hs₂
      | assign hs₂ | free hs₂ | nop hs₂ | switchBranch hs₂
      | switchFallback hs₂ | «match» hs₂ | loopOutOfFuel hs₂
      | loopExit hs₂ | loopContinue hs₂ =>
          rw [hs] at hs₂
          exact absurd hs₂ (by simp)
  | empty hb ho =>
      intro _ o' h'
      cases h' with
      | empty hb₂ ho₂ =>
          refine ⟨1, BlockRenaming.one_fixes _, ?_⟩
          rw [Outcome.rename_one, ho, ho₂]
      | seqContinue hb₂ | seqExit hb₂ =>
          rw [hb] at hb₂
          exact absurd hb₂ (by simp)
  | seqContinue hb hstmt hblock ih₁ ih₂ =>
      intro hclosed o' h'
      cases h' with
      | empty hb₂ ho₂ =>
          rw [hb] at hb₂
          exact absurd hb₂ (by simp)
      | seqContinue hb₂ hstmt₂ hblock₂ =>
          rw [hb] at hb₂
          injection hb₂ with hsEq hbEq
          subst hsEq
          subst hbEq
          obtain ⟨σ₁, hfix₁, hEq₁⟩ := ih₁ hclosed _ hstmt₂
          rw [Outcome.rename_state] at hEq₁
          injection hEq₁ with _ hSEq
          obtain ⟨hclosed₁, hdom₁⟩ := (EvalStmt.closed hstmt) hclosed _ _ rfl
          have hblock₂' := EvalBlock.rename σ₁⁻¹ hblock₂
          rw [hSEq, State.rename_symm] at hblock₂'
          obtain ⟨σ₂, hfix₂, hEq₂⟩ := ih₂ hclosed₁ _ hblock₂'
          refine ⟨σ₁ * σ₂,
            BlockRenaming.mul_fixes hfix₁ (fun j hj => hfix₂ j (hdom₁ hj)), ?_⟩
          rw [← Outcome.rename_rename]
          exact Outcome.eq_rename_of_rename_inv hEq₂
      | seqExit hb₂ hstmt₂ hnotunit₂ =>
          rw [hb] at hb₂
          injection hb₂ with hsEq hbEq
          subst hsEq
          subst hbEq
          obtain ⟨σ₁, hfix₁, hEq₁⟩ := ih₁ hclosed _ hstmt₂
          rw [Outcome.rename_state] at hEq₁
          exact absurd ⟨_, hEq₁⟩ hnotunit₂
  | seqExit hb hstmt hnotunit ih =>
      intro hclosed o' h'
      cases h' with
      | empty hb₂ ho₂ =>
          rw [hb] at hb₂
          exact absurd hb₂ (by simp)
      | seqContinue hb₂ hstmt₂ hblock₂ =>
          rw [hb] at hb₂
          injection hb₂ with hsEq hbEq
          subst hsEq
          subst hbEq
          obtain ⟨σ₁, hfix₁, hEq₁⟩ := ih hclosed _ hstmt₂
          obtain ⟨S₀, hS₀⟩ := Outcome.eq_state_of_rename hEq₁.symm
          exact absurd ⟨S₀, hS₀⟩ hnotunit
      | seqExit hb₂ hstmt₂ hnotunit₂ =>
          rw [hb] at hb₂
          injection hb₂ with hsEq hbEq
          subst hsEq
          subst hbEq
          exact ih hclosed _ hstmt₂

/-- Target theorem from `doc/PL.typ`, pending first-match switch/match
semantics. -/
theorem EvalStmt.deterministic {D : BC.DeclCtx} {S : State} {n : Nat}
    {s : BC.Statement} {o o' : Outcome}
    (hS : S.Closed)
    (h : EvalStmt D S n s o) (h' : EvalStmt D S n s o') :
    ∃ σ : BlockSubst, S.rename σ = S ∧ o' = o.rename σ := by
  obtain ⟨τ, hfix, hEq⟩ := EvalStmt.deterministic_aux h hS o' h'
  exact ⟨τ.toEmbedding, State.rename_eq_self hS hfix, hEq⟩

/-- Block counterpart of `EvalStmt.deterministic`, with the same pending
cases. -/
theorem EvalBlock.deterministic {D : BC.DeclCtx} {S : State} {n : Nat}
    {b : BC.Block} {o o' : Outcome}
    (hS : S.Closed)
    (h : EvalBlock D S n b o) (h' : EvalBlock D S n b o') :
    ∃ σ : BlockSubst, S.rename σ = S ∧ o' = o.rename σ := by
  obtain ⟨τ, hfix, hEq⟩ := EvalBlock.deterministic_aux h hS o' h'
  exact ⟨τ.toEmbedding, State.rename_eq_self hS hfix, hEq⟩

end BorrowCheck.PL

end
