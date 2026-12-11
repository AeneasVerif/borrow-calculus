module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.WalkDescX469

/-!
# RF-c(i) along a loan path: the forgetting stop is itself a RightForget site (round m519A, IMG-CHAIN)

`reports/bc3-wA-m519.md`; m499I cp. 5 (`reports/bc3-wI-m499.md`, RF-c(i)). At the row `realizeRFFold`'s
residue RF-c(i) (`RfSiteResF_m501B`) the field's own descent stops at a forgetting rule at `N'` strictly
above the RightForget node `N`, the transparent path `R` from `N'` to `N` reaching `N` outside an
indirection. When `R` consists of value-level loan steps only (visible / hidden shared loans, fake mutable
loans), `N'` is itself a realizable RightForget site strictly above `N`, refuted by the site's outermost
clause:

* IMG-CHAIN along value loans (`Value.StructAtD.splitImg_m519A`, `Value.StructAtD.loanOnly_m519A`): a
  landing image at `P ++ R` of a non-`⊥` type is also a landing image at `P` (the value-level loan steps
  keep the type, the type-level strips move up to the node `N'`);
* the site's live mutable-loan image WITH its killed typing (`Value.StructAtD.siteMutK_m519A`, m438B's
  `siteMut_m438B` carrying `N ≤ τ'` in `kill ρ'`);
* the loans of `R` eliminated on the source side (`BC.Subtype.loanElim_m519A`: a shared loan by
  Subtype-SharedLoan-Subsumed with its own region in the index, a fake mutable loan by
  MutableLoan-Dead-Left — dead since `N'` is forgettable outside).

Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx}

/-- **IMG-CHAIN, the split** (round m519A): a landing image at `A ++ B` that is not `⊥` passes through an
    image at `A` of which it is an image below the node read at `A`. -/
theorem Value.StructAtD.splitImg_m519A {v : Value} {τ u : BC.Ty} {P : PathElems}
    (h : Value.StructAtD D true v τ P u) (hu : ∀ A, u ≠ .bot A) :
    ∀ {A B : PathElems} {n : Value}, P = A ++ B → Read v A n →
      ∃ Y, Value.StructAtD D true v τ A Y ∧ Value.StructAtD D true n Y B u := by
  induction h with
  | nil =>
      intro A B n hP hr
      obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp hP.symm
      cases Read.det hr (.base rfl rfl)
      exact ⟨_, .nil, .nil⟩
  | tyIte => exact absurd rfl (hu _)
  | botBelow => exact absurd rfl (hu _)
  | tyMutLoan hlt _ ih =>
      intro A B n hP hr
      obtain ⟨Y, h1, h2⟩ := ih hu hP hr
      exact ⟨Y, .tyMutLoan hlt h1, h2⟩
  | tyShrLoan hlt _ ih =>
      intro A B n hP hr
      obtain ⟨Y, h1, h2⟩ := ih hu hP hr
      exact ⟨Y, .tyShrLoan hlt h1, h2⟩
  | tyMutLoanE _ ih =>
      intro A B n hP hr
      obtain ⟨Y, h1, h2⟩ := ih hu hP hr
      exact ⟨Y, .tyMutLoanE h1, h2⟩
  | tyShrLoanE _ ih =>
      intro A B n hP hr
      obtain ⟨Y, h1, h2⟩ := ih hu hP hr
      exact ⟨Y, .tyShrLoanE h1, h2⟩
  | tyResLoan hlt hnh _ ih =>
      intro A B n hP hr
      obtain ⟨Y, h1, h2⟩ := ih hu hP hr
      exact ⟨Y, .tyResLoan hlt hnh h1, h2⟩
  | @resLoanCur ℓ α₀ α τp w vis β₀ β τf τs α' τ_p τ_c β' τ_f u P hlt h0 ih =>
      intro A B n hP hr
      cases A with
      | nil =>
          cases Read.det hr (.base rfl rfl)
          simp only [List.nil_append] at hP
          subst hP
          exact ⟨_, .nil, by simpa using (Value.StructAtD.resLoanCur hlt h0 : Value.StructAtD D true
            (.resLoan true ℓ α₀ α τp w vis β₀ β τf τs) (.resLoan α' τ_p τ_c β' τ_f) (.loan :: P) u)⟩
      | cons e A' =>
          simp only [List.cons_append, List.cons.injEq] at hP
          obtain ⟨rfl, rfl⟩ := hP
          obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          obtain ⟨Y, h1, h2⟩ := ih hu rfl hrc
          exact ⟨Y, .resLoanCur hlt h1, h2⟩
  | @ite s b w τ_i_0 τ' τ₀ τ₁ u P h0 ih =>
      intro A B n hP hr
      cases A with
      | nil =>
          cases Read.det hr (.base rfl rfl)
          simp only [List.nil_append] at hP
          subst hP
          exact ⟨_, .nil, by simpa using (Value.StructAtD.ite h0 : Value.StructAtD D true
            (.ifThenElse s b w τ_i_0 τ') (.ifThenElse s τ₀ τ₁) (.ifThenElse :: P) u)⟩
      | cons e A' =>
          simp only [List.cons_append, List.cons.injEq] at hP
          obtain ⟨rfl, rfl⟩ := hP
          obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          obtain ⟨Y, h1, h2⟩ := ih hu rfl hrc
          exact ⟨Y, .ite h1, h2⟩
  | @vIte s b w τ_i_0 τ' τ u P h0 ih =>
      intro A B n hP hr
      cases A with
      | nil =>
          cases Read.det hr (.base rfl rfl)
          simp only [List.nil_append] at hP
          subst hP
          exact ⟨_, .nil, by simpa using (Value.StructAtD.vIte h0 : Value.StructAtD D true
            (.ifThenElse s b w τ_i_0 τ') τ (.ifThenElse :: P) u)⟩
      | cons e A' =>
          simp only [List.cons_append, List.cons.injEq] at hP
          obtain ⟨rfl, rfl⟩ := hP
          obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          obtain ⟨Y, h1, h2⟩ := ih hu rfl hrc
          exact ⟨Y, .vIte h1, h2⟩
  | @vLoan v w τ u P hc hfs hnl h0 ih =>
      intro A B n hP hr
      cases A with
      | nil =>
          cases Read.det hr (.base rfl rfl)
          simp only [List.nil_append] at hP
          subst hP
          exact ⟨_, .nil, by simpa using (Value.StructAtD.vLoan hc hfs hnl h0 :
            Value.StructAtD D true v τ (.loan :: P) u)⟩
      | cons e A' =>
          simp only [List.cons_append, List.cons.injEq] at hP
          obtain ⟨rfl, rfl⟩ := hP
          obtain ⟨c, hc', hrc⟩ := Read.cons_iff.mp hr
          rw [hc] at hc'
          cases hc'
          obtain ⟨Y, h1, h2⟩ := ih hu rfl hrc
          exact ⟨Y, .vLoan hc hfs hnl h1, h2⟩
  | @box w τ u P h0 ih =>
      intro A B n hP hr
      cases A with
      | nil =>
          cases Read.det hr (.base rfl rfl)
          simp only [List.nil_append] at hP
          subst hP
          exact ⟨_, .nil, by simpa using (Value.StructAtD.box h0 :
            Value.StructAtD D true (.box w) (.box τ) (.deref :: P) u)⟩
      | cons e A' =>
          simp only [List.cons_append, List.cons.injEq] at hP
          obtain ⟨rfl, rfl⟩ := hP
          obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          obtain ⟨Y, h1, h2⟩ := ih hu rfl hrc
          exact ⟨Y, .box h1, h2⟩
  | @mutBorrow ℓ α₀ α τp0 τp w β τ_p τ_c u P h0 ih =>
      intro A B n hP hr
      cases A with
      | nil =>
          cases Read.det hr (.base rfl rfl)
          simp only [List.nil_append] at hP
          subst hP
          exact ⟨_, .nil, by simpa using (Value.StructAtD.mutBorrow h0 :
            Value.StructAtD D true (.mutBorrow ℓ α₀ α τp0 τp w) (.mutBorrow β τ_p τ_c)
              (.deref :: P) u)⟩
      | cons e A' =>
          simp only [List.cons_append, List.cons.injEq] at hP
          obtain ⟨rfl, rfl⟩ := hP
          obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          obtain ⟨Y, h1, h2⟩ := ih hu rfl hrc
          exact ⟨Y, .mutBorrow h1, h2⟩
  | @resBorrow ℓ α₀ α τp0 τp w α' τ_c β τ_f u P hlt h0 ih =>
      intro A B n hP hr
      cases A with
      | nil =>
          cases Read.det hr (.base rfl rfl)
          simp only [List.nil_append] at hP
          subst hP
          exact ⟨_, .nil, by simpa using (Value.StructAtD.resBorrow hlt h0 :
            Value.StructAtD D true (.mutBorrow ℓ α₀ α τp0 τp w) (.resBorrow α' τ_c β τ_f)
              (.deref :: P) u)⟩
      | cons e A' =>
          simp only [List.cons_append, List.cons.injEq] at hP
          obtain ⟨rfl, rfl⟩ := hP
          obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          obtain ⟨Y, h1, h2⟩ := ih hu rfl hrc
          exact ⟨Y, .resBorrow hlt h1, h2⟩
  | @tuple ws τs i w τ u P hw hτ h0 ih =>
      intro A B n hP hr
      cases A with
      | nil =>
          cases Read.det hr (.base rfl rfl)
          simp only [List.nil_append] at hP
          subst hP
          exact ⟨_, .nil, by simpa using (Value.StructAtD.tuple hw hτ h0 :
            Value.StructAtD D true (.tuple ws) (.tuple τs) (.field i :: P) u)⟩
      | cons e A' =>
          simp only [List.cons_append, List.cons.injEq] at hP
          obtain ⟨rfl, rfl⟩ := hP
          obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
          have hcw : c = w := by
            simp only [Value.childAt] at hc
            rw [hw] at hc
            exact (Option.some.inj hc).symm
          subst hcw
          obtain ⟨Y, h1, h2⟩ := ih hu rfl hrc
          exact ⟨Y, .tuple hw hτ h1, h2⟩
  | @cons T n c h τs' vs ηs ζ φ τs υs k w υ u P hw hυ h0 ih =>
      intro A B n' hP hr
      cases A with
      | nil =>
          cases Read.det hr (.base rfl rfl)
          simp only [List.nil_append] at hP
          subst hP
          exact ⟨_, .nil, by simpa using (Value.StructAtD.cons hw hυ h0 :
            Value.StructAtD D true (.adt T n c h τs' vs ηs ζ φ) (.cons T n τs υs) (.field k :: P) u)⟩
      | cons e A' =>
          simp only [List.cons_append, List.cons.injEq] at hP
          obtain ⟨rfl, rfl⟩ := hP
          obtain ⟨c', hc, hrc⟩ := Read.cons_iff.mp hr
          have hcw : c' = w := by
            simp only [Value.childAt] at hc
            rw [hw] at hc
            exact (Option.some.inj hc).symm
          subst hcw
          obtain ⟨Y, h1, h2⟩ := ih hu rfl hrc
          exact ⟨Y, .cons hw hυ h1, h2⟩
  | @variants T n c h τs' vs ηs ζ φ τs Vv υs k w υ u P hltV hnV hw hυ h0 ih =>
      intro A B n' hP hr
      cases A with
      | nil =>
          cases Read.det hr (.base rfl rfl)
          simp only [List.nil_append] at hP
          subst hP
          exact ⟨_, .nil, by simpa using (Value.StructAtD.variants hltV hnV hw hυ h0 :
            Value.StructAtD D true (.adt T n c h τs' vs ηs ζ φ) (.variants T τs Vv) (.field k :: P) u)⟩
      | cons e A' =>
          simp only [List.cons_append, List.cons.injEq] at hP
          obtain ⟨rfl, rfl⟩ := hP
          obtain ⟨c', hc, hrc⟩ := Read.cons_iff.mp hr
          have hcw : c' = w := by
            simp only [Value.childAt] at hc
            rw [hw] at hc
            exact (Option.some.inj hc).symm
          subst hcw
          obtain ⟨Y, h1, h2⟩ := ih hu rfl hrc
          exact ⟨Y, .variants hltV hnV hw hυ h1, h2⟩
  | @vField T n τsF vs VF τF k w υ u P hltV hw hυ h0 ih =>
      intro A B n' hP hr
      cases A with
      | nil =>
          cases Read.det hr (.base rfl rfl)
          simp only [List.nil_append] at hP
          subst hP
          exact ⟨_, .nil, by simpa using (Value.StructAtD.vField hltV hw hυ h0 :
            Value.StructAtD D true (.variants T n τsF vs VF) τF (.field k :: P) u)⟩
      | cons e A' =>
          simp only [List.cons_append, List.cons.injEq] at hP
          obtain ⟨rfl, rfl⟩ := hP
          obtain ⟨c', hc, hrc⟩ := Read.cons_iff.mp hr
          have hcw : c' = w := by
            simp only [Value.childAt] at hc
            rw [hw] at hc
            exact (Option.some.inj hc).symm
          subst hcw
          obtain ⟨Y, h1, h2⟩ := ih hu rfl hrc
          exact ⟨Y, .vField hltV hw hυ h1, h2⟩
  | @adt T n c h τs' vs ηs ζ φ T_d αsT τsT k w τ u P hd hw hτ h0 ih =>
      intro A B n' hP hr
      cases A with
      | nil =>
          cases Read.det hr (.base rfl rfl)
          simp only [List.nil_append] at hP
          subst hP
          exact ⟨_, .nil, by simpa using (Value.StructAtD.adt hd hw hτ h0 :
            Value.StructAtD D true (.adt T n c h τs' vs ηs ζ φ) (.adt T (αsT.map BC.LftVar.ofOpt) τsT)
              (.field k :: P) u)⟩
      | cons e A' =>
          simp only [List.cons_append, List.cons.injEq] at hP
          obtain ⟨rfl, rfl⟩ := hP
          obtain ⟨c', hc, hrc⟩ := Read.cons_iff.mp hr
          have hcw : c' = w := by
            simp only [Value.childAt] at hc
            rw [hw] at hc
            exact (Option.some.inj hc).symm
          subst hcw
          obtain ⟨Y, h1, h2⟩ := ih hu rfl hrc
          exact ⟨Y, .adt hd hw hτ h1, h2⟩

/-- A loan node continuing a forgettability-transparent path holds a live reservation exactly when its
    content does. -/
theorem Value.FSpine_m404B.holdsLoan_m519A {v w : Value} {P : PathElems}
    (h : v.FSpine_m404B (.loan :: P)) (hc : v.childAt .loan = some w) :
    ¬ w.HoldsLiveRes → ¬ v.HoldsLiveRes := by
  cases v with
  | fakeMutLoan a w' =>
      simp only [Value.childAt, Option.some.injEq] at hc
      subst hc
      simp [Value.HoldsLiveRes]
  | shrLoan vis ℓ a w' =>
      simp only [Value.childAt, Option.some.injEq] at hc
      subst hc
      simp [Value.HoldsLiveRes]
  | lit | var | tuple | variants | mutLoan | mutBorrow | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow
  | pinnedMutBorrow | virtualMutLoan | shrBorrow | deadShrBorrow | resBorrow | cyclicResBorrow
  | resLoan | activatedResBorrow | activatedResLoan | cyclicResLoan | box | adt | bot | fnPtr
  | ifThenElse => exact h.elim

/-- **IMG-CHAIN along value loans** (round m519A): an image below a node along a
    forgettability-transparent path of value-level loan steps only is an image at the node itself (the
    value-level loan steps keep the type; the type-level strips move up to the node). -/
theorem Value.StructAtD.loanOnly_m519A {N : Value} {Y X : BC.Ty} {R : PathElems}
    (h : Value.StructAtD D true N Y R X) :
    N.FSpine_m404B R → (∀ e ∈ R, e = .loan) → Value.StructAtD D true N Y [] X := by
  induction h with
  | nil => exact fun _ _ => .nil
  | tyIte hlt _ _ ih₀ ih₁ => exact fun hs hl => .tyIte hlt (ih₀ hs hl) (ih₁ hs hl)
  | botBelow hlt => exact fun _ _ => .botBelow hlt
  | tyMutLoan hlt _ ih => exact fun hs hl => .tyMutLoan hlt (ih hs hl)
  | tyShrLoan hlt _ ih => exact fun hs hl => .tyShrLoan hlt (ih hs hl)
  | tyMutLoanE _ ih => exact fun hs hl => .tyMutLoanE (ih hs hl)
  | tyShrLoanE _ ih => exact fun hs hl => .tyShrLoanE (ih hs hl)
  | tyResLoan hlt hnh _ ih => exact fun hs hl => .tyResLoan hlt hnh (ih hs hl)
  | resLoanCur => exact fun hs _ => hs.elim
  | ite => exact fun _ hl => absurd (hl _ (List.mem_cons_self ..)) (by simp)
  | vIte => exact fun _ hl => absurd (hl _ (List.mem_cons_self ..)) (by simp)
  | vLoan hc _ _ h0 ih =>
      intro hs hl
      obtain ⟨c, hc', hs'⟩ := Value.FSpine_m404B.cons_child hs
      rw [hc] at hc'
      cases hc'
      exact Value.StructAtD.nil_transfer_tuD (ih hs' fun e he => hl e (List.mem_cons_of_mem _ he))
        rfl (hs.holdsLoan_m519A hc)
  | box => exact fun _ hl => absurd (hl _ (List.mem_cons_self ..)) (by simp)
  | mutBorrow => exact fun _ hl => absurd (hl _ (List.mem_cons_self ..)) (by simp)
  | resBorrow => exact fun _ hl => absurd (hl _ (List.mem_cons_self ..)) (by simp)
  | tuple => exact fun _ hl => absurd (hl _ (List.mem_cons_self ..)) (by simp)
  | cons => exact fun _ hl => absurd (hl _ (List.mem_cons_self ..)) (by simp)
  | variants => exact fun _ hl => absurd (hl _ (List.mem_cons_self ..)) (by simp)
  | vField => exact fun _ hl => absurd (hl _ (List.mem_cons_self ..)) (by simp)
  | adt => exact fun _ hl => absurd (hl _ (List.mem_cons_self ..)) (by simp)

/-- At the node itself, the image of a `⊥` type is `⊥`. -/
theorem Value.StructAtD.botNil_m519A {N : Value} {A X : BC.Ty}
    (h : Value.StructAtD D true N (.bot A) [] X) : X = .bot A := by
  cases h with
  | nil => rfl
  | botBelow => rfl

/-- **IMG-CHAIN** (round m519A): a non-`⊥` landing image at `P ++ R`, `R` value-level loan steps along a
    forgettability-transparent path from the node `N'` read at `P`, is a landing image at `P`. -/
theorem Value.StructAtD.upLoan_m519A {v N' : Value} {τ X : BC.Ty} {P R : PathElems}
    (h : Value.StructAtD D true v τ (P ++ R) X) (hX : ∀ A, X ≠ .bot A) (hr : Read v P N')
    (hs : N'.FSpine_m404B R) (hl : ∀ e ∈ R, e = .loan) :
    Value.StructAtD D true v τ P X := by
  obtain ⟨Y, h1, h2⟩ := h.splitImg_m519A hX rfl hr
  have h3 := h2.loanOnly_m519A hs hl
  refine Value.StructAtD.endExt_m404B h1 (fun N hN => ?_) fun A hA => ?_
  · cases Read.det hN hr
    exact h3
  · subst hA
    exact (h3.botNil_m519A).symm ▸ rfl

/-- **The site's live mutable-loan image with its killed typing** (round m519A; m438B's
    `Value.StructAtD.siteMut_m438B` carrying the RightForget site's own typing): from `&ρ mut σ ≤ X`
    (trans-free, `ρ` live), `X` a landing image at the site, and the site's node `s` typed `s ≤ σ` in
    `kill ρ` and forgettable inside (both at the index), some landing image at the site is
    `mut_loan(ρ', τ')` with `ρ'` live and `s ≤ τ'` in `kill ρ'` at some index — unless a peel reaches a
    reserved-loan type or a forgetting rule. -/
theorem Value.StructAtD.siteMutK_m519A {Δ : BC.TyVarCtx} {Γ : BC.LftCtx} {v : Value}
    {τ : BC.Ty} {P : PathElems} {ρ : Lifetime} {σ s : BC.Ty} (hρ : BC.LftLive Γ ρ) :
    ∀ (n : Nat) {Α : BC.LftSet} {X : BC.Ty}, sizeOf X < n → Value.StructAtD D true v τ P X →
      BC.SubtypeTF D Δ Γ Α (.mutLoan (BC.LftVar.ofOpt (some ρ)) σ) X →
      BC.Subtype D Δ (Γ.killOpt (some ρ)) Α s σ → BC.Forgettable D Δ Γ Α true s →
      (∃ (ρ' : Lifetime) (τ' : BC.Ty) (Α' : BC.LftSet), BC.LftLive Γ ρ' ∧
        Value.StructAtD D true v τ P (.mutLoan (BC.LftVar.ofOpt (some ρ')) τ') ∧
        BC.Subtype D Δ (Γ.killOpt (some ρ')) Α' s τ') ∨
      ∃ (Α' : BC.LftSet) (Y : BC.Ty), Value.StructAtD D true v τ P Y ∧
        ((∃ (a b : Option BC.LftVar) (p c f : BC.Ty), Y = .resLoan a p c b f) ∨
          BC.Forgettable D Δ Γ Α' false (.mutLoan (BC.LftVar.ofOpt (some ρ)) σ))
  | 0, _, _, hn, _, _, _, _ => absurd hn (Nat.not_lt_zero _)
  | n + 1, Α, X, hn, hX, h, hs, hsf => by
      have hlive : BC.LftLiveOpt Γ (some ρ) := hρ
      /- the site's node below its own RightForget view, in `Γ` -/
      have hsv : BC.Subtype D Δ Γ Α s (.mutLoan (BC.LftVar.ofOpt (some ρ)) σ) :=
        BC.SubtypeM.mutLoanRightForget (α := some ρ) rfl (by decide) hs hsf
      cases h with
      | refl he =>
          subst he
          exact .inl ⟨ρ, σ, Α, hρ, hX, hs⟩
      | @mutLoan _ _ _ _ α β τ₀ τ' h0 h1 hle hsub =>
          subst h1
          simp only [BC.LftVar.monadLift_eq_ofOpt, BC.Ty.mutLoan.injEq, BC.LftVar.ofOpt_inj] at h0
          obtain ⟨rfl, rfl⟩ := h0
          obtain ⟨b, rfl, hb⟩ : ∃ b, β = some b ∧ BC.LftLive Γ b := by
            have hl := BC.LftLiveOpt.of_le hlive hle
            cases β with
            | none => exact hl.elim
            | some b => exact ⟨b, rfl, hl⟩
          exact .inl ⟨b, τ', Α, hb, by simpa only [BC.LftVar.monadLift_eq_ofOpt] using hX,
            (hs.mono (BC.Ctx.Le.kill_le hle)).trans
              (hsub.toSubtype.mono (BC.Ctx.Le.kill_self Γ (some b)))⟩
      | @mutLoanRightForget _ _ _ _ α τ₀ τ' h0 h1 hk hf =>
          subst h0 h1
          by_cases hd : BC.LftDead Γ α
          · rw [BC.LftCtx.kill_eq_of_dead hd] at hk
            exact Value.StructAtD.siteMutK_m519A hρ n (by simp at hn; omega)
              (Value.StructAtD.peelMut_m438B hX) hk hs hsf
          · obtain ⟨b, rfl, hb⟩ : ∃ b, α = some b ∧ BC.LftLive Γ b := by
              cases α with
              | none => exact absurd (.emptyDead rfl) hd
              | some b =>
                  refine ⟨b, rfl, ?_⟩
                  by_contra hn'
                  exact hd (.dead rfl hn')
            exact .inl ⟨b, τ', Α, hb, by simpa only [BC.LftVar.monadLift_eq_ofOpt] using hX,
              (hsv.mono (BC.Ctx.Le.kill_self Γ (some b))).trans hk.toSubtype⟩
      | @mutLoanRight _ _ _ _ α τ₀ τ' h0 h1 hsub =>
          subst h0 h1
          by_cases hd : BC.LftDead Γ α
          · exact Value.StructAtD.siteMutK_m519A hρ n (by simp at hn; omega)
              (Value.StructAtD.peelMut_m438B hX) hsub hs hsf
          · obtain ⟨b, rfl, hb⟩ : ∃ b, α = some b ∧ BC.LftLive Γ b := by
              cases α with
              | none => exact absurd (.emptyDead rfl) hd
              | some b =>
                  refine ⟨b, rfl, ?_⟩
                  by_contra hn'
                  exact hd (.dead rfl hn')
            exact .inl ⟨b, τ', Α, hb, by simpa only [BC.LftVar.monadLift_eq_ofOpt] using hX,
              (hsv.trans hsub.toSubtype).mono (BC.Ctx.Le.kill_self Γ (some b))⟩
      | @shrLoanRight _ _ _ _ α τ₀ τ' h0 h1 hsub =>
          subst h0 h1
          exact Value.StructAtD.siteMutK_m519A hρ n (by simp at hn; omega)
            (Value.StructAtD.peelShr_m438B hX) hsub (hs.mono_alpha (Finset.subset_insert _ _))
            hsf.change_alpha_inside
      | resLoanRight h1 _ _ _ _ _ _ =>
          subst h1
          exact .inr ⟨Α, _, hX, .inl ⟨_, _, _, _, _, rfl⟩⟩
      | bot h0 h1 hf _ _ =>
          subst h0
          exact .inr ⟨Α, X, hX, .inr hf⟩
      | mutBorrowDeadRight _ _ hf _ _ => exact .inr ⟨Α, X, hX, .inr hf⟩
      | shrBorrowDeadRight _ _ hf _ => exact .inr ⟨Α, X, hX, .inr hf⟩
      | mutLoanDeadLeft h0 _ hd _ =>
          simp only [BC.LftVar.monadLift_eq_ofOpt, BC.Ty.mutLoan.injEq, BC.LftVar.ofOpt_inj] at h0
          obtain ⟨rfl, rfl⟩ := h0
          exact absurd hlive (BC.LftDead.not_liveOpt_m438B hd)
      | resBorrowRight h1 hm _ =>
          subst h1
          cases hm with
          | mutBorrowDeadRight _ _ hf _ _ => exact .inr ⟨Α, _, hX, .inr hf⟩
          | mutLoanDeadLeft h0 _ hd _ =>
              simp only [BC.LftVar.monadLift_eq_ofOpt, BC.Ty.mutLoan.injEq,
                BC.LftVar.ofOpt_inj] at h0
              obtain ⟨rfl, rfl⟩ := h0
              exact absurd hlive (BC.LftDead.not_liveOpt_m438B hd)
          | _ => simp_all
      | _ => simp_all

/-- **The loans of a value-level loan path are eliminated on the source side** (round m519A): along a
    forgettability-transparent path of loan steps from `N'` (forgettable outside at `Α`) to `N`, at any
    index containing the regions of the crossed visible shared loans (`Ι`) and in any killed context,
    `N'`'s view is below `N`'s: a visible shared loan by Subtype-SharedLoan-Subsumed (its own region in
    the index), a hidden one is transparent, a fake mutable loan by MutableLoan-Dead-Left (dead: `N'` is
    forgettable outside, so is every node along the path). -/
theorem BC.Subtype.loanElim_m519A {Δ : BC.TyVarCtx} (hD : D.WellFormed) {Γ : BC.LftCtx} :
    ∀ (R : PathElems) (N' N : Value) (Α : BC.LftSet), N'.FSpine_m404B R → (∀ e ∈ R, e = .loan) →
      Read N' R N → N'.toBC.WellFormed D Δ → BC.Forgettable D Δ Γ Α false N'.toBC →
      ∃ Ι : BC.LftSet, ∀ (γ : Option Lifetime) (Α'' : BC.LftSet), Ι ⊆ Α'' →
        BC.Subtype D Δ (Γ.killOpt γ) Α'' N'.toBC N.toBC
  | [], N', N, _, _, _, hr, _, _ => by
      cases Read.det hr (.base rfl rfl)
      exact ⟨∅, fun _ _ _ => .refl⟩
  | e :: R, N', N, Α, hs, hl, hr, hw, hf => by
      have he : e = .loan := hl e (List.mem_cons_self ..)
      subst he
      have hl' : ∀ e ∈ R, e = .loan := fun e he => hl e (List.mem_cons_of_mem _ he)
      obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
      have hh := hf.forgetHead hD hw
      cases N' with
      | fakeMutLoan a w =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          simp only [Value.toBC, BC.ForgetHead] at hh hw
          obtain ⟨hw', hcl⟩ := BC.Ty.WellFormed.mutLoan_iff.mp hw
          have hd : BC.LftDead Γ a := by
            have h' := hh.1
            simpa [BC.LftVar.toFree?_bind_free, BC.LftVar.monadLift_eq_ofOpt] using
              h'.resolve_left (by simp)
          obtain ⟨Ι, hΙ⟩ := BC.Subtype.loanElim_m519A hD R w N Α hs hl' hrc hw' hh.2.1
          refine ⟨Ι, fun γ Α'' hsub => ?_⟩
          simp only [Value.toBC]
          exact BC.SubtypeM.mutLoanDeadLeft (α := a) rfl (by decide) (hd.kill_mono γ)
            (hΙ γ Α'' hsub)
      | shrLoan vis ℓ a w =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          cases vis with
          | true =>
              simp only [Value.toBC, BC.ForgetHead] at hh hw
              obtain ⟨hw', hcl⟩ := BC.Ty.WellFormed.shrLoan_iff.mp hw
              obtain ⟨Ι, hΙ⟩ := BC.Subtype.loanElim_m519A hD R w N _ hs hl' hrc hw' (by
                simpa [BC.LftVar.toFree?_bind_free, BC.LftVar.monadLift_eq_ofOpt] using hh.2.1)
              refine ⟨insert a Ι, fun γ Α'' hsub => ?_⟩
              simp only [Value.toBC]
              exact BC.SubtypeM.shrLoanSubsumed (α := a) (β := a) rfl (by decide)
                (hsub (Finset.mem_insert_self _ _)) BC.LftLe.refl
                (hΙ γ Α'' ((Finset.subset_insert _ _).trans hsub))
          | false =>
              simp only [Value.toBC] at hw hf ⊢
              exact BC.Subtype.loanElim_m519A hD R w N Α hs hl' hrc hw hf
      | lit | var | tuple | variants | mutLoan | mutBorrow | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow
      | pinnedMutBorrow | virtualMutLoan | shrBorrow | deadShrBorrow | resBorrow | cyclicResBorrow
      | resLoan | activatedResBorrow | activatedResLoan | cyclicResLoan | box | adt | bot | fnPtr
      | ifThenElse => exact hs.elim

end BorrowCheck.LLBCA
