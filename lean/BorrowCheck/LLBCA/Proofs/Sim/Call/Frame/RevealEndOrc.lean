module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.RevealEndCarry
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.OuterRevealedSteps

/-!
# The carried covers below the moving sites of a callee's cleanup run

`reports/bc3-hcs-design-v16.md` §5.10, case `endStep` (ii)/(iii). A give-back writes the moved
content over a loan at an invisible outer path; the loan itself needs a cover in the callee's own
`outer_revealed_covered` of the run (`Env.OuterRevealedCoveredAt`: its hard initial lifetime is
dying, or it is an escaped cycle entry), and that cover, above the loan, covers the tracked nodes
of the moved content (`Env.RevealPayload.write_orc`). A cyclic conversion turns the loan into a
cyclic loan, then moves the content of the borrow from `deref` to `cycle`
(`Env.RevealPayload.cyclicConvert`). Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA.Call

/-- **The carried covers across a give-back below a run cover**: the replaced node `n` needs a
    cover in the callee's `outer_revealed_covered` of the run (`horc`, on an environment `Ω₀` whose
    named outer bindings include those of `Ω`), at an invisible path; that cover, above `n`,
    covers every tracked node of the written value. -/
theorem Env.RevealPayload.write_orc {D : BC.DeclCtx} {Δ : TyVarCtx} {G Γk Θ : BC.LftCtx}
    {F : Finset Lifetime} {X : List Lifetime} {Ω₀ Ω : Env} {i : Nat} {root root' n nv : Value}
    {P : PathElems} (h : Env.RevealPayload D Δ G F Ω) (hl : Ω.lookup i = some root)
    (hvw : Env.VariantsWf D Δ Ω) (hr : Read root P n) (hw : Write root P nv root')
    (hsub : ∀ Α, BC.SubtypeM D Δ.toBC G Α .regular nv.toBC n.toBC)
    (hsubE : ∀ x r, (BC.Binder.named x, r) ∈ Ω.outFrames.bindings →
      (BC.Binder.named x, r) ∈ Ω₀.outFrames.bindings)
    (horc : Env.OuterRevealedCoveredAt D Δ Γk X Θ Ω₀) (hG : BC.Ctx.Le Θ G)
    (hn : ∀ ℓ α₀ α τ_p_0 τ_p w, n ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w)
    (hob : ∀ x, (BC.Binder.named x, root) ∈ Ω₀.outFrames.bindings →
      ¬ root.VisibleAlong P ∧
        ((∃ a ∈ n.hardInitLfts, a ∉ Γk.frozen ∧ a ∉ X) ∨ n.EscapedAt root P)) :
    Env.RevealPayload D Δ G F (Ω.update i root') := by
  refine h.write hl (.inl hvw) hr hw hsub fun x Q₀ e R y' c' u' _ hmem₀ hvis _ _ _ _ _ _ _ _ => .inr ?_
  obtain ⟨hP, hq⟩ := hob x (hsubE x root hmem₀)
  refine ⟨fun ⟨S, hS⟩ => hP ?_, fun y c RP hm hvis₀ hy hct hyc hcn hfree hPe => ?_⟩
  · subst hS
    exact (Write.visibleAlong_iff hw P (fun e' S' he' => by
      have := congrArg List.length he'
      simp at this)).mp hvis.of_append
  · subst hPe
    obtain ⟨R₁, R₂, w, hR, hw₁, Α, inside, hf⟩ :=
      horc x root Q₀ e RP y c n (hsubE x root hm) hvis₀ hy hct hyc hcn hfree hn hq
    exact ⟨R₁, R₂, w, hR, hw₁, Α, inside, hf.mono hG⟩

/-- **The carried covers across a cyclic conversion** (`Env.OuterRevealedCoveredAt.cyclicConvert`):
    the loan `ℓ` inside the content of the borrow `n` becomes a cyclic mutable loan (a leaf with no
    hard initial lifetime), then `n` becomes `nv` with that content moved from `deref` to
    `cycle`. -/
theorem Env.RevealPayload.cyclicConvert {D : BC.DeclCtx} {Δ : TyVarCtx} {G : BC.LftCtx}
    {F : Finset Lifetime} {Ω : Env} {i : Nat} {root root' n n₁ nv v_c v'_c : Value}
    {P π_l : PathElems} {vis_l : Bool} {ℓ : LoanId} {Α_c : BC.LftSet} {α₀ α_l : Lifetime}
    {α'_l : Option Lifetime} {τ_f : BC.Ty} {τs : List BC.Ty}
    (h : Env.RevealPayload D Δ G F Ω) (hl : Ω.lookup i = some root)
    (hvw : Env.VariantsWf D Δ Ω) (hr : Read root P n) (hw : Write root P nv root')
    (hP : (∀ x r, (BC.Binder.named x, r) ∈ Ω.outFrames.bindings → (Read r P n ∨ Read r P n₁) →
      ¬ r.VisibleAlong P) ∨ (n₁.IsContentContainer ∧ nv.IsContentContainer))
    (hml : Read root (P ++ PathElem.deref :: π_l) (.mutLoan vis_l ℓ α₀ α_l τ_f τs))
    (hwv : Write v_c π_l (.cyclicMutLoan vis_l ℓ Α_c α'_l τ_f τs) v'_c)
    (hα : BC.LftLe G α'_l (some α_l))
    (hn₁ : Write n [PathElem.deref] v'_c n₁) (hnc : n.childAt .deref = some v_c)
    (hn₁0 : n₁.childAt .deref = some v'_c)
    (hnv : ∀ e d, nv.childAt e = some d → e = .cycle ∧ d = v'_c)
    (hfs : n₁.forgetSourceAt .deref = none) (hhard : nv.hardInitLfts = ∅)
    (hsub : ∀ Α, BC.SubtypeM D Δ.toBC G Α .regular nv.toBC n₁.toBC) :
    Env.RevealPayload D Δ G F (Ω.update i root') := by
  have hcv : Read n [PathElem.deref] v_c := Read.cons_iff.mpr ⟨v_c, hnc, .base rfl rfl⟩
  have hwA : Write n (PathElem.deref :: π_l) (.cyclicMutLoan vis_l ℓ Α_c α'_l τ_f τs) n₁ := by
    have := Write.append hcv hwv hn₁
    simpa using this
  obtain ⟨root₁, hw₁⟩ := read_write_exists hr n₁
  have hwA' : Write root (P ++ PathElem.deref :: π_l) (.cyclicMutLoan vis_l ℓ Α_c α'_l τ_f τs)
      root₁ := Write.append hr hwA hw₁
  have hA := h.write_leaf hl (.inl hvw) hml hwA' (cml_toBC_le hα) (fun e => by cases e with | deref | loan | cycle | bot | var | field | ifThenElse => rfl)
    (by simp [Value.IsContentContainer])
    (fun _ ⟨a, ha, _⟩ => by simp [Value.hardInitLfts] at ha)
  have hl₁ : (Ω.update i root₁).lookup i = some root₁ := Env.lookup_update_self hl
  have hvis₁ : root₁.VisibleAlong P ↔ root.VisibleAlong P := Write.visibleAlong_iff hw₁ P
    (fun e S h' => by
      have := congrArg List.length h'
      simp at this)
  have hvn := (hvw.root hl).read hr
  have hv'c := hwv.variantsWf (hvn.child hnc) (.of_leaf (fun _ _ _ _ _ => nofun)
    (fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl))
  have hvw₁ : Env.VariantsWf D Δ (Ω.update i root₁) :=
    EnvWrite.variantsWf (π := ⟨i, P⟩) (.base hl hw₁ rfl) hvw (hn₁.variantsWf hvn hv'c)
  rw [← Env.update_update_same Ω i root₁]
  refine hA.relabel hl₁ hvw₁ hw₁.readback (Write.overwrite hw₁ hw) (fun x hm₁ => ?_) hsub hn₁0 hnv
    (fun _ => hfs) hhard
  rcases hP with hinv | hcont
  · left
    rcases Env.mem_outFrames_bindings_update Ω i root₁ _ hm₁ with hm | ⟨hr', w₀, hm₀, hlw⟩
    · exact hinv x root₁ hm (.inr hw₁.readback)
    · obtain rfl : w₀ = root := Option.some.inj (hlw.symm.trans hl)
      exact fun h₁ => hinv x w₀ hm₀ (.inl hr) (hvis₁.mp h₁)
  · exact .inr hcont

end BorrowCheck.LLBCA.Call

end
