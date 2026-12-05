module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldPassRelaxDeadDR581

/-!
# WRAP-K / WRAP-BOX at an (LS1) level of the pass's chain walk (round m588A)

`reports/bc3-wA-m588.md`. The (LS1) exit of the pass's loan-spine chain walk through reservations
(`fold_pass_chainAtLR_m527B`, `Reorg/FoldPassRun.lean`) is taken when the field descent of `K₀`'s
field ends by Subtype-Bot / Dead-Right at a node `N` ABOVE the nested unanchored fold `K`, with no
mutable borrow on `N`'s `SLPathFP` continuation. m527B did not port WRAP-K through reservations
(its report: "Not ported: NUNFOLD and WRAP-K through reservations"); m582A ported it on the
ACTIVATED side only (`Env.actWrapKCandW_m582A`). This file is the fold-field twin:

* `Env.foldWrapKCandW_m588A` — WRAP-K (the `⊥`-wrap of `K` itself, index-free by
  `BC.Forgettable.adtIndexFree_m464I`) or WRAP-BOX (`BC.Forgettable.box_anyIndex_m476A`) through
  live reservations (a live reservation on `N`'s segment forces a box above it), by
  `Env.wrapIdxCoreW_m518B`; left: a one-constructor existential-free struct below no box. Round
  m589A: moved (name kept) to `EndLifetimes/FoldWrapKW589.lean`, below `ExitLive.lean`, whose
  loan-spine chain walk uses it too.
* **`fold_pass_ls1WrapK_m588A`** — every (LS1) level (`Env.LS1RAt_m576F`) is an X6 candidate
  (`Env.FoldCurBotWrap_m326A`) or a NUNFOLD candidate (`Env.UnfoldCand_m533B`). No index is read,
  no header is chosen: the index gap of `reports/bc3-wI-m576.md` cp. 2 (a visible live shared loan
  between `N` and `K`, which blocks the X6 wrap of `N`) lies ABOVE `K`.
* `Env.ChainLeftLRS1R_m576F.wrapK_m588A`, `Env.RelaxDeadLeftC_m581B.wrapK_m588A` — the
  consequences for the (LS1) leftover and the first disjunct of R1.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx} {Δ : TyVarCtx}

/-- **Every (LS1) level is an X6 or a NUNFOLD candidate** (round m588A): at an (LS1) level of the
    pass's chain walk with its rebuild (`Env.LS1RAt_m576F`; current frame), the nested fold `K` is
    either existential-free — a NUNFOLD candidate `Env.UnfoldCand_m533B` — or HIDING, hence not a
    one-constructor existential-free struct (`BC.TypeDecl.notStruct_of_hiding_m576F`), and then
    `Env.foldWrapKCandW_m588A` gives WRAP-K or WRAP-BOX, an X6 candidate
    (`Env.FoldWrapCandR_m230I.curBotWrap_m518B`). No header, no index, no field type of `K` is read. -/
theorem fold_pass_ls1WrapK_m588A {Γ₀ : BC.LftCtx} {Ω : Env}
    (hinv : Env.SimInvariant D Δ Γ₀ [] Ω) {π_b : Path} {x : String} {root : Value}
    (hcur : π_b.pos < Ω.curFrame.bindings.length)
    (hget : Ω.bindings[π_b.pos]? = some (.named x, root))
    {Q₀ R S₁ : PathElems} {k₀ : Nat} {T₀ : String} {n₀ : Nat} {αs₀ : List (Option Lifetime)}
    {θ₀ : BC.Ty} {τs₀ : List BC.Ty} {vs₀ : List Value} {ηs₀ : List Lifetime} {φ₀ : Bool}
    {f₀ : Value} {T_d₀ : BC.TypeDecl} {τ₀ : BC.Ty} {k : Nat} {T : String} {n : Nat}
    {αs : List (Option Lifetime)} {θ : BC.Ty} {τs : List BC.Ty} {vs : List Value}
    {ηs : List Lifetime} {φ : Bool} {f : Value} {R₁ R₂ : PathElems} {N : Value} {t : BC.Ty}
    {Α' : BC.LftSet}
    (hat : Env.LS1RAt_m576F D Δ Γ₀ Ω root π_b Q₀ R S₁ k₀ T₀ n₀ αs₀ θ₀ τs₀ vs₀ ηs₀ φ₀ f₀ T_d₀ τ₀ k
      T n αs θ τs vs ηs φ f R₁ R₂ N t Α') :
    Env.FoldCurBotWrap_m326A D Δ Γ₀ Ω root π_b ∨ Env.UnfoldCand_m533B D Ω := by
  obtain ⟨hP, hK₀, hpa₀, hf₀, hT₀, hτ₀, hR, hK, -, -, hRe, hrN, hj, hsh, hno, hrb⟩ := hat
  have hcons : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
  have hwf : Env.WellFormedAndLive D Δ Γ₀ Ω := hcons ▸ hinv.core.wellFormedAndLive
  have hhw : Env.HiddenWf Γ₀ Ω := hcons ▸ hinv.hiddenWf
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hQ₀ : root.FoldedSpineAlong Q₀ := Value.PinAlong.foldedSpine Q₀ hpa₀
  obtain ⟨hk₀, rfl⟩ := List.getElem?_eq_some_iff.mp hf₀
  obtain ⟨hk₀', hτ₀'⟩ := List.getElem?_eq_some_iff.mp hτ₀
  subst hτ₀'
  /- `K`'s declaration, and the NUNFOLD candidate at an existential-free `K` -/
  have hwfK₀ := Value.WellFormed.read_at_spine hK₀ (hwf.bindingsWf _ hmem) hQ₀
  have hKspine : (Value.adt T₀ n₀ false (some (αs₀, θ₀)) τs₀ vs₀ ηs₀ none φ₀).FoldedSpineAlong
      (.field k₀ :: R) :=
    ⟨vs₀[k₀], List.getElem?_eq_getElem hk₀, Value.LoanSpineAlong.foldedSpine R hR⟩
  have hwfK := Value.WellFormed.read_at_spine
    (Read.cons_iff.mpr ⟨vs₀[k₀], by simp [Value.childAt, hk₀], hK⟩) hwfK₀ hKspine
  obtain ⟨T_d, hT, -, -, -, hn, -, hηs, -⟩ := id hwfK
  by_cases hex : T_d.ctorExists n = []
  · obtain ⟨hlen, -⟩ := hηs rfl
    rw [hex] at hlen
    obtain rfl : ηs = [] := List.eq_nil_of_length_eq_zero hlen
    exact .inr ⟨π_b.pos, x, root, Q₀, R, k₀, T₀, n₀, αs₀, θ₀, τs₀, vs₀, ηs₀, φ₀, hk₀, T, n, αs, θ,
      τs, vs, φ, T_d, hcur, hget, hQ₀, hK₀, hR, hK, hT, hex⟩
  have hns := BC.TypeDecl.notStruct_of_hiding_m576F (n := n) (T_d := T_d) hn hex
  /- WRAP-K / WRAP-BOX on `N`'s segment `R₂` -/
  subst hRe
  have hls₁ : vs₀[k₀].LoanSpineAlong false R₁ := Value.LoanSpineAlong.prefix_m518B hR
  have hls₂ : N.LoanSpineAlong false R₂ := Value.LoanSpineAlong.suffix_m518B R₁ hR hrN
  have hrX : Read N R₂ (.adt T n false (some (αs, θ)) τs vs ηs none φ) := by
    obtain ⟨N₁, hN₁, hN₁K⟩ := hK.split
    cases Read.det hN₁ hrN
    exact hN₁K
  rcases Env.foldWrapKCandW_m588A (U := .field k :: S₁) hwf hhw hget hQ₀ hK₀
      (List.getElem?_eq_getElem hk₀) hls₁ hrN hls₂ hrX hT hT₀ hk₀' hj hsh hrb hno with
    ⟨Rm, R₃, c₀, τ_b, f', hR₂, hcand⟩ | ⟨h1, h0, -⟩
  · refine .inl (Env.FoldWrapCandR_m230I.curBotWrap_m518B (S := R₃ ++ .field k :: S₁) hcur ?_ hK₀
      (List.getElem?_eq_getElem hk₀) hcand)
    rw [hP, hR₂]
    simp only [List.append_assoc]
  · exact (hns ⟨h1, h0⟩).elim

/-- **The (LS1) leftover has no leftover** (round m588A): the rebuild-carrying (LS1) leftover
    `Env.ChainLeftLRS1R_m576F` of the pass walk (current frame) is an X6 or a NUNFOLD candidate at
    the SAME state. This is the drop-in for `fold_pass_ls1Chain_m581B` at the (LS1) exit of
    `fold_pass_chainAtLR_m527B`: X6 ↦ `.done … (.inr (.inr (.inr (.inl hbw))))`, NUNFOLD ↦ the
    walk's `UnfoldCand` leftover (refuted at the residue by `hnUF`); the walk's
    `Env.RelaxDeadLeftC_m581B` leftover (R1 of `Env.PassResLeft_m583`) is then never produced. -/
theorem Env.ChainLeftLRS1R_m576F.wrapK_m588A {Γ₀ : BC.LftCtx} {Ω : Env}
    (hinv : Env.SimInvariant D Δ Γ₀ [] Ω) {π_b : Path} {x : String} {root : Value}
    (hcur : π_b.pos < Ω.curFrame.bindings.length)
    (hget : Ω.bindings[π_b.pos]? = some (.named x, root))
    (h : Env.ChainLeftLRS1R_m576F D Δ Γ₀ Ω root π_b) :
    Env.FoldCurBotWrap_m326A D Δ Γ₀ Ω root π_b ∨ Env.UnfoldCand_m533B D Ω := by
  obtain ⟨Q₀, R, S₁, k₀, T₀, n₀, αs₀, θ₀, τs₀, vs₀, ηs₀, φ₀, f₀, T_d₀, τ₀, k, T, n, αs, θ, τs,
    vs, ηs, φ, f, R₁, R₂, N, t, Α', hat⟩ := h
  exact fold_pass_ls1WrapK_m588A hinv hcur hget hat

/-- **R1's level disjunct is an X6 or a NUNFOLD candidate** (round m588A): the first disjunct of
    `Env.RelaxDeadLeftC_m581B` (an (LS1) level with no RELAX-DEAD / DR-FIELD header) carries an
    `Env.LS1RAt_m576F`, so `fold_pass_ls1WrapK_m588A` applies whatever the header classes; the
    second disjunct `Env.DeepImgAt_m581B` is returned as is (it is produced only BELOW an (LS1)
    level by `fold_pass_ls1Deep_m581B`, which the WRAP-K exit never reaches). -/
theorem Env.RelaxDeadLeftC_m581B.wrapK_m588A {Γ₀ : BC.LftCtx} {Ω : Env}
    (hinv : Env.SimInvariant D Δ Γ₀ [] Ω) {π_b : Path} {x : String} {root nM : Value}
    (hcur : π_b.pos < Ω.curFrame.bindings.length)
    (hget : Ω.bindings[π_b.pos]? = some (.named x, root))
    (h : Env.RelaxDeadLeftC_m581B D Δ Γ₀ Ω root π_b nM) :
    Env.FoldCurBotWrap_m326A D Δ Γ₀ Ω root π_b ∨ Env.UnfoldCand_m533B D Ω ∨
      Env.DeepImgAt_m581B D Δ Γ₀ Ω root π_b := by
  rcases h with ⟨Q₀, R, S₁, k₀, T₀, n₀, αs₀, θ₀, τs₀, vs₀, ηs₀, φ₀, f₀, T_d₀, τ₀, k, T, n, αs, θ,
    τs, vs, ηs, φ, f, R₁, R₂, N, t, Α', hat, -, -, -⟩ | himg
  · rcases fold_pass_ls1WrapK_m588A hinv hcur hget hat with hbw | huf
    · exact .inl hbw
    · exact .inr (.inl huf)
  · exact .inr (.inr himg)

end BorrowCheck.LLBCA

end
