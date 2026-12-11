module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.G1bInt368
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HidingShapesOrderA375
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HidingShapesFold76

@[expose] public section

/-! # V1-R4: G1b-INT's step S1 as a REAL, order-neutral step (round m375B)

Proof-only. Investigator m368I stated the corrected G1b row (`Env.G1bIntRow_m368I`, a typechecked
`def … : Prop` in `Tests/M368IG1bScratch.lean`, `reports/bc3-wI-m368.md` cp. 2) and argued its
Env assembly. This file proves it, for the three outcome forms of the future descent
(forgettability-ended, RightForget, index-free end rule):

* `Ty.LoanReplaceFP.allLifetimes_m375B`: a replacement by a node whose lifetimes satisfy a
  predicate keeps "every lifetime satisfies it" (validity of the retargeted header);
* `Value.FoldedSpineAlong.noVmlAlong_m375B` (a folded spine crosses no VML) and
  `Write.sig7_eq_m375B`: along a folded spine, writing a node with the same seven counts keeps
  the seven counts of the root (count-under-write for V1's key);
* `Env.g1bIntRowCore_m375B` (the Env assembly from G1b-INT's three BC facts), `Env.g1bIntNode_m375B`
  (the node's stored content check, future WF and validity), and the three outcome forms
  `Env.g1bIntRowRF_m375B` (RightForget), `Env.g1bIntRowTgt_m375B` (index-free end rule) and
* **`Env.g1bIntRow_m375B`**: at a current-frame fold field holding an activated reserved loan
  `N = ARL(α, τ_p, τ_c, β, τ_f, c)` at a loan-spine path, reached by the field descent through
  Subtype-ReservedLoan at the descent's index `Α'` (with the field's rebuild), the future descent
  `τ_f ≤ τ'_f` ending at `P₁` by a forgettability outcome and `C` the first index-free node below
  it: the header retarget `N ↦ ARL(α, τ_p, τ_c, β, τ''_f, c)`, `τ''_f = τ_f[P₁ ++ P₂ ↦ ⊥ C]`, is an
  `Env.FoldFieldRewriteAt_m109C` step that is a REAL step of class `rewriteAt` and **neutral for
  V1's 7-key** (`Env.NeutralA_m375B`). No `AlphaRetarget`, LENGTHEN or MATERIALIZE premise. -/

namespace BorrowCheck.BC

/-- **A replacement keeps a lifetime predicate** when the replacing node satisfies it. -/
theorem Ty.LoanReplaceFP.allLifetimes_m375B {Pr : Option LftVar → Prop} :
    ∀ {σ : Ty} {P : PathElems} {u w σ' : Ty}, Ty.LoanReplaceFP σ P u w σ' →
      σ.allLifetimes Pr → w.allLifetimes Pr → σ'.allLifetimes Pr := by
  intro σ P u w σ' h
  induction h with
  | nil => exact fun _ hw => hw
  | box _ ih =>
      intro hσ hw
      simp only [Ty.allLifetimes] at hσ ⊢
      exact ih hσ hw
  | @tuple τs i τ τ' u w P hg _ ih =>
      intro hσ hw
      simp only [Ty.allLifetimes] at hσ ⊢
      obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hg
      intro x hx
      rcases List.mem_or_eq_of_mem_set hx with hx | rfl
      · exact hσ x hx
      · exact ih (hσ _ (List.getElem_mem hi)) hw
  | @cons T n τs υs k υ υ' u w P hg _ ih =>
      intro hσ hw
      simp only [Ty.allLifetimes] at hσ ⊢
      obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.mp hg
      intro x hx
      rcases List.mem_or_eq_of_mem_set hx with hx | rfl
      · exact hσ x hx
      · exact ih (hσ _ (List.getElem_mem hk)) hw
  | mutBorrow _ ih =>
      intro hσ hw
      simp only [Ty.allLifetimes] at hσ ⊢
      exact ⟨hσ.1, hσ.2.1, ih hσ.2.2 hw⟩
  | mutLoan _ ih =>
      intro hσ hw
      simp only [Ty.allLifetimes] at hσ ⊢
      exact ⟨hσ.1, ih hσ.2 hw⟩
  | shrLoan _ ih =>
      intro hσ hw
      simp only [Ty.allLifetimes] at hσ ⊢
      exact ⟨hσ.1, ih hσ.2 hw⟩
  | ite0 _ ih =>
      intro hσ hw
      simp only [Ty.allLifetimes] at hσ ⊢
      exact ⟨ih hσ.1 hw, hσ.2⟩
  | ite1 _ ih =>
      intro hσ hw
      simp only [Ty.allLifetimes] at hσ ⊢
      exact ⟨hσ.1, ih hσ.2 hw⟩
  | @variants T τs V n υs k υ υ' u w P hl hg _ ih =>
      intro hσ hw
      simp only [Ty.allLifetimes] at hσ ⊢
      obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.mp hg
      intro ws hws x hx
      rcases List.mem_or_eq_of_mem_set hws with hws | hws
      · exact hσ ws hws x hx
      · obtain rfl := Option.some.inj hws
        rcases List.mem_or_eq_of_mem_set hx with hx | rfl
        · exact hσ υs (Variants.lookup_mem hl) x hx
        · exact ih (hσ υs (Variants.lookup_mem hl) _ (List.getElem_mem hk)) hw

end BorrowCheck.BC

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx}

/-- A folded spine crosses no virtual mutable loan. -/
theorem Value.FoldedSpineAlong.noVmlAlong_m375B {v : Value} {P : PathElems}
    (hsp : v.FoldedSpineAlong P) : v.NoVmlAlong P := by
  intro P₁ e P₂ x hP hx a b c τ l hxe
  subst hP hxe
  have h := Value.FoldedSpineAlong.suffix_m68D hsp hx
  simp [Value.FoldedSpineAlong] at h

/-- **Count-under-write for V1's key**: along a folded spine, writing a node with the same seven
    counts as the old one keeps the seven counts of the root. -/
theorem Write.sig7_eq_m375B {w w' nv old : Value} {P : PathElems} (hw : Write w P nv w')
    (hr : Read w P old) (hsp : w.FoldedSpineAlong P) (he : nv.sig7_m368I = old.sig7_m368I) :
    w'.sig7_m368I = w.sig7_m368I := by
  simp only [Value.sig7_m368I, Prod.mk.injEq] at he ⊢
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := he
  have e1 := hw.openMbCount_add hr hsp.var_bot_not_mem.2 hsp.noVmlAlong_m375B
  have e2 := hw.rlTrueCount_add hr
  have e3 := hw.openNodesP_eq_m92C hr h3
  have e4 := hw.openNodes_eq_m76D hr h4
  have e5 := hw.foldedCnt_add_m81D hr
  have e6 := hw.visShr_add_m81D hr
  have e7 := hw.openNodesA_eq_m375B hr h7
  exact ⟨by omega, by omega, e3, e4, by omega, by omega, e7⟩

/-- **G1b-INT's step S1, the Env assembly** (proved): at a current-frame fold field holding an
    activated reserved loan `N = ARL(α, τ_p, τ_c, β, τ_f, c)` at a loan-spine path, reached by the
    field descent through Subtype-ReservedLoan at the descent's index `Α'` (premises
    `hα hβ hp hc`, the field's rebuild `hreb` at `P`), and an intermediate future `τ''_f` with
    G1b-INT's three facts — (a) `τ_f ≤ τ''_f` and (c) `c.toBC ≤ mut_loan β τ''_f` at the ARL's own
    index, (b) `τ''_f ≤ τ'_f` at `Α'` — and well formed, compatible with `τ_f` and valid: the header
    retarget `N ↦ ARL(α, τ_p, τ_c, β, τ''_f, c)` is an `Env.FoldFieldRewriteAt_m109C` step of class
    `rewriteAt` (riders: the content and the children are kept) that keeps V1's key
    (`Value.sig7_hdr_m368I` lifted by `Write.sig7_eq_m375B`). The three outcome forms of the future
    descent supply (a)–(c): `Env.g1bIntRow_m375B` (forgettability-ended), `Env.g1bIntRowRF_m375B`
    (RightForget), `Env.g1bIntRowTgt_m375B` (index-free end rule). Round m493B: with the field's
    rebuild at `∅` under R10.3 (`hreb0`), for the step's R10.3 data (the four lemmas of this
    family have no caller). -/
theorem Env.g1bIntRowCore_m375B {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hs : Env.RealState_m68D D Δ Γ Ω) {i : Nat} {x : String} {root : Value} {Q : PathElems}
    {T : String} {n : Nat} {αs : List (Option Lifetime)} {θ₀ : BC.Ty} {τs : List BC.Ty}
    {vs : List Value} {ηs : List Lifetime} {φ : Bool} {k : Nat} (hk : k < vs.length)
    {P : PathElems} {α α' β β' : Option Lifetime} {τp τ'p τc τ'c τf τf' : BC.Ty} {c : Value}
    {Α' : BC.LftSet} {τf'' : BC.Ty}
    (hcur : i < Ω.curFrame.bindings.length) (hget : Ω.bindings[i]? = some (.named x, root))
    (hQ : root.FoldedSpineAlong Q)
    (hrK : Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs none φ))
    (hP : vs[k].LoanSpineAlong false P) (hrN : Read vs[k] P (.activatedResLoan α τp τc β τf c))
    (hα : BC.LftGe (Env.hctx Γ Ω) α α') (hβ : BC.LftLe (Env.hctx Γ Ω) β β')
    (hp : BC.Subtype D Δ.toBC (Env.hctx Γ Ω) ∅ τ'p τp)
    (hc : BC.Subtype D Δ.toBC (Env.hctx Γ Ω) (BC.LftSet.filterLe (Env.hctx Γ Ω) α Α') τc τ'c)
    (hreb : ∀ (w : Value) (f' : Value), Write vs[k] P w f' →
      BC.Subtype D Δ.toBC (Env.hctx Γ Ω) Α' w.toBC
        (.resLoan (BC.LftVar.ofOpt α') τ'p τ'c (BC.LftVar.ofOpt β') τf') →
      ∀ T_d, D.HasTypeDecl T T_d →
        ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
          BC.Subtype D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) f'.toBC
            (T_d.fieldTypesExists n αs τs (ηs.map some))[k])
    (hreb0 : Env.FoldedFieldsAtEmpty D Δ Γ [] Ω → ∀ (w : Value) (f' : Value),
      Write vs[k] P w f' →
      BC.Subtype D Δ.toBC (Env.hctx Γ Ω) Α' w.toBC
        (.resLoan (BC.LftVar.ofOpt α') τ'p τ'c (BC.LftVar.ofOpt β') τf') →
      ∀ T_d, D.HasTypeDecl T T_d →
        ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
          BC.Subtype D Δ.toBC (Env.hctx Γ Ω) ∅ f'.toBC
            (T_d.fieldTypesExists n αs τs (ηs.map some))[k])
    (ha : BC.Subtype D Δ.toBC (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) vs[k] P) τf τf'')
    (hb : BC.Subtype D Δ.toBC (Env.hctx Γ Ω) Α' τf'' τf')
    (hcc : BC.Subtype D Δ.toBC (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) vs[k] P) c.toBC
      (.mutLoan (BC.LftVar.ofOpt β) τf''))
    (hf''w : τf''.WellFormed D Δ.toBC) (hcomp : BC.Compat D τf τf'')
    (hf''v : τf''.ValidLifetimes (Env.hctx Γ Ω)) :
    ∃ Ω', Env.FoldFieldRewriteAt_m109C D Δ Γ (.activatedResLoan α τp τc β τf c)
        (.activatedResLoan α τp τc β τf'' c) Ω Ω' ∧
      Env.NeutralA_m375B Env.foldedCnt_m81D Env.visShr_m81D D Δ Γ Ω Ω' := by
  set Γh := Env.hctx Γ Ω
  set ΑN := Value.alphaAt Γh (Value.alphaAt Γh ∅ root Q) vs[k] P
  obtain ⟨hnwf, halN⟩ := Env.nestedNodeL_wf_m104D hs hget hQ hrK hk hP hrN
  unfold Value.WellFormed at hnwf
  obtain ⟨hdead, hhdr, hwfc, -⟩ := hnwf
  obtain ⟨hpc, hpf, hpw, hcw, -, hαc, hβc⟩ := BC.Ty.WellFormed.resLoan_iff.mp hhdr
  have hu_wf : (Value.activatedResLoan α τp τc β τf'' c).WellFormed D Δ Γh ΑN := by
    unfold Value.WellFormed
    refine ⟨hdead, BC.Ty.WellFormed.resLoan_iff.mpr ⟨hpc, hpf.trans hcomp, hpw, hcw, hf''w, hαc,
      hβc⟩, hwfc, ?_⟩
    simpa only [HasType, BC.LftVar.monadLift_eq_ofOpt] using hcc
  have hu_al : (Value.activatedResLoan α τp τc β τf'' c).AllValidLifetimes Γh := by
    obtain ⟨hva, hvβ, hvc, hvp, hvcc, -⟩ := halN
    unfold Value.AllValidLifetimes
    exact ⟨hva, hvβ, hvc, hvp, hvcc, hf''v⟩
  -- the LLBCα leaf at the node's own index
  have hleaf : Subtype D Δ Γh ΑN Ω.loanSet (.activatedResLoan α τp τc β τf c)
      (.activatedResLoan α τp τc β τf'' c) :=
    Subtype.g1bInt_leaf_m368I hdead ha hcc
  -- the writes
  obtain ⟨f', hwP⟩ := read_write_exists hrN (.activatedResLoan α τp τc β τf'' c)
  obtain ⟨out, hwK⟩ := read_write_exists hrK
    (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs none φ)
  -- the field re-check at the fold, by the field's rebuild at the descent's index
  have hfield : BC.Subtype D Δ.toBC Γh Α' (Value.activatedResLoan α τp τc β τf'' c).toBC
      (.resLoan (BC.LftVar.ofOpt α') τ'p τ'c (BC.LftVar.ofOpt β') τf') := by
    simpa only [Value.toBC, BC.LftVar.monadLift_eq_ofOpt] using
      BC.g1bInt_fieldNode_m368I hα hβ hp hc hb
  have hstep : Env.FoldFieldRewriteAt_m109C D Δ Γ (.activatedResLoan α τp τc β τf c)
      (.activatedResLoan α τp τc β τf'' c) Ω (Ω.update i out) :=
    ⟨i, x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, φ, k, hk, P, f', hcur, hget, hQ, hrK, hwK, hP,
      hrN, hwP, hleaf, hu_wf, hu_al, hreb _ f' hwP hfield, rfl⟩
  -- the class (riders: the content and the children are kept)
  have hcl : Env.RealStepClass_m75D D Δ Γ Ω (Ω.update i out) := by
    refine .rewriteAt hstep (fun {Γa} => ⟨fun h => by simpa [Value.AnchorsDead] using h,
      fun h => by simpa [Value.AnchorsContained] using h⟩)
      (fun r hr => by simpa [Value.resFalseLoans] using hr)
      ((Value.MbFoldBack_m119D.same (fun e => ?_) (fun _ _ _ _ _ _ he => by cases he)
        (fun _ _ _ _ _ _ _ _ he => by cases he) (fun _ _ he => by cases he)).toK_m126D _)
      (fun hff => Env.stepFF_of_write_m493B hk hget hrK hP hrN
        (Write.append hrK (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl rfl hwP) hwK) rfl
        (fun hN => by simpa only [Value.FFAR] using hN)
        fun f'' hwP'' T_d hT hk' => hreb0 hff _ f'' hwP'' hfield T_d hT hk')
    cases e with
    | loan => rfl
    | var | deref | bot | cycle | field | ifThenElse => rfl
  -- neutrality: the seven counts of the node, hence of the root, hence of the environment
  have hrAll : Read root (Q ++ .field k :: P) (.activatedResLoan α τp τc β τf c) :=
    hrK.append (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl hrN)
  have hwAll : Write root (Q ++ .field k :: P) (.activatedResLoan α τp τc β τf'' c) out :=
    Write.append hrK (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl rfl hwP) hwK
  have hsK : (Value.adt T n false (some (αs, θ₀)) τs vs ηs none φ).FoldedSpineAlong
      (.field k :: P) :=
    show ∃ v, vs[k]? = some v ∧ v.FoldedSpineAlong P from
      ⟨vs[k], List.getElem?_eq_getElem hk, Value.LoanSpineAlong.foldedSpine P hP⟩
  have hspAll : root.FoldedSpineAlong (Q ++ .field k :: P) :=
    (Value.FoldedSpineAlong.append_iff_tuD hrK).mpr ⟨hQ, hsK⟩
  have hsig : out.sig7_m368I = root.sig7_m368I :=
    hwAll.sig7_eq_m375B hrAll hspAll (Value.sig7_hdr_m368I α β τp τc τf τf'' c)
  exact ⟨Ω.update i out, hstep, hcl, Env.keyA_update_m375B hget hsig⟩

/-- The node's stored data: its content check at its own index, and its future well formed and
    valid. -/
theorem Env.g1bIntNode_m375B {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hs : Env.RealState_m68D D Δ Γ Ω) {i : Nat} {x : String} {root : Value} {Q : PathElems}
    {T : String} {n : Nat} {αs : List (Option Lifetime)} {θ₀ : BC.Ty} {τs : List BC.Ty}
    {vs : List Value} {ηs : List Lifetime} {φ : Bool} {k : Nat} (hk : k < vs.length)
    {P : PathElems} {α β : Option Lifetime} {τp τc τf : BC.Ty} {c : Value}
    (hget : Ω.bindings[i]? = some (.named x, root)) (hQ : root.FoldedSpineAlong Q)
    (hrK : Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs none φ))
    (hP : vs[k].LoanSpineAlong false P) (hrN : Read vs[k] P (.activatedResLoan α τp τc β τf c)) :
    BC.Subtype D Δ.toBC (Env.hctx Γ Ω)
        (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) vs[k] P) c.toBC
        (.mutLoan (BC.LftVar.ofOpt β) τf) ∧
      τf.WellFormed D Δ.toBC ∧ τf.ValidLifetimes (Env.hctx Γ Ω) := by
  obtain ⟨hnwf, halN⟩ := Env.nestedNodeL_wf_m104D hs hget hQ hrK hk hP hrN
  unfold Value.WellFormed at hnwf
  obtain ⟨-, hhdr, -, hty⟩ := hnwf
  obtain ⟨-, -, -, -, hfw, -, -⟩ := BC.Ty.WellFormed.resLoan_iff.mp hhdr
  obtain ⟨-, -, -, -, -, hvf⟩ := halN
  exact ⟨by simpa only [HasType, BC.LftVar.monadLift_eq_ofOpt] using hty, hfw, hvf⟩

/-- **G1b-INT's step S1 is a REAL step, neutral for V1's 7-key** (proved; m368I's
    `Env.G1bIntRow_m368I` for the forgettability-ended outcomes — Subtype-Bot,
    -MutableBorrow-Dead-Right, -SharedBorrow-Dead-Right, abstracted as `hJ`). A current-frame named
    binding, a fold `K` at the folded-spine path `Q`, its field `k` holding at the loan-spine path
    `P` an activated reserved loan `N = ARL(α, τ_p, τ_c, β, τ_f, c)`; the field descent reaches
    `N`'s view by Subtype-ReservedLoan at the descent's index `Α'` (premises `hα hβ hp hc`) with
    the field's rebuild `hreb` at `P`; inside the future the descent ends at `P₁` by a
    forgettability-ended outcome (`hJ`, `hfu`; rebuild `hrebf`), and `C` is the first index-free
    node below it (`hrep`, `hnmb`, `hC`). Then the header retarget
    `N ↦ ARL(α, τ_p, τ_c, β, τ''_f, c)`, `τ''_f = τ_f[P₁ ++ P₂ ↦ ⊥ C]`, is an
    `Env.FoldFieldRewriteAt_m109C` step, of class `rewriteAt`, keeping V1's key. -/
theorem Env.g1bIntRow_m375B {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hs : Env.RealState_m68D D Δ Γ Ω) {i : Nat} {x : String} {root : Value} {Q : PathElems}
    {T : String} {n : Nat} {αs : List (Option Lifetime)} {θ₀ : BC.Ty} {τs : List BC.Ty}
    {vs : List Value} {ηs : List Lifetime} {φ : Bool} {k : Nat} (hk : k < vs.length)
    {P : PathElems} {α α' β β' : Option Lifetime} {τp τ'p τc τ'c τf τf' : BC.Ty} {c : Value}
    {Α' : BC.LftSet} {P₁ P₂ : BC.PathElems} {u₁ tf C τf'' : BC.Ty}
    (hcur : i < Ω.curFrame.bindings.length) (hget : Ω.bindings[i]? = some (.named x, root))
    (hQ : root.FoldedSpineAlong Q)
    (hrK : Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs none φ))
    (hP : vs[k].LoanSpineAlong false P) (hrN : Read vs[k] P (.activatedResLoan α τp τc β τf c))
    (hα : BC.LftGe (Env.hctx Γ Ω) α α') (hβ : BC.LftLe (Env.hctx Γ Ω) β β')
    (hp : BC.Subtype D Δ.toBC (Env.hctx Γ Ω) ∅ τ'p τp)
    (hc : BC.Subtype D Δ.toBC (Env.hctx Γ Ω) (BC.LftSet.filterLe (Env.hctx Γ Ω) α Α') τc τ'c)
    (hreb : ∀ (w : Value) (f' : Value), Write vs[k] P w f' →
      BC.Subtype D Δ.toBC (Env.hctx Γ Ω) Α' w.toBC
        (.resLoan (BC.LftVar.ofOpt α') τ'p τ'c (BC.LftVar.ofOpt β') τf') →
      ∀ T_d, D.HasTypeDecl T T_d →
        ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
          BC.Subtype D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) f'.toBC
            (T_d.fieldTypesExists n αs τs (ηs.map some))[k])
    (hreb0 : Env.FoldedFieldsAtEmpty D Δ Γ [] Ω → ∀ (w : Value) (f' : Value),
      Write vs[k] P w f' →
      BC.Subtype D Δ.toBC (Env.hctx Γ Ω) Α' w.toBC
        (.resLoan (BC.LftVar.ofOpt α') τ'p τ'c (BC.LftVar.ofOpt β') τf') →
      ∀ T_d, D.HasTypeDecl T T_d →
        ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
          BC.Subtype D Δ.toBC (Env.hctx Γ Ω) ∅ f'.toBC
            (T_d.fieldTypesExists n αs τs (ηs.map some))[k])
    (hat : BC.Ty.LoanAtFP τf P₁ u₁)
    (hrebf : ∀ w σ', BC.Ty.LoanReplaceFP τf P₁ u₁ w σ' →
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Α' w tf →
        BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Α' σ' τf')
    (hJ : ∀ w, w.WellFormed D Δ.toBC → BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Α' false w →
      BC.Compat D u₁ w → BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Α' w tf)
    (hfu : BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Α' false u₁)
    (hrep : BC.Ty.LoanReplaceFP τf (P₁ ++ P₂) C (.bot C) τf'')
    (hnmb : ∀ (R₁ R₂ : BC.PathElems) (a : Option BC.LftVar) (p c' : BC.Ty),
      P₂ = R₁ ++ .deref :: R₂ → ¬ BC.Ty.LoanAtFP u₁ R₁ (.mutBorrow a p c'))
    (hC : ∀ Α, BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Α false C) :
    ∃ Ω', Env.FoldFieldRewriteAt_m109C D Δ Γ (.activatedResLoan α τp τc β τf c)
        (.activatedResLoan α τp τc β τf'' c) Ω Ω' ∧
      Env.NeutralA_m375B Env.foldedCnt_m81D Env.visShr_m81D D Δ Γ Ω Ω' := by
  have hD : D.WellFormed := hs.1.declsWf
  obtain ⟨hcont, hfw, hvf⟩ := Env.g1bIntNode_m375B hs hk hget hQ hrK hP hrN
  obtain ⟨ha, hb, hcc⟩ :=
    BC.g1bInt_forget_m368I hD hcont hfw hat hrebf hJ hfu hrep hnmb hC
  have hCw : C.WellFormed D Δ.toBC := hrep.loanAt_src_m368I.wellFormed hfw
  obtain ⟨hf''w, hcomp⟩ := hrep.wf_m348A hfw (BC.Ty.WellFormed.bot_iff.mpr hCw)
    (BC.Compat.bot rfl .refl).symm
  have hf''v : τf''.ValidLifetimes (Env.hctx Γ Ω) := by
    unfold BC.Ty.ValidLifetimes at hvf ⊢
    exact hrep.allLifetimes_m375B hvf (by simp [BC.Ty.allLifetimes])
  exact Env.g1bIntRowCore_m375B hs hk hcur hget hQ hrK hP hrN hα hβ hp hc hreb hreb0 ha
    hb.toSubtype
    hcc hf''w hcomp hf''v

/-- **G1b-INT's step S1 for the RightForget outcome** (proved): the future descent judged
    `u₁ ≤ mut_loan ρ Y` at `P₁` (`u₁ ≤ Y` in `kill ρ` at `Α'`, `u₁` forgettable inside), and
    `τ''_f := τ_f[P₁ ↦ mut_loan ρ u₁]` (`BC.g1bInt_rf_m368I`); the new loan layer's lifetimes valid
    (`hwv`). -/
theorem Env.g1bIntRowRF_m375B {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hs : Env.RealState_m68D D Δ Γ Ω) {i : Nat} {x : String} {root : Value} {Q : PathElems}
    {T : String} {n : Nat} {αs : List (Option Lifetime)} {θ₀ : BC.Ty} {τs : List BC.Ty}
    {vs : List Value} {ηs : List Lifetime} {φ : Bool} {k : Nat} (hk : k < vs.length)
    {P : PathElems} {α α' β β' ρ : Option Lifetime} {τp τ'p τc τ'c τf τf' : BC.Ty} {c : Value}
    {Α' : BC.LftSet} {P₁ : BC.PathElems} {u₁ Y τf'' : BC.Ty}
    (hcur : i < Ω.curFrame.bindings.length) (hget : Ω.bindings[i]? = some (.named x, root))
    (hQ : root.FoldedSpineAlong Q)
    (hrK : Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs none φ))
    (hP : vs[k].LoanSpineAlong false P) (hrN : Read vs[k] P (.activatedResLoan α τp τc β τf c))
    (hα : BC.LftGe (Env.hctx Γ Ω) α α') (hβ : BC.LftLe (Env.hctx Γ Ω) β β')
    (hp : BC.Subtype D Δ.toBC (Env.hctx Γ Ω) ∅ τ'p τp)
    (hc : BC.Subtype D Δ.toBC (Env.hctx Γ Ω) (BC.LftSet.filterLe (Env.hctx Γ Ω) α Α') τc τ'c)
    (hreb : ∀ (w : Value) (f' : Value), Write vs[k] P w f' →
      BC.Subtype D Δ.toBC (Env.hctx Γ Ω) Α' w.toBC
        (.resLoan (BC.LftVar.ofOpt α') τ'p τ'c (BC.LftVar.ofOpt β') τf') →
      ∀ T_d, D.HasTypeDecl T T_d →
        ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
          BC.Subtype D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) f'.toBC
            (T_d.fieldTypesExists n αs τs (ηs.map some))[k])
    (hreb0 : Env.FoldedFieldsAtEmpty D Δ Γ [] Ω → ∀ (w : Value) (f' : Value),
      Write vs[k] P w f' →
      BC.Subtype D Δ.toBC (Env.hctx Γ Ω) Α' w.toBC
        (.resLoan (BC.LftVar.ofOpt α') τ'p τ'c (BC.LftVar.ofOpt β') τf') →
      ∀ T_d, D.HasTypeDecl T T_d →
        ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
          BC.Subtype D Δ.toBC (Env.hctx Γ Ω) ∅ f'.toBC
            (T_d.fieldTypesExists n αs τs (ηs.map some))[k])
    (hat : BC.Ty.LoanAtFP τf P₁ u₁)
    (hrebf : ∀ w σ', BC.Ty.LoanReplaceFP τf P₁ u₁ w σ' →
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Α' w (.mutLoan (BC.LftVar.ofOpt ρ) Y) →
        BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Α' σ' τf')
    (hrf : BC.SubtypeTF D Δ.toBC ((Env.hctx Γ Ω).killOpt ρ) Α' u₁ Y)
    (hfi : BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Α' true u₁)
    (hrep : BC.Ty.LoanReplaceFP τf P₁ u₁ (.mutLoan (BC.LftVar.ofOpt ρ) u₁) τf'')
    (hwv : (BC.Ty.mutLoan (BC.LftVar.ofOpt ρ) u₁).ValidLifetimes (Env.hctx Γ Ω)) :
    ∃ Ω', Env.FoldFieldRewriteAt_m109C D Δ Γ (.activatedResLoan α τp τc β τf c)
        (.activatedResLoan α τp τc β τf'' c) Ω Ω' ∧
      Env.NeutralA_m375B Env.foldedCnt_m81D Env.visShr_m81D D Δ Γ Ω Ω' := by
  have hD : D.WellFormed := hs.1.declsWf
  obtain ⟨hcont, hfw, hvf⟩ := Env.g1bIntNode_m375B hs hk hget hQ hrK hP hrN
  obtain ⟨ha, hb, hcc⟩ := BC.g1bInt_rf_m368I hD hcont hfw hat hrebf hrf hfi hrep
  have hu₁ : u₁.WellFormed D Δ.toBC := hat.wellFormed hfw
  have hwml : (BC.Ty.mutLoan (BC.LftVar.ofOpt ρ) u₁).WellFormed D Δ.toBC :=
    BC.Ty.WellFormed.mutLoan (α := ρ) (by rw [BC.LftVar.monadLift_eq_ofOpt]) hu₁
  have hcuw : BC.Compat D u₁ (.mutLoan (BC.LftVar.ofOpt ρ) u₁) :=
    (BC.Compat.mutLoan (α := ρ) (by rw [BC.LftVar.monadLift_eq_ofOpt]) .refl).symm
  obtain ⟨hf''w, hcomp⟩ := hrep.wf_m348A hfw hwml hcuw
  have hf''v : τf''.ValidLifetimes (Env.hctx Γ Ω) := by
    unfold BC.Ty.ValidLifetimes at hvf hwv ⊢
    exact hrep.allLifetimes_m375B hvf hwv
  exact Env.g1bIntRowCore_m375B hs hk hcur hget hQ hrK hP hrN hα hβ hp hc hreb hreb0 ha
    hb.toSubtype
    hcc hf''w hcomp hf''v

/-- **G1b-INT's step S1 for an index-free end judgement** (proved): the future descent ended at
    `P₁` by a judgement `u₁ ≤ t` holding at every index (Subtype-ReservedLoan-Activate, …:
    `BC.resLoanActivate_anyIndex_m368I`), and `τ''_f := τ_f[P₁ ↦ t]` (`BC.g1bInt_tgt_m368I`); `t`
    well formed, compatible with `u₁` and valid. -/
theorem Env.g1bIntRowTgt_m375B {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hs : Env.RealState_m68D D Δ Γ Ω) {i : Nat} {x : String} {root : Value} {Q : PathElems}
    {T : String} {n : Nat} {αs : List (Option Lifetime)} {θ₀ : BC.Ty} {τs : List BC.Ty}
    {vs : List Value} {ηs : List Lifetime} {φ : Bool} {k : Nat} (hk : k < vs.length)
    {P : PathElems} {α α' β β' : Option Lifetime} {τp τ'p τc τ'c τf τf' : BC.Ty} {c : Value}
    {Α' : BC.LftSet} {P₁ : BC.PathElems} {u₁ t τf'' : BC.Ty}
    (hcur : i < Ω.curFrame.bindings.length) (hget : Ω.bindings[i]? = some (.named x, root))
    (hQ : root.FoldedSpineAlong Q)
    (hrK : Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs none φ))
    (hP : vs[k].LoanSpineAlong false P) (hrN : Read vs[k] P (.activatedResLoan α τp τc β τf c))
    (hα : BC.LftGe (Env.hctx Γ Ω) α α') (hβ : BC.LftLe (Env.hctx Γ Ω) β β')
    (hp : BC.Subtype D Δ.toBC (Env.hctx Γ Ω) ∅ τ'p τp)
    (hc : BC.Subtype D Δ.toBC (Env.hctx Γ Ω) (BC.LftSet.filterLe (Env.hctx Γ Ω) α Α') τc τ'c)
    (hreb : ∀ (w : Value) (f' : Value), Write vs[k] P w f' →
      BC.Subtype D Δ.toBC (Env.hctx Γ Ω) Α' w.toBC
        (.resLoan (BC.LftVar.ofOpt α') τ'p τ'c (BC.LftVar.ofOpt β') τf') →
      ∀ T_d, D.HasTypeDecl T T_d →
        ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
          BC.Subtype D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) f'.toBC
            (T_d.fieldTypesExists n αs τs (ηs.map some))[k])
    (hreb0 : Env.FoldedFieldsAtEmpty D Δ Γ [] Ω → ∀ (w : Value) (f' : Value),
      Write vs[k] P w f' →
      BC.Subtype D Δ.toBC (Env.hctx Γ Ω) Α' w.toBC
        (.resLoan (BC.LftVar.ofOpt α') τ'p τ'c (BC.LftVar.ofOpt β') τf') →
      ∀ T_d, D.HasTypeDecl T T_d →
        ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
          BC.Subtype D Δ.toBC (Env.hctx Γ Ω) ∅ f'.toBC
            (T_d.fieldTypesExists n αs τs (ηs.map some))[k])
    (hrebf : ∀ w σ', BC.Ty.LoanReplaceFP τf P₁ u₁ w σ' →
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Α' w t →
        BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Α' σ' τf')
    (hif : ∀ Α, BC.Subtype D Δ.toBC (Env.hctx Γ Ω) Α u₁ t) (htw : t.WellFormed D Δ.toBC)
    (hct : BC.Compat D u₁ t) (htv : t.ValidLifetimes (Env.hctx Γ Ω))
    (hrep : BC.Ty.LoanReplaceFP τf P₁ u₁ t τf'') :
    ∃ Ω', Env.FoldFieldRewriteAt_m109C D Δ Γ (.activatedResLoan α τp τc β τf c)
        (.activatedResLoan α τp τc β τf'' c) Ω Ω' ∧
      Env.NeutralA_m375B Env.foldedCnt_m81D Env.visShr_m81D D Δ Γ Ω Ω' := by
  have hD : D.WellFormed := hs.1.declsWf
  obtain ⟨hcont, hfw, hvf⟩ := Env.g1bIntNode_m375B hs hk hget hQ hrK hP hrN
  obtain ⟨ha, hb, hcc⟩ := BC.g1bInt_tgt_m368I hD hcont hfw hrebf hif htw hrep
  obtain ⟨hf''w, hcomp⟩ := hrep.wf_m348A hfw htw hct
  have hf''v : τf''.ValidLifetimes (Env.hctx Γ Ω) := by
    unfold BC.Ty.ValidLifetimes at hvf htv ⊢
    exact hrep.allLifetimes_m375B hvf htv
  exact Env.g1bIntRowCore_m375B hs hk hcur hget hQ hrK hP hrN hα hβ hp hc hreb hreb0 ha
    hb.toSubtype
    hcc hf''w hcomp hf''v

end BorrowCheck.LLBCA

end
