module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.G1bIntRow375

@[expose] public section

/-! # V1-R4: the in-content `⊥` row at an activated reserved loan, as a strict step (round m375B)

Proof-only (`reports/bc3-wI-m363.md` cp. 2, row table: "Subtype-Bot at `N₀` inside an ARL's content:
`N₀ ↦ ⊥(some N₀, τ_b)`, neutral on round m92C's six counts unless `N₀` holds an open MB"; attacker
`reports/bc3-wC-m365.md` A2: with `openNodesA` LAST the row is strict). The value-level burial is
lifted to the whole ARL by `Env.actContentRewrite_m363I` (class `toBCRewrite`, riders at the inner
node: the `⊥` wrap with one child), and the 7-key decreases:

* `Write.sig6_eq_m375B`: along a folded spine, writing a node with the same six counts keeps the
  six counts of the root;
* the node-level order `Value.sig7Lt_m375B` (V1's key on the seven counts of a value) and its
  lifts: to the environment (`Env.realLtA_update_lt_m375B`) and from an ARL to the root along a
  folded spine (`Write.sig7Lt_arl_m375B`: round m79C's and m72D's counts of an ARL are `0`);
* **`Env.arlContentRow_m375B`**: the generic in-content row — a node change `N₀ ↦ u₀` in the
  content of an ARL with `rewriteAt`'s riders at the node, the node-level leaf, the new node's
  well-formedness and validity, the content re-check, and a node-level decrease of the ARL — is
  one REAL step of class `toBCRewrite` lowering V1's 7-key; the count lemmas of its instances:
  `Value.arlWrap_sig7Lt_m375B` (`⊥` / WRAP-V of an MB-free node: 7th count),
  `Value.arlFirst_sig7Lt_m375B` (DR-F, wraps of a node holding an open borrow: 1st count),
  `Value.arlSecond_sig7Lt_m375B` (D-RES, ACT-LIFT: 2nd count);
* **`Env.arlBotRow_m375B`**: the `⊥` row as a strict step (the gap B1 closed at the step level);
* the ARB site: `Write.sig7Lt_lift_m375B` (a node-level decrease lifts through a write crossing no
  wrapper), `Value.sig7Lt_arb_m375B`, **`Env.arbContentRow_m375B`** (the generic in-content row at
  an ARB not inside an ARL's content), `Value.botWrap_sig7Lt_m375B` (below an ARB the `⊥` wrap of
  an MB-free node is strict at round m92C's 3rd count).

What remains of R4 is the descent producing these leaves at an activated drop
(`Value.ActDropA_m363I`, `HidDropA363.lean`): the site sum under `Env.FoldSite_m73D`'s interface,
the future-level dispatch of G1b-INT, and an ARB nested in an ARL's content (its row is the
ARL's). -/

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx}

/-- **Count-under-write for round m92C's six counts**: along a folded spine, writing a node with
    the same six counts as the old one keeps the six counts of the root. -/
theorem Write.sig6_eq_m375B {w w' nv old : Value} {P : PathElems} (hw : Write w P nv w')
    (hr : Read w P old) (hsp : w.FoldedSpineAlong P) (he : nv.sig6_m363I = old.sig6_m363I) :
    w'.sig6_m363I = w.sig6_m363I := by
  simp only [Value.sig6_m363I, Prod.mk.injEq] at he ⊢
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := he
  have e1 := hw.openMbCount_add hr hsp.var_bot_not_mem.2 hsp.noVmlAlong_m375B
  have e2 := hw.rlTrueCount_add hr
  have e3 := hw.openNodesP_eq_m92C hr h3
  have e4 := hw.openNodes_eq_m76D hr h4
  have e5 := hw.foldedCnt_add_m81D hr
  have e6 := hw.visShr_add_m81D hr
  exact ⟨by omega, by omega, e3, e4, by omega, by omega⟩

/-! ## The generic in-content row at an activated reserved loan -/

/-- Proof-only (round m375B): **the seven counts of a value, compared lexicographically** (V1's
    key at the node level). -/
def Value.sig7Lt_m375B (v' v : Value) : Prop :=
  Prod.Lex (· < ·) (Prod.Lex (· < ·) (Prod.Lex (· < ·) (Prod.Lex (· < ·)
    (Prod.Lex (· < ·) (Prod.Lex (· < ·) (· < ·)))))) v'.sig7_m368I v.sig7_m368I

theorem Value.sig7Lt_m375B.iff {v' v : Value} :
    Value.sig7Lt_m375B v' v ↔ v'.openMbCount < v.openMbCount ∨
      (v'.openMbCount = v.openMbCount ∧ (v'.rlTrueCount < v.rlTrueCount ∨
        (v'.rlTrueCount = v.rlTrueCount ∧
          (v'.openNodesP_m79C < v.openNodesP_m79C ∨
            (v'.openNodesP_m79C = v.openNodesP_m79C ∧
              (v'.openNodes_m72D < v.openNodes_m72D ∨
                (v'.openNodes_m72D = v.openNodes_m72D ∧
                  (v'.foldedCnt_m81D < v.foldedCnt_m81D ∨ (v'.foldedCnt_m81D = v.foldedCnt_m81D ∧
                    (v'.visShr_m81D < v.visShr_m81D ∨ (v'.visShr_m81D = v.visShr_m81D ∧
                      v'.openNodesA_m363I < v.openNodesA_m363I))))))))))) := by
  simp only [Value.sig7Lt_m375B, Value.sig7_m368I, Prod.lex_def]

/-- **A binding update whose new value is below the old one in V1's node-level order is strict for
    V1's order** (each environment count moves by the binding's change). -/
theorem Env.realLtA_update_lt_m375B {Ω : Env} {i : Nat} {b : BC.Binder} {root out : Value}
    (hget : Ω.bindings[i]? = some (b, root)) (hlt : Value.sig7Lt_m375B out root) :
    Env.realLtA_m375B Env.foldedCnt_m81D Env.visShr_m81D (Ω.update i out) Ω := by
  obtain ⟨e1, e2, e3, e4, e5, e6, e7⟩ := Env.counts_update_m375B (out := out) hget
  rw [Value.sig7Lt_m375B.iff] at hlt
  rw [Env.realLtA_m375B.iff]
  rcases hlt with h | ⟨h1, h | ⟨h2, h | ⟨h3, h | ⟨h4, h | ⟨h5, h | ⟨h6, h⟩⟩⟩⟩⟩⟩
  · exact .inl (by omega)
  · exact .inr ⟨by omega, .inl (by omega)⟩
  · exact .inr ⟨by omega, .inr ⟨by omega, .inl (by omega)⟩⟩
  · exact .inr ⟨by omega, .inr ⟨by omega, .inr ⟨by omega, .inl (by omega)⟩⟩⟩
  · exact .inr ⟨by omega, .inr ⟨by omega, .inr ⟨by omega, .inr ⟨by omega, .inl (by omega)⟩⟩⟩⟩
  · exact .inr ⟨by omega, .inr ⟨by omega, .inr ⟨by omega, .inr ⟨by omega,
      .inr ⟨by omega, .inl (by omega)⟩⟩⟩⟩⟩
  · exact .inr ⟨by omega, .inr ⟨by omega, .inr ⟨by omega, .inr ⟨by omega,
      .inr ⟨by omega, .inr ⟨by omega, by omega⟩⟩⟩⟩⟩⟩

/-- **An ARL-level decrease lifts to the root** along a folded spine: round m79C's and m72D's
    counts of an ARL are `0` (so the root's are kept whatever the content), the five others are
    additive along a folded spine. -/
theorem Write.sig7Lt_arl_m375B {root out : Value} {Q : PathElems} {α β : Option Lifetime}
    {τp τc τf : BC.Ty} {c c' : Value}
    (hwA : Write root Q (.activatedResLoan α τp τc β τf c') out)
    (hrA : Read root Q (.activatedResLoan α τp τc β τf c)) (hQ : root.FoldedSpineAlong Q)
    (hlt : Value.sig7Lt_m375B (.activatedResLoan α τp τc β τf c')
      (.activatedResLoan α τp τc β τf c)) :
    Value.sig7Lt_m375B out root := by
  have e1 := hwA.openMbCount_add hrA hQ.var_bot_not_mem.2 hQ.noVmlAlong_m375B
  have e2 := hwA.rlTrueCount_add hrA
  have e3 := hwA.openNodesP_eq_m92C hrA (by simp only [Value.openNodesP_m79C])
  have e4 := hwA.openNodes_eq_m76D hrA (by simp only [Value.openNodes_m72D])
  have e5 := hwA.foldedCnt_add_m81D hrA
  have e6 := hwA.visShr_add_m81D hrA
  have e7 := hwA.openNodesA_add_m375B hrA hQ
  rw [Value.sig7Lt_m375B.iff] at hlt ⊢
  simp only [Value.openNodesP_m79C, Value.openNodes_m72D, lt_self_iff_false, false_or,
    true_and] at hlt
  rcases hlt with h | ⟨h1, h | ⟨h2, h | ⟨h5, h | ⟨h6, h⟩⟩⟩⟩
  · exact .inl (by omega)
  · exact .inr ⟨by omega, .inl (by omega)⟩
  · exact .inr ⟨by omega, .inr ⟨by omega, .inr ⟨e3, .inr ⟨e4, .inl (by omega)⟩⟩⟩⟩
  · exact .inr ⟨by omega, .inr ⟨by omega, .inr ⟨e3, .inr ⟨e4, .inr ⟨by omega, .inl (by omega)⟩⟩⟩⟩⟩
  · exact .inr ⟨by omega, .inr ⟨by omega, .inr ⟨e3, .inr ⟨e4, .inr ⟨by omega,
      .inr ⟨by omega, by omega⟩⟩⟩⟩⟩⟩

/-- **The generic in-content row at an activated reserved loan** (proved): a node change
    `N₀ ↦ u₀` at a loan-spine path of the content of an ARL read at a current-frame folded-spine
    path, with `rewriteAt`'s riders at the node (anchors, unreserved loans, `MbFoldBackLeK`), the
    node-level leaf at the content's index and `Ω.loanSet`, the new node well formed and valid,
    every content written this way re-checked against the header's target, and the ARL with the
    new content below the old one in V1's node-level order: one REAL step of class `toBCRewrite`
    lowering V1's 7-key (round m493B: the node keeping R10.3, `hu₀`, gives the step's data). Instances: the `⊥` and WRAP-V wraps of an MB-free node (7th count:
    `Value.arlWrap_sig7Lt_m375B`), DR-F and every wrap of a node holding an open borrow (1st
    count: `Value.arlFirst_sig7Lt_m375B`), D-RES / ACT-LIFT (2nd count). -/
theorem Env.arlContentRow_m375B {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hs : Env.RealState_m68D D Δ Γ Ω) {i : Nat} {x : String} {root : Value}
    {Q P : PathElems} {α β : Option Lifetime} {τp τc τf : BC.Ty} {c N₀ u₀ : Value}
    (hcur : i < Ω.curFrame.bindings.length) (hget : Ω.bindings[i]? = some (.named x, root))
    (hQ : root.FoldedSpineAlong Q) (hrA : Read root Q (.activatedResLoan α τp τc β τf c))
    (hP : c.LoanSpineAlong false P) (hrN : Read c P N₀)
    (hleaf : Subtype D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) c P) Ω.loanSet N₀ u₀)
    (hxwf : u₀.WellFormed D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) c P))
    (hxal : u₀.AllValidLifetimes (Env.hctx Γ Ω))
    (hanc : ∀ {Γa : BC.LftCtx},
      (N₀.AnchorsDead Γa → u₀.AnchorsDead Γa) ∧ (N₀.AnchorsContained Γa → u₀.AnchorsContained Γa))
    (hkept : N₀.ResKept u₀) (hmb : Value.MbFoldBackLeK_m126D D Δ (Env.hctx Γ Ω) N₀ u₀)
    (hre : ∀ c', Write c P u₀ c' →
      BC.Subtype D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) c'.toBC
        (.mutLoan β τf))
    (hlt : ∀ c', Write c P u₀ c' →
      Value.sig7Lt_m375B (.activatedResLoan α τp τc β τf c') (.activatedResLoan α τp τc β τf c))
    (hu₀ : N₀.FFAR D Δ (Env.hctx Γ Ω) → u₀.FFAR D Δ (Env.hctx Γ Ω)) :
    Env.StepLtA_m375B Env.foldedCnt_m81D Env.visShr_m81D D Δ Γ Ω := by
  obtain ⟨c', hwP⟩ := read_write_exists hrN u₀
  obtain ⟨out, hwA, hstep⟩ := Env.actContentRewrite_m363I hs.1 hcur hget hQ hrA hP hrN hwP
    hleaf hxwf hxal (hre c' hwP)
  exact ⟨Ω.update i out, .single (.toBCRewrite hstep hanc hkept hmb
      fun _ => Env.viewKeptFF_arl_m493B hget hrA hwA hP hrN hwP hu₀),
    Env.realLtA_update_lt_m375B hget (hwA.sig7Lt_arl_m375B hrA hQ (hlt c' hwP))⟩

/-- **The wrap counts inside an ARL's content** (the `⊥` and WRAP-V rows of an MB-free node):
    a new node `u₀` with no open mutable borrow, the same `rlTrueCount`, `foldedCnt`, `visShr` as
    `N₀` and a lower 7th count — the ARL with the new content is below the old one. -/
theorem Value.arlWrap_sig7Lt_m375B {α β : Option Lifetime} {τp τc τf : BC.Ty}
    {c c' N₀ u₀ : Value} {P : PathElems} (hP : c.FoldedSpineAlong P) (hrN : Read c P N₀)
    (hwP : Write c P u₀ c') (hmb₀ : N₀.openMbCount = 0) (hmb : u₀.openMbCount = 0)
    (hrl : u₀.rlTrueCount = N₀.rlTrueCount) (hfc : u₀.foldedCnt_m81D = N₀.foldedCnt_m81D)
    (hvs : u₀.visShr_m81D = N₀.visShr_m81D) (hA : u₀.openNodesA_m363I < N₀.openNodesA_m363I) :
    Value.sig7Lt_m375B (.activatedResLoan α τp τc β τf c') (.activatedResLoan α τp τc β τf c) := by
  have e1 := hwP.openMbCount_add hrN hP.var_bot_not_mem.2 hP.noVmlAlong_m375B
  have e2 := hwP.rlTrueCount_add hrN
  have e5 := hwP.foldedCnt_add_m81D hrN
  have e6 := hwP.visShr_add_m81D hrN
  have e7 := hwP.openNodesA_add_m375B hrN hP
  rw [Value.sig7Lt_m375B.iff]
  simp only [Value.openMbCount, Value.rlTrueCount, Value.openNodesP_m79C, Value.openNodes_m72D,
    Value.foldedCnt_m81D, Value.visShr_m81D, Value.openNodesA_m363I]
  exact .inr ⟨by omega, .inr ⟨by omega, .inr ⟨trivial, .inr ⟨trivial, .inr ⟨by omega,
    .inr ⟨by omega, by omega⟩⟩⟩⟩⟩⟩

/-- **The first-count rows inside an ARL's content** (DR-F, and every wrap of a node holding an
    open mutable borrow): a new node with fewer open mutable borrows — the ARL with the new content
    is below the old one. -/
theorem Value.arlFirst_sig7Lt_m375B {α β : Option Lifetime} {τp τc τf : BC.Ty}
    {c c' N₀ u₀ : Value} {P : PathElems} (hP : c.FoldedSpineAlong P) (hrN : Read c P N₀)
    (hwP : Write c P u₀ c') (hmb : u₀.openMbCount < N₀.openMbCount) :
    Value.sig7Lt_m375B (.activatedResLoan α τp τc β τf c') (.activatedResLoan α τp τc β τf c) := by
  have e1 := hwP.openMbCount_add hrN hP.var_bot_not_mem.2 hP.noVmlAlong_m375B
  rw [Value.sig7Lt_m375B.iff]
  simp only [Value.openMbCount]
  exact .inl (by omega)

/-- **The second-count rows inside an ARL's content** (D-RES, ACT-LIFT): the same open mutable
    borrows and fewer live reservations. -/
theorem Value.arlSecond_sig7Lt_m375B {α β : Option Lifetime} {τp τc τf : BC.Ty}
    {c c' N₀ u₀ : Value} {P : PathElems} (hP : c.FoldedSpineAlong P) (hrN : Read c P N₀)
    (hwP : Write c P u₀ c') (hmb : u₀.openMbCount = N₀.openMbCount)
    (hrl : u₀.rlTrueCount < N₀.rlTrueCount) :
    Value.sig7Lt_m375B (.activatedResLoan α τp τc β τf c') (.activatedResLoan α τp τc β τf c) := by
  have e1 := hwP.openMbCount_add hrN hP.var_bot_not_mem.2 hP.noVmlAlong_m375B
  have e2 := hwP.rlTrueCount_add hrN
  rw [Value.sig7Lt_m375B.iff]
  simp only [Value.openMbCount, Value.rlTrueCount]
  exact .inr ⟨by omega, .inl (by omega)⟩

/-- **The in-content `⊥` row at an activated reserved loan is a strict step of V1's order**
    (proved; the gap B1 closed): at a current-frame named binding, an ARL read at the folded-spine
    path `Q` (visible or in a fold), a loan-spine path `P` of its content to an MB-free non-wrapper
    node `N₀`, the leaf `N₀ ≤ ⊥(some N₀, τ_b)` (Subtype-Bot) at the content's index and
    `Ω.loanSet`, the new node well formed and valid there, and every content written this way
    re-checked against the header's target `mut_loan β τ_f` at the node's index: one REAL step of
    class `toBCRewrite` lowering `Env.realLtA_m375B` (six counts kept, `openNodesA` lowered) —
    `Env.arlContentRow_m375B` with the wrap rider and `Value.arlWrap_sig7Lt_m375B`. -/
theorem Env.arlBotRow_m375B {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hs : Env.RealState_m68D D Δ Γ Ω) {i : Nat} {x : String} {root : Value}
    {Q P : PathElems} {α β : Option Lifetime} {τp τc τf τb : BC.Ty} {c N₀ : Value}
    (hcur : i < Ω.curFrame.bindings.length) (hget : Ω.bindings[i]? = some (.named x, root))
    (hQ : root.FoldedSpineAlong Q) (hrA : Read root Q (.activatedResLoan α τp τc β τf c))
    (hP : c.LoanSpineAlong false P) (hrN : Read c P N₀)
    (hleaf : Subtype D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) c P) Ω.loanSet N₀
      (.bot (some N₀) τb))
    (hxwf : (Value.bot (some N₀) τb).WellFormed D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) c P))
    (hxal : (Value.bot (some N₀) τb).AllValidLifetimes (Env.hctx Γ Ω))
    (hre : ∀ c', Write c P (.bot (some N₀) τb) c' →
      BC.Subtype D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) c'.toBC
        (.mutLoan β τf))
    (hmb : N₀.openMbCount = 0) (hnw : ¬ N₀.IsWrapA_m375B) :
    Env.StepLtA_m375B Env.foldedCnt_m81D Env.visShr_m81D D Δ Γ Ω := by
  refine Env.arlContentRow_m375B hs hcur hget hQ hrA hP hrN hleaf hxwf hxal
    (fun {Γa} => ⟨fun _ => by simp [Value.AnchorsDead],
      fun h => by simpa [Value.AnchorsContained] using h⟩)
    (fun r hr => by simpa [Value.resFalseLoans] using hr)
    ((Value.MbFoldBack_m119D.wrap (e₀ := .bot) (fun e c => ?_)
      (fun _ _ _ _ _ _ he => by cases he) (fun _ _ he => by cases he)).toK_m126D _)
    hre (fun c' hwP => Value.arlWrap_sig7Lt_m375B (hP.foldedSpine P) hrN hwP hmb
      (by simp [Value.openMbCount]) (by simp [Value.rlTrueCount])
      (by simp [Value.foldedCnt_m81D]) (by simp [Value.visShr_m81D])
      (by
        have := Value.openNodesA_pos_m375B hnw
        simp only [Value.openNodesA_m363I]
        exact this))
    (fun hN => by simpa only [Value.FFAR] using hN)
  cases e with
  | bot => simp [Value.childAt, eq_comm]
  | var | deref | loan | cycle | field | ifThenElse => simp [Value.childAt]

/-! ## The generic in-content row at an activated reserved borrow -/

/-- **A node-level decrease lifts through a write crossing no wrapper** (all seven counts are
    additive along a folded spine with no VML / ARL strictly above the written node). -/
theorem Write.sig7Lt_lift_m375B {w w' nv old : Value} {P : PathElems} (hw : Write w P nv w')
    (hr : Read w P old) (hsp : w.FoldedSpineAlong P) (hnw : w.NoWrapAlong_m72D P)
    (hlt : Value.sig7Lt_m375B nv old) : Value.sig7Lt_m375B w' w := by
  have e1 := hw.openMbCount_add hr hsp.var_bot_not_mem.2 hsp.noVmlAlong_m375B
  have e2 := hw.rlTrueCount_add hr
  have e3 := hw.openNodesP_add_m79C hr hnw hsp.var_bot_not_mem.2
  have e4 := hw.openNodes_add_m72D hr hnw
  have e5 := hw.foldedCnt_add_m81D hr
  have e6 := hw.visShr_add_m81D hr
  have e7 := hw.openNodesA_add_m375B hr hsp
  rw [Value.sig7Lt_m375B.iff] at hlt ⊢
  rcases hlt with h | ⟨h1, h | ⟨h2, h | ⟨h3, h | ⟨h4, h | ⟨h5, h | ⟨h6, h⟩⟩⟩⟩⟩⟩
  · exact .inl (by omega)
  · exact .inr ⟨by omega, .inl (by omega)⟩
  · exact .inr ⟨by omega, .inr ⟨by omega, .inl (by omega)⟩⟩
  · exact .inr ⟨by omega, .inr ⟨by omega, .inr ⟨by omega, .inl (by omega)⟩⟩⟩
  · exact .inr ⟨by omega, .inr ⟨by omega, .inr ⟨by omega, .inr ⟨by omega, .inl (by omega)⟩⟩⟩⟩
  · exact .inr ⟨by omega, .inr ⟨by omega, .inr ⟨by omega, .inr ⟨by omega,
      .inr ⟨by omega, .inl (by omega)⟩⟩⟩⟩⟩
  · exact .inr ⟨by omega, .inr ⟨by omega, .inr ⟨by omega, .inr ⟨by omega,
      .inr ⟨by omega, .inr ⟨by omega, by omega⟩⟩⟩⟩⟩⟩

/-- An activated reserved borrow is no wrapper of any count: a decrease of its content is one of
    the node. -/
theorem Value.sig7Lt_arb_m375B {α β : Option Lifetime} {τp τf : BC.Ty} {c c' : Value}
    (hlt : Value.sig7Lt_m375B c' c) :
    Value.sig7Lt_m375B (.activatedResBorrow α τp β τf c') (.activatedResBorrow α τp β τf c) := by
  rw [Value.sig7Lt_m375B.iff] at hlt ⊢
  simp only [Value.openMbCount, Value.rlTrueCount, Value.openNodesP_m79C, Value.openNodes_m72D,
    Value.foldedCnt_m81D, Value.visShr_m81D, Value.openNodesA_m363I]
  rcases hlt with h | ⟨h1, h | ⟨h2, h | ⟨h3, h | ⟨h4, h | ⟨h5, h | ⟨h6, h⟩⟩⟩⟩⟩⟩
  · exact .inl (by omega)
  · exact .inr ⟨by omega, .inl (by omega)⟩
  · exact .inr ⟨by omega, .inr ⟨by omega, .inl (by omega)⟩⟩
  · exact .inr ⟨by omega, .inr ⟨by omega, .inr ⟨by omega, .inl (by omega)⟩⟩⟩
  · exact .inr ⟨by omega, .inr ⟨by omega, .inr ⟨by omega, .inr ⟨by omega, .inl (by omega)⟩⟩⟩⟩
  · exact .inr ⟨by omega, .inr ⟨by omega, .inr ⟨by omega, .inr ⟨by omega,
      .inr ⟨by omega, .inl (by omega)⟩⟩⟩⟩⟩
  · exact .inr ⟨by omega, .inr ⟨by omega, .inr ⟨by omega, .inr ⟨by omega,
      .inr ⟨by omega, .inr ⟨by omega, by omega⟩⟩⟩⟩⟩⟩

/-- **The generic in-content row at an activated reserved borrow** (proved): a node change
    `N₀ ↦ u₀` at a loan-spine path of the content of an ARB read at a current-frame folded-spine
    path crossing no wrapper (`NoWrapAlong_m72D`: the ARB is not inside an ARL's content — that
    nested case is the ARL's site), the path inside the content crossing no wrapper either (the
    ARB is the innermost site), with `rewriteAt`'s riders at the node, the node-level leaf, the
    new node well formed and valid, every content written this way re-checked against the
    header's target `&β mut (τ_f | τ_p)`, and `u₀` below `N₀` in V1's node-level order: one REAL
    step of class `toBCRewrite` lowering V1's 7-key. Below an ARB the `⊥` wrap is already strict
    for round m92C's 3rd count (`Value.openNodesP_arb_botWrap_m363I`;
    `Value.botWrap_sig7Lt_m375B`). Round m493B: the node keeping R10.3 (`hu₀`) gives the step's
    data. -/
theorem Env.arbContentRow_m375B {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hs : Env.RealState_m68D D Δ Γ Ω) {i : Nat} {x : String} {root : Value}
    {Q P : PathElems} {α β : Option Lifetime} {τp τf : BC.Ty} {c N₀ u₀ : Value}
    (hcur : i < Ω.curFrame.bindings.length) (hget : Ω.bindings[i]? = some (.named x, root))
    (hQ : root.FoldedSpineAlong Q) (hQw : root.NoWrapAlong_m72D Q)
    (hrA : Read root Q (.activatedResBorrow α τp β τf c))
    (hP : c.LoanSpineAlong false P) (hPw : c.NoWrapAlong_m72D P) (hrN : Read c P N₀)
    (hleaf : Subtype D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) c P) Ω.loanSet N₀ u₀)
    (hxwf : u₀.WellFormed D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) c P))
    (hxal : u₀.AllValidLifetimes (Env.hctx Γ Ω))
    (hanc : ∀ {Γa : BC.LftCtx},
      (N₀.AnchorsDead Γa → u₀.AnchorsDead Γa) ∧ (N₀.AnchorsContained Γa → u₀.AnchorsContained Γa))
    (hkept : N₀.ResKept u₀) (hmb : Value.MbFoldBackLeK_m126D D Δ (Env.hctx Γ Ω) N₀ u₀)
    (hre : ∀ c', Write c P u₀ c' →
      BC.Subtype D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) c'.toBC
        (.mutBorrow β τf τp))
    (hlt : Value.sig7Lt_m375B u₀ N₀)
    (hu₀ : N₀.FFAR D Δ (Env.hctx Γ Ω) → u₀.FFAR D Δ (Env.hctx Γ Ω)) :
    Env.StepLtA_m375B Env.foldedCnt_m81D Env.visShr_m81D D Δ Γ Ω := by
  obtain ⟨c', hwP⟩ := read_write_exists hrN u₀
  obtain ⟨out, hwA, hstep⟩ := Env.actContentRewriteB_m375B hs.1 hcur hget hQ hrA hP hrN hwP
    hleaf hxwf hxal (hre c' hwP)
  have hc : Value.sig7Lt_m375B c' c := hwP.sig7Lt_lift_m375B hrN (hP.foldedSpine P) hPw hlt
  exact ⟨Ω.update i out, .single (.toBCRewrite hstep hanc hkept hmb
      fun _ => Env.viewKeptFF_arb_m493B hget hrA hwA hP hrN hwP hu₀),
    Env.realLtA_update_lt_m375B hget
      (hwA.sig7Lt_lift_m375B hrA hQ hQw (Value.sig7Lt_arb_m375B hc))⟩

/-- **The `⊥` wrap of an MB-free non-wrapper node is a node-level decrease** (round m92C's 3rd
    count: a `⊥(some _)` node counts `0`). -/
theorem Value.botWrap_sig7Lt_m375B {N₀ : Value} {τb : BC.Ty} (hmb : N₀.openMbCount = 0)
    (hnw : ¬ N₀.IsWrapP_m79C) : Value.sig7Lt_m375B (.bot (some N₀) τb) N₀ := by
  have hpos := Value.openNodesP_pos_m79C hnw
  rw [Value.sig7Lt_m375B.iff]
  simp only [Value.openMbCount, Value.rlTrueCount, Value.openNodesP_m79C, hmb]
  exact .inr ⟨trivial, .inr ⟨trivial, .inl hpos⟩⟩

end BorrowCheck.LLBCA

end
