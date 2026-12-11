module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.TrackedUncrossableDEndPhase
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.SpineFixedD
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.SlotSafeDef328

@[expose] public section

/-! # E1 landing half: the give-backs of the End phase (proof layer)

Round 44 (`reports/bc3-w1-r44.md`; `reports/bc3-inv-held.md` §C, `reports/bc3-atk-held.md`). The
landing half of `Env.P3D` (`Env.OuterLoansLandedD`) across a give-back of the End phase, for every
family `Φ`: the value given back arrives at the slot of a mutable loan whose initial lifetime
dies; the slot is landed by a chain-free disjunct (`Env.DyingOuterLanded`, threaded along the End
run from `loans_landed`'s outer disjunct), so every loan arriving below it is landed too:

* off-spine, or inside an activated reserved loan's content, as the slot;
* deep below `⊥` as the slot, re-routing the landing walk at the slot itself when it reaches `⊥`
  there (G-SLOT, `Value.BelowBotD.write_slot_tuD`).

The walk kit first. -/

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx}

/-! ### Landing walks reaching `⊥` -/

/-- **A landing walk reaching `⊥` extends along any path**: below a `⊥` type every path reaches
    `⊥` (`botBelow`). -/
theorem Value.StructAtD.extend_bot_tuD {v : Value} {τ u : BC.Ty} {S : PathElems}
    (h : Value.StructAtD D true v τ S u) :
    ∀ {A : BC.Ty}, u = .bot A → ∀ T, Value.StructAtD D true v τ (S ++ T) u := by
  induction h with
  | nil =>
      intro A hu T
      subst hu
      exact .botBelow rfl
  | tyIte hlt _ _ ih₀ ih₁ =>
      intro A hu T
      exact .tyIte hlt (ih₀ rfl T) (ih₁ rfl T)
  | botBelow hlt =>
      intro A hu T
      exact .botBelow hlt
  | tyMutLoan hlt _ ih =>
      intro A hu T
      exact .tyMutLoan hlt (ih hu T)
  | tyShrLoan hlt _ ih =>
      intro A hu T
      exact .tyShrLoan hlt (ih hu T)
  | tyMutLoanE _ ih =>
      intro A hu T
      exact .tyMutLoanE (ih hu T)
  | tyShrLoanE _ ih =>
      intro A hu T
      exact .tyShrLoanE (ih hu T)
  | tyResLoan hlt hres _ ih =>
      intro A hu T
      exact .tyResLoan hlt hres (ih hu T)
  | resLoanCur hlt _ ih =>
      intro A hu T
      exact .resLoanCur hlt (ih hu T)
  | ite _ ih =>
      intro A hu T
      exact .ite (ih hu T)
  | vIte _ ih =>
      intro A hu T
      exact .vIte (ih hu T)
  | vLoan hl hsp hres _ ih =>
      intro A hu T
      exact .vLoan hl hsp hres (ih hu T)
  | box _ ih =>
      intro A hu T
      exact .box (ih hu T)
  | mutBorrow _ ih =>
      intro A hu T
      exact .mutBorrow (ih hu T)
  | resBorrow hlt _ ih =>
      intro A hu T
      exact .resBorrow hlt (ih hu T)
  | tuple hwi hτ _ ih =>
      intro A hu T
      exact .tuple hwi hτ (ih hu T)
  | cons hwk hυ _ ih =>
      intro A hu T
      exact .cons hwk hυ (ih hu T)
  | variants hltV hnV hwk hυ _ ih =>
      intro A hu T
      exact .variants hltV hnV hwk hυ (ih hu T)
  | vField hltV hwk hυ _ ih =>
      intro A hu T
      exact .vField hltV hwk hυ (ih hu T)
  | adt hT hwk hτ _ ih =>
      intro A hu T
      exact .adt hT hwk hτ (ih hu T)

/-- **A landing walk reaching `⊥` at a node along the empty path re-routes to any node `x`**,
    along any path `X` read in `x`, provided the first node along `X` without a conditional child is no live reservation (`hnl`): the
    walk only reads the node's liveness (`Value.StructAtD.nil_transfer_tuD`);
    a conditional `x` is passed by its value-level step `vIte`. -/
theorem Value.StructAtD.reroute_tuD {n : Value} {τ A : BC.Ty}
    (h : Value.StructAtD D true n τ [] (.bot A)) (X : PathElems) :
    ∀ (x : Value), (∃ y, Read x X y) →
      (∀ Z z, Z <+: X → Read x Z z → z.HoldsLiveRes →
        ∃ Z' z', Z' <+: Z ∧ Z' ≠ Z ∧ Read x Z' z' ∧ z'.childAt .ifThenElse = none) →
      ∃ A', Value.StructAtD D true x τ X (.bot A') := by
  induction X with
  | nil =>
      intro x _ hnl
      have hlive : ¬ x.HoldsLiveRes := fun hl => by
        obtain ⟨Z', z', hZ', hne, -, -⟩ := hnl [] x (List.prefix_refl _) (.base rfl rfl) hl
        exact hne (List.eq_nil_of_prefix_nil hZ')
      exact ⟨A, h.nil_transfer_tuD rfl fun _ => hlive⟩
  | cons e X' ih =>
      intro x hX hnl
      by_cases hx : x.childAt .ifThenElse = none
      · have hlive : ¬ x.HoldsLiveRes := fun hl => by
          obtain ⟨Z', z', hZ', hne, -, -⟩ := hnl [] x List.nil_prefix (.base rfl rfl) hl
          exact hne (List.eq_nil_of_prefix_nil hZ')
        exact ⟨A, by
          simpa using (h.nil_transfer_tuD rfl fun _ => hlive).extend_bot_tuD rfl (e :: X')⟩
      · obtain ⟨y, hy⟩ := hX
        obtain ⟨c, hc, hcy⟩ := Read.cons_iff.mp hy
        cases x with
        | ifThenElse s b w τ₁ τ₂ =>
            cases e with
            | ifThenElse =>
                simp only [Value.childAt, Option.some.injEq] at hc
                subst hc
                obtain ⟨A', h'⟩ := ih w ⟨y, hcy⟩
                  (fun Z z hZ hz hl => by
                    obtain ⟨Z', z', hZ', hne, hrz, hzn⟩ := hnl (.ifThenElse :: Z) z
                      (List.cons_prefix_cons.mpr ⟨rfl, hZ⟩) (Read.cons_iff.mpr ⟨w, rfl, hz⟩) hl
                    cases Z' with
                    | nil =>
                        obtain rfl := Read.det hrz (.base rfl rfl)
                        simp [Value.childAt] at hzn
                    | cons a Z'' =>
                        obtain ⟨rfl, hZ''⟩ := List.cons_prefix_cons.mp hZ'
                        obtain ⟨c', hc', hrz'⟩ := Read.cons_iff.mp hrz
                        simp only [Value.childAt, Option.some.injEq] at hc'
                        subst hc'
                        exact ⟨Z'', z', hZ'', fun he => hne (by rw [he]), hrz', hzn⟩)
                exact ⟨A', .vIte h'⟩
            | var | deref | loan | cycle | bot | field => simp [Value.childAt] at hc
        | bot o τ₀ | deadMutBorrow _ _ _ _ τ₀ o | deadShrBorrow _ _ τ₀ o =>
            cases o with
            | none => simp [Value.childAt] at hx
            | some u => simp [Value.childAt] at hx
        | lit | var | tuple | mutLoan | mutBorrow | cyclicMutLoan
        | cyclicMutBorrow | pinnedMutBorrow | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow
        | resBorrow | activatedResBorrow | cyclicResBorrow | resLoan
        | activatedResLoan | cyclicResLoan | box | adt | variants | fnPtr =>
            simp [Value.childAt] at hx

/-- **A landing walk to `⊥` through the node written at its end continues below the new node**
    (G-SLOT, `reports/bc3-atk-held.md`): the walk along `P` to `⊥`, the node at `P` replaced by
    `x`; the walk's last steps at the written node, along the empty path, re-route to `x` along
    `X` (`hroute`). Above the written node, its steps are kept: the value-level steps by the
    write below, the type-level ones by the kept heads (`Write.headKept_tuD`; an `∅` loan layer
    by `tyMutLoan` / `tyShrLoan`, which the landing reading allows without inspection). -/
theorem Value.StructAtD.write_end_tuD {v : Value} {τ u : BC.Ty} {P : PathElems}
    (h : Value.StructAtD D true v τ P u) {X : PathElems} {x : Value}
    (hroute : ∀ (n : Value) (τ' A : BC.Ty), Value.StructAtD D true n τ' [] (.bot A) →
      ∃ A', Value.StructAtD D true x τ' X (.bot A')) (hxH : ¬ x.HoldsLiveRes) :
    ∀ {A : BC.Ty} {v' : Value}, u = .bot A → Write v P x v' →
      ∃ A', Value.StructAtD D true v' τ (P ++ X) (.bot A') := by
  induction h with
  | @nil v₀ τ₀ =>
      intro A v' hu hw
      subst hu
      rw [Write.nil_eq_tuD hw]
      simpa using hroute v₀ _ _ .nil
  | @tyIte v₀ s τ₀ τ₁ A₀ A₁ P hlt h₀ h₁ ih₀ ih₁ =>
      intro A v' hu hw
      cases P with
      | nil =>
          rw [Write.nil_eq_tuD hw]
          simpa using hroute _ _ _ (.tyIte hlt h₀ h₁)
      | cons e P =>
          obtain ⟨B₀, h₀'⟩ := ih₀ rfl hw
          obtain ⟨B₁, h₁'⟩ := ih₁ rfl hw
          exact ⟨B₀, .tyIte hlt h₀' h₁'⟩
  | botBelow hlt =>
      intro A v' hu hw
      exact ⟨_, .botBelow hlt⟩
  | @tyMutLoan v₀ α τ₀ u₀ P hlt h' ih =>
      intro A v' hu hw
      cases P with
      | nil =>
          subst hu
          rw [Write.nil_eq_tuD hw]
          simpa using hroute _ _ _ (.tyMutLoan hlt h')
      | cons e P =>
          obtain ⟨B, h''⟩ := ih hu hw
          exact ⟨B, .tyMutLoan hlt h''⟩
  | @tyShrLoan v₀ α τ₀ u₀ P hlt h' ih =>
      intro A v' hu hw
      cases P with
      | nil =>
          subst hu
          rw [Write.nil_eq_tuD hw]
          simpa using hroute _ _ _ (.tyShrLoan hlt h')
      | cons e P =>
          obtain ⟨B, h''⟩ := ih hu hw
          exact ⟨B, .tyShrLoan hlt h''⟩
  | @tyMutLoanE v₀ τ₀ u₀ P h' ih =>
      intro A v' hu hw
      cases P with
      | nil =>
          subst hu
          rw [Write.nil_eq_tuD hw]
          simpa using hroute _ _ _ (.tyMutLoanE h')
      | cons e P =>
          obtain ⟨B, h''⟩ := ih hu hw
          exact ⟨B, .tyMutLoan rfl h''⟩
  | @tyShrLoanE v₀ τ₀ u₀ P h' ih =>
      intro A v' hu hw
      cases P with
      | nil =>
          subst hu
          rw [Write.nil_eq_tuD hw]
          simpa using hroute _ _ _ (.tyShrLoanE h')
      | cons e P =>
          obtain ⟨B, h''⟩ := ih hu hw
          exact ⟨B, .tyShrLoan rfl h''⟩
  | @tyResLoan v₀ α τ_p τ_c β τ_f u₀ P hlt hres h' ih =>
      intro A v' hu hw
      cases P with
      | nil =>
          subst hu
          rw [Write.nil_eq_tuD hw]
          simpa using hroute _ _ _ (.tyResLoan hlt hres h')
      | cons e P =>
          obtain ⟨B, h''⟩ := ih hu hw
          exact ⟨B, .tyResLoan hlt ((Write.headKept_tuD (lt := true) hw
            fun h => absurd h hxH) hlt hres) h''⟩
  | resLoanCur hlt _ ih =>
      intro A v' hu hw
      obtain ⟨c, c', hc, hw', rfl⟩ := Write.cons_tuD hw
      simp only [Value.childAt, Option.some.injEq] at hc
      subst hc
      obtain ⟨B, h''⟩ := ih hu hw'
      exact ⟨B, .resLoanCur hlt h''⟩
  | ite _ ih =>
      intro A v' hu hw
      obtain ⟨c, c', hc, hw', rfl⟩ := Write.cons_tuD hw
      simp only [Value.childAt, Option.some.injEq] at hc
      subst hc
      obtain ⟨B, h''⟩ := ih hu hw'
      exact ⟨B, .ite h''⟩
  | vIte _ ih =>
      intro A v' hu hw
      obtain ⟨c, c', hc, hw', rfl⟩ := Write.cons_tuD hw
      simp only [Value.childAt, Option.some.injEq] at hc
      subst hc
      obtain ⟨B, h''⟩ := ih hu hw'
      exact ⟨B, .vIte h''⟩
  | vLoan hl hsp hres _ ih =>
      intro A v' hu hw
      obtain ⟨c, c', hc, hw', rfl⟩ := Write.cons_tuD hw
      rw [hl] at hc
      cases hc
      obtain ⟨B, h''⟩ := ih hu hw'
      exact ⟨B, .vLoan (Value.childAt_setChildTuD_self hl)
        (fun hlt => Value.foldedSpineAlong_loan_setChildTuD (hsp hlt))
        (fun h₁ => hres (Value.isLiveRes_setChildTuD.mp h₁)) h''⟩
  | box _ ih =>
      intro A v' hu hw
      obtain ⟨c, c', hc, hw', rfl⟩ := Write.cons_tuD hw
      simp only [Value.childAt, Option.some.injEq] at hc
      subst hc
      obtain ⟨B, h''⟩ := ih hu hw'
      exact ⟨B, .box h''⟩
  | mutBorrow _ ih =>
      intro A v' hu hw
      obtain ⟨c, c', hc, hw', rfl⟩ := Write.cons_tuD hw
      simp only [Value.childAt, Option.some.injEq] at hc
      subst hc
      obtain ⟨B, h''⟩ := ih hu hw'
      exact ⟨B, .mutBorrow h''⟩
  | resBorrow hlt _ ih =>
      intro A v' hu hw
      obtain ⟨c, c', hc, hw', rfl⟩ := Write.cons_tuD hw
      simp only [Value.childAt, Option.some.injEq] at hc
      subst hc
      obtain ⟨B, h''⟩ := ih hu hw'
      exact ⟨B, .resBorrow hlt h''⟩
  | tuple hwi hτ _ ih =>
      intro A v' hu hw
      obtain ⟨c, c', hc, hw', rfl⟩ := Write.cons_tuD hw
      simp only [Value.childAt] at hc
      rw [hwi] at hc
      cases hc
      obtain ⟨B, h''⟩ := ih hu hw'
      exact ⟨B, .tuple (List.getElem?_set_self (List.getElem?_eq_some_iff.mp hwi).1) hτ h''⟩
  | cons hwk hυ _ ih =>
      intro A v' hu hw
      obtain ⟨c, c', hc, hw', rfl⟩ := Write.cons_tuD hw
      simp only [Value.childAt] at hc
      rw [hwk] at hc
      cases hc
      obtain ⟨B, h''⟩ := ih hu hw'
      exact ⟨B, .cons (List.getElem?_set_self (List.getElem?_eq_some_iff.mp hwk).1) hυ h''⟩
  | variants hltV hnV hwk hυ _ ih =>
      intro A v' hu hw
      obtain ⟨c, c', hc, hw', rfl⟩ := Write.cons_tuD hw
      simp only [Value.childAt] at hc
      rw [hwk] at hc
      cases hc
      obtain ⟨B, h''⟩ := ih hu hw'
      exact ⟨B, .variants hltV hnV (List.getElem?_set_self (List.getElem?_eq_some_iff.mp hwk).1) hυ h''⟩
  | vField hltV hwk hυ _ ih =>
      intro A v' hu hw
      obtain ⟨c, c', hc, hw', rfl⟩ := Write.cons_tuD hw
      simp only [Value.childAt] at hc
      rw [hwk] at hc
      cases hc
      obtain ⟨B, h''⟩ := ih hu hw'
      exact ⟨B, .vField hltV (List.getElem?_set_self (List.getElem?_eq_some_iff.mp hwk).1) hυ h''⟩
  | adt hT hwk hτ _ ih =>
      intro A v' hu hw
      obtain ⟨c, c', hc, hw', rfl⟩ := Write.cons_tuD hw
      simp only [Value.childAt] at hc
      rw [hwk] at hc
      cases hc
      obtain ⟨B, h''⟩ := ih hu hw'
      exact ⟨B, .adt hT (List.getElem?_set_self (List.getElem?_eq_some_iff.mp hwk).1) hτ h''⟩

/-- **G-SLOT: deep below `⊥` at a written slot extends below the new node**
    (`reports/bc3-atk-held.md`, gap G-SLOT): the landing walk reaching `⊥` strictly above the
    slot is kept (`Value.BelowBotD.write_tuD`); reaching it at the slot, it is re-routed into the
    new node `x` along `X` (`Value.StructAtD.write_end_tuD`, `Value.StructAtD.reroute_tuD`); the
    typing anchor, at or above the slot, is kept (`Value.TypeAnchor.write_notThru_tuD`). -/
theorem Value.BelowBotD.write_slot_tuD {root root' x : Value} {W X : PathElems}
    (h : root.BelowBotD D W) (hw : Write root W x root') (hX : ∃ y, Read x X y)
    (hnl : ∀ Z z, Z <+: X → Read x Z z → z.HoldsLiveRes →
      ∃ Z' z', Z' <+: Z ∧ Z' ≠ Z ∧ Read x Z' z' ∧ z'.childAt .ifThenElse = none) :
    root'.BelowBotD D (W ++ X) := by
  have hxH : ¬ x.HoldsLiveRes := fun hl => by
    obtain ⟨Z', z', hZ', hne, -, -⟩ := hnl [] x List.nil_prefix (.base rfl rfl) hl
    exact hne (List.eq_nil_of_prefix_nil hZ')
  have hroute : ∀ (n : Value) (τ' A : BC.Ty), Value.StructAtD D true n τ' [] (.bot A) →
      ∃ A', Value.StructAtD D true x τ' X (.bot A') :=
    fun _ _ _ hn => hn.reroute_tuD X x hX hnl
  obtain ⟨Q, v, τ, S₁, S₂, A, hW, hanc, hst⟩ := h
  by_cases hWS : W <+: Q ++ S₁
  · have hS₂ : S₂ = [] := by
      have := hWS.length_le
      rw [hW] at this
      simp only [List.length_append] at this
      exact List.eq_nil_of_length_eq_zero (by omega)
    subst hS₂
    rw [List.append_nil] at hW
    subst hW
    obtain ⟨c, c', hc, hw₁, hw₂⟩ := Write.split (π₀ := Q) (π₁ := S₁) hw
    have hrQ : Read root Q v := by
      obtain ⟨_, _, h', _⟩ := hanc
      exact h'
    obtain rfl := Read.det hc hrQ
    have hanc' : root'.TypeAnchor D Q c' τ := hanc.write_notThru_tuD hw
      (fun e Y he => by simpa using congrArg List.length he) hw₂.readback
      fun h => absurd h hxH
    obtain ⟨B, hst'⟩ := hst.write_end_tuD hroute hxH rfl hw₁
    exact ⟨Q, c', τ, S₁ ++ X, [], B, by simp, hanc', hst'⟩
  · have h₀ : root.BelowBotD D (Q ++ S₁) := ⟨Q, v, τ, S₁, [], A, by simp, hanc, hst⟩
    have h₁ := (h₀.write_tuD hw hWS fun h => absurd h hxH).append_tuD (S₂ ++ X)
    rw [hW]
    simpa [List.append_assoc] using h₁

/-- **G-SLOT at an arrival, row-free** (round m328B; the former use of the row
    `Env.P3DTransportOpen.outerSlotRobust` in the arrival transports): at a slot on a folded
    spine, off activated content, deep below `⊥`, every path through the arrival stays deep below
    `⊥` — by `Value.BelowBotD.write_slot_tuD` when the arrival is no top holder, by the slot fact
    (`Value.SlotSafe_m310B.arrival`) when it is. -/
theorem Value.BelowBotD.arrivalT_m328B {root root' x : Value} {W X : PathElems}
    (hsafe : x.TopHolds_m328B → root.SlotSafe_m310B D W)
    (hw : Write root W x root') (hX : ∃ y, Read x X y)
    (hsp : root.FoldedSpineAlong W) (hna : ¬ root.InArlArbContent W)
    (hbb : root.BelowBotD D W) : root'.BelowBotD D (W ++ X) := by
  by_cases hnl : ∀ Z z, Z <+: X → Read x Z z → z.HoldsLiveRes →
      ∃ Z' z', Z' <+: Z ∧ Z' ≠ Z ∧ Read x Z' z' ∧ z'.childAt .ifThenElse = none
  · exact hbb.write_slot_tuD hw hX hnl
  · push Not at hnl
    obtain ⟨Z, z, -, hz, hh, hall⟩ := hnl
    obtain ⟨n, hn⟩ := Write.read_source_tuD hw
    exact (hsafe ⟨Z, z, hz, hh, hall⟩).arrival hw hn hsp hna hbb

/-! ### Chain-free landing -/

/-- Proof-only: `P` is landed in `root` by a chain-free disjunct of `Value.LandedAt` (off-spine,
    deep below `⊥`, or inside an activated reserved loan's content). -/
def Value.LandedFreeD (D : BC.DeclCtx) (root : Value) (P : PathElems) : Prop :=
  ¬ root.FoldedSpineAlong P ∨ root.BelowBotD D P ∨ root.InArlArbContent P

/-- Chain-free landing is landing, in any environment. -/
theorem Value.LandedFreeD.landedAt {root : Value} {P : PathElems} (h : root.LandedFreeD D P)
    (E : Env) (α₀ : Lifetime) : root.LandedAt D E P α₀ := by
  rcases h with h | h | h
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h))

/-- **A loan landed of an unhidden initial lifetime is landed chain-free**: the hiding-chain
    disjunct needs `α₀` hidden (hidden by a fold of `root`, or the target of an anchor pair). -/
theorem Value.LandedAt.free_tuD {E : Env} {root : Value} {P : PathElems} {α₀ : Lifetime}
    {H : List Lifetime} (h : root.LandedAt D E P α₀) (hroot : ∀ η ∈ root.hidden, η ∈ H)
    (hE : ∀ η ∈ E.hidden, η ∈ H) (hα : α₀ ∉ H) : root.LandedFreeD D P := by
  rcases h with h | h | h | ⟨Q, e, S, T, n, αs, τs, υs, ηs, ζ, φ, -, hr, hη⟩
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr h)
  · exfalso
    rcases hη with hη | ⟨η, -, hc⟩
    · exact hα (hroot α₀ (hr.hidden_subset α₀ (by simp [Value.hidden, hη])))
    · rw [Env.mem_chain] at hc
      cases hc with
      | single hs => exact hα (hE α₀ (Env.mem_hidden_of_mem_anchors hs.1))
      | tail _ hs => exact hα (hE α₀ (Env.mem_hidden_of_mem_anchors hs.1))

/-- Chain-free landing is kept by a write not at or above the path that creates no holder of a
    live reservation (`hxH`; round m284A: no row). -/
theorem Value.LandedFreeD.write_tuD {root root' x u : Value} {W P : PathElems}
    (h : root.LandedFreeD D P) (hw : Write root W x root') (hr : Read root W u)
    (hW : ¬ W <+: P)
    (hxH : x.HoldsLiveRes → u.HoldsLiveRes := by intro h; simpa [Value.HoldsLiveRes] using h) :
    root'.LandedFreeD D P := by
  rcases h with hns | hbb | harl
  · exact .inl fun hs' => hns (Value.FoldedSpineAlong.write_tuD hs' (Write.reverse_tuD hw hr)
      fun e Y he => hW ⟨e :: Y, he.symm⟩)
  · exact .inr (.inl (hbb.write_nh_m284A hw hr hW hxH))
  · exact .inr (.inr (harl.write_tuD hw hW))

/-- **Chain-free landing across an arrival** (round m284A; round m292A: at a non-link node at
    `P`, `hS`): deep below `⊥` off activated content by `Value.BelowBotD.write_res_tuD` (row-free),
    the other disjuncts as `Value.LandedFreeD.write_tuD`. -/
theorem Value.LandedFreeD.write_slot_m284A {root root' x u : Value} {W P : PathElems}
    (h : root.LandedFreeD D P) (hw : Write root W x root') (hr : Read root W u)
    (hW : ¬ W <+: P) (hS : ∃ s, Read root P s ∧ ¬ s.IsLink_m288I) : root'.LandedFreeD D P := by
  rcases h with hn | hbb | harl
  · exact .inl fun hs' => hn (Value.FoldedSpineAlong.write_tuD hs' (Write.reverse_tuD hw hr)
      fun e Y he => hW ⟨e :: Y, he.symm⟩)
  · by_cases hna : root.InArlArbContent P
    · exact .inr (.inr (hna.write_tuD hw hW))
    · exact .inr (.inl (hbb.write_res_tuD hw hW hna hS))
  · exact .inr (.inr (harl.write_tuD hw hW))

/-- **A value arriving at a slot landed chain-free is landed chain-free below the slot**
    (`reports/bc3-inv-held.md` §C3, route (c)): off-spine and inside an activated reserved loan's
    content extend to longer paths, deep below `⊥` as given (`hbb`; G-SLOT,
    `Value.BelowBotD.write_slot_tuD`). -/
theorem Value.LandedFreeD.arrival_tuD {root root' x n : Value} {W X : PathElems}
    (h : root.LandedFreeD D W) (hw : Write root W x root') (hr : Read root W n)
    (hbb : root.FoldedSpineAlong W → ¬ root.InArlArbContent W → root.BelowBotD D W →
      root'.BelowBotD D (W ++ X)) :
    root'.LandedFreeD D (W ++ X) := by
  have hoff : ¬ root.FoldedSpineAlong W → root'.LandedFreeD D (W ++ X) := fun hns =>
    .inl fun hs => hns (Value.FoldedSpineAlong.write_tuD (Value.FoldedSpineAlong.of_append_tuD hs)
      (Write.reverse_tuD hw hr) fun e Y he => by simpa using congrArg List.length he)
  have harl : root.InArlArbContent W → root'.LandedFreeD D (W ++ X) := by
    intro ⟨Q₀, R, u, hW, hru, hu⟩
    refine .inr (.inr ?_)
    have hWQ : ¬ W <+: Q₀ := fun h' => by
      have := h'.length_le
      rw [hW] at this
      simp at this
      omega
    obtain ⟨u', hru', hk⟩ := Write.read_not_below_tuD hw hru hWQ
    refine ⟨Q₀, R ++ X, u', by simp [hW], hru', ?_⟩
    rcases hk with rfl | ⟨Z, -, hZ, hwZ⟩
    · exact hu
    · rcases hu with ⟨α, τ_p, β, τ_f, c, rfl⟩ | ⟨α, τ_p, τ_c, β, τ_f, c, rfl⟩
      · obtain ⟨c', rfl⟩ := Write.arb_fwd_tuD hwZ hZ
        exact .inl ⟨α, τ_p, β, τ_f, c', rfl⟩
      · obtain ⟨c', rfl⟩ := Write.arl_fwd_tuD hwZ hZ
        exact .inr ⟨α, τ_p, τ_c, β, τ_f, c', rfl⟩
  rcases h with hns | hbb' | ha
  · exact hoff hns
  · by_cases hs : root.FoldedSpineAlong W
    · by_cases ha : root.InArlArbContent W
      · exact harl ha
      · exact .inr (.inl (hbb hs ha hbb'))
    · exact hoff hs
  · exact harl ha

/-- A hard loan node has no conditional child. -/
theorem Value.HardLoanAt.childAt_ite_none_tuD {y : Value} {a : Lifetime}
    (h : y.HardLoanAt [] a) : y.childAt .ifThenElse = none := by
  rcases h with (⟨_, _, _, _, _, hr⟩ | ⟨_, _, _, _, hr⟩) | ⟨_, _, _, _, _, _, _, _, _, _, hr, -⟩
  · obtain rfl := Read.det hr (.base rfl rfl)
    rfl
  · obtain rfl := Read.det hr (.base rfl rfl)
    rfl
  · obtain rfl := Read.det hr (.base rfl rfl)
    rfl

/-- The hidden lifetimes of the frames below are hidden lifetimes of the environment. -/
theorem Env.hidden_iterate_outFrames_sub_tuD (k : Nat) :
    ∀ (Ω : Env), ∀ η ∈ (Env.outFrames^[k] Ω).hidden, η ∈ Ω.hidden := by
  induction k with
  | zero => exact fun _ _ h => h
  | succ k ih =>
      intro Ω η hη
      rw [Function.iterate_succ_apply] at hη
      have h₁ := ih Ω.outFrames η hη
      simp only [Env.hidden, List.mem_flatMap] at h₁ ⊢
      obtain ⟨p, hp, hη'⟩ := h₁
      rw [Env.outFrames_bindings] at hp
      exact ⟨p, by rw [Env.bindings_eq_curFrame_append]; exact List.mem_append_right _ hp, hη'⟩

/-! ### Landing in fixed environments -/

/-- Proof-only: `Env.OuterLoansLandedD` with the landing read in the environments `E k` (the
    give-back's source frames), for the intermediate states of a give-back. -/
def Env.OuterLoansLandedIn (D : BC.DeclCtx) (Φ : Nat → Finset Lifetime) (Ω : Env)
    (E : Nat → Env) : Prop :=
  ∀ (k : Nat) (π : Path) (x : String) (root : Value) (α₀ : Lifetime),
    (Env.outFrames^[k] Ω).OutsideCurFrame π →
    (Env.outFrames^[k] Ω).bindings[π.pos]? = some (.named x, root) →
    root.LandSubjectAt π.projs α₀ → α₀ ∉ Φ k → root.LandedAt D (E k) π.projs α₀

/-- Landing in the source environment is landing, when the chains grow (only the whole
    environment's chains are read, Fix B; round m219A: the premise is stated at depth 0 only,
    the all-depth form being FALSE across a give-back crossing a frame, crate KGL). -/
theorem Env.OuterLoansLandedIn.toD {Φ : Nat → Finset Lifetime} {Ω Ω' : Env}
    (h : Env.OuterLoansLandedIn D Φ Ω' fun _ => Ω)
    (hC : Env.ChainSubTuD Ω Ω') :
    Env.OuterLoansLandedD D Φ Ω' :=
  fun k π x root α₀ ho hb hl hn => (h k π x root α₀ ho hb hl hn).of_chain_kst (hC α₀)

/-- `Env.OuterLoansLandedD` at a binding read by its position in the environment. -/
theorem Env.OuterLoansLandedD.at_tuD {Φ : Nat → Finset Lifetime} {Ω : Env}
    (h : Env.OuterLoansLandedD D Φ Ω) {k i : Nat} {x : String} {root : Value} {P : PathElems}
    {α₀ : Lifetime} (hk : Call.Env.outOffset (k + 1) Ω ≤ i)
    (hb : Ω.bindings[i]? = some (.named x, root)) (hl : root.LandSubjectAt P α₀)
    (hΦ : α₀ ∉ Φ k) : root.LandedAt D Ω P α₀ := by
  have hle : Call.Env.outOffset k Ω ≤ i := by
    have := Call.Env.outOffset_succ_iterate k Ω
    omega
  refine h k ⟨i - Call.Env.outOffset k Ω, P⟩ x root α₀
    (Env.outsideCurFrame_of_offset_tuD (fun _ => rfl) (by simp only; omega)) ?_ hl hΦ
  rw [Call.Env.iterate_outFrames_getElem?, Nat.sub_add_cancel hle]
  exact hb

/-- **Landing in fixed environments across the update of one binding**, given the value-level
    push-forward of its loans' landing (`hLL`) where it is a named binding outside the current
    frame. -/
theorem Env.OuterLoansLandedIn.update {Φ : Nat → Finset Lifetime} {Ω : Env} {E : Nat → Env}
    {i : Nat} {b : Binder} {root out : Value} (h : Env.OuterLoansLandedIn D Φ Ω E)
    (hget : Ω.bindings[i]? = some (b, root))
    (hLL : ∀ k, Call.Env.outOffset (k + 1) Ω ≤ i → ∀ x, b = .named x →
      ∀ (P : PathElems) (α₀ : Lifetime), out.HardLoanAt P α₀ → α₀ ∉ Φ k →
        out.LandedAt D (E k) P α₀ ∨ ∃ (P₀ : PathElems) (α₀' : Lifetime),
          root.HardLoanAt P₀ α₀' ∧ α₀' ∉ Φ k ∧
          (root.LandedAt D (E k) P₀ α₀' → out.LandedAt D (E k) P α₀))
    (hLLs : ∀ k, Call.Env.outOffset (k + 1) Ω ≤ i → ∀ x, b = .named x →
      ∀ (P : PathElems) (α₀ : Lifetime), out.SoftLoanAt P α₀ → α₀ ∉ Φ k →
        out.LandedAt D (E k) P α₀ ∨ ∃ (P₀ : PathElems) (α₀' : Lifetime),
          root.LandSubjectAt P₀ α₀' ∧ α₀' ∉ Φ k ∧
          (root.LandedAt D (E k) P₀ α₀' → out.LandedAt D (E k) P α₀)) :
    Env.OuterLoansLandedIn D Φ (Ω.update i out) E := by
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hew : EnvWrite Ω ⟨i, []⟩ out (Ω.update i out) := .base hl (.base rfl rfl) rfl
  have hoff := Call.EnvWrite.outOffset_eq hew
  have hbs := Env.bindings_update Ω i out hget
  have hlt : i < Ω.bindings.length := (List.getElem?_eq_some_iff.mp hget).1
  intro d π x root' α₀ ho hb hl' hΦ
  have hj := Env.outsideCurFrame_iterate_tuD ho
  rw [hoff, hoff] at hj
  rw [Call.Env.iterate_outFrames_getElem?, hoff, hbs] at hb
  by_cases hji : π.pos + Call.Env.outOffset d Ω = i
  · rw [hji, List.getElem?_set_self hlt] at hb
    simp only [Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    have hLL' : out.LandedAt D (E d) π.projs α₀ ∨ ∃ (P₀ : PathElems) (α₀' : Lifetime),
        root.LandSubjectAt P₀ α₀' ∧ α₀' ∉ Φ d ∧
          (root.LandedAt D (E d) P₀ α₀' → out.LandedAt D (E d) π.projs α₀) := by
      rcases hl' with hh | hs
      · rcases hLL d (by omega) x rfl π.projs α₀ hh hΦ with hL | ⟨P₀, α₀', hl₀, hΦ₀, hlift⟩
        · exact .inl hL
        · exact .inr ⟨P₀, α₀', .inl hl₀, hΦ₀, hlift⟩
      · exact hLLs d (by omega) x rfl π.projs α₀ hs hΦ
    rcases hLL' with hL | ⟨P₀, α₀', hl₀, hΦ₀, hlift⟩
    · exact hL
    · refine hlift (h d ⟨π.pos, P₀⟩ x root α₀' (Env.outsideCurFrame_of_offset_tuD (fun _ => rfl) hj)
        ?_ hl₀ hΦ₀)
      rw [Call.Env.iterate_outFrames_getElem?, hji]
      exact hget
  · rw [List.getElem?_set_ne (Ne.symm hji)] at hb
    refine h d π x root' α₀ (Env.outsideCurFrame_of_offset_tuD (fun _ => rfl) hj) ?_ hl' hΦ
    rw [Call.Env.iterate_outFrames_getElem?]
    exact hb

/-- **Landing in fixed environments across the write of a dead end that is not a loan.** -/
theorem Env.OuterLoansLandedIn.envWrite_deadEnd {Φ : Nat → Finset Lifetime} {Ω Ω' : Env}
    {E : Nat → Env} {π : Path} {x : Value} (h : Env.OuterLoansLandedIn D Φ Ω E)
    (hw : EnvWrite Ω π x Ω') (hxS : ∀ e Y, ¬ x.FoldedSpineAlong (e :: Y))
    (hxL : ∀ α, ¬ x.LoanAt [] α)
    (hxs : ∀ α, ¬ x.SoftNode α := by intro _ h; simp [Value.SoftNode] at h) :
    Env.OuterLoansLandedIn D Φ Ω' E := by
  cases hw with
  | @base root out hl hwr hΩ =>
      obtain ⟨⟨b, root₀⟩, hget, hroot⟩ := Option.map_eq_some_iff.mp hl
      change root₀ = root at hroot
      subst hroot hΩ
      obtain ⟨u, hr⟩ := Write.read_source_tuD hwr
      refine h.update hget (fun k _ _ _ P α₀ hl' hn => ?_) (fun k _ _ _ P α₀ hs hn => ?_)
      · rcases Value.HardLoanAt.write_back_deadEnd_tuD (E := E k) hwr hr hxS hxL hl' with
          hL | ⟨hl₀, hlift⟩
        · exact .inl hL
        · exact .inr ⟨P, α₀, hl₀, hn, hlift⟩
      · rcases Value.LandSubjectAt.write_back_deadEnd_tuD (E := E k) hwr hr hxS hxL hxs
            (.inr hs) with hL | ⟨hl₀, hlift⟩
        · exact .inl hL
        · exact .inr ⟨P, α₀, hl₀, hn, hlift⟩

/-- The offset of the frames below the current one is the current frame's length, below the
    offsets at greater depths. -/
theorem Env.curFrame_length_le_outOffset_tuD (Ω : Env) :
    ∀ k, Ω.curFrame.bindings.length ≤ Call.Env.outOffset (k + 1) Ω
  | 0 => by simp [Call.Env.outOffset]
  | k + 1 => by
      have := Call.Env.outOffset_succ_iterate (k + 1) Ω
      have := Env.curFrame_length_le_outOffset_tuD Ω k
      omega

/-- **The slot premise of a give-back from the run-carried slot fact** (round m328B). -/
theorem Env.DyingOuterSafe_m328B.slot_m328B {G : BC.LftCtx} {a : Env} {π_l : Path}
    {u x : Value} (h : Env.DyingOuterSafe_m328B D G a) (hl : EnvRead a π_l u)
    (hu : u.GbSlot_m328B G) : Env.SlotSafeAt_m328B D a π_l x := by
  intro k x' root hk hb _
  cases hl with
  | base hla hrl =>
      have hla' : a.lookup π_l.pos = some root := by simp [Env.lookup, hb]
      rw [hla'] at hla
      cases hla
      exact h π_l.pos x' root π_l.projs u
        (le_trans (Env.curFrame_length_le_outOffset_tuD a k) hk) hb hrl hu

/-- **The slot premise at a landing subject of a dying lifetime** (round m328B). -/
theorem Env.DyingOuterSafe_m328B.slotDead_m328B {G : BC.LftCtx} {a : Env} {π_l : Path}
    {u x : Value} {α₀ : Lifetime} (h : Env.DyingOuterSafe_m328B D G a) (hl : EnvRead a π_l u)
    (hu : u.HardLoanAt [] α₀ ∨ u.SoftNode α₀) (hdead : BC.LftDead G (some α₀)) :
    Env.SlotSafeAt_m328B D a π_l x := by
  have hα : α₀ ∉ G.live := by
    cases hdead with
    | emptyDead hα_eq => cases hα_eq
    | dead hα_eq hn => cases hα_eq; exact hn
  rcases hu with hu | hu
  · exact h.slot_m328B hl (hu.gbSlot_m328B hα)
  · exact h.slot_m328B hl (hu.gbSlot_m328B hα)

/-- A soft node has no conditional child. -/
theorem Value.SoftNode.childAt_ite_none_m130I {y : Value} {a : Lifetime} (h : y.SoftNode a) :
    y.childAt .ifThenElse = none := by
  cases y with
  | resLoan res =>
      cases res with
      | false => rfl
      | true => exact h.elim
  | cyclicResLoan => rfl
  | _ => exact h.elim

/-- **Landing in fixed environments across a give-back's write at its slot** (`π_l`): the slot,
    where it is a named binding outside the current frame, is landed chain-free (`hslot`); every
    loan arriving below it is then landed (`Value.LandedFreeD.arrival_tuD`, G-SLOT; residue
    `Env.P3DTransportOpen.outerSlotRobust` for claim C-5 until round m328B, now the slot premise
    `hsafe` and `Value.BelowBotD.arrivalT_m328B`), the others keep their
    landing. Round m132D (port of m130's `slotWrite_m130I`): the slot fact is asked at the landing
    subjects (hard or soft) of the arrived value, and the soft subjects arriving below the slot are
    landed exactly like the hard ones (a soft node has no conditional child,
    `Value.SoftNode.childAt_ite_none_m130I`): no `softTransport`. -/
theorem Env.OuterLoansLandedIn.slotWrite {Φ : Nat → Finset Lifetime} {Ω Ω' : Env}
    {E : Nat → Env} {π_l : Path} {w : Value} (h : Env.OuterLoansLandedIn D Φ Ω E)
    (hw : EnvWrite Ω π_l w Ω')
    (hslot : ∀ k x root, Call.Env.outOffset (k + 1) Ω ≤ π_l.pos →
      Ω.bindings[π_l.pos]? = some (.named x, root) → root.LandedFreeD D π_l.projs)
    (hsafe : Env.SlotSafeAt_m328B D Ω π_l w) :
    Env.OuterLoansLandedIn D Φ Ω' E := by
  obtain ⟨p, W⟩ := π_l
  cases hw with
  | @base root out hl hwr hΩ =>
      obtain ⟨⟨b, root₀⟩, hget, hroot⟩ := Option.map_eq_some_iff.mp hl
      change root₀ = root at hroot
      subst hroot hΩ
      obtain ⟨n, hrn⟩ := Write.read_source_tuD hwr
      refine h.update hget (fun k hk x hbx P α₀ hl' hn => ?_) (fun k hk x hbx P α₀ hs hn => ?_)
      · subst hbx
        by_cases hWP : W <+: P
        · obtain ⟨X, rfl⟩ := hWP
          left
          obtain ⟨y, hy, hyl⟩ := hl'.split_tuD
          obtain ⟨m, hm, hmX⟩ := Read.split hy
          obtain rfl := Read.det hm hwr.readback
          have hfree := hslot k x root₀ hk hget
          exact (hfree.arrival_tuD hwr hrn fun hsp hna hbb =>
            Value.BelowBotD.arrivalT_m328B (hsafe k x root₀ hk hget) hwr ⟨y, hmX⟩ hsp hna
              hbb).landedAt _ _
        · have hl₀ : root₀.HardLoanAt P α₀ := hl'.write_tuD (Write.reverse_tuD hwr hrn) hWP
          exact .inr ⟨P, α₀, hl₀, hn, fun hL => hL.write_slot_m284A hwr hrn hWP
            (Value.LandSubjectAt.nonLink_m292A (.inl hl₀))⟩
      · subst hbx
        by_cases hWP : W <+: P
        · obtain ⟨X, rfl⟩ := hWP
          left
          obtain ⟨y, hy, hys⟩ := Value.softLoanAt_iff.mp hs
          obtain ⟨m, hm, hmX⟩ := Read.split hy
          obtain rfl := Read.det hm hwr.readback
          have hfree := hslot k x root₀ hk hget
          exact (hfree.arrival_tuD hwr hrn fun hsp hna hbb =>
            Value.BelowBotD.arrivalT_m328B (hsafe k x root₀ hk hget) hwr ⟨y, hmX⟩ hsp hna
              hbb).landedAt _ _
        · have hl₀ : root₀.LandSubjectAt P α₀ :=
            Value.LandSubjectAt.write_tuD (.inr hs) (Write.reverse_tuD hwr hrn) hWP
          exact .inr ⟨P, α₀, hl₀, hn, fun hL => hL.write_slot_m284A hwr hrn hWP
            hl₀.nonLink_m292A⟩

/-! ### Dying outer loans and the give-backs -/

/-- Proof-only: **dying outer loans are landed** (`reports/bc3-inv-held.md` §C3, threaded along
    the End run): a hard loan of a named binding outside the current frame (at any depth) whose
    initial lifetime is dead in `G` (`BC.LftDead G (some α₀)`, i.e. `α₀ ∉ G.live`) is landed.
    `Env.OuterLoansLandedD` at the family `G.live`. -/
def Env.DyingOuterLanded (D : BC.DeclCtx) (G : BC.LftCtx) (Ω : Env) : Prop :=
  Env.OuterLoansLandedD D (fun _ => G.live) Ω

/-- **The slot of a give-back in its source is landed chain-free**: a hard loan of a lifetime
    dead in `G`, at a named binding outside the current frame, is landed (`hdl`), and not by the
    hiding-chain disjunct (a dead lifetime is not hidden, `hG`). -/
theorem Env.DyingOuterLanded.slot_tuD {G : BC.LftCtx} {a : Env} {π_l : Path} {u : Value}
    {α₀ : Lifetime} (hdl : Env.DyingOuterLanded D G a)
    (hG : ∀ α₀, α₀ ∉ G.live → α₀ ∉ a.hidden) (hl : EnvRead a π_l u) (hlu : u.HardLoanAt [] α₀)
    (hdead : BC.LftDead G (some α₀)) :
    ∀ k x root, Call.Env.outOffset (k + 1) a ≤ π_l.pos →
      a.bindings[π_l.pos]? = some (.named x, root) → root.LandedFreeD D π_l.projs := by
  intro k x root hk hb
  have hα : α₀ ∉ G.live := by
    cases hdead with
    | emptyDead hα_eq => cases hα_eq
    | dead hα_eq h => cases hα_eq; exact h
  cases hl with
  | base hla hrl =>
      have hla' : a.lookup π_l.pos = some root := by simp [Env.lookup, hb]
      rw [hla'] at hla
      cases hla
      exact (hdl.at_tuD hk hb (.inl (Value.HardLoanAt.of_read_tuD hrl hlu)) hα).free_tuD
        (Env.mem_hidden_of_lookup hla') (fun _ h => h) (hG α₀ hα)

/-- A conditional choice of two non-holders holds no live reservation (round m284A). -/
theorem Value.not_holds_ite_m284A {c : Bool} {a b : Value} (ha : ¬ a.HoldsLiveRes)
    (hb : ¬ b.HoldsLiveRes) : ¬ (if c then a else b).HoldsLiveRes := by
  cases c with
  | true => exact ha
  | false => exact hb

/-- The chain-free slot across a first write at a disjoint path (round m284A: of a node holding
    no live reservation, `hxH`). -/
theorem Env.slot_envWrite_tuD {a Ω₁ : Env} {π_b π_l : Path} {x₁ : Value}
    (hw : EnvWrite a π_b x₁ Ω₁) (hdisj : Path.Disjoint π_b π_l)
    (hslot : ∀ k x root, Call.Env.outOffset (k + 1) a ≤ π_l.pos →
      a.bindings[π_l.pos]? = some (.named x, root) → root.LandedFreeD D π_l.projs)
    (hxH : ¬ x₁.HoldsLiveRes := by exact fun h => h) :
    ∀ k x root, Call.Env.outOffset (k + 1) Ω₁ ≤ π_l.pos →
      Ω₁.bindings[π_l.pos]? = some (.named x, root) → root.LandedFreeD D π_l.projs := by
  have hoff := Call.EnvWrite.outOffset_eq hw
  intro k x root hk hb
  rw [hoff] at hk
  cases hw with
  | @base root_b out hl hwr hΩ =>
      subst hΩ
      obtain ⟨⟨b, root₀⟩, hget, hroot⟩ := Option.map_eq_some_iff.mp hl
      change root₀ = root_b at hroot
      subst hroot
      have hlt : π_b.pos < a.bindings.length := (List.getElem?_eq_some_iff.mp hget).1
      rw [Env.bindings_update a π_b.pos out hget] at hb
      by_cases hp : π_b.pos = π_l.pos
      · rw [← hp, List.getElem?_set_self hlt] at hb
        simp only [Option.some.injEq, Prod.mk.injEq] at hb
        obtain ⟨rfl, rfl⟩ := hb
        obtain ⟨u, hru⟩ := Write.read_source_tuD hwr
        exact (hslot k x root₀ hk (hp ▸ hget)).write_tuD hwr hru (fun h' => hdisj.1 ⟨hp, h'⟩)
          fun h => absurd h hxH
      · rw [List.getElem?_set_ne hp] at hb
        exact hslot k x root hk hb

/-- The three shapes of a hard loan node. -/
theorem Value.HardLoanAt.nil_cases_tuD {y : Value} {a : Lifetime} (h : y.HardLoanAt [] a) :
    (∃ vis ℓ α τ_f τs, y = .mutLoan vis ℓ a α τ_f τs) ∨
      (∃ α v τ_f τs, y = .virtualMutLoan a α v τ_f τs) ∨
      ∃ ℓ α₀ α τ_p v_c vis β₀ β τ_f τs, y = .resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs := by
  rcases h with (⟨vis, ℓ, α, τ_f, τs, hr⟩ | ⟨α, v, τ_f, τs, hr⟩) |
      ⟨ℓ, α₀, α, τ_p, v_c, vis, β₀, β, τ_f, τs, hr, -⟩
  · exact .inl ⟨vis, ℓ, α, τ_f, τs, (Read.det hr (.base rfl rfl)).symm⟩
  · exact .inr (.inl ⟨α, v, τ_f, τs, (Read.det hr (.base rfl rfl)).symm⟩)
  · exact .inr (.inr ⟨ℓ, α₀, α, τ_p, v_c, vis, β₀, β, τ_f, τs, (Read.det hr (.base rfl rfl)).symm⟩)

/-- Proof-only: every hard loan of `w` is landed relative to `w` without anchor: off-spine, or
    inside an activated reserved loan's content. -/
def Value.SelfLandedD (w : Value) : Prop :=
  ∀ (X : PathElems) (a : Lifetime), w.HardLoanAt X a →
    ¬ w.FoldedSpineAlong X ∨ w.InArlArbContent X

/-- A cyclic reserved loan is a spine dead end and no hard loan. -/
theorem Value.selfLanded_cyclicResLoan_tuD {vis : Bool} {ℓ : LoanId} {Α_c : BC.LftSet}
    {β₀ β : Lifetime} {τ_f : BC.Ty} {τs : List BC.Ty} {c : Value} :
    (Value.cyclicResLoan vis ℓ Α_c β₀ β τ_f τs c).SelfLandedD := by
  intro X a hl
  cases X with
  | nil =>
      obtain ⟨y, hy, hyl⟩ := hl.split_tuD
      obtain rfl := Read.det hy (.base rfl rfl)
      rcases hyl.nil_cases_tuD with ⟨_, _, _, _, _, he⟩ | ⟨_, _, _, _, he⟩ |
          ⟨_, _, _, _, _, _, _, _, _, _, he⟩
      · cases he
      · cases he
      · cases he
  | cons e X => exact .inl (by simp [Value.FoldedSpineAlong])

/-- A fake loan over a cyclic reserved loan: its only spine step reaches the cyclic loan. -/
theorem Value.selfLanded_fake_cyclicResLoan_tuD {α' : Option Lifetime} {vis : Bool} {ℓ : LoanId}
    {Α_c : BC.LftSet} {β₀ β : Lifetime} {τ_f : BC.Ty} {τs : List BC.Ty} {c : Value} :
    (Value.fakeMutLoan α' (.cyclicResLoan vis ℓ Α_c β₀ β τ_f τs c)).SelfLandedD := by
  intro X a hl
  obtain ⟨y, hy, hyl⟩ := hl.split_tuD
  have hny : ∀ {Z}, Read (.cyclicResLoan vis ℓ Α_c β₀ β τ_f τs c) Z y →
      ¬ (Value.cyclicResLoan vis ℓ Α_c β₀ β τ_f τs c).FoldedSpineAlong Z := fun {Z} hz hs => by
    cases Z with
    | nil =>
        obtain rfl := Read.det hz (.base rfl rfl)
        rcases hyl.nil_cases_tuD with ⟨_, _, _, _, _, he⟩ | ⟨_, _, _, _, he⟩ |
            ⟨_, _, _, _, _, _, _, _, _, _, he⟩
        · cases he
        · cases he
        · cases he
    | cons e Z => simp [Value.FoldedSpineAlong] at hs
  cases X with
  | nil =>
      obtain rfl := Read.det hy (.base rfl rfl)
      rcases hyl.nil_cases_tuD with ⟨_, _, _, _, _, he⟩ | ⟨_, _, _, _, he⟩ |
          ⟨_, _, _, _, _, _, _, _, _, _, he⟩
      · cases he
      · cases he
      · cases he
  | cons e X =>
      obtain ⟨d, hd, hdy⟩ := Read.cons_iff.mp hy
      cases e with
      | loan =>
          simp only [Value.childAt, Option.some.injEq] at hd
          subst hd
          exact .inl fun hs => hny hdy (by simpa [Value.FoldedSpineAlong] using hs)
      | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at hd

/-- Every loan below an activated reserved loan is inside its content; it is no hard loan. -/
theorem Value.selfLanded_activatedResLoan_tuD {α β : Option Lifetime} {τ_p τ_c τ_f : BC.Ty}
    {c : Value} : (Value.activatedResLoan α τ_p τ_c β τ_f c).SelfLandedD := by
  intro X a hl
  obtain ⟨y, hy, hyl⟩ := hl.split_tuD
  cases X with
  | nil =>
      obtain rfl := Read.det hy (.base rfl rfl)
      rcases hyl.nil_cases_tuD with ⟨_, _, _, _, _, he⟩ | ⟨_, _, _, _, he⟩ |
          ⟨_, _, _, _, _, _, _, _, _, _, he⟩
      · cases he
      · cases he
      · cases he
  | cons e X =>
      obtain ⟨d, hd, -⟩ := Read.cons_iff.mp hy
      cases e with
      | loan => exact .inr ⟨[], X, _, rfl, .base rfl rfl, .inr ⟨α, τ_p, τ_c, β, τ_f, c, rfl⟩⟩
      | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at hd

/-- Every loan below an activated reserved borrow is inside its content; it is no hard loan. -/
theorem Value.selfLanded_activatedResBorrow_tuD {α β : Option Lifetime} {τ_p τ_f : BC.Ty}
    {c : Value} : (Value.activatedResBorrow α τ_p β τ_f c).SelfLandedD := by
  intro X a hl
  obtain ⟨y, hy, hyl⟩ := hl.split_tuD
  cases X with
  | nil =>
      obtain rfl := Read.det hy (.base rfl rfl)
      rcases hyl.nil_cases_tuD with ⟨_, _, _, _, _, he⟩ | ⟨_, _, _, _, he⟩ |
          ⟨_, _, _, _, _, _, _, _, _, _, he⟩
      · cases he
      · cases he
      · cases he
  | cons e X =>
      obtain ⟨d, hd, -⟩ := Read.cons_iff.mp hy
      cases e with
      | loan => exact .inr ⟨[], X, _, rfl, .base rfl rfl, .inl ⟨α, τ_p, β, τ_f, c, rfl⟩⟩
      | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at hd

/-- The soft twin of `Value.SelfLandedD`. -/
def Value.SelfLandedSoftD_m130I (w : Value) : Prop :=
  ∀ (X : PathElems) (a : Lifetime), w.SoftLoanAt X a →
    ¬ w.FoldedSpineAlong X ∨ w.InArlArbContent X

theorem Value.selfLandedSoft_activatedResLoan_m130I {α β : Option Lifetime} {τ_p τ_c τ_f : BC.Ty}
    {c : Value} : (Value.activatedResLoan α τ_p τ_c β τ_f c).SelfLandedSoftD_m130I := by
  intro X a hs
  obtain ⟨y, hy, hys⟩ := Value.softLoanAt_iff.mp hs
  cases X with
  | nil =>
      obtain rfl := Read.det hy (.base rfl rfl)
      exact hys.elim
  | cons e X =>
      obtain ⟨d, hd, -⟩ := Read.cons_iff.mp hy
      cases e with
      | loan => exact .inr ⟨[], X, _, rfl, .base rfl rfl, .inr ⟨α, τ_p, τ_c, β, τ_f, c, rfl⟩⟩
      | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at hd

theorem Value.selfLandedSoft_activatedResBorrow_m130I {α β : Option Lifetime} {τ_p τ_f : BC.Ty}
    {c : Value} : (Value.activatedResBorrow α τ_p β τ_f c).SelfLandedSoftD_m130I := by
  intro X a hs
  obtain ⟨y, hy, hys⟩ := Value.softLoanAt_iff.mp hs
  cases X with
  | nil =>
      obtain rfl := Read.det hy (.base rfl rfl)
      exact hys.elim
  | cons e X =>
      obtain ⟨d, hd, -⟩ := Read.cons_iff.mp hy
      cases e with
      | loan => exact .inr ⟨[], X, _, rfl, .base rfl rfl, .inl ⟨α, τ_p, β, τ_f, c, rfl⟩⟩
      | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at hd

/-- **Landing in fixed environments across the write of a self-landed value**: every hard loan
    arriving with the value is off-spine or inside activated content (`Value.SelfLandedD`), the
    others keep their landing. Round m132D (port of m130's `selfWrite_m130I`): the soft subjects
    likewise (`hselfS`, `Value.SelfLandedSoftD_m130I`), no `softTransport`. -/
theorem Env.OuterLoansLandedIn.selfWrite {Φ : Nat → Finset Lifetime} {Ω Ω' : Env}
    {E : Nat → Env} {π : Path} {w : Value} (h : Env.OuterLoansLandedIn D Φ Ω E)
    (hw : EnvWrite Ω π w Ω') (hself : w.SelfLandedD) (hselfS : w.SelfLandedSoftD_m130I)
    (hwH : ¬ w.HoldsLiveRes := by exact fun h => h) :
    Env.OuterLoansLandedIn D Φ Ω' E := by
  obtain ⟨p, W⟩ := π
  cases hw with
  | @base root out hl hwr hΩ =>
      obtain ⟨⟨b, root₀⟩, hget, hroot⟩ := Option.map_eq_some_iff.mp hl
      change root₀ = root at hroot
      subst hroot hΩ
      obtain ⟨n, hrn⟩ := Write.read_source_tuD hwr
      refine h.update hget (fun k _ x _ P α₀ hl' hn => ?_) (fun k _ x _ P α₀ hs hn => ?_)
      · by_cases hWP : W <+: P
        · obtain ⟨X, rfl⟩ := hWP
          left
          obtain ⟨y, hy, hyl⟩ := hl'.split_tuD
          obtain ⟨m, hm, hmX⟩ := Read.split hy
          obtain rfl := Read.det hm hwr.readback
          rcases hself X α₀ (Value.HardLoanAt.of_read_tuD hmX hyl) with
            hns | ⟨Q₀, R, u, rfl, hru, hu⟩
          · exact .inl fun hs => hns ((Value.FoldedSpineAlong.append_iff_tuD hwr.readback).mp hs).2
          · exact .inr (.inr (.inl ⟨W ++ Q₀, R, u, by simp, hwr.readback.append hru, hu⟩))
        · exact .inr ⟨P, α₀, hl'.write_tuD (Write.reverse_tuD hwr hrn) hWP, hn,
            fun hL => hL.write_tuD hwr hrn hWP fun h => absurd h hwH⟩
      · by_cases hWP : W <+: P
        · obtain ⟨X, rfl⟩ := hWP
          left
          obtain ⟨y, hy, hys⟩ := Value.softLoanAt_iff.mp hs
          obtain ⟨m, hm, hmX⟩ := Read.split hy
          obtain rfl := Read.det hm hwr.readback
          rcases hselfS X α₀ (Value.softLoanAt_iff.mpr ⟨y, hmX, hys⟩) with
            hns | ⟨Q₀, R, u, rfl, hru, hu⟩
          · exact .inl fun hs => hns ((Value.FoldedSpineAlong.append_iff_tuD hwr.readback).mp hs).2
          · exact .inr (.inr (.inl ⟨W ++ Q₀, R, u, by simp, hwr.readback.append hru, hu⟩))
        · exact .inr ⟨P, α₀, Value.LandSubjectAt.write_tuD (.inr hs) (Write.reverse_tuD hwr hrn)
            hWP, hn, fun hL => hL.write_tuD hwr hrn hWP fun h => absurd h hwH⟩

/-! ### Soft slots -/

/-- Proof-only (round 48, `reports/bc3-inv-gbcyc.md` §3): **the soft slots of the named bindings
    outside the current frame are landed chain-free**. Derived at every state of the End run from
    `outer_frozen` and the absence of visible outer cycle entries
    (`Env.SoftSlotsLanded.of_outerFrozen`), modulo the Q-FOLD residue. -/
def Env.SoftSlotsLanded (D : BC.DeclCtx) (F : Finset Lifetime) (Ω : Env) : Prop :=
  ∀ (i : Nat) (x : String) (root : Value) (P : PathElems) (n : Value),
    Ω.curFrame.bindings.length ≤ i → Ω.bindings[i]? = some (.named x, root) → Read root P n →
    n.SoftSlotD F → root.LandedFreeD D P

/-- The soft slot of a give-back in its source is landed chain-free. -/
theorem Env.SoftSlotsLanded.slot_tuD {F : Finset Lifetime} {a : Env} {π : Path} {n : Value}
    (h : Env.SoftSlotsLanded D F a) (hl : EnvRead a π n) (hn : n.SoftSlotD F) :
    ∀ k x root, Call.Env.outOffset (k + 1) a ≤ π.pos →
      a.bindings[π.pos]? = some (.named x, root) → root.LandedFreeD D π.projs := by
  intro k x root hk hb
  cases hl with
  | base hla hrl =>
      have hla' : a.lookup π.pos = some root := by simp [Env.lookup, hb]
      rw [hla'] at hla
      cases hla
      exact h π.pos x root π.projs n (le_trans (Env.curFrame_length_le_outOffset_tuD a k) hk) hb
        hrl hn

/-- Proof-only (round m132D; m130's `Env.BorrowSlotsLanded_m130I`): **the outer soft slots that
    are not landing subjects are landed chain-free** (`Value.SoftSlotB_m130I`). What the
    give-backs need besides `Env.DyingOuterLanded` (which covers the soft subjects of a dying
    lifetime, `Env.DyingOuterLanded.softSlot_m130I`). -/
def Env.BorrowSlotsLanded_m130I (D : BC.DeclCtx) (F : Finset Lifetime) (Ω : Env) : Prop :=
  ∀ (i : Nat) (x : String) (root : Value) (P : PathElems) (n : Value),
    Ω.curFrame.bindings.length ≤ i → Ω.bindings[i]? = some (.named x, root) → Read root P n →
    n.SoftSlotB_m130I F → root.LandedFreeD D P

/-- `Env.SoftSlotsLanded` gives it. -/
theorem Env.SoftSlotsLanded.toB_m130I {F : Finset Lifetime} {Ω : Env}
    (h : Env.SoftSlotsLanded D F Ω) : Env.BorrowSlotsLanded_m130I D F Ω := by
  intro i x root P n hi hb hr hn
  refine h i x root P n hi hb hr ?_
  rcases hn with ⟨_, _, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, _, _, _, rfl⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, rfl, hα⟩
  · exact .inl ⟨_, _, _, _, _, _, rfl⟩
  · exact .inr (.inl ⟨_, _, _, _, _, _, _, _, rfl⟩)
  · exact .inr (.inr (.inr (.inr ⟨_, _, _, _, _, _, _, _, _, _, rfl, hα⟩)))

theorem Env.BorrowSlotsLanded_m130I.slot {F : Finset Lifetime} {a : Env} {π : Path} {n : Value}
    (h : Env.BorrowSlotsLanded_m130I D F a) (hl : EnvRead a π n) (hn : n.SoftSlotB_m130I F) :
    ∀ k x root, Call.Env.outOffset (k + 1) a ≤ π.pos →
      a.bindings[π.pos]? = some (.named x, root) → root.LandedFreeD D π.projs := by
  intro k x root hk hb
  cases hl with
  | base hla hrl =>
      have hla' : a.lookup π.pos = some root := by simp [Env.lookup, hb]
      rw [hla'] at hla
      cases hla
      exact h π.pos x root π.projs n (le_trans (Env.curFrame_length_le_outOffset_tuD a k) hk) hb
        hrl hn

/-- **A soft subject of a dying lifetime at an outer slot is landed chain-free** (the soft twin of
    `Env.DyingOuterLanded.slot_tuD`; `Env.DyingOuterLanded` reads the soft subjects). -/
theorem Env.DyingOuterLanded.softSlot_m130I {G : BC.LftCtx} {a : Env} {π_l : Path} {u : Value}
    {α₀ : Lifetime} (hdl : Env.DyingOuterLanded D G a)
    (hG : ∀ α₀, α₀ ∉ G.live → α₀ ∉ a.hidden) (hl : EnvRead a π_l u) (hlu : u.SoftNode α₀)
    (hdead : BC.LftDead G (some α₀)) :
    ∀ k x root, Call.Env.outOffset (k + 1) a ≤ π_l.pos →
      a.bindings[π_l.pos]? = some (.named x, root) → root.LandedFreeD D π_l.projs := by
  intro k x root hk hb
  have hα : α₀ ∉ G.live := by
    cases hdead with
    | emptyDead hα_eq => cases hα_eq
    | dead hα_eq h => cases hα_eq; exact h
  cases hl with
  | base hla hrl =>
      have hla' : a.lookup π_l.pos = some root := by simp [Env.lookup, hb]
      rw [hla'] at hla
      cases hla
      exact (hdl.at_tuD hk hb (.inr (Value.softLoanAt_iff.mpr ⟨u, hrl, hlu⟩)) hα).free_tuD
        (Env.mem_hidden_of_lookup hla') (fun _ h => h) (hG α₀ hα)

/-- An unconditional slot fact is a conditional one. -/
theorem Env.slotCond_tuD {Φ : Nat → Finset Lifetime} {Ω : Env} {π : Path} {w : Value}
    (h : ∀ k x root, Call.Env.outOffset (k + 1) Ω ≤ π.pos →
      Ω.bindings[π.pos]? = some (.named x, root) → root.LandedFreeD D π.projs) :
    ∀ k x root, Call.Env.outOffset (k + 1) Ω ≤ π.pos →
      Ω.bindings[π.pos]? = some (.named x, root) →
      (∃ X α₀, w.LandSubjectAt X α₀ ∧ α₀ ∉ Φ k) → root.LandedFreeD D π.projs :=
  fun k x root hk hb _ => h k x root hk hb

/-- The only hard loan of a mutable loan node is itself, of its initial lifetime. -/
theorem Value.HardLoanAt.mutLoan_tuD {vis : Bool} {ℓ : LoanId} {β₀ β : Lifetime} {τ_f : BC.Ty}
    {τs : List BC.Ty} {X : PathElems} {a : Lifetime}
    (h : (Value.mutLoan vis ℓ β₀ β τ_f τs).HardLoanAt X a) : a = β₀ := by
  obtain ⟨y, hy, hyl⟩ := h.split_tuD
  cases X with
  | nil =>
      obtain rfl := Read.det hy (.base rfl rfl)
      rcases hyl.nil_cases_tuD with ⟨_, _, _, _, _, he⟩ | ⟨_, _, _, _, he⟩ |
          ⟨_, _, _, _, _, _, _, _, _, _, he⟩
      · cases he
        rfl
      · cases he
      · cases he
  | cons e X =>
      obtain ⟨c, hc, -⟩ := Read.cons_iff.mp hy
      simp [Value.childAt] at hc

/-- A lifetime dead in `G` is not in a set of lifetimes live in `G`. -/
theorem BC.LftDead.not_mem_tuD {G : BC.LftCtx} {F : Finset Lifetime} {a : Lifetime}
    (h : BC.LftDead G (some a)) (hFG : ∀ x ∈ F, x ∈ G.live) : a ∉ F := by
  cases h with
  | emptyDead hα_eq => cases hα_eq
  | dead hα_eq hn => cases hα_eq; exact fun hF => hn (hFG a hF)

/-- A mutable loan node holds no soft subject. -/
theorem Value.not_softLoanAt_mutLoan_m130I {vis : Bool} {ℓ : LoanId} {β₀ β : Lifetime}
    {τ_f : BC.Ty} {τs : List BC.Ty} {X : PathElems} {a : Lifetime} :
    ¬ (Value.mutLoan vis ℓ β₀ β τ_f τs).SoftLoanAt X a := by
  intro hs
  obtain ⟨y, hy, hys⟩ := Value.softLoanAt_iff.mp hs
  cases X with
  | nil =>
      obtain rfl := Read.det hy (.base rfl rfl)
      exact hys.elim
  | cons e X =>
      obtain ⟨c, hc, -⟩ := Read.cons_iff.mp hy
      simp [Value.childAt] at hc

/-- `Env.OuterLoansLandedIn.update` with one pull-back arm, to the landing subjects (hard or soft)
    of the old value. -/
theorem Env.OuterLoansLandedIn.update_m130I {Φ : Nat → Finset Lifetime} {Ω : Env} {E : Nat → Env}
    {i : Nat} {b : Binder} {root out : Value} (h : Env.OuterLoansLandedIn D Φ Ω E)
    (hget : Ω.bindings[i]? = some (b, root))
    (hLL : ∀ k, Call.Env.outOffset (k + 1) Ω ≤ i → ∀ x, b = .named x →
      ∀ (P : PathElems) (α₀ : Lifetime), out.LandSubjectAt P α₀ → α₀ ∉ Φ k →
        out.LandedAt D (E k) P α₀ ∨ ∃ (P₀ : PathElems) (α₀' : Lifetime),
          root.LandSubjectAt P₀ α₀' ∧ α₀' ∉ Φ k ∧
          (root.LandedAt D (E k) P₀ α₀' → out.LandedAt D (E k) P α₀)) :
    Env.OuterLoansLandedIn D Φ (Ω.update i out) E := by
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hew : EnvWrite Ω ⟨i, []⟩ out (Ω.update i out) := .base hl (.base rfl rfl) rfl
  have hoff := Call.EnvWrite.outOffset_eq hew
  have hbs := Env.bindings_update Ω i out hget
  have hlt : i < Ω.bindings.length := (List.getElem?_eq_some_iff.mp hget).1
  intro d π x root' α₀ ho hb hl' hΦ
  have hj := Env.outsideCurFrame_iterate_tuD ho
  rw [hoff, hoff] at hj
  rw [Call.Env.iterate_outFrames_getElem?, hoff, hbs] at hb
  by_cases hji : π.pos + Call.Env.outOffset d Ω = i
  · rw [hji, List.getElem?_set_self hlt] at hb
    simp only [Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    rcases hLL d (by omega) x rfl π.projs α₀ hl' hΦ with hL | ⟨P₀, α₀', hl₀, hΦ₀, hlift⟩
    · exact hL
    · refine hlift (h d ⟨π.pos, P₀⟩ x root α₀' (Env.outsideCurFrame_of_offset_tuD (fun _ => rfl) hj)
        ?_ hl₀ hΦ₀)
      rw [Call.Env.iterate_outFrames_getElem?, hji]
      exact hget
  · rw [List.getElem?_set_ne (Ne.symm hji)] at hb
    refine h d π x root' α₀ (Env.outsideCurFrame_of_offset_tuD (fun _ => rfl) hj) ?_ hl' hΦ
    rw [Call.Env.iterate_outFrames_getElem?]
    exact hb

/-- **Landing in fixed environments across the swap of a node for a node with the same landing
    subject**: the new node `x` keeps the head of the old node `n`, holds no live reservation, and
    its only landing subjects are at its root, of a lifetime of which `n` is a landing subject. -/
theorem Env.OuterLoansLandedIn.nodeSwap_m130I {Φ : Nat → Finset Lifetime} {Ω Ω' : Env}
    {E : Nat → Env} {π : Path} {x n : Value} (h : Env.OuterLoansLandedIn D Φ Ω E)
    (hw : EnvWrite Ω π x Ω') (hrd : EnvRead Ω π n)
    (hK : Value.HeadKeptTuD true n x) (hxH : ¬ x.HoldsLiveRes)
    (hsub : ∀ X a, x.LandSubjectAt X a → X = [] ∧ n.LandSubjectAt [] a) :
    Env.OuterLoansLandedIn D Φ Ω' E := by
  obtain ⟨p, W⟩ := π
  cases hw with
  | @base root out hl hwr hΩ =>
      obtain ⟨⟨b, root₀⟩, hget, hroot⟩ := Option.map_eq_some_iff.mp hl
      change root₀ = root at hroot
      subst hroot hΩ
      have hrn : Read root₀ W n := by
        cases hrd with
        | base hla hrl =>
            rw [hl] at hla
            cases hla
            exact hrl
      refine h.update_m130I hget (fun k _ y _ P α₀ hl' hn => ?_)
      by_cases hWP : W <+: P
      · obtain ⟨X, rfl⟩ := hWP
        obtain ⟨z, hz, hzl⟩ := hl'.split_tuD
        obtain ⟨m, hm, hmX⟩ := Read.split hz
        obtain rfl := Read.det hm hwr.readback
        obtain ⟨rfl, hn'⟩ := hsub X α₀ (Value.LandSubjectAt.of_read_tuD hmX hzl)
        refine .inr ⟨W, α₀, Value.LandSubjectAt.of_read_tuD hrn hn', hn, fun hL => ?_⟩
        rw [List.append_nil]
        exact hL.write_at_m1w3 hwr hrn hK hxH
      · exact .inr ⟨P, α₀, hl'.write_tuD (Write.reverse_tuD hwr hrn) hWP, hn,
          fun hL => hL.write_tuD hwr hrn hWP fun h => absurd h hxH⟩

/-- **The landing half of P3D across a give-back, for every family `Φ`** (`reports/bc3-inv-held.md`
    §C3; the landing half of `Env.P3D.giveBack`): ReorgEnd-MutableBorrow-Kill,
    ReorgEnd-PinnedMutableBorrow-Kill (the borrow's node becomes a dead end, then the content
    arrives at the loan's slot) and ReorgEnd-VirtualMutableLoan (the content arrives at the
    virtual loan's slot); the slot's loan dies, so it is landed chain-free
    (`Env.DyingOuterLanded.slot_tuD`) and so is every loan arriving below it
    (`Env.OuterLoansLandedIn.slotWrite`). Round 45: the cyclic reserved activation and the
    reserved activation of a reservation by a reserved borrow write self-landed values
    (`Value.SelfLandedD`; `Env.OuterLoansLandedIn.selfWrite`). Round 48
    (`reports/bc3-inv-gbcyc.md`): the other give-backs write at soft slots (cyclic loans, cyclic
    reserved borrows and loans, reservations and reserved borrows of a dying initial lifetime),
    landed chain-free by `Env.SoftSlotsLanded` (`hsl`, with `F` live in `G`, `hFG`).
    Round m132D, plan R3 (m130's `giveBackB_m130I`): `hsl` is only the borrow-slot fact
    `Env.BorrowSlotsLanded_m130I` (kinds 1, 2, 5); the soft subjects `RL(false)` / `CRL` of a dying
    lifetime are landed by `hdl` (`Env.DyingOuterLanded.softSlot_m130I`), the `CRL` of
    ReorgEnd-CyclicReservedBorrow needs no slot fact (node swap). Round m132D (port of `Env.OuterLoansLandedD.giveBack_m130I`, `reports/m130I-part-A.md`
    A2/A3): no residue row any more but `outerSlotRobust` (inside `slotWrite`). The soft subjects
    are handled like the hard ones (`Env.OuterLoansLandedIn.slotWrite` reads the slot fact at
    `Value.LandSubjectAt`; the self-landed values hold their soft subjects in activated content,
    `Value.SelfLandedSoftD_m130I`); ReorgEnd-ReservedBorrow-Cyclic at a reservation `RL(false)` is
    a slot write at that soft slot; the `ML(β₀)` written by ReorgEnd-CyclicReservedBorrow over the
    cyclic reserved loan `CRL(β₀)` is a node swap (`Env.OuterLoansLandedIn.nodeSwap_m130I`: same
    lifetime, path and head, carried by `Value.LandedAt.write_at_m1w3`). The former rows
    `Env.P3DTransportOpen.softTransport` and `crlFrozenSlot` are deleted. -/
theorem Env.OuterLoansLandedD.giveBack {Δ : TyVarCtx} {G : BC.LftCtx}
    {Φ : Nat → Finset Lifetime} {F : Finset Lifetime} {a b : Env}
    (hg : DirectReorgEnd.GiveBack D Δ G a b)
    (h : Env.OuterLoansLandedD D Φ a) (hdl : Env.DyingOuterLanded D G a)
    (hG : ∀ α₀, α₀ ∉ G.live → α₀ ∉ a.hidden) (hsl : Env.BorrowSlotsLanded_m130I D F a)
    (hFG : ∀ x ∈ F, x ∈ G.live)
    (hC : Env.ChainSubTuD a b) (hds : Env.DyingOuterSafe_m328B D G a) :
    Env.OuterLoansLandedD D Φ b := by
  have hdeadEnd : ∀ {α : Option Lifetime} {τ₁ τ₂ τ₃ τ₄ : BC.Ty},
      (∀ e Y, ¬ (Value.deadMutBorrow α τ₁ τ₂ τ₃ τ₄ none).FoldedSpineAlong (e :: Y)) ∧
        ∀ β, ¬ (Value.deadMutBorrow α τ₁ τ₂ τ₃ τ₄ none).LoanAt [] β := fun {_ _ _ _ _} =>
    ⟨fun e Y hs => by
      cases e with
      | var | deref | loan | cycle | bot | field | ifThenElse =>
        simp [Value.FoldedSpineAlong] at hs,
     Value.not_loanAt_tuD (fun _ _ _ _ _ _ he => by cases he) (fun _ _ _ _ _ he => by cases he)⟩
  have hIn : Env.OuterLoansLandedIn D Φ a fun _ => a := h
  cases hg with
  | mutBorrowKill _ hl hdisj hdead _ hw₁ _ _ _ hw₂ =>
      refine Env.OuterLoansLandedIn.toD ?_ hC
      exact ((hIn.envWrite_deadEnd hw₁ hdeadEnd.1 hdeadEnd.2).slotWrite hw₂
        (Env.slot_envWrite_tuD hw₁ hdisj (hdl.slot_tuD hG hl
          (.inl (.inl ⟨_, _, _, _, _, .base rfl rfl⟩)) hdead))
        ((hds.slotDead_m328B hl (.inl (.inl (.inl ⟨_, _, _, _, _, .base rfl rfl⟩))) hdead).envWrite_m328B
          hw₁ hdisj hl fun h => h.elim))
  | pinnedMutBorrowKill _ hl hdisj hdead _ hw₁ _ _ _ hw₂ =>
      refine Env.OuterLoansLandedIn.toD ?_ hC
      exact ((hIn.envWrite_deadEnd hw₁ hdeadEnd.1 hdeadEnd.2).slotWrite hw₂
        (Env.slot_envWrite_tuD hw₁ hdisj (hdl.slot_tuD hG hl
          (.inl (.inl ⟨_, _, _, _, _, .base rfl rfl⟩)) hdead))
        ((hds.slotDead_m328B hl (.inl (.inl (.inl ⟨_, _, _, _, _, .base rfl rfl⟩))) hdead).envWrite_m328B
          hw₁ hdisj hl fun h => h.elim))
  | virtualMutLoan hl hdead _ _ _ _ hw =>
      refine Env.OuterLoansLandedIn.toD ?_ hC
      exact hIn.slotWrite hw ((hdl.slot_tuD hG hl
        (.inl (.inr ⟨_, _, _, _, .base rfl rfl⟩)) hdead))
        (hds.slotDead_m328B hl (.inl (.inl (.inr ⟨_, _, _, _, .base rfl rfl⟩))) hdead)
  | cyclicMutBorrow _ hl hdisj hw₁ _ _ _ hw₂ =>
      refine Env.OuterLoansLandedIn.toD ?_ hC
      exact ((hIn.envWrite_deadEnd hw₁ hdeadEnd.1 hdeadEnd.2).slotWrite hw₂
        ((Env.slot_envWrite_tuD hw₁ hdisj
          (hsl.slot hl (.inl ⟨_, _, _, _, _, _, rfl⟩))))
        ((hds.slot_m328B hl trivial).envWrite_m328B hw₁ hdisj hl fun h => h.elim))
  | @resBorrowCyclic π_l Pi_b res_l res_b vis vis' ℓ Α_c α₀ α_b β₀ β'_l α_l β_b β_l τ_p_l τ_f_l
      τ_p_b τ_f_b_0 τ_f_b τ_s_l τ_s_b v_c v'_c v_b v'_b v_l v'_l v''_l
      hl _ hdead _ _ _ _ _ hvl hv'l hv''l hw =>
      subst hvl hv'l hv''l
      cases res_l with
      | true =>
          exact Env.OuterLoansLandedIn.toD (hIn.selfWrite hw
            Value.selfLanded_activatedResLoan_tuD Value.selfLandedSoft_activatedResLoan_m130I) hC
      | false =>
          exact Env.OuterLoansLandedIn.toD (hIn.slotWrite hw ((hdl.softSlot_m130I hG hl rfl hdead))
            (hds.slotDead_m328B hl (.inr rfl) hdead)) hC
  | @resBorrowActivate π_l π_b π_src res_l res_b vis vis' ℓ α₀ α_b β₀ β'_l α_l β_b β_l τ_p_l
      τ_f_l τ_p_b τ_f_b_0 τ_f_b τ_s_l τ_s_b v_c v_p v_b v'_b v_l v'_l v''_l v_src Ω₁ P_src Α_b
      hl hb hdead hdisj _ _ _ hvb hv'b _ _ hvl hv'l hv''l hw₁ hw₂ =>
      have hαF : α₀ ∉ F := BC.LftDead.not_mem_tuD hdead hFG
      have hslb := (Env.slot_envWrite_tuD hw₁ hdisj
        (hsl.slot hb (.inr (.inr ⟨_, _, _, _, _, _, _, _, _, _, rfl, hαF⟩)))
        (by
          subst hvl hv'l hv''l
          exact Value.not_holds_ite_m284A (fun h => h)
            (Value.not_holds_ite_m284A (fun h => h) (fun h => h))))
      cases res_l with
      | true =>
          cases res_b with
          | true =>
              subst hv'b hv''l
              exact Env.OuterLoansLandedIn.toD ((hIn.selfWrite hw₁
                Value.selfLanded_activatedResLoan_tuD
                Value.selfLandedSoft_activatedResLoan_m130I).selfWrite hw₂
                Value.selfLanded_activatedResBorrow_tuD
                Value.selfLandedSoft_activatedResBorrow_m130I) hC
          | false =>
              subst hv''l hv'b hvb
              exact Env.OuterLoansLandedIn.toD ((hIn.selfWrite hw₁
                Value.selfLanded_activatedResLoan_tuD
                Value.selfLandedSoft_activatedResLoan_m130I).slotWrite hw₂ hslb
                (.of_not_topHolds (Value.not_topHolds_m328B (fun h => h) rfl))) hC
      | false =>
          exact Env.OuterLoansLandedIn.toD ((hIn.slotWrite hw₁ ((hdl.softSlot_m130I hG hl rfl hdead))
            (hds.slotDead_m328B hl (.inr rfl) hdead)).slotWrite hw₂ hslb
            (.of_not_topHolds (by
              rw [hv'b, hvb]
              exact Value.not_topHolds_ite_m328B (Value.not_topHolds_m328B (fun h => h) rfl)
                (Value.not_topHolds_m328B (fun h => h) rfl)))) hC
  | @cyclicResBorrow π_l π_b π_src vis ℓ Α_c β₀ β β_b τ_f τ_b_0 τ_b τ_p τs τs' v_c v_p v_src Ω₁
      P_src Α_b hl hb hdisj _ _ _ hw₁ hw₂ =>
      have hslb := (Env.slot_envWrite_tuD hw₁ hdisj (hsl.slot hb (.inr (.inl ⟨_, _, _, _, _, _, _, _,
          rfl⟩))))
      refine Env.OuterLoansLandedIn.toD ((hIn.nodeSwap_m130I hw₁ hl
        (fun _ _ hh => hh) (fun hh => hh) ?_).slotWrite hw₂ hslb
        (.of_not_topHolds (Value.not_topHolds_m328B (fun h => h) rfl))) hC
      intro X a' hX
      have hX0 : X = [] := by
        obtain ⟨y, hy, -⟩ := hX.split_tuD
        cases X with
        | nil => rfl
        | cons e X =>
            obtain ⟨c, hc, -⟩ := Read.cons_iff.mp hy
            simp [Value.childAt] at hc
      subst hX0
      refine ⟨rfl, ?_⟩
      rcases hX with hX | hX
      · obtain rfl := hX.mutLoan_tuD
        exact .inr (.inr ⟨vis, ℓ, Α_c, β, τ_f, τs, v_c, .base rfl rfl⟩)
      · exact absurd hX Value.not_softLoanAt_mutLoan_m130I
  | cyclicResBorrowMutReturn hl _ hβ₀ _ _ _ _ _ _ _ hw =>
      refine Env.OuterLoansLandedIn.toD ?_ hC
      exact hIn.slotWrite hw ((hdl.softSlot_m130I hG hl rfl hβ₀))
        (hds.slotDead_m328B hl (.inr rfl) hβ₀)

/-! ### Threading along the End run -/

/-- **Dying outer loans are landed at the End's entry** (`reports/bc3-inv-held.md` §C3, claim
    C-1 of `reports/bc3-atk-held.md`): from `loans_landed`'s outer disjunct. A lifetime dead in
    `(Γ.kill Alpha)^Ω` is not frozen (`BC.NoOutliveFrozen`) and not hidden, so the outer named
    loans of it are landed, chain-free. -/
theorem Env.DyingOuterLanded.of_loansLanded {Γ : BC.LftCtx} {Alpha : Finset Lifetime} {Ω : Env}
    (hLL : Env.LoansLandedOuter D Γ Ω) (hgroup : BC.NoOutliveFrozen Γ Alpha) :
    Env.DyingOuterLanded D (Env.hctx (Γ.kill Alpha) Ω) Ω := by
  intro k π x root α₀ ho hb hl hα
  have hj := Env.outsideCurFrame_iterate_tuD ho
  rw [Call.Env.iterate_outFrames_getElem?] at hb
  have hcur := Env.curFrame_length_le_outOffset_tuD Ω k
  have hα' : α₀ ∉ (Γ.kill Alpha).live ∧ α₀ ∉ Ω.hidden := by
    rw [Env.hctx_live_mem_iff] at hα
    exact not_or.mp hα
  have hfz : α₀ ∉ Γ.frozen := fun hf => hα'.1 (hgroup α₀ hf)
  have hlu : Ω.lookup (π.pos + Call.Env.outOffset k Ω) = some root := by simp [Env.lookup, hb]
  exact ((hLL _ x root π.projs α₀ hb hl (by omega) (.inr hfz)).free_tuD
    (Env.mem_hidden_of_lookup hlu) (fun _ h => h) hα'.2).landedAt _ _

/-- With no tracked lifetime, P3D is its landing half. -/
theorem Env.P3D.of_landing_tuD {Φ : Nat → Finset Lifetime} {Ω : Env}
    (h : Env.OuterLoansLandedD D Φ Ω) : Env.P3D D (fun _ => ∅) Φ Ω :=
  ⟨fun _ _ _ _ _ _ _ _ _ _ _ _ _ htr => by
    rcases htr with ⟨h₀, -⟩ | ⟨_, -, h₀, -⟩
    · exact absurd h₀ (Finset.notMem_empty _)
    · exact absurd h₀ (Finset.notMem_empty _), h⟩

/-- **Dying outer loans stay landed along the End's runtime cleanup**: every step but the
    give-backs by the P3D transports (`DirectReorgEnd.p3D`, at no tracked lifetime), the
    give-backs by `Env.OuterLoansLandedD.giveBack` (a step's source has its hidden lifetimes live
    in `G`, `ReorgEnd.Checked`'s context equation). -/
theorem ReorgEnd.Checked.dyingOuterLanded {Δ : TyVarCtx} {G : BC.LftCtx}
    {F : Finset Lifetime} {Ω Ω' : Env} (hc : ReorgEnd.Checked D Δ G Ω Ω')
    (hC : ∀ a b, ReorgEnd.Checked D Δ G Ω a → DirectReorgEnd D Δ G a b →
      Env.ChainSubTuD a b)
    (hsl : ∀ a, ReorgEnd.Checked D Δ G Ω a → Env.BorrowSlotsLanded_m130I D F a)
    (hFG : ∀ x ∈ F, x ∈ G.live)
    (hds : ∀ a, ReorgEnd.Checked D Δ G Ω a → Env.DyingOuterSafe_m328B D G a)
    (h : Env.DyingOuterLanded D G Ω) : Env.DyingOuterLanded D G Ω' := by
  induction hc with
  | refl => exact h
  | tail hprefix hlast ih =>
      obtain ⟨-, -, hs, Γ₀, Alpha, -, hG, -⟩ := hlast
      have hGh : ∀ α₀, α₀ ∉ G.live → α₀ ∉ _ := fun α₀ hα hh => hα (by
        rw [hG, Env.hctx_live_mem_iff]
        exact .inr hh)
      exact (hs.p3D (fun hg hP => Env.P3D.of_landing_tuD
          (hP.2.giveBack hg hP.2 hGh (hsl _ hprefix) hFG (hC _ _ hprefix hs) (hds _ hprefix)))
        (hC _ _ hprefix hs) (Env.P3D.of_landing_tuD ih)).2

/-- **P3D along the End's runtime cleanup, its give-backs' landing half discharged**: the
    twin of `ReorgEnd.Checked.p3D` whose give-back premise is only the tracked-uncrossable half
    (`hgbTU`, given P3D and the dying outer loans' landing at the source); the landing half is
    `Env.OuterLoansLandedD.giveBack`, the dying outer loans threaded alongside
    (`ReorgEnd.Checked.dyingOuterLanded`). Round m178A: at the empty tracked family, as
    `ReorgEnd.Checked.p3D` (its only use, `Env.P3D.endPhase_dl`, is there). -/
theorem ReorgEnd.Checked.p3D_dl {Φ : Nat → Finset Lifetime} {Δ : TyVarCtx} {G : BC.LftCtx}
    {Ω Ω' : Env} (hc : ReorgEnd.Checked D Δ G Ω Ω')
    (hgbTU : ∀ a b, ReorgEnd.Checked D Δ G Ω a → DirectReorgEnd.GiveBack D Δ G a b →
      Env.P3D D (fun _ => ∅) Φ a → Env.DyingOuterLanded D G a →
      Env.TrackedUncrossableD D (fun _ => ∅) Φ b)
    (hC : ∀ a b, ReorgEnd.Checked D Δ G Ω a → DirectReorgEnd D Δ G a b →
      Env.ChainSubTuD a b)
    {F : Finset Lifetime}
    (hsl : ∀ a, ReorgEnd.Checked D Δ G Ω a → Env.BorrowSlotsLanded_m130I D F a)
    (hFG : ∀ x ∈ F, x ∈ G.live)
    (hds : ∀ a, ReorgEnd.Checked D Δ G Ω a → Env.DyingOuterSafe_m328B D G a)
    (h : Env.P3D D (fun _ => ∅) Φ Ω) (hdl : Env.DyingOuterLanded D G Ω) : Env.P3D D (fun _ => ∅) Φ Ω' := by
  induction hc with
  | refl => exact h
  | @tail a b hprefix hlast ih =>
      have hdla : Env.DyingOuterLanded D G a :=
        ReorgEnd.Checked.dyingOuterLanded hprefix hC hsl hFG hds hdl
      obtain ⟨-, -, hs, Γ₀, Alpha, -, hG, -⟩ := hlast
      have hGh : ∀ α₀, α₀ ∉ G.live → α₀ ∉ a.hidden := fun α₀ hα hh => hα (by
        rw [hG, Env.hctx_live_mem_iff]
        exact .inr hh)
      exact hs.p3D (fun hg hP => ⟨hgbTU a b hprefix hg hP hdla,
          hP.2.giveBack hg hdla hGh (hsl _ hprefix) hFG (hC _ _ hprefix hs) (hds _ hprefix)⟩)
        (hC _ _ hprefix hs) ih

/-- **P3D at the start of the post-phase wrap walk, the give-backs' landing half discharged**
    (`Env.P3D.endPhase` with the landing half of its premise `hgb` proved): the dying outer loans
    are landed at the End's entry (`Env.DyingOuterLanded.of_loansLanded`, from `loans_landed` and
    `BC.NoOutliveFrozen`) and threaded along the run; the give-backs' tracked-uncrossable half
    remains a premise (`hgbTU`). -/
theorem Env.P3D.endPhase_dl {Δ : TyVarCtx} {Γ : BC.LftCtx} {L Φ : Nat → Finset Lifetime}
    {Alpha : Finset Lifetime} {Ω Ω_f Ω' : Env}
    (hchecked : ReorgEnd.Checked D Δ (Env.hctx (Γ.kill Alpha) Ω)
      (Ω.endHardShrBorrows (Env.hctx (Γ.kill Alpha) Ω)) Ω_f)
    (hmetadata : Env.EndLifetimes D (Γ.kill Alpha) Ω_f Ω')
    (hP3 : Env.P3D D L Φ Ω) (hLL : Env.LoansLandedOuter D Γ Ω)
    (hgroup : BC.NoOutliveFrozen Γ Alpha)
    (hgbTU : ∀ a b, ReorgEnd.Checked D Δ (Env.hctx (Γ.kill Alpha) Ω)
        (Ω.endHardShrBorrows (Env.hctx (Γ.kill Alpha) Ω)) a →
      DirectReorgEnd.GiveBack D Δ (Env.hctx (Γ.kill Alpha) Ω) a b →
      Env.P3D D L Φ a → Env.DyingOuterLanded D (Env.hctx (Γ.kill Alpha) Ω) a →
      Env.TrackedUncrossableD D L Φ b)
    (hCc : ∀ a b, ReorgEnd.Checked D Δ (Env.hctx (Γ.kill Alpha) Ω)
        (Ω.endHardShrBorrows (Env.hctx (Γ.kill Alpha) Ω)) a →
      DirectReorgEnd D Δ (Env.hctx (Γ.kill Alpha) Ω) a b →
      Env.ChainSubTuD a b)
    (hCm : Env.ChainSubTuD Ω_f Ω')
    {F : Finset Lifetime}
    (hsl : ∀ a, ReorgEnd.Checked D Δ (Env.hctx (Γ.kill Alpha) Ω)
      (Ω.endHardShrBorrows (Env.hctx (Γ.kill Alpha) Ω)) a → Env.BorrowSlotsLanded_m130I D F a)
    (hFG : ∀ x ∈ F, x ∈ (Env.hctx (Γ.kill Alpha) Ω).live) (hL : ∀ k, L k = ∅)
    (hds : ∀ a, ReorgEnd.Checked D Δ (Env.hctx (Γ.kill Alpha) Ω)
      (Ω.endHardShrBorrows (Env.hctx (Γ.kill Alpha) Ω)) a →
      Env.DyingOuterSafe_m328B D (Env.hctx (Γ.kill Alpha) Ω) a) :
    Env.P3D D L Φ Ω'.dropDeadHidden := by
  obtain rfl : L = fun _ => ∅ := funext hL
  have hshr := Env.endHardShrBorrows_shr (Γ := Env.hctx (Γ.kill Alpha) Ω)
    (fun _ hα => BC.LftDead.dead rfl hα) Ω
  have hs : Env.P3D D (fun _ => ∅) Φ (Ω.endHardShrBorrows (Env.hctx (Γ.kill Alpha) Ω)) :=
    hP3.shrEnvEnd hshr
  have hdl : Env.DyingOuterLanded D (Env.hctx (Γ.kill Alpha) Ω)
      (Ω.endHardShrBorrows (Env.hctx (Γ.kill Alpha) Ω)) :=
    ((Env.P3D.of_landing_tuD (Env.DyingOuterLanded.of_loansLanded hLL hgroup)).shrEnvEnd hshr).2
  exact (((hchecked.p3D_dl hgbTU hCc hsl hFG hds hs hdl).endLifetimes hmetadata hCm hL).dropDeadHidden hL)

end BorrowCheck.LLBCA

end
