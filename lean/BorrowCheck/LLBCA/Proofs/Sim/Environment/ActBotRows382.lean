module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HidDropAct379

@[expose] public section

/-! # V1-R4: the in-content `⊥` row by the first index-free node (round m382B)

Proof-only. Round m379B's `Env.ActBotRow_m379B` (the `bot` hook of the descent at an activated
site) was proved when a mutable borrow lies below the `⊥` node (`Env.actBotRowOfMB_m379B`,
WRAP-MB). Here the `⊥` row wraps the FIRST node `C` below the `⊥` node `N` on the subject's path
whose forgettability is index-free — a box, a mutable borrow or an activated reserved borrow —
and the remaining stops are isolated:

* `Write.isWrap_m382B`, `Value.wrapCounts_zero_m382B`, **`Write.sig7Lt_wrapBot_m382B`**: a
  `⊥(some C)` wrap at any folded-spine path lowers V1's node-level order of the root (round m79C's
  count if no wrapper lies above, else the 7th count; this is the "refined lift" round m379B
  asked for: `⊥(some _)` is passable for round m72D's count);
* `Env.actRowW_m382B`: round m379B's generic in-content row with the order given at the root;
* `Env.actBotRowC_m382B`: WRAP-C — the wrap of an index-free `C` below `N` (round m362B's
  WRAP-MB for any index-free node);
* the stops of the subject's path below `N` (`SpineToA_m363I.firstStop_m382B`) and the
  contradiction when the path reaches the subject without crossing a box or a mutable borrow. -/

namespace BorrowCheck.BC

variable {D : DeclCtx} {Δ : TyVarCtx}

/-- **A reserved-borrow type forgettable at one index and flag is forgettable at all** (the
    ARB twin of round m361I's `Forgettable.mutBorrow_anyIndex_m361I`: Forgettable-ReservedBorrow
    goes through a mutable borrow type, whose current is checked `inside`). -/
theorem Forgettable.resBorrow_anyIndex_m382B {Γ : LftCtx} {α β : Option Lifetime} {p f : Ty}
    (hD : D.WellFormed) (hw : (Ty.resBorrow α p β f).WellFormed D Δ) {Α : LftSet} {ins : Bool}
    (h : Forgettable D Δ Γ Α ins (.resBorrow α p β f)) (Α' : LftSet) (ins' : Bool) :
    Forgettable D Δ Γ Α' ins' (.resBorrow α p β f) := by
  have hh := h.forgetHead hD hw
  simp only [ForgetHead, LftVar.toFree?_bind_free] at hh
  exact .resBorrow rfl (.mutBorrow rfl hh.1 hh.2.change_alpha_inside)

/-- **Forgettability descends along a loan path crossing no indirection, with its flag**
    (round m362B's `Ty.LoanAtFP.forgettable_m362B` keeping `inside`: only a box or a mutable
    borrow — a `.deref` step — sets it). -/
theorem Ty.LoanAtFP.forgettable_noDeref_m382B (hD : D.WellFormed) :
    ∀ {u P m}, Ty.LoanAtFP u P m → PathElem.deref ∉ P → ∀ {Γ : LftCtx} {Α : LftSet}
      {inside : Bool}, u.WellFormed D Δ → Forgettable D Δ Γ Α inside u →
      ∃ (Α' : LftSet), Forgettable D Δ Γ Α' inside m := by
  intro u P m h
  induction h with
  | nil => exact fun _ _ _ _ _ hf => ⟨_, hf⟩
  | box _ _ => exact fun hd => absurd (List.mem_cons_self ..) hd
  | mutBorrow _ _ => exact fun hd => absurd (List.mem_cons_self ..) hd
  | tuple hget _ ih =>
      intro hd Γ Α inside hw hf
      have hh := hf.forgetHead hD hw
      simp only [ForgetHead] at hh
      have hmem := List.mem_of_getElem? hget
      exact ih (fun h' => hd (List.mem_cons_of_mem _ h')) (Ty.WellFormed.tuple_iff.mp hw _ hmem)
        (hh _ hmem)
  | cons hget _ ih =>
      intro hd Γ Α inside hw hf
      have hh := hf.forgetHead hD hw
      simp only [ForgetHead] at hh
      have hmem := List.mem_of_getElem? hget
      exact ih (fun h' => hd (List.mem_cons_of_mem _ h')) ((Ty.WellFormed.cons_iff.mp hw).2.2 _ hmem)
        (hh _ hmem)
  | mutLoan _ ih =>
      intro hd Γ Α inside hw hf
      have hh := hf.forgetHead hD hw
      simp only [ForgetHead] at hh
      exact ih (fun h' => hd (List.mem_cons_of_mem _ h')) (Ty.WellFormed.mutLoan_iff.mp hw).1 hh.2.1
  | shrLoan _ ih =>
      intro hd Γ Α inside hw hf
      have hh := hf.forgetHead hD hw
      simp only [ForgetHead] at hh
      exact ih (fun h' => hd (List.mem_cons_of_mem _ h')) (Ty.WellFormed.shrLoan_iff.mp hw).1 hh.2.1
  | ite0 _ ih =>
      intro hd Γ Α inside hw hf
      have hh := hf.forgetHead hD hw
      simp only [ForgetHead] at hh
      exact ih (fun h' => hd (List.mem_cons_of_mem _ h')) (Ty.WellFormed.ifThenElse_iff.mp hw).2.1
        hh.1
  | ite1 _ ih =>
      intro hd Γ Α inside hw hf
      have hh := hf.forgetHead hD hw
      simp only [ForgetHead] at hh
      exact ih (fun h' => hd (List.mem_cons_of_mem _ h')) (Ty.WellFormed.ifThenElse_iff.mp hw).2.2
        hh.2
  | variants hl hget _ ih =>
      intro hd Γ Α inside hw hf
      have hh := hf.forgetHead hD hw
      simp only [ForgetHead] at hh
      obtain ⟨hk, hυe⟩ := List.getElem?_eq_some_iff.mp hget
      exact ih (fun h' => hd (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h')))
        (hυe ▸ (Ty.WellFormed.variants_inv hw).2 _ _ hl _ hk)
        (hh _ (Variants.lookup_mem hl) _ (List.mem_of_getElem? hget))


/-- **Replacing a node along a loan path crossing no indirection keeps forgettability**, when the
    replacement is forgettable wherever the replaced node is (round m361I's
    `Forgettable.replace_m361I` for a monotone replacement; no `.deref` step, so no mutable
    borrow's premise is touched). -/
theorem Forgettable.replaceMono_m382B (hD : D.WellFormed) {w : Ty} :
    ∀ {σ u σ' : Ty} {R : PathElems}, Ty.LoanReplaceFP σ R u w σ' → σ.WellFormed D Δ →
      PathElem.deref ∉ R →
      ∀ {Γ : LftCtx}, (∀ (Α : LftSet) (ins : Bool), Forgettable D Δ Γ Α ins u →
        Forgettable D Δ Γ Α ins w) →
      ∀ {Α : LftSet} {ins : Bool}, Forgettable D Δ Γ Α ins σ → Forgettable D Δ Γ Α ins σ' := by
  intro σ u σ' R hr
  induction hr with
  | nil => intro _ _ Γ hw Α ins hF; exact hw Α ins hF
  | box _ _ => intro _ hd; exact absurd (List.mem_cons_self ..) hd
  | mutBorrow _ _ => intro _ hd; exact absurd (List.mem_cons_self ..) hd
  | @tuple τs i τ τ' u w P hget _ ih =>
      intro hwf hd Γ hw Α ins hF
      have hh := hF.forgetHead hD hwf
      simp only [ForgetHead] at hh
      refine .tuple rfl fun j hj => ?_
      have hj' : j < τs.length := by simpa using hj
      by_cases hji : j = i
      · subst hji
        simp only [List.getElem_set_self]
        have hmem : τ ∈ τs := List.mem_of_getElem? hget
        exact ih (Ty.WellFormed.tuple_iff.mp hwf _ hmem) (fun h' => hd (List.mem_cons_of_mem _ h'))
          hw (hh _ hmem)
      · simp only [List.getElem_set_ne (Ne.symm hji)]
        exact hh _ (List.getElem_mem hj')
  | @cons T n τs υs k υ υ' u w P hget _ ih =>
      intro hwf hd Γ hw Α ins hF
      have hh := hF.forgetHead hD hwf
      simp only [ForgetHead] at hh
      obtain ⟨-, ⟨T_d, hT, hlenτ, hn, hlenυ, -⟩, hυwf⟩ := Ty.WellFormed.cons_iff.mp hwf
      refine .cons rfl hT hlenτ hn (by simpa [TypeDecl.length_fieldTypes] using hlenυ.symm)
        fun j hj => ?_
      have hj' : j < υs.length := by simpa using hj
      by_cases hjk : j = k
      · subst hjk
        simp only [List.getElem_set_self]
        have hmem : υ ∈ υs := List.mem_of_getElem? hget
        exact ih (hυwf _ hmem) (fun h' => hd (List.mem_cons_of_mem _ h')) hw (hh _ hmem)
      · simp only [List.getElem_set_ne (Ne.symm hjk)]
        exact hh _ (List.getElem_mem hj')
  | @mutLoan α τ τ' u w P _ ih =>
      intro hwf hd Γ hw Α ins hF
      have hh := hF.forgetHead hD hwf
      simp only [ForgetHead] at hh
      have hc := Ty.WellFormed.mutLoan_iff.mp hwf
      exact .mutLoan (β := LftVar.toFree? α)
        (by simp only [LftVar.monadLift_eq_ofOpt, LftVar.ofOpt_toFree?_of_closed hc.2])
        (ih hc.1 (fun h' => hd (List.mem_cons_of_mem _ h')) hw hh.2.1) hh.1
  | @shrLoan α τ τ' u w P _ ih =>
      intro hwf hd Γ hw Α ins hF
      have hh := hF.forgetHead hD hwf
      simp only [ForgetHead] at hh
      have hc := Ty.WellFormed.shrLoan_iff.mp hwf
      exact .shrLoan (β := LftVar.toFree? α)
        (by simp only [LftVar.monadLift_eq_ofOpt, LftVar.ofOpt_toFree?_of_closed hc.2])
        (ih hc.1 (fun h' => hd (List.mem_cons_of_mem _ h')) hw (by
            have e : Α ∪ {LftVar.toFree? α} = insert (LftVar.toFree? α) Α := by
              ext x; simp [or_comm]
            rw [e]; exact hh.2.1)) hh.1
  | ite0 _ ih =>
      intro hwf hd Γ hw Α ins hF
      have hh := hF.forgetHead hD hwf
      simp only [ForgetHead] at hh
      exact .ifThenElse rfl (ih (Ty.WellFormed.ifThenElse_iff.mp hwf).2.1
        (fun h' => hd (List.mem_cons_of_mem _ h')) hw hh.1) hh.2
  | ite1 _ ih =>
      intro hwf hd Γ hw Α ins hF
      have hh := hF.forgetHead hD hwf
      simp only [ForgetHead] at hh
      exact .ifThenElse rfl hh.1 (ih (Ty.WellFormed.ifThenElse_iff.mp hwf).2.2
        (fun h' => hd (List.mem_cons_of_mem _ h')) hw hh.2)
  | @variants T τs V n υs k υ υ' u w P hl hget _ ih =>
      intro hwf hd Γ hw Α ins hF
      have hh := hF.forgetHead hD hwf
      simp only [ForgetHead] at hh
      obtain ⟨-, ⟨T_d, hT, hτlen, hVlen, hlenF, -⟩, -⟩ := Ty.WellFormedL.variants_iff.mp hwf.toL
      have hnV : n < V.length := Variants.lt_length_of_lookup hl
      have hυwf := (Ty.WellFormed.variants_inv hwf).2 n υs hl
      refine .variants rfl hT hτlen (by rw [List.length_set]; exact hVlen.symm)
        (fun m υs₁ hm => ?_) (fun m υs₁ hm j hj => ?_)
      · by_cases hmn : m = n
        · subst hmn
          rw [Variants.lookup_set_self hnV] at hm
          cases hm
          rw [List.length_set]
          exact (hlenF m υs hl).symm
        · rw [Variants.lookup_set_ne hmn] at hm
          exact (hlenF m υs₁ hm).symm
      · by_cases hmn : m = n
        · subst hmn
          rw [Variants.lookup_set_self hnV] at hm
          cases hm
          have hj' : j < υs.length := by simpa using hj
          by_cases hjk : j = k
          · subst hjk
            simp only [List.getElem_set_self]
            have hmem : υ ∈ υs := List.mem_of_getElem? hget
            obtain ⟨hkl, hυe⟩ := List.getElem?_eq_some_iff.mp hget
            exact ih (hυe ▸ hυwf j hkl)
              (fun h' => hd (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h'))) hw
              (hh _ (Variants.lookup_mem hl) _ hmem)
          · simp only [List.getElem_set_ne (Ne.symm hjk)]
            exact hh _ (Variants.lookup_mem hl) _ (List.getElem_mem hj')
        · rw [Variants.lookup_set_ne hmn] at hm
          exact hh _ (Variants.lookup_mem hm) _ (List.getElem_mem hj)

/-- **A reserved-loan type keeps its forgettability when its future does** (any index and
    flag). -/
theorem Forgettable.resLoanF_m382B (hD : D.WellFormed) {Γ : LftCtx} {α β : Option Lifetime}
    {τp τc τf τf'' : Ty} (hw : (Ty.resLoan α τp τc β τf).WellFormed D Δ)
    (hfg : ∀ (Α : LftSet) (ins : Bool), Forgettable D Δ Γ Α ins τf →
      Forgettable D Δ Γ Α ins τf'')
    {Α : LftSet} {ins : Bool} (h : Forgettable D Δ Γ Α ins (.resLoan α τp τc β τf)) :
    Forgettable D Δ Γ Α ins (.resLoan α τp τc β τf'') := by
  have hh := h.forgetHead hD hw
  simp only [ForgetHead, LftVar.toFree?_bind_free] at hh
  obtain ⟨⟨hsub, hfc⟩, hside, hff, -⟩ := hh
  exact .resLoan rfl (.mutBorrow rfl hsub hfc) (.mutLoan rfl (hfg _ _ hff) hside)

end BorrowCheck.BC

namespace BorrowCheck.LLBCA

open BorrowCheck.LLBCA.HidingShapes

variable {D : BC.DeclCtx}

/-! ## The order of a `⊥(some C)` wrap -/

/-- Writing strictly below a wrapper of round m72D's kind gives a wrapper. -/
theorem Write.isWrap_m382B {x x' nv : Value} {e : PathElem} {P : PathElems}
    (hw : Write x (e :: P) nv x') (hx : x.IsWrap_m72D) : x'.IsWrap_m72D := by
  cases hw with
  | base hP _ => cases hP
  | virtualMutLoan _ _ hout _ | activatedResLoan _ _ hout _ =>
      subst hout
      trivial
  | var hv _ _ _ | derefBox hv _ _ _ | derefMutBorrow hv _ _ _ | cyclicMutBorrow hv _ _ _
  | pinnedMutBorrow hv _ _ _ | fakeMutLoan hv _ _ _ | bot hv _ _ _ | shrLoan hv _ _ _
  | activatedResBorrow hv _ _ _ | resLoan hv _ _ _ | cyclicResLoan hv _ _ _
  | ifThenElse hv _ _ _ | deadMutBorrow hv _ _ _ | deadShrBorrow hv _ _ _
  | fieldTuple hv _ _ _ _ | fieldAdt hv _ _ _ _ | fieldVariants hv _ _ _ _ =>
      subst hv
      exact hx.elim

/-- A wrapper of round m72D's kind counts `0` for round m79C's and round m72D's counts. -/
theorem Value.wrapCounts_zero_m382B {x : Value} (hx : x.IsWrap_m72D) :
    x.openNodesP_m79C = 0 ∧ x.openNodes_m72D = 0 := by
  cases x with
  | virtualMutLoan | activatedResLoan => exact ⟨rfl, rfl⟩
  | lit | var | tuple | variants | mutLoan | mutBorrow | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow
  | pinnedMutBorrow | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow | resBorrow
  | activatedResBorrow | cyclicResBorrow | resLoan | cyclicResLoan | box | adt | bot | fnPtr
  | ifThenElse => exact hx.elim

/-- **A `⊥(some C)` wrap at any folded-spine path lowers V1's node-level order of the root**
    (the refined lift): `openMbCount` if `C` holds an open mutable borrow; otherwise the first two
    counts are kept, and round m79C's count goes down if no wrapper lies above the written node,
    while below a wrapper (an ARL: a folded spine crosses no VML) round m79C's and round m72D's
    counts are kept and the 7th goes down (`foldedCnt` and `visShr` count through `⊥(some _)`). -/
theorem Write.sig7Lt_wrapBot_m382B {w w' C : Value} {A : BC.Ty} {P : PathElems}
    (hw : Write w P (.bot (some C) A) w') (hr : Read w P C) (hsp : w.FoldedSpineAlong P)
    (hP : 0 < C.openNodesP_m79C) (hA : 0 < C.openNodesA_m363I) :
    Value.sig7Lt_m375B w' w := by
  have e1 := hw.openMbCount_add hr hsp.var_bot_not_mem.2 hsp.noVmlAlong_m375B
  have e2 := hw.rlTrueCount_add hr
  have e5 := hw.foldedCnt_add_m81D hr
  have e6 := hw.visShr_add_m81D hr
  have e7 := hw.openNodesA_add_m375B hr hsp
  simp only [Value.openMbCount, Value.rlTrueCount, Value.foldedCnt_m81D, Value.visShr_m81D,
    Value.openNodesA_m363I] at e1 e2 e5 e6 e7
  rw [Value.sig7Lt_m375B.iff]
  by_cases hmb : 0 < C.openMbCount
  · exact .inl (by omega)
  refine .inr ⟨by omega, .inr ⟨by omega, ?_⟩⟩
  by_cases hnw : w.NoWrapAlong_m72D P
  · have e3 := hw.openNodesP_add_m79C hr hnw hsp.var_bot_not_mem.2
    simp only [Value.openNodesP_m79C] at e3
    exact .inl (by omega)
  · have hex : ∃ (P₁ : PathElems) (e : PathElem) (P₂ : PathElems) (x : Value),
        P = P₁ ++ e :: P₂ ∧ Read w P₁ x ∧ x.IsWrap_m72D := by
      by_contra hno
      exact hnw fun P₁ e P₂ x hP hrx hx => hno ⟨P₁, e, P₂, x, hP, hrx, hx⟩
    obtain ⟨P₁, e, P₂, x, rfl, hrx, hx⟩ := hex
    obtain ⟨v₁, v₁', hr1, hw1, hw0⟩ := hw.split
    cases Read.det hr1 hrx
    have hz := Value.wrapCounts_zero_m382B hx
    have hz' := Value.wrapCounts_zero_m382B (hw1.isWrap_m382B hx)
    have h3 := hw0.openNodesP_eq_m92C hrx (hz'.1.trans hz.1.symm)
    have h4 := hw0.openNodes_eq_m76D hrx (hz'.2.trans hz.2.symm)
    exact .inr ⟨h3, .inr ⟨h4, .inr ⟨by omega, .inr ⟨by omega, by omega⟩⟩⟩⟩

/-! ## The stops of the subject's path below a node -/

/-- Proof-only (round m382B): **the stops of a `SpineToA` path**: a box, a mutable borrow, an
    activated reserved borrow (the three index-free nodes), an activated reserved loan, a folded
    ADT, a live reservation, or the end of the path (the subject itself). -/
def Value.BotStop_m382B (C : Value) (Rrest : PathElems) : Prop :=
  (∃ w, C = .box w) ∨
  (∃ (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τp0 τp : BC.Ty) (w : Value),
    C = .mutBorrow ℓ α₀ α τp0 τp w) ∨
  (∃ (α : Option Lifetime) (τp : BC.Ty) (β : Option Lifetime) (τf : BC.Ty) (w : Value),
    C = .activatedResBorrow α τp β τf w) ∨
  (∃ (α : Option Lifetime) (τp τc : BC.Ty) (β : Option Lifetime) (τf : BC.Ty) (w : Value),
    C = .activatedResLoan α τp τc β τf w) ∨
  (∃ (T : String) (n : Nat) (hd : Option AdtHeader) (τs : List BC.Ty) (vs : List Value)
    (ηs : List Lifetime) (φ : Bool), C = .adt T n false hd τs vs ηs none φ) ∨
  C.IsLiveRes ∨ Rrest = []

/-- **The first stop below a node** (proved): along a `SpineToA` path, the first box, mutable
    borrow, activated node, folded ADT, live reservation or the subject is read at an `SLPathFP`
    prefix whose BC image crosses no indirection. Merge m639A: given a structural walk of `N`'s
    view along the path's type path (`hw`), which places the actual constructor of every set of
    variants on the path among its variants (the guard of `SLPathFP.variants`). -/
theorem SpineToA_m363I.firstStop_m382B {N u : Value} {Rrest : PathElems} {π : List HStep_m61D}
    (h : SpineToA_m363I N Rrest π u) {Γ Γe : BC.LftCtx} {τe : BC.Ty}
    (hw : WalkTo_m61D D Γ N.toBC π Γe τe) :
    ∃ (R₂ Rrest₂ : PathElems) (P₂ : BC.PathElems) (C : Value) (π₂ : List HStep_m61D),
      Rrest = R₂ ++ Rrest₂ ∧ N.SLPathFP R₂ P₂ ∧ Read N R₂ C ∧ BC.PathElem.deref ∉ P₂ ∧
      SpineToA_m363I C Rrest₂ π₂ u ∧ Value.BotStop_m382B C Rrest₂ := by
  induction h generalizing Γ Γe τe with
  | nil => exact ⟨[], [], [], _, [], rfl, .nil, .base rfl rfl, by simp, .nil, .inr (.inr (.inr
      (.inr (.inr (.inr rfl)))))⟩
  | box h _ => exact ⟨[], _, [], _, _, rfl, .nil, .base rfl rfl, by simp, .box h,
      .inl ⟨_, rfl⟩⟩
  | mutBorrow h _ => exact ⟨[], _, [], _, _, rfl, .nil, .base rfl rfl, by simp, .mutBorrow h,
      .inr (.inl ⟨_, _, _, _, _, _, rfl⟩)⟩
  | @tuple ws j w u R π hget _ ih =>
      simp only [Value.toBC] at hw
      have hg' : (ws.map Value.toBC)[j]? = some w.toBC := by simp [hget]
      cases hw with
      | tuple hk hw' =>
          rw [hg'] at hk
          cases hk
          obtain ⟨R₂, Rrest₂, P₂, C, π₂, rfl, hs, hr, hd, hsp, hst⟩ := ih hw'
          exact ⟨_ :: R₂, Rrest₂, _ :: P₂, C, π₂, rfl, .tuple hget hs,
            Read.cons_iff.mpr ⟨_, by simp [Value.childAt, hget], hr⟩, by simpa using hd, hsp, hst⟩
  | @adt T n c hd τs vs ηs φ k w u R π hget h ih =>
      cases c with
      | true =>
          simp only [Value.toBC] at hw
          have hg' : (vs.map Value.toBC)[k]? = some w.toBC := by simp [hget]
          cases hw with
          | cons hk hw' =>
              rw [hg'] at hk
              cases hk
              obtain ⟨R₂, Rrest₂, P₂, C, π₂, rfl, hs, hr, hdr, hsp, hst⟩ := ih hw'
              exact ⟨_ :: R₂, Rrest₂, _ :: P₂, C, π₂, rfl, .adt hget hs,
                Read.cons_iff.mpr ⟨_, by simp [Value.childAt, hget], hr⟩, by simpa using hdr,
                hsp, hst⟩
      | false =>
          exact ⟨[], _, [], _, _, rfl, .nil, .base rfl rfl, by simp, .adt hget h,
            .inr (.inr (.inr (.inr (.inl ⟨_, _, _, _, _, _, _, rfl⟩))))⟩
  | @variants T n τs vs V k w u R π hget _ ih =>
      simp only [Value.toBC] at hw
      have hg' : (vs.map Value.toBC)[k]? = some w.toBC := by simp [hget]
      cases hw with
      | variants hl hk hw' =>
          have hnV : n < V.length := by
            simpa using BC.Variants.lt_length_of_lookup hl
          rw [BC.Variants.lookup_set_self hnV] at hl
          cases hl
          rw [hg'] at hk
          cases hk
          obtain ⟨R₂, Rrest₂, P₂, C, π₂, rfl, hs, hr, hd, hsp, hst⟩ := ih hw'
          exact ⟨_ :: R₂, Rrest₂, _ :: _ :: P₂, C, π₂, rfl, .variants hnV hget hs,
            Read.cons_iff.mpr ⟨_, by simp [Value.childAt, hget], hr⟩, by simpa using hd, hsp, hst⟩
  | @fakeMutLoan a₁ w u R π _ ih =>
      simp only [Value.toBC] at hw
      have hw' : ∃ Γ' Γe' τe', WalkTo_m61D D Γ' w.toBC π Γe' τe' := by
        cases hw with
        | nil => exact ⟨Γ, Γ, w.toBC, .nil⟩
        | mutLoanL _ hw₁ => exact ⟨_, _, _, hw₁⟩
      obtain ⟨Γ', Γe', τe', hw'⟩ := hw'
      obtain ⟨R₂, Rrest₂, P₂, C, π₂, rfl, hs, hr, hd, hsp, hst⟩ := ih hw'
      exact ⟨_ :: R₂, Rrest₂, _ :: P₂, C, π₂, rfl, .fakeMutLoan hs,
        Read.cons_iff.mpr ⟨_, rfl, hr⟩, by simpa using hd, hsp, hst⟩
  | @shrLoan vis ℓ a w u R π _ ih =>
      cases vis with
      | true =>
          simp only [Value.toBC] at hw
          have hw' : ∃ Γe' τe', WalkTo_m61D D Γ w.toBC π Γe' τe' := by
            cases hw with
            | nil => exact ⟨Γ, w.toBC, .nil⟩
            | shrLoanL hw₁ => exact ⟨_, _, hw₁⟩
          obtain ⟨Γe', τe', hw'⟩ := hw'
          obtain ⟨R₂, Rrest₂, P₂, C, π₂, rfl, hs, hr, hd, hsp, hst⟩ := ih hw'
          exact ⟨_ :: R₂, Rrest₂, _ :: P₂, C, π₂, rfl, .shrLoanVis hs,
            Read.cons_iff.mpr ⟨_, rfl, hr⟩, by simpa using hd, hsp, hst⟩
      | false =>
          simp only [Value.toBC] at hw
          obtain ⟨R₂, Rrest₂, P₂, C, π₂, rfl, hs, hr, hd, hsp, hst⟩ := ih hw
          exact ⟨_ :: R₂, Rrest₂, P₂, C, π₂, rfl, .shrLoanHid hs,
            Read.cons_iff.mpr ⟨_, rfl, hr⟩, hd, hsp, hst⟩
  | resLoan h _ => exact ⟨[], _, [], _, _, rfl, .nil, .base rfl rfl, by simp, .resLoan h,
      .inr (.inr (.inr (.inr (.inr (.inl trivial)))))⟩
  | @ite s b w τ₀ τ u R π _ ih =>
      cases b with
      | true =>
          simp only [Value.toBC, if_true] at hw
          cases hw with
          | ite hw' =>
              simp only [if_true] at hw'
              obtain ⟨R₂, Rrest₂, P₂, C, π₂, rfl, hs, hr, hd, hsp, hst⟩ := ih hw'
              exact ⟨_ :: R₂, Rrest₂, _ :: P₂, C, π₂, rfl, .iteT hs,
                Read.cons_iff.mpr ⟨_, rfl, hr⟩, by simpa using hd, hsp, hst⟩
      | false =>
          simp only [Value.toBC, Bool.false_eq_true, if_false] at hw
          cases hw with
          | ite hw' =>
              simp only [Bool.false_eq_true, if_false] at hw'
              obtain ⟨R₂, Rrest₂, P₂, C, π₂, rfl, hs, hr, hd, hsp, hst⟩ := ih hw'
              exact ⟨_ :: R₂, Rrest₂, _ :: P₂, C, π₂, rfl, .iteF hs,
                Read.cons_iff.mpr ⟨_, rfl, hr⟩, by simpa using hd, hsp, hst⟩
  | arl h _ => exact ⟨[], _, [], _, _, rfl, .nil, .base rfl rfl, by simp, .arl h,
      .inr (.inr (.inr (.inl ⟨_, _, _, _, _, _, rfl⟩)))⟩
  | arb h _ => exact ⟨[], _, [], _, _, rfl, .nil, .base rfl rfl, by simp, .arb h,
      .inr (.inr (.inl ⟨_, _, _, _, _, rfl⟩))⟩

/-! ## The generic in-content row with the order at the root -/

/-- **Round m379B's generic in-content row, the order given at the root** (proved; the proof of
    `Env.actRow_m379B` with `Value.ActLt_m379B` replaced by a decrease of V1's node-level order
    for every folded-spine write of the new node; round m493B: with `hu₀`, the step's R10.3
    data). -/
theorem Env.actRowW_m382B {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hs : Env.RealState_m68D D Δ Γ Ω) {i : Nat} {x : String} {root : Value}
    {Q P : PathElems} {N c N₀ u₀ : Value} {τt : BC.Ty}
    (hcur : i < Ω.curFrame.bindings.length) (hget : Ω.bindings[i]? = some (.named x, root))
    (hQ : root.FoldedSpineAlong Q) (hrA : Read root Q N) (hN : Value.ActSite_m363I N c τt)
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
      BC.Subtype D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) c'.toBC τt)
    (hlt : ∀ {w w' : Value} {P' : PathElems}, Write w P' u₀ w' → Read w P' N₀ →
      w.FoldedSpineAlong P' → Value.sig7Lt_m375B w' w)
    (hu₀ : N₀.FFAR D Δ (Env.hctx Γ Ω) → u₀.FFAR D Δ (Env.hctx Γ Ω)) :
    Env.StepLtA_m375B Env.foldedCnt_m81D Env.visShr_m81D D Δ Γ Ω := by
  obtain ⟨c', hwP⟩ := read_write_exists hrN u₀
  have hcP : c.FoldedSpineAlong P := hP.foldedSpine P
  rcases hN with ⟨α, τp, τc, β, τf, rfl, rfl⟩ | ⟨α, τp, β, τf, rfl, rfl⟩
  · obtain ⟨out, hwA, hstep⟩ := Env.actContentRewrite_m363I hs.1 hcur hget hQ hrA hP hrN hwP
      hleaf hxwf hxal (by rw [BC.LftVar.monadLift_eq_ofOpt]; exact hre c' hwP)
    have hwAll : Write root (Q ++ .loan :: P) u₀ out :=
      Write.append hrA (.activatedResLoan rfl rfl rfl hwP) hwA
    have hrAll : Read root (Q ++ .loan :: P) N₀ :=
      hrA.append (Read.cons_iff.mpr ⟨c, by simp [Value.childAt], hrN⟩)
    have hspAll : root.FoldedSpineAlong (Q ++ .loan :: P) :=
      (Value.FoldedSpineAlong.append_iff_tuD hrA).mpr ⟨hQ, by simpa [Value.FoldedSpineAlong] using hcP⟩
    exact ⟨Ω.update i out, .single (.toBCRewrite hstep hanc hkept hmb
        fun _ => Env.viewKeptFF_arl_m493B hget hrA hwA hP hrN hwP hu₀),
      Env.realLtA_update_lt_m375B hget (hlt hwAll hrAll hspAll)⟩
  · obtain ⟨out, hwA, hstep⟩ := Env.actContentRewriteB_m375B hs.1 hcur hget hQ hrA hP hrN hwP
      hleaf hxwf hxal (by rw [BC.LftVar.monadLift_eq_ofOpt]; exact hre c' hwP)
    have hwAll : Write root (Q ++ .loan :: P) u₀ out :=
      Write.append hrA (.activatedResBorrow rfl rfl rfl hwP) hwA
    have hrAll : Read root (Q ++ .loan :: P) N₀ :=
      hrA.append (Read.cons_iff.mpr ⟨c, by simp [Value.childAt], hrN⟩)
    have hspAll : root.FoldedSpineAlong (Q ++ .loan :: P) :=
      (Value.FoldedSpineAlong.append_iff_tuD hrA).mpr ⟨hQ, by simpa [Value.FoldedSpineAlong] using hcP⟩
    exact ⟨Ω.update i out, .single (.toBCRewrite hstep hanc hkept hmb
        fun _ => Env.viewKeptFF_arb_m493B hget hrA hwA hP hrN hwP hu₀),
      Env.realLtA_update_lt_m375B hget (hlt hwAll hrAll hspAll)⟩

/-! ## WRAP-C: the `⊥` wrap of an index-free node below the `⊥` node -/

/-- **WRAP-C in the content of an activated site** (proved; round m379B's
    `Env.actBotRowMB_m379B` for any node `C` whose forgettability is index-free): the descent
    types a content node `N` (at the `SLPathFP` prefix `R₁`, BC image `P₁`) `N ≤ ⊥A` at its index
    `Α'`, with its rebuild to the site's target; `C` lies below `N` along an `SLPathFP` segment
    `Rm` whose BC image `Pm` crosses no mutable borrow of `N`'s view, `C`'s forgettability at one
    index gives it at every index (`hCi`), and `C` counts for round m79C's and V1's 7th count.
    Then the node change `C ↦ ⊥(some C, toBC C)` at `R₁ ++ Rm` is a REAL step of class
    `toBCRewrite` lowering V1's 7-key. -/
theorem Env.actBotRowC_m382B {b : Bool} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hs : Env.RealState_m68D D Δ Γ Ω) {i : Nat} {x : String} {root Nd c : Value}
    {Q₀ : PathElems} {τt : BC.Ty} (hcur : i < Ω.curFrame.bindings.length)
    (hget : Ω.bindings[i]? = some (.named x, root)) (hQ₀ : root.FoldedSpineAlong Q₀)
    (hrNd : Read root Q₀ Nd) (hNd : Value.ActSite_m363I Nd c τt)
    {R₁ Rm : PathElems} {P₁ Pm : BC.PathElems} {N C : Value} {A : BC.Ty} {Α' : BC.LftSet}
    (hs₁ : c.SLPathB_m82A b R₁ P₁) (hrN : Read c R₁ N)
    (hsm : N.SLPathFP Rm Pm) (hrC : Read N Rm C)
    (hnmb : ∀ (R₁' R₂' : BC.PathElems) (a : Option BC.LftVar) (p c' : BC.Ty),
      Pm = R₁' ++ .deref :: R₂' → ¬ BC.Ty.LoanAtFP N.toBC R₁' (.mutBorrow a p c'))
    (hCi : ∀ {Α : BC.LftSet} {ins : Bool}, C.toBC.WellFormed D Δ.toBC →
      BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Α ins C.toBC →
      ∀ (Α'' : BC.LftSet) (ins' : Bool), BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Α'' ins' C.toBC)
    (hCP : 0 < C.openNodesP_m79C) (hCA : 0 < C.openNodesA_m363I)
    (hj : BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Α' N.toBC (.bot A))
    (hreb : ∀ w' σ', BC.Ty.LoanReplaceB_m82A b c.toBC P₁ N.toBC w' σ' →
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Α' w' (.bot A) →
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q₀) σ' τt) :
    Env.StepLtA_m375B Env.foldedCnt_m81D Env.visShr_m81D D Δ Γ Ω := by
  have hD : D.WellFormed := hs.1.declsWf
  set Γh := Env.hctx Γ Ω
  have hsC : c.SLPathB_m82A b (R₁ ++ Rm) (P₁ ++ Pm) := hs₁.append_m73D hrN hsm
  have hrCf : Read c (R₁ ++ Rm) C := hrN.append hrC
  obtain ⟨hnwf, halC, hHLC, hancC, -, hfwf, -, -⟩ :=
    Env.actContentNode_m379B hs hget hQ₀ hrNd hNd hsC.loanSpine hrCf
  have hLN := hs₁.read_toBC hrN
  have hwN : N.toBC.WellFormed D Δ.toBC := hLN.wellFormed hfwf
  have hLC := hsm.read_toBC hrC
  have hwC : C.toBC.WellFormed D Δ.toBC := hLC.wellFormed hwN
  obtain ⟨hfN, hcA, hAwf⟩ := BC.SubtypeTF.bot_premises hD hwN hj
  obtain ⟨Α'', ins'', hfC⟩ := hLC.forgettable_m362B hD hwN hfN
  have hfC' : BC.Forgettable D Δ.toBC Γh
      (Value.alphaAt Γh (Value.alphaAt Γh ∅ root Q₀) c (R₁ ++ Rm)) false C.toBC :=
    hCi hwC hfC _ _
  have hforg := Forgettable.of_toBC hD hnwf halC rfl hfC' hHLC hancC
  have hcompT : CompatType D C C.toBC := by
    unfold CompatType
    exact .refl
  have hxwf : (Value.bot (some C) C.toBC).WellFormed D Δ Γh
      (Value.alphaAt Γh (Value.alphaAt Γh ∅ root Q₀) c (R₁ ++ Rm)) := by
    unfold Value.WellFormed
    exact ⟨hforg, hcompT, hnwf, hwC⟩
  refine Env.actRowW_m382B hs hcur hget hQ₀ hrNd hNd hsC.loanSpine hrCf
    (.bot rfl rfl (.refl rfl) hforg hcompT) hxwf (by simpa [Value.AllValidLifetimes] using halC)
    (fun {Γa} => ⟨fun _ => by simp [Value.AnchorsDead],
      fun h => by simpa [Value.AnchorsContained] using h⟩)
    (fun r hr => by simpa [Value.resFalseLoans] using hr)
    (Value.MbFoldBack_m119D.botWrap_m119D.toK_m126D _)
    (fun c' hwP => ?_) (fun hw hr hsp => hw.sig7Lt_wrapBot_m382B hr hsp hCP hCA) (fun hN => by simpa only [Value.FFAR] using hN)
  have hrep := hsC.write_toBC hrCf hwP
  have hbto : (Value.bot (some C) C.toBC).toBC = .bot C.toBC := by simp only [Value.toBC]
  rw [hbto] at hrep
  obtain ⟨N', hrN', hrf'⟩ := BC.Ty.LoanReplaceB_m82A.split_m69D hLN hLC hrep
  have hbw : (BC.Ty.bot C.toBC).WellFormed D Δ.toBC := BC.Ty.WellFormed.bot_iff.mpr hwC
  obtain ⟨-, hcN'⟩ := BC.Ty.LoanReplaceFP.wf_m348A hrN' hwN hbw (.symm (.bot rfl .refl))
  have hfN' : BC.Forgettable D Δ.toBC Γh Α' false N' :=
    BC.Forgettable.replace_m361I hD (fun _ _ => .bot rfl) hrN' hwN hnmb hfN
  have hsub : BC.SubtypeTF D Δ.toBC Γh Α' N' (.bot A) :=
    .bot rfl rfl hfN' (.trans hcA hcN') hAwf
  exact (hreb N' c'.toBC hrf' hsub).toSubtype

/-! ## The `⊥` row at an activated site, up to three stops -/

/-- Proof-only (round m382B): **the stops of the in-content `⊥` row left open**: at a `⊥` state of
    the descent at the site `S` (node `N`, forgettable at `inside = false`), the first stop `C` on
    the subject's path below `N` — reached crossing no indirection — is an activated reserved
    loan, a folded ADT, or a live reservation. (Every other stop is a row or a contradiction:
    `Env.actBotRowOf_m382B`.) -/
def Env.ActBotStopOpen_m382B (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env) (i : Nat)
    (S : Env.DSite_m379B D Δ Ω i) (P : PathElems) (a : Lifetime) (u : Value)
    (b : Bool := false) : Prop :=
  ∀ (R : PathElems) (R' : BC.PathElems) (N : Value) (Rrest : PathElems)
    (π : List HStep_m61D) (τ_b : BC.Ty) (Αn : BC.LftSet) (Γw : BC.LftCtx),
    Env.DescStateG_m379B b false D Δ Γ Ω i S P a u R R' N Rrest π (.bot τ_b) Αn Γw →
    ¬ N.HoldsLiveRes → BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Αn false N.toBC →
    ∀ (R₂ Rrest₂ : PathElems) (P₂ : BC.PathElems) (C : Value) (π₂ : List HStep_m61D),
      Rrest = R₂ ++ Rrest₂ → N.SLPathFP R₂ P₂ → Read N R₂ C → BC.PathElem.deref ∉ P₂ →
      SpineToA_m363I C Rrest₂ π₂ u →
      ((∃ (α : Option Lifetime) (τp τc : BC.Ty) (β : Option Lifetime) (τf : BC.Ty) (w : Value),
          C = .activatedResLoan α τp τc β τf w) ∨
        (∃ (T : String) (n : Nat) (hd : Option AdtHeader) (τs : List BC.Ty) (vs : List Value)
          (ηs : List Lifetime) (φ : Bool), C = .adt T n false hd τs vs ηs none φ) ∨
        C.IsLiveRes) →
      Env.StepLtA_m375B Env.foldedCnt_m81D Env.visShr_m81D D Δ Γ Ω

/-- **The in-content `⊥` row at an activated site** (proved, from the three open stops): at a `⊥`
    state, the first stop `C` below the `⊥` node `N` on the subject's path is
    * a box, a mutable borrow or an activated reserved borrow: WRAP-C (`Env.actBotRowC_m382B`;
      the three are index-free);
    * the subject itself (no stop above it), not a live reservation: a contradiction — the
      subject's view is a mutable loan of a lifetime `≥ a`, forgettable at `inside = false` (no
      indirection crossed) only if dead, while `a` is hidden;
    * an activated reserved loan, a folded ADT or a live reservation: the open
      `Env.ActBotStopOpen_m382B`. -/
theorem Env.actBotRowOf_m382B {b : Bool} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hs : Env.RealState_m68D D Δ Γ Ω) {i : Nat} {x : String} {root Nd c : Value}
    {Q₀ : PathElems} {τt : BC.Ty} (hcur : i < Ω.curFrame.bindings.length)
    (hget : Ω.bindings[i]? = some (.named x, root)) (hQ₀ : root.FoldedSpineAlong Q₀)
    (hrNd : Read root Q₀ Nd) (hNd : Value.ActSite_m363I Nd c τt) {P : PathElems} {a : Lifetime}
    {u : Value} (ha : a ∈ Ω.hidden) (hspP : root.FoldedSpineAlong P) (hun : u.LandNode_m62D a)
    (hO : Env.ActBotStopOpen_m382B D Δ Γ Ω i (Env.actDSite_m379B hs hcur hget hQ₀ hrNd hNd) P a u
      b) :
    Env.ActBotRow_m379B D Δ Γ Ω i (Env.actDSite_m379B hs hcur hget hQ₀ hrNd hNd) P a u b := by
  intro R R' N Rrest π τ_b Αn Γw hst hnr hf _ _
  have hD : D.WellFormed := hs.1.declsWf
  obtain ⟨hpath, hread, hP, hsp, hsub, hreb, -, -, -, hse, -, -⟩ := id hst
  obtain ⟨_, _, hwk, -⟩ := hse
  obtain ⟨R₂, Rrest₂, P₂, C, π₂, rfl, hs₂, hrC, hd, hspC, hstop⟩ := hsp.firstStop_m382B hwk
  have hnmb : ∀ (R₁' R₂' : BC.PathElems) (a : Option BC.LftVar) (p c' : BC.Ty),
      P₂ = R₁' ++ .deref :: R₂' → ¬ BC.Ty.LoanAtFP N.toBC R₁' (.mutBorrow a p c') := by
    intro R₁' R₂' _ _ _ hPm
    subst hPm
    exact absurd (List.mem_append_right _ (List.mem_cons_self ..)) hd
  have hwN : N.toBC.WellFormed D Δ.toBC :=
    (hpath.read_toBC hread).wellFormed (Env.actDSite_m379B hs hcur hget hQ₀ hrNd hNd).hfwf
  rcases hstop with ⟨w, rfl⟩ | ⟨ℓ, α₀, α, τp0, τp, w, rfl⟩ | ⟨α, τp, β, τf, w, rfl⟩ | hrest |
      hrest | hlive | hnil
  · refine Env.actBotRowC_m382B hs hcur hget hQ₀ hrNd hNd hpath hread hs₂ hrC hnmb
      (fun hw h Α'' ins' => ?_) (by simp [Value.openNodesP_m79C])
      (by simp [Value.openNodesA_m363I]) hsub hreb
    simp only [Value.toBC] at hw h ⊢
    exact BC.Forgettable.box_anyIndex_m368I hD hw h Α'' ins'
  · refine Env.actBotRowC_m382B hs hcur hget hQ₀ hrNd hNd hpath hread hs₂ hrC hnmb
      (fun hw h Α'' ins' => ?_) (by simp [Value.openNodesP_m79C])
      (by simp [Value.openNodesA_m363I]) hsub hreb
    simp only [Value.toBC] at hw h ⊢
    exact BC.Forgettable.mutBorrow_anyIndex_m361I hD hw h Α'' ins'
  · refine Env.actBotRowC_m382B hs hcur hget hQ₀ hrNd hNd hpath hread hs₂ hrC hnmb
      (fun hw h Α'' ins' => ?_) (by simp [Value.openNodesP_m79C])
      (by simp [Value.openNodesA_m363I]) hsub hreb
    simp only [Value.toBC] at hw h ⊢
    exact BC.Forgettable.resBorrow_anyIndex_m382B hD hw h Α'' ins'
  · exact hO R R' N _ π τ_b Αn Γw hst hnr hf R₂ Rrest₂ P₂ C π₂ rfl hs₂ hrC hd hspC (.inl hrest)
  · exact hO R R' N _ π τ_b Αn Γw hst hnr hf R₂ Rrest₂ P₂ C π₂ rfl hs₂ hrC hd hspC
      (.inr (.inl hrest))
  · exact hO R R' N _ π τ_b Αn Γw hst hnr hf R₂ Rrest₂ P₂ C π₂ rfl hs₂ hrC hd hspC (.inr (.inr hlive))
  · subst hnil
    by_cases hlive : C.IsLiveRes
    · exact hO R R' N _ π τ_b Αn Γw hst hnr hf R₂ [] P₂ C π₂ rfl hs₂ hrC hd hspC
        (.inr (.inr hlive))
    exfalso
    cases hspC
    have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
    have hrd : Read root P u := by
      rw [hP, List.append_nil]
      exact (Env.actDSite_m379B hs hcur hget hQ₀ hrNd hNd).hrd.append (hread.append hrC)
    have hwfu := Value.WellFormed.read_at_spine hrd (hs.1.bindingsWf _ hmem) hspP
    have hLC := hs₂.read_toBC hrC
    have hwu : u.toBC.WellFormed D Δ.toBC := hLC.wellFormed hwN
    obtain ⟨Α'', hfu⟩ := hLC.forgettable_noDeref_m382B hD hd hwN hf
    rcases Value.endNode_m73D hwfu hun hlive with hdd | ⟨b, X, hu, hab⟩
    · exact not_dead_hidden_m74D ha hdd
    · rw [hu] at hfu hwu
      have hh := hfu.forgetHead hD hwu
      simp only [BC.ForgetHead, BC.LftVar.toFree?_ofOpt] at hh
      obtain ⟨hdb | hdb, -⟩ := hh
      · cases hdb
      · exact not_dead_hidden_m74D ha (BC.LftDead.leDead hdb hab)

/-! ## The Dead-Right mode meeting an activated reserved borrow -/

/-- **The Dead-Right mode at an index-free node is a `⊥` wrap** (proved): at an activated site, a
    node `V` of the Dead-Right mode (forgettable at `inside = false`, of the dead borrow type's
    shape, the site re-checked for every forgettable, well-formed, same-shape replacement of its
    view) whose forgettability is index-free and which counts for round m79C's and the 7th count:
    the node change `V ↦ ⊥(some V, toBC V)` is a REAL step of class `toBCRewrite` lowering V1's
    7-key (the replacement `⊥ (toBC V)` is forgettable, well formed and of `V`'s shape). -/
theorem Env.actDrWrap_m382B {b : Bool} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hs : Env.RealState_m68D D Δ Γ Ω) {i : Nat} {x : String} {root Nd c : Value}
    {Q₀ : PathElems} {τt : BC.Ty} (hcur : i < Ω.curFrame.bindings.length)
    (hget : Ω.bindings[i]? = some (.named x, root)) (hQ₀ : root.FoldedSpineAlong Q₀)
    (hrNd : Read root Q₀ Nd) (hNd : Value.ActSite_m363I Nd c τt)
    {t : BC.Ty} {V : Value} {R : PathElems} {R' : BC.PathElems} {Α' : BC.LftSet}
    (hm : Env.DRModeG_m379B b D Δ Γ Ω i (Env.actDSite_m379B hs hcur hget hQ₀ hrNd hNd) t V R R'
      Α')
    (hVi : ∀ {Α : BC.LftSet} {ins : Bool}, V.toBC.WellFormed D Δ.toBC →
      BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Α ins V.toBC →
      ∀ (Α'' : BC.LftSet) (ins' : Bool), BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Α'' ins' V.toBC)
    (hVP : 0 < V.openNodesP_m79C) (hVA : 0 < V.openNodesA_m363I) :
    Env.StepLtA_m375B Env.foldedCnt_m81D Env.visShr_m81D D Δ Γ Ω := by
  have hD : D.WellFormed := hs.1.declsWf
  set Γh := Env.hctx Γ Ω
  have hwV : V.toBC.WellFormed D Δ.toBC := hm.wf
  obtain ⟨hpath, hread, -, hfV, -, hreb⟩ := hm
  have hpath' : c.SLPathB_m82A b R R' := hpath
  obtain ⟨hnwf, halV, hHLV, hancV, -, -, -, -⟩ :=
    Env.actContentNode_m379B hs hget hQ₀ hrNd hNd hpath'.loanSpine hread
  have hfV' : BC.Forgettable D Δ.toBC Γh
      (Value.alphaAt Γh (Value.alphaAt Γh ∅ root Q₀) c R) false V.toBC := hVi hwV hfV _ _
  have hforg := Forgettable.of_toBC hD hnwf halV rfl hfV' hHLV hancV
  have hcompT : CompatType D V V.toBC := by
    unfold CompatType
    exact .refl
  have hxwf : (Value.bot (some V) V.toBC).WellFormed D Δ Γh
      (Value.alphaAt Γh (Value.alphaAt Γh ∅ root Q₀) c R) := by
    unfold Value.WellFormed
    exact ⟨hforg, hcompT, hnwf, hwV⟩
  refine Env.actRowW_m382B hs hcur hget hQ₀ hrNd hNd hpath'.loanSpine hread
    (.bot rfl rfl (.refl rfl) hforg hcompT) hxwf (by simpa [Value.AllValidLifetimes] using halV)
    (fun {Γa} => ⟨fun _ => by simp [Value.AnchorsDead],
      fun h => by simpa [Value.AnchorsContained] using h⟩)
    (fun r hr => by simpa [Value.resFalseLoans] using hr)
    (Value.MbFoldBack_m119D.botWrap_m119D.toK_m126D _)
    (fun c' hwP => ?_) (fun hw hr hsp => hw.sig7Lt_wrapBot_m382B hr hsp hVP hVA) (fun hN => by simpa only [Value.FFAR] using hN)
  have hrep := hpath'.write_toBC hread hwP
  have hbto : (Value.bot (some V) V.toBC).toBC = .bot V.toBC := by simp only [Value.toBC]
  rw [hbto] at hrep
  exact (hreb _ _ hrep (.bot rfl) (BC.Ty.WellFormed.bot_iff.mpr hwV)
    (by simp only [BC.Ty.shape])).toSubtype

/-- Proof-only (round m382B): **the Dead-Right mode meeting an activated reserved LOAN** at an
    activated site (what is left of `Env.ActDrActRow_m379B`: the ARB case is
    `Env.actDrWrap_m382B`). -/
def Env.ActDrArlOpen_m382B (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env) (i : Nat)
    (S : Env.DSite_m379B D Δ Ω i) (P : PathElems) (u : Value) (b : Bool := false) : Prop :=
  ∀ (t : BC.Ty) (V : Value) (R : PathElems) (R' : BC.PathElems) (Α' : BC.LftSet)
    (Rrest : PathElems) (π : List HStep_m61D),
    (∃ (α : Option Lifetime) (τp τc : BC.Ty) (β : Option Lifetime) (τf : BC.Ty) (w : Value),
      V = .activatedResLoan α τp τc β τf w) → SpineToA_m363I V Rrest π u →
    P = S.Q ++ (R ++ Rrest) →
    Env.DRModeG_m379B b D Δ Γ Ω i S t V R R' Α' →
    Env.StepLtA_m375B Env.foldedCnt_m81D Env.visShr_m81D D Δ Γ Ω

/-- **The Dead-Right mode meeting an activated node** (proved, from the ARL case): an ARB is
    index-free (`BC.Forgettable.resBorrow_anyIndex_m382B`) and is wrapped (`Env.actDrWrap_m382B`). -/
theorem Env.actDrActRowOf_m382B {b : Bool} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hs : Env.RealState_m68D D Δ Γ Ω) {i : Nat} {x : String} {root Nd c : Value}
    {Q₀ : PathElems} {τt : BC.Ty} (hcur : i < Ω.curFrame.bindings.length)
    (hget : Ω.bindings[i]? = some (.named x, root)) (hQ₀ : root.FoldedSpineAlong Q₀)
    (hrNd : Read root Q₀ Nd) (hNd : Value.ActSite_m363I Nd c τt)
    {P : PathElems} {u : Value}
    (hO : Env.ActDrArlOpen_m382B D Δ Γ Ω i (Env.actDSite_m379B hs hcur hget hQ₀ hrNd hNd) P u b) :
    Env.ActDrActRow_m379B D Δ Γ Ω i (Env.actDSite_m379B hs hcur hget hQ₀ hrNd hNd) P u b := by
  intro t V R R' Α' Rrest π hV hsp hP hm
  have hD : D.WellFormed := hs.1.declsWf
  cases V with
  | activatedResLoan α τp τc β τf w =>
      exact hO t _ R R' Α' Rrest π ⟨α, τp, τc, β, τf, w, rfl⟩ hsp hP hm
  | activatedResBorrow α τp β τf w =>
      refine Env.actDrWrap_m382B hs hcur hget hQ₀ hrNd hNd hm (fun hw h Α'' ins' => ?_)
        (by simp [Value.openNodesP_m79C]) (by simp [Value.openNodesA_m363I])
      simp only [Value.toBC] at hw h ⊢
      exact BC.Forgettable.resBorrow_anyIndex_m382B hD hw h Α'' ins'
  | lit | var | tuple | variants | mutLoan | mutBorrow | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow
  | pinnedMutBorrow | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow | resBorrow
  | virtualMutLoan | cyclicResBorrow | resLoan | cyclicResLoan | box | adt | bot | fnPtr
  | ifThenElse => exact hV.elim

end BorrowCheck.LLBCA

end
