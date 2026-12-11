module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HidingShapesAct109
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HidingShapesRes102
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HidingShapesFoldR104
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HidingShapesRowLtK392

@[expose] public section

/-! # The `⊥` mode of the descent (round m111C, B1)

Proof-only. `reports/bc3-wC-m111.md`, plan item B1 of `reports/bc3-wC-m109.md`.

Round m89A's `⊥` row (`Env.descRowBot_m89A`, `Env.descRowBotB_m102D`) wraps the node `N` of a
descent state whose target is `⊥τ_b` and asks the forgettability of `N`'s view at the **value's**
index (`Env.BotIndex_m89A`, `Env.BotIndexB_m102D`). That index fact is FALSE as stated (crates
O1BOT, R-BOT of round m101C: a tuple whose sibling shared loan is covered by a target-only or
longer loan only). This file replaces it by a **`⊥` mode**: from the node, walk down the subject's
spine path keeping "the node's view is forgettable at `inside = false` (at the derivation's
index), and the field re-checks for every replacement of the view that is forgettable, well formed
and of the same shape" (`Env.BotModeB_m111C`, round m78A's forgetting mode without the live
reservation), and stop
* at a box or a mutable borrow, or a folded ADT that is not a structure — an index-free head
  (`BC.Forgettable.idxFreeHead_m101C`): the `⊥` row there (`Env.botRowLB_m102D`), with no index
  hypothesis;
* at a node holding a live reservation: the forgetting mode of kind `b` (`Env.fgModeB_m102D`),
  i.e. D-RES with the content unchanged and the guard at `∅` (both lifetimes dead), no `act`;
* at a folded structure: the hypothesis `Env.BotStructOpen_m111C` (re-seed at that fold);
* the landing node itself is a contradiction (its view, forgettable at `false`, would be dead).
Crossed: tuples, constructor applications, sets of variants, fake loans, visible / hidden shared loans, the live
branch of a conditional (`BC.Forgettable.forgetHead` gives the child's forgettability; the
rebuild goes up by the forgettability rules).

* `Env.botModeB_m111C`: the mode has a decrease of any measure of the interface;
* `Env.botRowB_m111C`: the hook `Env.BotRowB_m111C` (the `⊥` row at a descent state) from the
  mode, given `Env.BotStructOpen_m111C`, without the index fact. -/

namespace BorrowCheck.LLBCA

open BorrowCheck.LLBCA.HidingShapes

variable {D : BC.DeclCtx}

/-! ## The mode -/

/-- Proof-only (round m111C): **the `⊥` mode of kind `b`** at the node `V` of the field of the
    fold site `F` (loan path `R` of kind `b`, BC path `R'`): `V`'s view is forgettable at
    `inside = false` at the index `Α'`, and the field typing is rebuilt for every replacement of
    `V`'s view that is forgettable at `false` (index `Α'`), well formed and of the same shape.
    Round m102D's forgetting mode `Env.FgModeB_m102D` without "`V` holds a live reservation". -/
def Env.BotModeB_m111C (b : Bool) (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env)
    (i : Nat) (F : Env.FoldSite_m73D D Ω i) (V : Value) (R : PathElems) (R' : BC.PathElems)
    (Α' : BC.LftSet) : Prop :=
  F.fld.SLPathB_m82A b R R' ∧ Read F.fld R V ∧
  BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Α' false V.toBC ∧
  ∀ T σ', BC.Ty.LoanReplaceB_m82A b F.fld.toBC R' V.toBC T σ' →
    BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Α' false T → T.WellFormed D Δ.toBC →
    T.shape = V.toBC.shape →
    BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) (F.ΑD Δ Γ) σ' F.τk

namespace Env.BotModeB_m111C

variable {b : Bool} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {i : Nat}
  {F : Env.FoldSite_m73D D Ω i} {V : Value} {R : PathElems} {R' : BC.PathElems} {Α' : BC.LftSet}

/-- The node's view is well formed. -/
theorem wf (hs : Env.RealState_m68D D Δ Γ Ω) (h : Env.BotModeB_m111C b D Δ Γ Ω i F V R R' Α') :
    V.toBC.WellFormed D Δ.toBC :=
  (h.1.read_toBC h.2.1).wellFormed (Env.field_toBC_wf_m69D hs.1 F.hget F.hQ F.hrK F.hk)

/-- At a node holding a live reservation the `⊥` mode is the forgetting mode. -/
theorem toFg (h : Env.BotModeB_m111C b D Δ Γ Ω i F V R R' Α') (hh : V.HoldsLiveRes) :
    Env.FgModeB_m102D b D Δ Γ Ω i F V R R' Α' :=
  ⟨h.1, h.2.1, hh, h.2.2.1, h.2.2.2⟩

/-- **The `⊥` mode moves to a child** (round m102D's `Env.FgModeB_m102D.child` without the live
    reservation). -/
theorem child (h : Env.BotModeB_m111C b D Δ Γ Ω i F V R R' Α') {e : PathElem}
    {S' : BC.PathElems} {V' : Value} {sV : BC.Ty} {Α'' : BC.LftSet}
    (hc : V.childAt e = some V') (hpe : V.SLPathFP [e] S')
    (hN : V.toBC = sV) (hf : BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Α'' false V'.toBC)
    (hstep : ∀ T s', BC.Ty.LoanReplaceFP sV S' V'.toBC T s' →
      BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Α'' false T → T.WellFormed D Δ.toBC →
      T.shape = V'.toBC.shape →
      BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Α' false s' ∧ s'.WellFormed D Δ.toBC ∧
        s'.shape = sV.shape) :
    Env.BotModeB_m111C b D Δ Γ Ω i F V' (R ++ [e]) (R' ++ S') Α'' := by
  obtain ⟨hpath, hread, -, hreb⟩ := h
  subst hN
  refine ⟨hpath.append_m73D hread hpe, hread.append (Read.cons_iff.mpr ⟨V', hc, .base rfl rfl⟩),
    hf, fun T σ' hr hT hTw hTs => ?_⟩
  obtain ⟨s₁, hr₁, hr₂⟩ := BC.Ty.LoanReplaceB_m82A.split_m69D (hpath.read_toBC hread)
    (hpe.read_toBC (Read.cons_iff.mpr ⟨V', hc, .base rfl rfl⟩)) hr
  obtain ⟨h₁, h₂, h₃⟩ := hstep T s₁ hr₁ hT hTw hTs
  exact hreb s₁ σ' hr₂ h₁ h₂ h₃

end Env.BotModeB_m111C

/-! ## The list congruences (tuples, constructor applications) -/

/-- Setting a forgettable element keeps every element forgettable. -/
theorem forget_set_m111C {Δ : BC.TyVarCtx} {Γ : BC.LftCtx} {Α : BC.LftSet} {L : List BC.Ty}
    {j : Nat} {T : BC.Ty} (hall : ∀ τ ∈ L, BC.Forgettable D Δ Γ Α false τ)
    (hT : BC.Forgettable D Δ Γ Α false T) :
    ∀ k (hk : k < (L.set j T).length), BC.Forgettable D Δ Γ Α false (L.set j T)[k] := by
  intro k hk
  rw [List.getElem_set]
  split
  · exact hT
  · exact hall _ (List.getElem_mem _)

/-- Setting a well-formed element keeps every element well formed. -/
theorem wf_set_m111C {Δ : BC.TyVarCtx} {L : List BC.Ty} {j : Nat} {T : BC.Ty}
    (hall : ∀ τ ∈ L, τ.WellFormed D Δ) (hT : T.WellFormed D Δ) :
    ∀ τ ∈ L.set j T, τ.WellFormed D Δ := by
  intro τ hτ
  rcases List.mem_or_eq_of_mem_set hτ with h | rfl
  · exact hall τ h
  · exact hT

/-- Setting an element of the same shape keeps the shapes. -/
theorem shape_set_m111C {L : List BC.Ty} {j : Nat} {x T : BC.Ty} (hx : L[j]? = some x)
    (hs : T.shape = x.shape) : (L.set j T).map BC.Ty.shape = L.map BC.Ty.shape := by
  rw [List.map_set, hs]
  apply List.ext_getElem?
  intro k
  rw [List.getElem?_set]
  split
  · next h =>
      subst h
      obtain ⟨hj, hxj⟩ := List.getElem?_eq_some_iff.mp hx
      simp [hj, hxj]
  · rfl

/-- Replacing a field of a present variant of a well-formed set of variants by a well-formed
    type of the same shape keeps the set of variants well formed. -/
theorem wf_variants_setField_m111C {Δ : BC.TyVarCtx} {T : String} {τs : List BC.Ty}
    {V : List (Option (List BC.Ty))} {n k : Nat} {υs : List BC.Ty} {x T' : BC.Ty}
    (hw : (BC.Ty.variants T τs V).WellFormed D Δ) (hl : BC.Variants.lookup V n = some υs)
    (hx : υs[k]? = some x) (hTw : T'.WellFormed D Δ) (hTs : T'.shape = x.shape) :
    (BC.Ty.variants T τs (V.set n (some (υs.set k T')))).WellFormed D Δ := by
  have hnV : n < V.length := BC.Variants.lt_length_of_lookup hl
  obtain ⟨hk, hxe⟩ := List.getElem?_eq_some_iff.mp hx
  cases hw with
  | variants hv hτs hT hlenτ hlenV hσ hlenυ hcomp hυw =>
      injection hv with hT' hτ' hV'
      subst hT' hτ' hV'
      have hxw : x.WellFormed D Δ := hxe ▸ hυw n υs hl k hk
      refine .variants rfl hτs hT hlenτ (by rw [List.length_set]; exact hlenV) hσ
        (fun m ws hm => ?_) (fun m ws hm j hj hj' => ?_) (fun m ws hm j hj => ?_)
      · by_cases hmn : m = n
        · subst hmn
          rw [BC.Variants.lookup_set_self hnV, Option.some.injEq] at hm
          subst hm
          rw [List.length_set]
          exact hlenυ m υs hl
        · rw [BC.Variants.lookup_set_ne hmn] at hm
          exact hlenυ m ws hm
      · by_cases hmn : m = n
        · subst hmn
          rw [BC.Variants.lookup_set_self hnV, Option.some.injEq] at hm
          subst hm
          have hj₁ : j < υs.length := by simpa using hj
          have hc := hcomp m υs hl j hj₁ hj'
          by_cases hjk : j = k
          · subst hjk
            simp only [List.getElem_set_self]
            rw [hxe] at hc
            exact BC.Compat.trans hc (BC.Compat.ofShape hxw hTw hTs.symm)
          · simp only [List.getElem_set_ne (Ne.symm hjk)]
            exact hc
        · rw [BC.Variants.lookup_set_ne hmn] at hm
          exact hcomp m ws hm j hj hj'
      · by_cases hmn : m = n
        · subst hmn
          rw [BC.Variants.lookup_set_self hnV, Option.some.injEq] at hm
          subst hm
          have hj₁ : j < υs.length := by simpa using hj
          by_cases hjk : j = k
          · subst hjk
            simp only [List.getElem_set_self]
            exact hTw
          · simp only [List.getElem_set_ne (Ne.symm hjk)]
            exact hυw m υs hl j hj₁
        · rw [BC.Variants.lookup_set_ne hmn] at hm
          exact hυw m ws hm j hj
  | lit hv => cases hv
  | var hv => cases hv
  | tuple hv => cases hv
  | adt hv => cases hv
  | cons hv => cases hv
  | box hv => cases hv
  | mutBorrow hv => cases hv
  | shrBorrow hv => cases hv
  | mutLoan hv => cases hv
  | shrLoan hv => cases hv
  | resBorrow hv => cases hv
  | resLoan hv => cases hv
  | bot hv => cases hv
  | symbolic hv => cases hv
  | ifThenElse hv => cases hv
  | fnPtr hv => cases hv

/-! ## The `⊥` row at an index-free node -/

/-- **The `⊥` row at a node of the `⊥` mode whose view is forgettable at every index** (an
    index-free head): the wrap `⊥(some V)` at `V`'s own view, by `Env.botRowLB_m102D`, the field
    re-check being the mode's rebuild at `⊥(V.toBC)`. -/
theorem Env.botModeWrap_m111C {b : Bool} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {i : Nat}
    {lt : Env → Env → Prop} (hlt : Env.RowLt_m89A D Δ Γ lt) (hs : Env.RealState_m68D D Δ Γ Ω)
    (F : Env.FoldSite_m73D D Ω i) {P : PathElems}
    (hspP : F.root.FoldedSpineAlong P) (harl : ¬ F.root.InArlArbContent P)
    {V : Value} {R : PathElems} {R' : BC.PathElems} {Α' : BC.LftSet} {e : PathElem}
    {rest : PathElems} (hP : P = F.Q₀ ++ .field F.k :: (R ++ e :: rest))
    (h : Env.BotModeB_m111C b D Δ Γ Ω i F V R R' Α') (hNw : ¬ V.IsWrapP_m79C)
    (hidx : ∀ Α'', BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Α'' false V.toBC) :
    Env.RealDecL_m89A D Δ Γ lt Ω := by
  have hVwf := h.wf hs
  obtain ⟨hpath, hread, -, hreb⟩ := h
  have hsp' : F.root.FoldedSpineAlong ((F.Q₀ ++ .field F.k :: R) ++ e :: rest) := by
    rw [hP] at hspP
    simpa using hspP
  have harl' : ¬ F.root.InArlArbContent ((F.Q₀ ++ .field F.k :: R) ++ e :: rest) := by
    rw [hP] at harl
    simpa using harl
  exact Env.botRowLB_m102D hlt hs F.hcur F.hget F.hQ F.hrK F.hk hpath hread hNw
    (Env.wrapSiteOpen_of_spine_m89A F.hget hsp' harl') (hidx _) (BC.Compat.reflOld rfl) hVwf
    (fun σ' hr T_d' hT' hk'' => by
      cases F.hT.unique hT'
      exact (F.upTF_m490B (hreb _ σ' hr (.bot rfl) (BC.Ty.WellFormed.bot_iff.mpr hVwf)
        (by simp only [BC.Ty.shape]))).toSubtype)
    (fun hff σ' hr T_d' hT' hk'' => by
      cases F.hT.unique hT'
      exact F.ff0_m490B hff (hreb _ σ' hr (.bot rfl) (BC.Ty.WellFormed.bot_iff.mpr hVwf)
        (by simp only [BC.Ty.shape])).toSubtype)

/-- **The `⊥` row at an index-free node, guarded** (round m392B): `Env.botModeWrap_m111C` with the
    subject's path out of activated content only under the guard `κ`; when `κ` fails the `⊥`
    wrap is ordered by `hbA` (a V1 wrap site: the node is no wrapper of round m79C's count). -/
theorem Env.botModeWrapK_m392B {b : Bool} {κ : Prop} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    {i : Nat} {lt : Env → Env → Prop} (hlt : Env.RowLt_m89A D Δ Γ lt)
    (hbA : Env.BotLtA_m392B κ D Δ Γ lt) (hs : Env.RealState_m68D D Δ Γ Ω)
    (F : Env.FoldSite_m73D D Ω i) {P : PathElems}
    (hspP : F.root.FoldedSpineAlong P) (harl : κ → ¬ F.root.InArlArbContent P)
    {V : Value} {R : PathElems} {R' : BC.PathElems} {Α' : BC.LftSet} {e : PathElem}
    {rest : PathElems} (hP : P = F.Q₀ ++ .field F.k :: (R ++ e :: rest))
    (h : Env.BotModeB_m111C b D Δ Γ Ω i F V R R' Α') (hNw : ¬ V.IsWrapP_m79C)
    (hidx : ∀ Α'', BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Α'' false V.toBC) :
    Env.RealDecL_m89A D Δ Γ lt Ω := by
  by_cases hκ : κ
  · exact Env.botModeWrap_m111C hlt hs F hspP (harl hκ) hP h hNw hidx
  have hVwf := h.wf hs
  obtain ⟨hpath, hread, -, hreb⟩ := h
  obtain ⟨Ω', hat, -, -, -, hFF⟩ := Env.botWrapAtB_m102D hs F.hcur F.hget F.hQ F.hrK F.hk hpath hread
    hNw (hidx _) (BC.Compat.reflOld rfl) hVwf
    (fun σ' hr T_d' hT' hk'' => by
      cases F.hT.unique hT'
      exact (F.upTF_m490B (hreb _ σ' hr (.bot rfl) (BC.Ty.WellFormed.bot_iff.mpr hVwf)
        (by simp only [BC.Ty.shape]))).toSubtype)
  have hreadAll : Read F.root (F.Q₀ ++ .field F.k :: R) V :=
    F.hrK.append (.fieldAdt rfl (List.getElem?_eq_getElem F.hk) rfl hread)
  have hl := hbA hκ hat (Env.wrapSiteA_of_read_m392B F.hget hreadAll
    (Value.notWrapA_of_notWrapP_m392B hNw))
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, N₁, A₁, -, -, -, -, -, -, -, -, -,
    hFR, -⟩ := hat
  exact ⟨Ω', .single (.rewriteK (N := N₁) (u := .bot (some N₁) A₁) hFR
    (fun hr => Value.read_botSome_m69D hr)
    (fun {Γa} => ⟨fun _ => by simp [Value.AnchorsDead], fun h => by
      simpa [Value.AnchorsContained] using h⟩)
    (fun r hr => by simpa [Value.resFalseLoans] using hr) Value.MbFoldBack_m119D.botWrap_m119D
    (fun hff => hFF (fun σ' hr T_d' hT' hk'' => by
      cases F.hT.unique hT'
      exact F.ff0_m490B hff (hreb _ σ' hr (.bot rfl) (BC.Ty.WellFormed.bot_iff.mpr hVwf)
        (by simp only [BC.Ty.shape])).toSubtype) hff)), hl⟩

/-! ## The open case: a folded structure -/

/-- Proof-only (round m111C): **the `⊥` mode at a folded structure** (the only node of the
    subject's path where the `⊥` mode neither wraps, nor deactivates, nor descends): every `⊥`-mode
    state of kind `b` at a nested folded value of a structure type on the subject's path gives a
    decrease of `lt`. Verdict: TRUE-argued (`reports/bc3-wC-m109.md` cp. 6 (3a), round B1's stop
    rule): the structure is a fold site of the same binding (the folded spine crosses it); its
    view is forgettable at `false`, so every field type is forgettable (`BC.ForgetHead` of an
    ADT), hence does not reflect the live hidden lifetime `a`, while the field's view does: a fold
    drop at the structure, from which the promise descent is re-seeded with the structure's OWN
    field typing at its value index (as round m104D re-seeds a deeper drop,
    `Env.descSeedAtC_m97D`). Not proved here: the transport of the reflection (`Sees_m61D`)
    along the `⊥` mode's path and through the folded header. -/
def Env.BotStructOpen_m111C (b : Bool) (lt : Env → Env → Prop) (D : BC.DeclCtx)
    (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env) (i : Nat) (F : Env.FoldSite_m73D D Ω i)
    (P : PathElems) (u : Value) : Prop :=
  ∀ (V : Value) (R : PathElems) (R' : BC.PathElems) (Α' : BC.LftSet) (Rrest : PathElems)
    (π : List HStep_m61D) (T : String) (n : Nat) (hd : Option AdtHeader) (τs : List BC.Ty)
    (vs : List Value) (ηs : List Lifetime) (φ : Bool) (T_d : BC.TypeDecl),
    Env.BotModeB_m111C b D Δ Γ Ω i F V R R' Α' → P = F.Q₀ ++ .field F.k :: (R ++ Rrest) →
    SpineTo_m62D V Rrest π u → V = .adt T n false hd τs vs ηs none φ →
    D.HasTypeDecl T T_d → T_d.IsStruct_m87D → Env.RealDecL_m89A D Δ Γ lt Ω

/-! ## The mode has a decrease -/

/-- Round m392B: `Env.botModeB_m111C` with the guard `κ` (`hbA` orders the `⊥` wraps below a wrapper). -/
theorem Env.botModeBK_m392B {κ : Prop} {b : Bool} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {i : Nat}
    {lt : Env → Env → Prop} (hlt : Env.RowLt_m89A D Δ Γ lt) (hs : Env.RealState_m68D D Δ Γ Ω)
    (F : Env.FoldSite_m73D D Ω i) {P : PathElems} {a : Lifetime} {u : Value}
    (hspP : F.root.FoldedSpineAlong P) (harl : κ → ¬ F.root.InArlArbContent P)
    (hbA : Env.BotLtA_m392B κ D Δ Γ lt)
    (hun : u.LandNode_m62D a) (hnd : ¬ BC.LftDead (Env.hctx Γ Ω) (some a))
    (hstr : Env.BotStructOpen_m111C b lt D Δ Γ Ω i F P u) :
    ∀ {V : Value} {Rrest : PathElems} {π : List HStep_m61D}, SpineTo_m62D V Rrest π u →
      ∀ {R : PathElems} {R' : BC.PathElems} {Α' : BC.LftSet},
      P = F.Q₀ ++ .field F.k :: (R ++ Rrest) →
      Env.BotModeB_m111C b D Δ Γ Ω i F V R R' Α' → Env.RealDecL_m89A D Δ Γ lt Ω := by
  have hD : D.WellFormed := hs.1.declsWf
  have hmem : (BC.Binder.named F.x, F.root) ∈ Ω.bindings := List.mem_of_getElem? F.hget
  intro V Rrest π hsp
  induction hsp with
  | @nil v =>
      intro R R' Α' hP h
      by_cases hh : v.HoldsLiveRes
      · exact (Env.fgModeB_m102D hs F .nil hun (h.toFg hh)).decL_m104D hlt hs
      · exfalso
        have hVwf := h.wf hs
        obtain ⟨-, hread, hf, -⟩ := h
        have hrd : Read F.root P v := by
          rw [hP, List.append_nil]
          exact F.hrK.append (.fieldAdt rfl (List.getElem?_eq_getElem F.hk) rfl hread)
        have hwfu := Value.WellFormed.read_at_spine hrd (hs.1.bindingsWf _ hmem) hspP
        rcases Value.endNode_m73D hwfu hun (fun h' => hh h'.holds) with hdead | ⟨b', X, hu, hab⟩
        · exact hnd hdead
        · rw [hu] at hf hVwf
          have hhd := hf.forgetHead hD hVwf
          simp only [BC.ForgetHead, BC.LftVar.toFree?_ofOpt] at hhd
          obtain ⟨hdb | hdb, -⟩ := hhd
          · cases hdb
          · exact hnd (BC.LftDead.leDead hdb hab)
  | box _ _ =>
      intro R R' Α' hP h
      have hVwf := h.wf hs
      have hf := h.2.2.1
      exact Env.botModeWrapK_m392B hlt hbA hs F hspP harl hP h (by simp [Value.IsWrapP_m79C])
        (BC.Forgettable.idxFreeHead_m101C hD hVwf (by simp [Value.toBC, BC.Ty.IdxFreeHead_m101C])
          hf)
  | mutBorrow _ _ =>
      intro R R' Α' hP h
      have hVwf := h.wf hs
      have hf := h.2.2.1
      exact Env.botModeWrapK_m392B hlt hbA hs F hspP harl hP h (by simp [Value.IsWrapP_m79C])
        (BC.Forgettable.idxFreeHead_m101C hD hVwf (by simp [Value.toBC, BC.Ty.IdxFreeHead_m101C])
          hf)
  | @tuple ws j w _ R₁ π₁ hget _ ih =>
      intro R R' Α' hP h
      have hVwf := h.wf hs
      have hf := h.2.2.1
      simp only [Value.toBC] at hf hVwf
      have hhd := hf.forgetHead hD hVwf
      simp only [BC.ForgetHead] at hhd
      have hwj : w.toBC ∈ ws.map Value.toBC := List.mem_map_of_mem (List.mem_of_getElem? hget)
      have hwall := BC.Ty.WellFormed.tuple_iff.mp hVwf
      refine ih hun hstr (R := R ++ [.field j]) (by rw [hP]; simp)
        (h.child (sV := .tuple (ws.map Value.toBC)) (by simp [Value.childAt, hget])
          (.tuple hget .nil) (by simp only [Value.toBC]) (hhd _ hwj)
          (fun T s' hr hT hTw hTs => ?_))
      cases hr with
      | tuple hget' hr' =>
          cases hr'
          refine ⟨.tuple rfl (forget_set_m111C hhd hT), BC.Ty.WellFormed.tuple_iff.mpr
            (wf_set_m111C hwall hTw), ?_⟩
          simp only [BC.Ty.shape]
          rw [shape_set_m111C hget' hTs]
  | @adt T n c hd τs vs ηs φ k w _ R₁ π₁ hget hsp₁ ih =>
      intro R R' Α' hP h
      have hVwf := h.wf hs
      have hf := h.2.2.1
      cases c with
      | true =>
          simp only [Value.toBC] at hf hVwf
          have hfs := hf.cons_inv hD hVwf
          obtain ⟨hτw, ⟨T_d, hT, hlenτ, hn, hlenυ, hcomp⟩, hυw⟩ :=
            BC.Ty.WellFormed.cons_iff.mp hVwf
          have hkv : k < vs.length := (List.getElem?_eq_some_iff.mp hget).1
          have hkm : k < (vs.map Value.toBC).length := by simpa using hkv
          have hwk : (vs.map Value.toBC)[k] = w.toBC := by
            simp [(List.getElem?_eq_some_iff.mp hget).2]
          refine ih hun hstr (R := R ++ [.field k]) (by rw [hP]; simp)
            (h.child (sV := .cons T n τs (vs.map Value.toBC)) (by simp [Value.childAt, hget])
              (.adt hget .nil) (by simp only [Value.toBC]) (hwk ▸ hfs k hkm)
              (fun T' s' hr hT' hTw hTs => ?_))
          cases hr with
          | cons hget' hr' =>
              cases hr'
              have hsh := shape_set_m111C hget' hTs
              have hlen' : ((vs.map Value.toBC).set k T').length =
                  (T_d.ctor n).fields.length := by
                rw [List.length_set, ← hlenυ, BC.TypeDecl.length_fieldTypes]
              refine ⟨.cons rfl hT hlenτ hn hlen' (fun k' hk' =>
                  forget_set_m111C (fun τ hτ => by
                    obtain ⟨k'', hk'', rfl⟩ := List.getElem_of_mem hτ
                    exact hfs k'' hk'') hT' k' hk'),
                BC.Ty.WellFormed.cons_iff.mpr ⟨hτw, ⟨T_d, hT, hlenτ, hn, ?_, ?_⟩,
                  wf_set_m111C hυw hTw⟩, ?_⟩
              · rw [List.length_set]
                exact hlenυ
              · intro k' hk₁ hk₂
                have hc := hcomp k' hk₁ (by simpa using hk₂)
                refine BC.Compat.trans hc (BC.Compat.ofShape (hυw _ (List.getElem_mem _))
                  (wf_set_m111C hυw hTw _ (List.getElem_mem _)) ?_)
                have := congrArg (fun L => L[k']?) hsh
                simp only [List.getElem?_map, List.getElem?_eq_getElem hk₂,
                  List.getElem?_eq_getElem (by simpa using hk₂ : k' < (vs.map Value.toBC).length),
                  Option.map_some, Option.some.injEq] at this
                exact this.symm
              · simp only [BC.Ty.shape]
      | false =>
          have hVwf' : ∃ αs₀, (BC.Ty.adt T αs₀ τs).WellFormed D Δ.toBC := by
            rcases hd with _ | ⟨αs₀, θ₀⟩
            · exact ⟨[], by simpa only [Value.toBC] using hVwf⟩
            · exact ⟨_, by simpa only [Value.toBC] using hVwf⟩
          obtain ⟨αs₀, hVwf'⟩ := hVwf'
          obtain ⟨⟨T_d, hT, -, -⟩, -, -⟩ := BC.Ty.WellFormed.adt_iff.mp hVwf'
          by_cases hstruct : T_d.IsStruct_m87D
          · exact hstr _ R R' Α' _ _ T n hd τs vs ηs φ T_d h hP (.adt hget hsp₁) rfl hT hstruct
          · exact Env.botModeWrapK_m392B hlt hbA hs F hspP harl hP h (by simp [Value.IsWrapP_m79C])
              (BC.Forgettable.idxFreeHead_m101C hD hVwf (by
                rcases hd with _ | ⟨αs₀, θ₀⟩
                · simp only [Value.toBC, BC.Ty.IdxFreeHead_m101C]
                  intro T_d' hT'
                  cases hT.unique hT'
                  exact hstruct
                · simp only [Value.toBC, BC.Ty.IdxFreeHead_m101C]
                  intro T_d' hT'
                  cases hT.unique hT'
                  exact hstruct) hf)
  | @variants T n τs vs V k w _ R₁ π₁ hget _ ih =>
      intro R R' Α' hP h
      have hVwf := h.wf hs
      have hf := h.2.2.1
      have hnV : n < V.length := by
        have hrd : Read F.root (F.Q₀ ++ .field F.k :: R) (.variants T n τs vs V) :=
          F.hrK.append (.fieldAdt rfl (List.getElem?_eq_getElem F.hk) rfl h.2.1)
        have hsp' : F.root.FoldedSpineAlong (F.Q₀ ++ .field F.k :: R) := by
          rw [hP] at hspP
          exact Value.FoldedSpineAlong.prefix_m73D (B := .field k :: R₁) (by simpa using hspP)
        exact (Value.WellFormed.read_at_spine hrd (hs.1.bindingsWf _ hmem)
          hsp').variants_lt_length_ksb
      simp only [Value.toBC] at hf hVwf
      have hlook : BC.Variants.lookup (V.set n (some (vs.map Value.toBC))) n =
          some (vs.map Value.toBC) := BC.Variants.lookup_set_self hnV
      have hhd := hf.forgetHead hD hVwf
      simp only [BC.ForgetHead] at hhd
      have hfw : BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Α' false w.toBC :=
        hhd _ (BC.Variants.lookup_mem hlook) _ (List.mem_map_of_mem (List.mem_of_getElem? hget))
      refine ih hun hstr (R := R ++ [.field k]) (by rw [hP]; simp)
        (h.child (sV := .variants T τs (V.set n (some (vs.map Value.toBC))))
          (by simp [Value.childAt, hget]) (.variants hnV hget .nil) (by simp only [Value.toBC])
          hfw (fun T' s' hr hT' hTw hTs => ?_))
      cases hr with
      | variants hl hget' hr' =>
          rw [hlook, Option.some.injEq] at hl
          subst hl
          cases hr'
          exact ⟨BC.Forgettable.variants_setField_m639 hD hVwf hlook hf hT',
            wf_variants_setField_m111C hVwf hlook hget' hTw hTs, by simp only [BC.Ty.shape]⟩
  | @fakeMutLoan a₁ w _ R₁ π₁ hsp₁ ih =>
      intro R R' Α' hP h
      by_cases hh : (Value.fakeMutLoan a₁ w).HoldsLiveRes
      · exact (Env.fgModeB_m102D hs F (.fakeMutLoan hsp₁) hun (h.toFg hh)).decL_m104D hlt hs
      have hVwf := h.wf hs
      have hf := h.2.2.1
      simp only [Value.toBC] at hf hVwf
      have hhd := hf.forgetHead hD hVwf
      simp only [BC.ForgetHead, BC.LftVar.toFree?_bind_free] at hhd
      obtain ⟨hda | hda, hfw, -⟩ := hhd
      · cases hda
      · obtain ⟨-, hcl⟩ := BC.Ty.WellFormed.mutLoan_iff.mp hVwf
        refine ih hun hstr (R := R ++ [.loan]) (by rw [hP]; simp)
          (h.child (sV := .mutLoan a₁ w.toBC) rfl (.fakeMutLoan .nil)
            (by simp only [Value.toBC]) hfw (fun T s' hr hT hTw hTs => ?_))
        cases hr with
        | mutLoan hr' =>
            rw [hr'.nil_inv_m73D]
            exact ⟨.mutLoan rfl hT (.inr hda), BC.Ty.WellFormed.mutLoan_iff.mpr ⟨hTw, hcl⟩,
              by simpa only [BC.Ty.shape] using hTs⟩
  | @shrLoan vis ℓ a₁ w _ R₁ π₁ hsp₁ ih =>
      intro R R' Α' hP h
      by_cases hh : (Value.shrLoan vis ℓ a₁ w).HoldsLiveRes
      · exact (Env.fgModeB_m102D hs F (.shrLoan hsp₁) hun (h.toFg hh)).decL_m104D hlt hs
      have hVwf := h.wf hs
      have hf := h.2.2.1
      cases vis with
      | true =>
          simp only [Value.toBC] at hf hVwf
          have hhd := hf.forgetHead hD hVwf
          simp only [BC.ForgetHead, BC.LftVar.toFree?_bind_free] at hhd
          obtain ⟨hside, hfw, -⟩ := hhd
          obtain ⟨-, hcl⟩ := BC.Ty.WellFormed.shrLoan_iff.mp hVwf
          refine ih hun hstr (R := R ++ [.loan]) (by rw [hP]; simp)
            (h.child (sV := .shrLoan a₁ w.toBC) rfl (.shrLoanVis .nil)
              (by simp only [Value.toBC]) hfw (fun T s' hr hT hTw hTs => ?_))
          cases hr with
          | shrLoan hr' =>
              rw [hr'.nil_inv_m73D]
              refine ⟨.shrLoan rfl ?_ hside, BC.Ty.WellFormed.shrLoan_iff.mpr ⟨hTw, hcl⟩,
                by simpa only [BC.Ty.shape] using hTs⟩
              rw [Finset.union_comm, ← Finset.insert_eq]
              exact hT
      | false =>
          simp only [Value.toBC] at hf
          refine ih hun hstr (R := R ++ [.loan]) (by rw [hP]; simp)
            (h.child (sV := w.toBC) (S' := []) rfl (.shrLoanHid .nil)
              (by simp only [Value.toBC]) hf (fun T s' hr hT hTw hTs => ?_))
          rw [hr.nil_inv_m73D]
          exact ⟨hT, hTw, hTs⟩
  | @resLoan ℓ α₀ α τp w vis β₀ β τf τs' _ R₁ π₁ hsp₁ _ =>
      intro R R' Α' hP h
      exact (Env.fgModeB_m102D hs F (.resLoan hsp₁) hun (h.toFg trivial)).decL_m104D hlt hs
  | @ite s bb w τ₀ τ _ R₁ π₁ hsp₁ ih =>
      intro R R' Α' hP h
      by_cases hh : (Value.ifThenElse s bb w τ₀ τ).HoldsLiveRes
      · exact (Env.fgModeB_m102D hs F (.ite hsp₁) hun (h.toFg hh)).decL_m104D hlt hs
      have hVwf := h.wf hs
      have hf := h.2.2.1
      cases bb with
      | true =>
          simp only [Value.toBC, ↓reduceIte] at hf hVwf
          have hhd := hf.forgetHead hD hVwf
          simp only [BC.ForgetHead] at hhd
          obtain ⟨hf0, hf1⟩ := hhd
          obtain ⟨hc01, -, hw1⟩ := BC.Ty.WellFormed.ifThenElse_iff.mp hVwf
          refine ih hun hstr (R := R ++ [.ifThenElse]) (by rw [hP]; simp)
            (h.child (sV := .ifThenElse s w.toBC τ) rfl (.iteT .nil)
              (by simp only [Value.toBC, ↓reduceIte]) hf0 (fun T s' hr hT hTw hTs => ?_))
          cases hr with
          | ite0 hr' =>
              rw [hr'.nil_inv_m73D]
              exact ⟨.ifThenElse rfl hT hf1, BC.Ty.WellFormed.ifThenElse_iff.mpr
                ⟨BC.Compat.ofShape hTw hw1 (hTs.trans hc01.toShape), hTw, hw1⟩,
                by simpa only [BC.Ty.shape] using hTs⟩
      | false =>
          simp only [Value.toBC, Bool.false_eq_true, ↓reduceIte] at hf hVwf
          have hhd := hf.forgetHead hD hVwf
          simp only [BC.ForgetHead] at hhd
          obtain ⟨hf0, hf1⟩ := hhd
          obtain ⟨hc01, hw0, -⟩ := BC.Ty.WellFormed.ifThenElse_iff.mp hVwf
          refine ih hun hstr (R := R ++ [.ifThenElse]) (by rw [hP]; simp)
            (h.child (sV := .ifThenElse s τ w.toBC) rfl (.iteF .nil)
              (by simp only [Value.toBC, Bool.false_eq_true, ↓reduceIte]) hf1
              (fun T s' hr hT hTw hTs => ?_))
          cases hr with
          | ite1 hr' =>
              rw [hr'.nil_inv_m73D]
              exact ⟨.ifThenElse rfl hf0 hT, BC.Ty.WellFormed.ifThenElse_iff.mpr
                ⟨BC.Compat.ofShape hw0 hTw (hc01.toShape.trans hTs.symm), hw0, hTw⟩,
                by simp only [BC.Ty.shape]⟩

/-- **The `⊥` mode of kind `b` has a decrease of any measure of the interface** (round m111C,
    proved up to `Env.BotStructOpen_m111C`), by induction on the spine path from the node to the
    landing node `u`:
    * a node holding a live reservation: the forgetting mode of kind `b` (`Env.fgModeB_m102D`:
      D-RES, both lifetimes dead, guard at `∅`);
    * the landing node: a contradiction (forgettable at `false`, its lifetime would be dead);
    * a box, a mutable borrow, a folded ADT that is not a structure: the `⊥` row
      (`Env.botModeWrap_m111C`, index-free by `BC.Forgettable.idxFreeHead_m101C`);
    * a folded structure: `Env.BotStructOpen_m111C`;
    * a tuple, a constructor application, a fake loan, a shared loan, a conditional: the child
      on the path (`BC.Forgettable.forgetHead`), the rebuild going up by the forgettability
      rules. -/
theorem Env.botModeB_m111C {b : Bool} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {i : Nat}
    {lt : Env → Env → Prop} (hlt : Env.RowLt_m89A D Δ Γ lt) (hs : Env.RealState_m68D D Δ Γ Ω)
    (F : Env.FoldSite_m73D D Ω i) {P : PathElems} {a : Lifetime} {u : Value}
    (hspP : F.root.FoldedSpineAlong P) (harl : ¬ F.root.InArlArbContent P)
    (hun : u.LandNode_m62D a) (hnd : ¬ BC.LftDead (Env.hctx Γ Ω) (some a))
    (hstr : Env.BotStructOpen_m111C b lt D Δ Γ Ω i F P u) :
    ∀ {V : Value} {Rrest : PathElems} {π : List HStep_m61D}, SpineTo_m62D V Rrest π u →
      ∀ {R : PathElems} {R' : BC.PathElems} {Α' : BC.LftSet},
      P = F.Q₀ ++ .field F.k :: (R ++ Rrest) →
      Env.BotModeB_m111C b D Δ Γ Ω i F V R R' Α' → Env.RealDecL_m89A D Δ Γ lt Ω :=
  Env.botModeBK_m392B hlt hs F hspP (fun _ => harl) Env.BotLtA_m392B.ofTrue hun hnd hstr

/-! ## The `⊥` row at a descent state, without the index fact -/

/-- Round m392B: `Env.botRowB_m111C` with the guard `κ` (`hbA` orders the `⊥` wraps below a wrapper). -/
theorem Env.botRowBK_m392B {κ : Prop} {b : Bool} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {i : Nat}
    {lt : Env → Env → Prop} (hlt : Env.RowLt_m89A D Δ Γ lt) (hs : Env.RealState_m68D D Δ Γ Ω)
    (F : Env.FoldSite_m73D D Ω i) {P : PathElems} {a : Lifetime} {u : Value}
    (hspP : F.root.FoldedSpineAlong P) (harl : κ → ¬ F.root.InArlArbContent P)
    (hbA : Env.BotLtA_m392B κ D Δ Γ lt)
    (ha : a ∈ Ω.hidden) (hun : u.LandNode_m62D a)
    (hstr : Env.BotStructOpen_m111C b lt D Δ Γ Ω i F P u) :
    Env.BotRowB_m111C b lt D Δ Γ Ω i F P a u := by
  rintro R R' N Rrest π τ_b Αn Γw hst - hf hc hwb
  obtain ⟨hpath, hread, hP, hsp, -, hreb, -⟩ := hst
  have hnd : ¬ BC.LftDead (Env.hctx Γ Ω) (some a) := fun hd => by
    cases hd with
    | dead he hl =>
        cases he
        exact hl ((Env.hctx_live_mem_iff Γ Ω a).mpr (.inr ha))
    | emptyDead he => cases he
  exact Env.botModeBK_m392B hlt hs F hspP harl hbA hun hnd hstr hsp hP
    ⟨hpath, hread, hf, fun T σ' hr hT hTw hTs =>
      hreb T σ' hr (.bot rfl rfl hT (BC.Compat.ofShape hwb hTw (hc.toShape.trans hTs.symm))
        hwb)⟩

/-- **The `⊥` row of kind `b` at a descent state, from the `⊥` mode** (round m111C, proved up to
    `Env.BotStructOpen_m111C`; replaces `Env.descRowBotB_m102D`, which asks the index fact
    `Env.BotIndexB_m102D`, FALSE as stated): Subtype-Bot at the node `N` of a descent state of
    kind `(b, false)` starts the `⊥` mode at `N` at the derivation's index (a replacement of
    `N`'s view forgettable, well formed and of the same shape is again below `⊥τ_b` by
    Subtype-Bot, so the descent's rebuild re-checks the field). The subject's lifetime is not
    dead: it is hidden, hence live in `Γ^Ω`. -/
theorem Env.botRowB_m111C {b : Bool} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {i : Nat}
    {lt : Env → Env → Prop} (hlt : Env.RowLt_m89A D Δ Γ lt) (hs : Env.RealState_m68D D Δ Γ Ω)
    (F : Env.FoldSite_m73D D Ω i) {P : PathElems} {a : Lifetime} {u : Value}
    (hspP : F.root.FoldedSpineAlong P) (harl : ¬ F.root.InArlArbContent P)
    (ha : a ∈ Ω.hidden) (hun : u.LandNode_m62D a)
    (hstr : Env.BotStructOpen_m111C b lt D Δ Γ Ω i F P u) :
    Env.BotRowB_m111C b lt D Δ Γ Ω i F P a u :=
  Env.botRowBK_m392B hlt hs F hspP (fun _ => harl) Env.BotLtA_m392B.ofTrue ha hun hstr

end BorrowCheck.LLBCA

end
