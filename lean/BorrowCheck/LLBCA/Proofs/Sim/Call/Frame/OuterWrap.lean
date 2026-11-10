module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.WalkCarry
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.RevealEndCarry
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.ContainerCover
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.WrapWalkEnv
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.InsideFolded
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.OuterWalk

/-!
# The outer ⊥-wrap (OWRAP)

Design v17.1 §3.0 and §3.3 (P-WRAP-O). After the closing End of a checked `Reorg-EndLifetimes`
phase, an outer mutable borrow whose region in the field typing of its folded container is `⊥`
is wrapped into an LLBCα bottom by one `Reorg-Subtype` in its frame: Subtype-Adt folded→folded
at the container `K`, Subtype-Bot at the field (`Env.WrapStepAt`, frame-generic, at a binding
outside the current frame: `Env.OuterWrapStepAt`).

- **Legality** (`Env.OuterWrapStepAt.legal`): from `K`'s local well-formedness alone. `K` types
  the field `kill(Γ^Ω, ζ_K) ⊢ toBC(f) ≤ ⊥ τ_b` with `ζ_K = ∅`; Subtype-Bot inversion gives
  `BC.Forgettable(false, toBC f)` and the compatibility, and `transportForgettableBackward` gives
  `Forgettable(false, f)`. No kill-step of a borrow of `f` is used.
- **Structure** (`Env.OuterWrapStepAt.reorg`): the step is a `Reorg` keeping the structural
  invariants, the BC view, the hidden lifetimes and anchor pairs, the current frame, and the var
  payloads; on the outer frames it is an `Env.OuterWrapStep`, hence a `FrameTransport`.
- **Carry** (`Env.KillCarry.outerWrap`): every mutable borrow of the wrapped binding is a borrow
  of the source with the same value, at the same position or one `⊥` deeper, so the carried
  clauses are the source's (a borrow below the new `⊥` asks no live form). The tracked hard
  lifetimes are carried because no node below the new `⊥` is read along a path free of
  forgettability sources.
- **The walk** (`Env.postPhaseWrap_outer`): the OWRAP half of `Env.postPhaseWrap`'s conclusion,
  for every walk of outer wraps.

The choice of the walk (the trigger of design v17.1 §3.3 (O)) is not part of these lemmas.
Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx}

/-- One outer ⊥-wrap (the shape of `Env.SimInvariant.outerSubtypeWalk`,
    `reports/bc3-refute-postwrap.md` §3): a named binding `x` at `i` whose typed container `K` at
    `Q` has its content `c` at `e` rewritten by a walk into `c'`, keeping the BC view and the
    initial lifetimes of the binding. -/
def Env.OuterWrapStep (Ω Ω' : Env) : Prop :=
  ∃ (i : Nat) (x : String) (root out K c c' : Value) (Q : PathElems) (e : PathElem),
    Ω.bindings[i]? = some (.named x, root) ∧ Read root Q K ∧ K.IsContentContainer ∧
    K.childAt e = some c ∧ Write root (Q ++ [e]) c' out ∧ Nonempty (Value.WalkTree c c') ∧
    out.toBC = root.toBC ∧ out.initLfts = root.initLfts ∧ Ω' = Ω.update i out

/-- The outer frames related by outer ⊥-wraps (`Env.OuterWrapStep`, read on `Env.outFrames`). -/
def Env.OuterWrapped (Ω Ω' : Env) : Prop :=
  Relation.ReflTransGen Env.OuterWrapStep Ω.outFrames Ω'.outFrames

/-- Proof-only: **one outer ⊥-wrap** (OWRAP, design v17.1 §3.0), `Env.WrapStepAt` at a named
    binding outside the current frame, of an unanchored folded value `K` read at `Q`: its `k`-th
    field `vs[k]` becomes `⊥(vs[k]) τ_b`. -/
def Env.OuterWrapStepAt (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω Ω' : Env) : Prop :=
  ∃ (i : Nat) (x : String) (root out : Value) (Q : PathElems) (T : String) (n : Nat)
    (αs : List (Option Lifetime)) (θ₀ : BC.Ty) (τs : List BC.Ty) (vs : List Value)
    (ηs : List Lifetime) (φ : Bool) (k : Nat) (τ_b : BC.Ty) (hk : k < vs.length),
    Ω.curFrame.bindings.length ≤ i ∧
    Ω.bindings[i]? = some (.named x, root) ∧
    WriteRead root Q (.adt T n false (some (αs, θ₀)) τs vs ηs none φ) ∧
    Write root Q (.adt T n false (some (αs, θ₀)) τs (vs.set k (.bot (some vs[k]) τ_b)) ηs none φ)
      out ∧
    (Value.adt T n false (some (αs, θ₀)) τs vs ηs none φ).WellFormed D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) ∧
    (∀ T_d, D.HasTypeDecl T T_d →
      ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
        BC.Compat D (.bot τ_b) (T_d.fieldTypesExists n αs τs (ηs.map some))[k] ∧
        BC.Subtype D Δ.toBC ((Env.hctx Γ Ω).killOpt none) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q)
          (.bot τ_b) (T_d.fieldTypesExists n αs τs (ηs.map some))[k]) ∧
    Forgettable D Δ (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) false vs[k] ∧
    CompatType D vs[k] τ_b ∧ BC.Ty.WellFormed D Δ.toBC τ_b ∧
    Ω' = Ω.update i out

theorem Env.OuterWrapStepAt.toWrapStepAt {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (h : Env.OuterWrapStepAt D Δ Γ Ω Ω') : Env.WrapStepAt D Δ Γ Ω Ω' := by
  obtain ⟨i, x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, φ, k, τ_b, hk, -, hget, hr, hw, hwfK,
    hbot, hforg, hcomp, hτb, rfl⟩ := h
  exact ⟨i, x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, none, φ, k, τ_b, hk, hget, hr, hw, hwfK,
    hbot, hforg, hcomp, hτb, rfl⟩

private theorem values_wellFormed_getElem' {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {ad : Bool} :
    ∀ {vs : List Value}, Values.WellFormed D Δ Γ Α vs ad →
      ∀ k (hk : k < vs.length), vs[k].WellFormed D Δ Γ Α ad
  | [], _, k, hk => by simp at hk
  | _ :: _, h, 0, _ => h.1
  | _ :: _, h, k + 1, hk => values_wellFormed_getElem' h.2 k (by simpa using hk)

/-- **Legality of an outer ⊥-wrap from the local well-formedness of the container** (design
    v17.1 §3.0, OWRAP): the folded value `K` at `Q` of a named binding outside the current frame
    is unanchored and its `k`-th field type is `⊥ τ_b`. Its local well-formedness types the field
    `Γ^Ω ⊢ toBC(vs[k]) ≤ ⊥ τ_b`, so `toBC(vs[k])` is forgettable in BC (Subtype-Bot), hence
    `vs[k]` is forgettable in LLBCα (`transportForgettableBackward`), and compatible with
    `τ_b`. -/
theorem Env.OuterWrapStepAt.legal {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {i : Nat} {x : String}
    {root out : Value} {Q : PathElems} {T : String} {n : Nat} {αs : List (Option Lifetime)}
    {θ₀ : BC.Ty} {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {φ : Bool}
    {k : Nat} {τ_b : BC.Ty} (hk : k < vs.length) (hD : D.WellFormed)
    (hout : Ω.curFrame.bindings.length ≤ i) (hget : Ω.bindings[i]? = some (.named x, root))
    (hr : WriteRead root Q (.adt T n false (some (αs, θ₀)) τs vs ηs none φ))
    (hw : Write root Q
      (.adt T n false (some (αs, θ₀)) τs (vs.set k (.bot (some vs[k]) τ_b)) ηs none φ) out)
    (hwfK : (Value.adt T n false (some (αs, θ₀)) τs vs ηs none φ).WellFormed D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q))
    (hτ : ∀ T_d, D.HasTypeDecl T T_d →
      ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
        (T_d.fieldTypesExists n αs τs (ηs.map some))[k] = .bot τ_b)
    {Γv : BC.LftCtx} (hval : vs[k].AllValidLifetimes Γv) (hHL : vs[k].HiddenLive (Env.hctx Γ Ω))
    (hah : vs[k].AnchorsHidden) :
    Env.OuterWrapStepAt D Δ Γ Ω (Ω.update i out) := by
  have hwf₀ := hwfK
  obtain ⟨T_d, hT, -, -, hτs, -, -, -, hlen, hcompat, hty, hvs, hτwf⟩ := hwf₀
  simp only [Bool.false_eq_true, if_false, Option.map_some, Option.getD_some] at hlen hcompat hty
  have hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length := hlen ▸ hk
  have hτk := hτ T_d hT hk'
  have hwk := values_wellFormed_getElem' hvs k hk
  have hsubBC : BC.Subtype D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q)
      vs[k].toBC (.bot τ_b) := by
    have h := hty trivial k hk hk'
    rw [hτk] at h
    exact h
  have hforgBC : BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q)
      false vs[k].toBC := .subtype hsubBC (.bot rfl)
  have hforg := transportForgettableBackward hD hwk hval rfl hforgBC hHL hah.anchorsDead
  have hcomp : CompatType D vs[k] τ_b := by
    have h := hcompat k hk hk'
    rw [hτk] at h
    exact BC.Compat.bot_right h
  have hτb : BC.Ty.WellFormed D Δ.toBC τ_b := by
    have h := BC.TypeDecl.fieldTypesExists_wellFormed_of_args hD hT hτs.symm hτwf k hk'
    rw [hτk] at h
    exact BC.Ty.WellFormed.bot_iff.mp h
  refine ⟨i, x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, φ, k, τ_b, hk, hout, hget, hr, hw, hwfK,
    fun T_d' hT' hk'' => ?_, hforg, hcomp, hτb, rfl⟩
  rw [hτ T_d' hT' hk'']
  exact ⟨BC.Compat.reflOld rfl, BC.Subtype.refl' _⟩

/-- The bindings of the outer frames are those of the environment past the current frame. -/
theorem Env.outFrames_getElem?_of_ge {Ω : Env} {i : Nat}
    (h : Ω.curFrame.bindings.length ≤ i) :
    Ω.outFrames.bindings[i - Ω.curFrame.bindings.length]? = Ω.bindings[i]? := by
  rw [Env.outFrames_bindings, Env.bindings_eq_curFrame_append Ω,
    List.getElem?_append_right h]

/-- The written folded value of an outer ⊥-wrap: its `k`-th field wrapped. -/
theorem Write.wrapField {T : String} {n : Nat} {h : Option AdtHeader} {τs : List BC.Ty}
    {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool} {k : Nat}
    (hk : k < vs.length) (τ_b : BC.Ty) :
    Write (.adt T n false h τs vs ηs ζ φ) [.field k] (.bot (some vs[k]) τ_b)
      (.adt T n false h τs (vs.set k (.bot (some vs[k]) τ_b)) ηs ζ φ) :=
  .fieldAdt rfl (List.getElem?_eq_getElem hk) rfl rfl (.base rfl rfl)

/-- **An outer ⊥-wrap is a `Reorg-Subtype`** keeping the structural invariants, the BC view, the
    hidden lifetimes, the anchor pairs and the current frame; on the outer frames it is an
    `Env.OuterWrapStep` (the walk `wrapBot` of the wrapped field). -/
theorem Env.OuterWrapStepAt.reorg {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hacyc : Ω.BorrowDepAcyclic) (hcc : Ω.ClosedCycles)
    (h : Env.OuterWrapStepAt D Δ Γ Ω Ω') :
    Reorg D Δ Γ Ω Γ Ω' ∧ Env.WellFormedAndLive D Δ Γ Ω' ∧ Ω'.BorrowDepAcyclic ∧
      Ω'.ClosedCycles ∧ Ω'.toBC = Ω.toBC ∧ Ω'.hidden = Ω.hidden ∧ Ω'.anchors = Ω.anchors ∧
      Ω'.curFrame.bindings = Ω.curFrame.bindings ∧ Env.OuterWrapStep Ω.outFrames Ω'.outFrames := by
  obtain ⟨hr, hwf', hacyc', hcc', hto, -, hh, ha⟩ := h.toWrapStepAt.reorg hwf hacyc hcc
  refine ⟨hr, hwf', hacyc', hcc', hto, hh, ha, ?_⟩
  obtain ⟨i, x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, φ, k, τ_b, hk, hout, hget, hrK, hw, -,
    -, -, -, -, rfl⟩ := h
  refine ⟨Env.curFrame_bindings_update_of_none Ω i out (List.getElem?_eq_none hout), ?_⟩
  have hK : Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs none φ) := hrK.toRead
  have hctK : (Value.adt T n false (some (αs, θ₀)) τs vs ηs none φ).IsContentContainer := by
    simp [Value.IsContentContainer]
  have hwe : Write root (Q ++ [.field k]) (.bot (some vs[k]) τ_b) out :=
    Write.append hK (Write.wrapField hk τ_b) hw
  refine ⟨i - Ω.curFrame.bindings.length, x, root, out, _, vs[k], _, Q, .field k,
    by rw [Env.outFrames_getElem?_of_ge hout]; exact hget, hK, hctK,
    by simp [Value.childAt, hk], hwe, ⟨.wrapBot τ_b (.same _)⟩, Write.toBC_through hwe hK hctK,
    Write.initLfts_congr hw hK (by rw [Value.IsContentContainer.initLfts_eq hctK,
      Value.IsContentContainer.initLfts_eq (by simp [Value.IsContentContainer])]),
    Env.outFrames_update_of_ge Ω i out hout⟩

/-! ### Outer ⊥-wraps at depth (G-16) -/

/-- The walk of a wrap at depth: along a box/tuple/borrow path the nodes keep their shape, and the
    node at the end is wrapped under `⊥` (`wrapBot`). -/
theorem Value.walkTree_wrapAt (τ_b : BC.Ty) :
    ∀ (P : PathElems) {v c v' : Value}, v.BoxBorrowAlong P → Read v P c →
      Write v P (.bot (some c) τ_b) v' → Nonempty (Value.WalkTree v v')
  | [], v, c, v', _, hr, hw => by
      obtain rfl := Read.det hr (.base rfl rfl)
      cases hw with
      | base _ ho => subst ho; exact ⟨.wrapBot τ_b (.same _)⟩
      | _ => simp_all
  | e :: P, v, c, v', hP, hr, hw => by
      cases v with
      | box w =>
          cases e <;> simp only [Value.BoxBorrowAlong] at hP
          cases hw with
          | derefBox hv hp ho hin =>
              cases hv; cases hp; subst ho
              obtain ⟨d, hd, hdr⟩ := Read.cons_iff.mp hr
              simp only [Value.childAt, Option.some.injEq] at hd
              subst hd
              obtain ⟨t⟩ := Value.walkTree_wrapAt τ_b P hP hdr hin
              refine ⟨.node ⟨fun e => by cases e <;> simp [Value.childAt],
                fun e => by cases e <;> simp [Value.forgetSourceAt],
                fun e _ h => by cases e <;> simp [Value.forgetSourceAt] at h,
                by simp [Value.hardInitLfts], rfl, rfl, rfl⟩ fun e c c' _ hc hc' => ?_⟩
              cases e <;> simp only [Value.childAt, Option.some.injEq, reduceCtorEq] at hc hc'
              subst hc hc'
              exact t
          | _ => simp_all
      | mutBorrow ℓ α₀ α τ_p_0 τ_p w =>
          cases e <;> simp only [Value.BoxBorrowAlong] at hP
          cases hw with
          | derefMutBorrow hv hp ho hin =>
              cases hv; cases hp; subst ho
              obtain ⟨d, hd, hdr⟩ := Read.cons_iff.mp hr
              simp only [Value.childAt, Option.some.injEq] at hd
              subst hd
              obtain ⟨t⟩ := Value.walkTree_wrapAt τ_b P hP hdr hin
              refine ⟨.node ⟨fun e => by cases e <;> simp [Value.childAt],
                fun e => by cases e <;> simp [Value.forgetSourceAt],
                fun e _ h => by cases e <;> simp [Value.forgetSourceAt] at h,
                by simp [Value.hardInitLfts], rfl, rfl, rfl⟩ fun e c c' _ hc hc' => ?_⟩
              cases e <;> simp only [Value.childAt, Option.some.injEq, reduceCtorEq] at hc hc'
              subst hc hc'
              exact t
          | _ => simp_all
      | tuple vs =>
          cases e with
          | field i =>
              obtain ⟨u, hu, hPu⟩ := hP
              cases hw with
              | fieldTuple hv hget hp ho hin =>
                  cases hv; cases hp; subst ho
                  rw [hu] at hget
                  cases hget
                  obtain ⟨d, hd, hdr⟩ := Read.cons_iff.mp hr
                  simp only [Value.childAt, hu, Option.some.injEq] at hd
                  subst hd
                  obtain ⟨t⟩ := Value.walkTree_wrapAt τ_b P hPu hdr hin
                  have hi : i < vs.length := (List.getElem?_eq_some_iff.mp hu).1
                  refine ⟨.node ⟨fun e => ?_, fun e => by cases e <;> simp [Value.forgetSourceAt],
                    fun e _ h => by cases e <;> simp [Value.forgetSourceAt] at h,
                    by simp [Value.hardInitLfts], rfl, rfl, rfl⟩ fun e c c' _ hc hc' => ?_⟩
                  · cases e with
                    | field j =>
                        simp only [Value.childAt]
                        by_cases hji : j = i
                        · subst hji; simp [hi]
                        · simp [List.getElem?_set_ne (Ne.symm hji)]
                    | _ => simp [Value.childAt]
                  · cases e with
                    | field j =>
                        simp only [Value.childAt] at hc hc'
                        if hji : j = i then
                          subst hji
                          rw [hu] at hc
                          rw [List.getElem?_set_self hi] at hc'
                          simp only [Option.some.injEq] at hc hc'
                          subst hc hc'
                          exact t
                        else
                          rw [List.getElem?_set_ne (Ne.symm hji), hc] at hc'
                          simp only [Option.some.injEq] at hc'
                          subst hc'
                          exact .same _
                    | _ => simp [Value.childAt] at hc
              | _ => simp_all
          | _ => simp [Value.BoxBorrowAlong] at hP
      | _ => cases e <;> simp [Value.BoxBorrowAlong] at hP

/-! ### The crossing fact for depth wraps (`reports/bc3-hcs-design-v17.md` R5.3) -/

/-- Proof-only: **`Cross(E)`** (design v17.5 R5.3) for a mutable borrow `E` of promise `τ_p` crossed
    by a depth wrap writing `⊥(some c, τ_b)` at the structural path `P` of its content: the
    promise has a `⊥ A` exactly at the image of `P`, compatible with `⊥ τ_b`. (R5.3's "no `⊥`
    above" conjunct is not needed by the transfer below.) -/
def WrapCross (D : BC.DeclCtx) (τ_p : BC.Ty) (P : PathElems) (τ_b : BC.Ty) : Prop :=
  ∃ A, BC.Ty.StructAt τ_p (PathElems.toBCBB P) (.bot A) ∧ BC.Compat D A (.bot τ_b)

/-- **A crossed borrow keeps its typing across a depth wrap** (design v17.5 R5.3, by
    `BC.Subtype.replace_botAt`): if the content `w` of a mutable borrow `E` is typed against its
    promise `τ_p` in any context, and the wrap writes `⊥(some c, τ_b)` at a box/tuple/borrow path
    `P` of `w` where `Cross(E)` holds, the wrapped content is typed against the same promise in
    the same context, provided no mutable borrow of the promise crossed by `P` is dead in that
    context (`BC.Ty.PathLive`, Subtype-MutableBorrow-Dead-Right). Without that proviso, the
    crossing fact of every borrow crossed by the wrap gives the transfer
    (`Value.WrapCrossAlong.retype`). -/
theorem HasType.wrapAt_cross {Δ : TyVarCtx} {K : BC.LftCtx} {Α : BC.LftSet} {w w' c : Value}
    {τ_p τ_b : BC.Ty} {P : PathElems} (hD : D.WellFormed) (h : HasType D Δ K Α w τ_p)
    (hwfw : w.toBC.WellFormed D Δ.toBC) (hwfτ : τ_p.WellFormed D Δ.toBC)
    (hbb : w.BoxBorrowAlong P) (hr : Read w P c) (hw : Write w P (.bot (some c) τ_b) w')
    (hcross : WrapCross D τ_p P τ_b) (hl : BC.Ty.PathLive K τ_p (PathElems.toBCBB P)) :
    HasType D Δ K Α w' τ_p := by
  obtain ⟨A, hst, hc⟩ := hcross
  have hrep := Write.toBC_replaceAt P hbb hr hw
  simp only [Value.toBC] at hrep
  exact BC.Subtype.replace_botAt hD h hwfw hwfτ hrep hst hc hl

/-- Proof-only: **one outer ⊥-wrap at depth** (OWRAP, design v17.1 §3.0, G-16): `Env.WrapStepAtDepth`
    at a named binding outside the current frame. -/
def Env.OuterWrapStepAtDepth (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω Ω' : Env) :
    Prop :=
  ∃ (i : Nat) (x : String) (root out : Value) (Q : PathElems) (T : String) (n : Nat)
    (αs : List (Option Lifetime)) (θ₀ : BC.Ty) (τs : List BC.Ty) (vs : List Value)
    (ηs : List Lifetime) (ζ : Option Lifetime) (φ : Bool) (k : Nat) (hk : k < vs.length)
    (P : PathElems) (c : Value) (τ_b A : BC.Ty) (f' : Value),
    Ω.curFrame.bindings.length ≤ i ∧
    Ω.bindings[i]? = some (.named x, root) ∧
    root.BoxBorrowAlong Q ∧ Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ) ∧
    Write root Q (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ) out ∧
    (Value.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ).WellFormed D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) ∧
    vs[k].BoxBorrowAlong P ∧ Read vs[k] P c ∧ Write vs[k] P (.bot (some c) τ_b) f' ∧
    (∀ T_d, D.HasTypeDecl T T_d →
      ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
        BC.Ty.StructAt (T_d.fieldTypesExists n αs τs (ηs.map some))[k] (PathElems.toBCBB P)
          (.bot A) ∧
        (T_d.fieldTypesExists n αs τs (ηs.map some))[k].WellFormed D Δ.toBC) ∧
    BC.Compat D A (.bot τ_b) ∧
    c.WellFormed D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) vs[k] P) ∧
    Forgettable D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) vs[k] P) false c ∧
    CompatType D c τ_b ∧ BC.Ty.WellFormed D Δ.toBC τ_b ∧
    Ω' = Ω.update i out

theorem Env.OuterWrapStepAtDepth.toWrapStepAtDepth {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (h : Env.OuterWrapStepAtDepth D Δ Γ Ω Ω') : Env.WrapStepAtDepth D Δ Γ Ω Ω' := by
  obtain ⟨i, x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, c, τ_b, A, f', -, h₁, h₂,
    h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂, h₁₃, h₁₄, h₁₅⟩ := h
  exact ⟨i, x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, c, τ_b, A, f', h₁, h₂, h₃,
    h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂, h₁₃, h₁₄, h₁₅⟩

/-- **An outer ⊥-wrap at depth is a `Reorg-Subtype`** keeping the structural invariants, the BC
    view, the hidden lifetimes, the anchor pairs and the current frame; on the outer frames it is an
    `Env.OuterWrapStep` (the walk of `Value.walkTree_wrapAt`). The step carries no crossing fact:
    the wrap path must cross no dead mutable borrow of the declared field type
    (`Env.WrapStepPathLive`). -/
theorem Env.OuterWrapStepAtDepth.reorg {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hacyc : Ω.BorrowDepAcyclic) (hcc : Ω.ClosedCycles)
    (h : Env.OuterWrapStepAtDepth D Δ Γ Ω Ω') (hlive : Env.WrapStepPathLive D Γ Ω Ω') :
    Reorg D Δ Γ Ω Γ Ω' ∧ Env.WellFormedAndLive D Δ Γ Ω' ∧ Ω'.BorrowDepAcyclic ∧
      Ω'.ClosedCycles ∧ Ω'.toBC = Ω.toBC ∧ Ω'.hidden = Ω.hidden ∧ Ω'.anchors = Ω.anchors ∧
      Ω'.curFrame.bindings = Ω.curFrame.bindings ∧ Env.OuterWrapStep Ω.outFrames Ω'.outFrames := by
  obtain ⟨hr, hwf', hacyc', hcc', hto, -, hh, ha⟩ := h.toWrapStepAtDepth.reorg hwf hacyc hcc hlive
  refine ⟨hr, hwf', hacyc', hcc', hto, hh, ha, ?_⟩
  obtain ⟨i, x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, c, τ_b, A, f', hout, hget,
    -, hK, hw, -, hP, hrc, hwP, -, -, -, -, -, -, rfl⟩ := h
  refine ⟨Env.curFrame_bindings_update_of_none Ω i out (List.getElem?_eq_none hout), ?_⟩
  have hctK : (Value.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ).IsContentContainer := by
    simp [Value.IsContentContainer]
  have hwe : Write root (Q ++ [.field k]) f' out :=
    Write.append hK (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl rfl (.base rfl rfl)) hw
  refine ⟨i - Ω.curFrame.bindings.length, x, root, out, _, vs[k], f', Q, .field k,
    by rw [Env.outFrames_getElem?_of_ge hout]; exact hget, hK, hctK,
    by simp [Value.childAt, hk], hwe, Value.walkTree_wrapAt τ_b P hP hrc hwP,
    Write.toBC_through hwe hK hctK,
    Write.initLfts_congr hw hK (by rw [Value.IsContentContainer.initLfts_eq hctK,
      Value.IsContentContainer.initLfts_eq (by simp [Value.IsContentContainer])]),
    Env.outFrames_update_of_ge Ω i out hout⟩

/-! ### Positions across an outer ⊥-wrap -/

section WrapPositions

variable {T : String} {n : Nat} {h : Option AdtHeader} {τs : List BC.Ty} {vs : List Value}
  {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool} {k : Nat} {τ_b : BC.Ty}

/-- A write into a field of an ADT value keeps its header and hidden lifetimes. -/
theorem Write.adt_shape {T : String} {n : Nat} {cons : Bool} {h : Option AdtHeader}
    {τs : List BC.Ty} {υs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool}
    {e : PathElem} {P : PathElems} {nv out : Value}
    (hw : Write (.adt T n cons h τs υs ηs ζ φ) (e :: P) nv out) :
    ∃ υs', out = .adt T n cons h τs υs' ηs ζ φ := by
  cases hw with
  | fieldAdt hv _ _ hout _ =>
      cases hv
      exact ⟨_, hout⟩
  | base hp _ => cases hp
  | _ => simp_all

/-- **A mutable borrow of the wrapped value** is one of the original value, with the same value,
    at the same position or (in the wrapped field) one `⊥` deeper. -/
theorem Read.wrapField_back (hk : k < vs.length) {S : PathElems} {ℓ : LoanId} {α₀ : Lifetime}
    {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hx : Read (.adt T n false h τs (vs.set k (.bot (some vs[k]) τ_b)) ηs ζ φ) S
      (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) :
    ∃ j R, S = .field j :: R ∧
      ((j ≠ k ∧ Read (.adt T n false h τs vs ηs ζ φ) S (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) ∨
        (j = k ∧ ∃ R', R = .bot :: R' ∧
          Read (.adt T n false h τs vs ηs ζ φ) (.field k :: R')
            (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))) := by
  cases S with
  | nil => cases Read.det hx (.base rfl rfl)
  | cons e R =>
      obtain ⟨c, hc, hcR⟩ := Read.cons_iff.mp hx
      cases e with
      | field j =>
          refine ⟨j, R, rfl, ?_⟩
          by_cases hjk : j = k
          · subst hjk
            simp only [Value.childAt, List.getElem?_set_self hk, Option.some.injEq] at hc
            subst hc
            cases R with
            | nil => cases Read.det hcR (.base rfl rfl)
            | cons e' R' =>
                obtain ⟨c', hc', hc'R⟩ := Read.cons_iff.mp hcR
                cases e' <;> simp only [Value.childAt, Option.some.injEq, reduceCtorEq] at hc'
                subst hc'
                exact .inr ⟨rfl, R', rfl, Read.cons_iff.mpr ⟨_, by simp [Value.childAt, hk], hc'R⟩⟩
          · simp only [Value.childAt, List.getElem?_set_ne (Ne.symm hjk)] at hc
            exact .inl ⟨hjk, Read.cons_iff.mpr ⟨c, by simpa [Value.childAt] using hc, hcR⟩⟩
      | _ => simp [Value.childAt] at hc

/-- **The positions of a mutable borrow across an outer ⊥-wrap**, in the wrapped binding: `root`
    reads the folded value `K` at `Q`, whose `k`-th field is wrapped into `root'`. A mutable borrow
    of `root'` below `K` is one of `root` with the same value, at a position BC does not see,
    whose folded ancestors hiding a lifetime remain ancestors hiding it, and which is inside a
    folded value not hiding a lifetime only if its source is. -/
theorem Value.wrapField_back {root root' : Value} {Q : PathElems} (hk : k < vs.length)
    (hrK : Read root Q (.adt T n false h τs vs ηs ζ φ))
    (hw : Write root Q (.adt T n false h τs (vs.set k (.bot (some vs[k]) τ_b)) ηs ζ φ) root')
    {S : PathElems} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty}
    {w : Value} (hx : Read root' (Q ++ S) (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) :
    ∃ S', Read root (Q ++ S') (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) ∧ ¬ root.VisibleAlong (Q ++ S') ∧
      (∀ a, root.InsideFoldedHidingAlong (Q ++ S') a → root'.InsideFoldedHidingAlong (Q ++ S) a) ∧
      (∀ a, root'.InsideFoldedNotHidingAlong (Q ++ S) a →
        root.InsideFoldedNotHidingAlong (Q ++ S') a) := by
  have hQ' := hw.readback
  obtain ⟨m, hm, hmS⟩ := Read.split hx
  obtain rfl := Read.det hm hQ'
  have hvisQ : root'.VisibleAlongUpToFolded Q ↔ root.VisibleAlongUpToFolded Q :=
    Write.visibleAlongUpToFolded_iff hw _ fun e S h' => by
      have := congrArg List.length h'
      simp at this
  /- the folded ancestors above `K` are rewritten in place, keeping their hiding -/
  have habove : ∀ {Q₁ : PathElems} {e : PathElem} {S₁ : PathElems} {T₁ : String} {n₁ : Nat}
      {αs₁ : Option AdtHeader} {τs₁ : List BC.Ty} {υs₁ : List Value} {ηs₁ : List Lifetime}
      {ζ₁ : Option Lifetime} {φ₁ : Bool} (S₀ : PathElems),
      Q = Q₁ ++ e :: S₁ → Read root Q₁ (.adt T₁ n₁ false αs₁ τs₁ υs₁ ηs₁ ζ₁ φ₁) →
      ∃ υs', Read root' Q₁ (.adt T₁ n₁ false αs₁ τs₁ υs' ηs₁ ζ₁ φ₁) ∧
        Q ++ S₀ = Q₁ ++ e :: (S₁ ++ S₀) := by
    intro Q₁ e S₁ T₁ n₁ αs₁ τs₁ υs₁ ηs₁ ζ₁ φ₁ S₀ hQ hr₁
    subst hQ
    obtain ⟨F₀, F', hF₀, hwF, hwQ⟩ := Write.split hw
    obtain rfl := Read.det hF₀ hr₁
    obtain ⟨υs', rfl⟩ := Write.adt_shape hwF
    exact ⟨υs', hwQ.readback, by simp⟩
  /- no folded value strictly above `K` sees into it -/
  have hblind : ∀ {Q₁ : PathElems} {k' : Nat} {c₂ : PathElems} {T₁ : String} {n₁ : Nat}
      {αs₁ : Option AdtHeader} {τs₁ : List BC.Ty} {υs₁ : List Value} {ηs₁ : List Lifetime}
      {ζ₁ : Option Lifetime} {φ₁ : Bool} {υ : Value} {j : Nat} {R : PathElems},
      Q = Q₁ ++ .field k' :: c₂ → Read root' Q₁ (.adt T₁ n₁ false αs₁ τs₁ υs₁ ηs₁ ζ₁ φ₁) →
      υs₁[k']? = some υ → ¬ υ.VisibleAlong (c₂ ++ .field j :: R) := by
    intro Q₁ k' c₂ T₁ n₁ αs₁ τs₁ υs₁ ηs₁ ζ₁ φ₁ υ j R hQ hr₁ hυ hvυ
    subst hQ
    obtain ⟨F, hF, hFr⟩ := Read.split (π₀ := Q₁ ++ [.field k']) (by simpa using hQ')
    obtain ⟨F₁, hF₁, hF₁r⟩ := Read.split hF
    obtain rfl := Read.det hF₁ hr₁
    obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hF₁r
    obtain rfl := Read.det hcr (.base rfl rfl)
    simp only [Value.childAt] at hc
    rw [hυ] at hc
    cases hc
    have h' := ((Read.visibleAlong_append hFr _).mp hvυ).2
    simp [Value.VisibleAlong] at h'
  have hnvK : ∀ {j : Nat} {R : PathElems}, ¬ root.VisibleAlong (Q ++ .field j :: R) := by
    intro j R hv
    have h' := ((Read.visibleAlong_append hrK _).mp hv).2
    simp [Value.VisibleAlong] at h'
  obtain ⟨j, R, rfl, ⟨hjk, hK⟩ | ⟨hjk, R', rfl, hK⟩⟩ := Read.wrapField_back hk hmS
  · -- a field other than `k`: the same position
    have hchild : (vs.set k (.bot (some vs[k]) τ_b))[j]? = vs[j]? :=
      List.getElem?_set_ne (Ne.symm hjk)
    refine ⟨.field j :: R, hrK.append hK, hnvK, ?_, ?_⟩
    · rintro a ⟨Q₁, e, S₁, T₁, n₁, αs₁, τs₁, υs₁, ηs₁, ζ₁, φ₁, hP, hr₁, hη⟩
      rcases List.append_eq_append_iff.mp hP with ⟨a₁, rfl, hS⟩ | ⟨c₁, hQ, hS⟩
      · cases a₁ with
        | nil =>
            cases Read.det (by simpa using hr₁) hrK
            simp only [List.nil_append] at hS
            exact ⟨Q, e, S₁, T, n, h, τs, _, ηs, ζ, φ, by rw [hS], hQ', hη⟩
        | cons e₁ a₂ =>
            simp only [List.cons_append, List.cons.injEq] at hS
            obtain ⟨rfl, rfl⟩ := hS
            obtain ⟨F, hF, hFr⟩ := Read.split hr₁
            obtain rfl := Read.det hF hrK
            obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hFr
            refine ⟨Q ++ .field j :: a₂, e, S₁, T₁, n₁, αs₁, τs₁, υs₁, ηs₁, ζ₁, φ₁, by simp, ?_,
              hη⟩
            exact hQ'.append
              (Read.cons_iff.mpr ⟨c, by simpa [Value.childAt, hchild] using hc, hcr⟩)
      · cases c₁ with
        | nil =>
            simp only [List.append_nil] at hQ
            subst hQ
            cases Read.det hr₁ hrK
            simp only [List.nil_append] at hS
            exact ⟨Q, e, S₁, T, n, h, τs, _, ηs, ζ, φ, by rw [← hS], hQ', hη⟩
        | cons e₁ c₂ =>
            simp only [List.cons_append, List.cons.injEq] at hS
            obtain ⟨rfl, rfl⟩ := hS
            obtain ⟨υs', hr', heq⟩ := habove (.field j :: R) hQ hr₁
            exact ⟨Q₁, e, c₂ ++ .field j :: R, T₁, n₁, αs₁, τs₁, υs', ηs₁, ζ₁, φ₁, heq, hr', hη⟩
    · rintro a ⟨Q₁, k', S'', T₁, n₁, αs₁, τs₁, υs₁, ηs₁, ζ₁, φ₁, υ, hP, hvf, hr₁, hη, hυ, hvυ⟩
      rcases List.append_eq_append_iff.mp hP with ⟨a₁, rfl, hS⟩ | ⟨c₁, hQ, hS⟩
      · cases a₁ with
        | nil =>
            cases Read.det (by simpa using hr₁) hQ'
            simp only [List.nil_append, List.cons.injEq, PathElem.field.injEq] at hS
            obtain ⟨rfl, rfl⟩ := hS
            rw [hchild] at hυ
            exact ⟨Q, j, R, T, n, h, τs, vs, ηs, ζ, φ, υ, rfl,
              hvisQ.mp (by simpa using hvf), hrK, hη, hυ, hvυ⟩
        | cons e₁ a₂ =>
            simp only [List.cons_append, List.cons.injEq] at hS
            obtain ⟨rfl, rfl⟩ := hS
            obtain ⟨hvQ, hvK⟩ := (Read.visibleAlongUpToFolded_append hQ' _).mp hvf
            obtain ⟨F, hF, hFr⟩ := Read.split hr₁
            obtain rfl := Read.det hF hQ'
            obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hFr
            simp only [Value.childAt, hchild] at hc
            have hvK' : (Value.adt T n false h τs vs ηs ζ φ).VisibleAlongUpToFolded
                (.field j :: a₂) := by
              obtain ⟨v, hv, hva⟩ := hvK
              rw [hchild] at hv
              exact ⟨v, hv, hva⟩
            refine ⟨Q ++ .field j :: a₂, k', S'', T₁, n₁, αs₁, τs₁, υs₁, ηs₁, ζ₁, φ₁, υ,
              by simp, (Read.visibleAlongUpToFolded_append hrK _).mpr ⟨hvisQ.mp hvQ, hvK'⟩,
              hrK.append (Read.cons_iff.mpr ⟨c, by simpa [Value.childAt] using hc, hcr⟩), hη, hυ,
              hvυ⟩
      · cases c₁ with
        | nil =>
            simp only [List.append_nil] at hQ
            subst hQ
            cases Read.det hr₁ hQ'
            simp only [List.nil_append, List.cons.injEq, PathElem.field.injEq] at hS
            obtain ⟨rfl, rfl⟩ := hS
            rw [hchild] at hυ
            exact ⟨Q, k', S'', T, n, h, τs, vs, ηs, ζ, φ, υ, rfl, hvisQ.mp hvf, hrK, hη, hυ, hvυ⟩
        | cons e₁ c₂ =>
            simp only [List.cons_append, List.cons.injEq] at hS
            obtain ⟨rfl, rfl⟩ := hS
            exact absurd hvυ (hblind hQ hr₁ hυ)
  · -- the wrapped field: one `⊥` deeper in the source
    subst j
    refine ⟨.field k :: R', hrK.append hK, hnvK, ?_, ?_⟩
    · rintro a ⟨Q₁, e, S₁, T₁, n₁, αs₁, τs₁, υs₁, ηs₁, ζ₁, φ₁, hP, hr₁, hη⟩
      rcases List.append_eq_append_iff.mp hP with ⟨a₁, rfl, hS⟩ | ⟨c₁, hQ, hS⟩
      · cases a₁ with
        | nil =>
            cases Read.det (by simpa using hr₁) hrK
            simp only [List.nil_append, List.cons.injEq] at hS
            obtain ⟨rfl, rfl⟩ := hS
            exact ⟨Q, .field k, .bot :: R', T, n, h, τs, _, ηs, ζ, φ, rfl, hQ', hη⟩
        | cons e₁ a₂ =>
            simp only [List.cons_append, List.cons.injEq] at hS
            obtain ⟨rfl, rfl⟩ := hS
            obtain ⟨F, hF, hFr⟩ := Read.split hr₁
            obtain rfl := Read.det hF hrK
            obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hFr
            simp only [Value.childAt] at hc
            have hck : c = vs[k] := by
              rw [List.getElem?_eq_getElem hk] at hc
              exact (Option.some.inj hc).symm
            subst hck
            refine ⟨Q ++ .field k :: .bot :: a₂, e, S₁, T₁, n₁, αs₁, τs₁, υs₁, ηs₁, ζ₁, φ₁,
              by simp, ?_, hη⟩
            refine hQ'.append (Read.cons_iff.mpr ⟨.bot (some vs[k]) τ_b,
              by simp [Value.childAt, List.getElem?_set_self hk], ?_⟩)
            exact Read.cons_iff.mpr ⟨_, by simp [Value.childAt], hcr⟩
      · cases c₁ with
        | nil =>
            simp only [List.append_nil] at hQ
            subst hQ
            cases Read.det hr₁ hrK
            simp only [List.nil_append, List.cons.injEq] at hS
            obtain ⟨rfl, rfl⟩ := hS
            exact ⟨Q, .field k, .bot :: S₁, T, n, h, τs, _, ηs, ζ, φ, rfl, hQ', hη⟩
        | cons e₁ c₂ =>
            simp only [List.cons_append, List.cons.injEq] at hS
            obtain ⟨rfl, rfl⟩ := hS
            obtain ⟨υs', hr', heq⟩ := habove (.field k :: .bot :: R') hQ hr₁
            exact ⟨Q₁, e, c₂ ++ .field k :: .bot :: R', T₁, n₁, αs₁, τs₁, υs', ηs₁, ζ₁, φ₁, heq,
              hr', hη⟩
    · rintro a ⟨Q₁, k', S'', T₁, n₁, αs₁, τs₁, υs₁, ηs₁, ζ₁, φ₁, υ, hP, hvf, hr₁, hη, hυ, hvυ⟩
      exfalso
      rcases List.append_eq_append_iff.mp hP with ⟨a₁, rfl, hS⟩ | ⟨c₁, hQ, hS⟩
      · cases a₁ with
        | nil =>
            cases Read.det (by simpa using hr₁) hQ'
            simp only [List.nil_append, List.cons.injEq, PathElem.field.injEq] at hS
            obtain ⟨rfl, rfl⟩ := hS
            rw [List.getElem?_set_self hk] at hυ
            cases hυ
            simp [Value.VisibleAlong] at hvυ
        | cons e₁ a₂ =>
            simp only [List.cons_append, List.cons.injEq] at hS
            obtain ⟨rfl, hS'⟩ := hS
            obtain ⟨-, hvK⟩ := (Read.visibleAlongUpToFolded_append hQ' _).mp hvf
            obtain ⟨v, hv, hva⟩ := hvK
            rw [List.getElem?_set_self hk] at hv
            cases hv
            cases a₂ with
            | nil =>
                simp only [List.nil_append, List.cons.injEq] at hS'
                exact absurd hS'.1 (by simp)
            | cons e₂ a₃ =>
                simp only [List.cons_append, List.cons.injEq] at hS'
                obtain ⟨rfl, -⟩ := hS'
                simp [Value.VisibleAlongUpToFolded] at hva
      · cases c₁ with
        | nil =>
            simp only [List.append_nil] at hQ
            subst hQ
            cases Read.det hr₁ hQ'
            simp only [List.nil_append, List.cons.injEq, PathElem.field.injEq] at hS
            obtain ⟨rfl, rfl⟩ := hS
            rw [List.getElem?_set_self hk] at hυ
            cases hυ
            simp [Value.VisibleAlong] at hvυ
        | cons e₁ c₂ =>
            simp only [List.cons_append, List.cons.injEq] at hS
            obtain ⟨rfl, rfl⟩ := hS
            exact hblind hQ hr₁ hυ hvυ

end WrapPositions

/-! ### The carried kill-steps across an outer ⊥-wrap -/

namespace Call

variable {Δ : TyVarCtx}

/-- The binding of a write's position, before and after: the same binder, the root rewritten. -/
private theorem EnvWrite.binding_at {E E' : Env} {p : Nat} {Q : PathElems} {nv root : Value}
    (hl : E.lookup p = some root) {root' : Value} (hwr : Write root Q nv root')
    (hE : E' = E.update p root') :
    ∃ b, E.bindings[p]? = some (b, root) ∧ E'.bindings[p]? = some (b, root') ∧
      E'.lookup p = some root' := by
  obtain ⟨⟨b, r⟩, hg, hrb⟩ := Option.map_eq_some_iff.mp hl
  change r = root at hrb
  subst hrb hE
  have hg' : (E.update p root').bindings[p]? = some (b, root') := by
    rw [Env.bindings_update _ _ _ hg, List.getElem?_set_self (List.getElem?_eq_some_iff.mp hg).1]
  exact ⟨b, hg, hg', by simp [Env.lookup, hg']⟩

variable {T : String} {n : Nat} {h : Option AdtHeader} {τs : List BC.Ty} {vs : List Value}
  {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool} {k : Nat} {τ_b : BC.Ty}

/-- **The positions of a mutable borrow across an outer ⊥-wrap**, in the environment. -/
theorem EnvWrite.wrapField_back {E E' : Env} {p : Nat} {Q : PathElems} (hk : k < vs.length)
    (hr : EnvRead E ⟨p, Q⟩ (.adt T n false h τs vs ηs ζ φ))
    (hw : EnvWrite E ⟨p, Q⟩ (.adt T n false h τs (vs.set k (.bot (some vs[k]) τ_b)) ηs ζ φ) E')
    {S : PathElems} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty}
    {w : Value} (hx : EnvRead E' ((⟨p, Q⟩ : Path) ++ S) (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) :
    ∃ S' : PathElems, EnvRead E ((⟨p, Q⟩ : Path) ++ S') (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) ∧
      ¬ E.VisiblePath ((⟨p, Q⟩ : Path) ++ S') ∧
      (∀ a, E.InsideFoldedHiding ((⟨p, Q⟩ : Path) ++ S') a →
        E'.InsideFoldedHiding ((⟨p, Q⟩ : Path) ++ S) a) ∧
      (∀ a, E'.InsideFoldedNotHiding ((⟨p, Q⟩ : Path) ++ S) a →
        E.InsideFoldedNotHiding ((⟨p, Q⟩ : Path) ++ S') a) ∧
      (E'.OutsideCurFrame ((⟨p, Q⟩ : Path) ++ S) → E.OutsideCurFrame ((⟨p, Q⟩ : Path) ++ S')) := by
  obtain ⟨hl, hwr, hE⟩ := hw
  obtain ⟨hl', hrK⟩ := hr
  obtain rfl := Option.some.inj (hl'.symm.trans hl)
  obtain ⟨b, hg, hg', hl''⟩ := EnvWrite.binding_at hl hwr hE
  obtain ⟨hlx, hrx⟩ := hx
  change E'.lookup p = _ at hlx
  obtain rfl := Option.some.inj (hlx.symm.trans hl'')
  obtain ⟨S', hrS', hnv, hIFH, hIFNH⟩ := Value.wrapField_back hk hrK hwr hrx
  refine ⟨S', .base hl hrS', ?_, ?_, ?_, ?_⟩
  · rintro ⟨x, u, hu, hvu⟩
    change E.bindings[p]? = _ at hu
    rw [hg] at hu
    cases hu
    exact hnv hvu
  · intro a hi
    obtain ⟨v, hv, hvi⟩ := Env.insideFoldedHiding_iff_along_lookup.mp hi
    change E.lookup p = _ at hv
    obtain rfl := Option.some.inj (hv.symm.trans hl')
    exact Env.insideFoldedHiding_iff_along_lookup.mpr ⟨_, hl'', hIFH a hvi⟩
  · intro a hi
    obtain ⟨x, v, hv, hvi⟩ := Env.insideFoldedNotHiding_iff_along.mp hi
    change E'.bindings[p]? = _ at hv
    rw [hg'] at hv
    cases hv
    exact Env.insideFoldedNotHiding_iff_along.mpr ⟨x, _, hg, hIFNH a hvi⟩
  · intro ho
    unfold Env.OutsideCurFrame at ho ⊢
    rw [hE, Env.curFrame_bindings_length_update] at ho
    exact ho

/-- **The clauses below a wrapped folded value**, from the source's: a borrow of the wrapped value
    is a source borrow with the same value (`EnvWrite.wrapField_back`). -/
theorem Env.CallerKillStepsBelow.of_wrap {Γ : BC.LftCtx} {F : Finset Lifetime}
    {X : List Lifetime} {E E' : Env} {p : Nat} {Q : PathElems} (hk : k < vs.length)
    (hpre : Env.KillStepsOutside D Δ Γ F X E)
    (hr : EnvRead E ⟨p, Q⟩ (.adt T n false h τs vs ηs ζ φ))
    (hw : EnvWrite E ⟨p, Q⟩ (.adt T n false h τs (vs.set k (.bot (some vs[k]) τ_b)) ηs ζ φ) E') :
    Env.CallerKillStepsBelow D Δ Γ F X E' ⟨p, Q⟩ := by
  intro S ℓ α₀ α τ_p_0 τ_p w hx _ hout hF hfr hfold
  obtain ⟨S', hx', hnv', hIFH, hIFNH, hout'⟩ := EnvWrite.wrapField_back hk hr hw hx
  obtain ⟨hlive, hkill⟩ := hpre _ ℓ α₀ α τ_p_0 τ_p w hx' hnv' (hout' hout) hF hfr
    (hfold.imp_right fun hn hi => hn (hIFH α₀ hi))
  exact ⟨fun hc => hlive (hc.imp_right (hIFNH α₀)), hkill⟩

/-- **The outer-view clauses below a wrapped folded value**, from the source's. -/
theorem Env.CallerKillStepsVBelow.of_wrap {P : Lifetime → Lifetime → Prop} {Θ : BC.LftCtx}
    {E E' : Env} {p : Nat} {Q : PathElems} (hk : k < vs.length)
    (hpre : Env.CallerKillStepsV D Δ P Θ E)
    (hr : EnvRead E ⟨p, Q⟩ (.adt T n false h τs vs ηs ζ φ))
    (hw : EnvWrite E ⟨p, Q⟩ (.adt T n false h τs (vs.set k (.bot (some vs[k]) τ_b)) ηs ζ φ) E') :
    Env.CallerKillStepsVBelow D Δ P Θ E' ⟨p, Q⟩ := by
  intro S ℓ α₀ a τ_p_0 τ_p w hx _ hout hP
  obtain ⟨S', hx', hnv', -, -, hout'⟩ := EnvWrite.wrapField_back hk hr hw hx
  exact hpre _ ℓ α₀ a τ_p_0 τ_p w hx' hnv' (hout' hout) hP

/-- **The kill-steps carry across an outer ⊥-wrap** (any frame). -/
theorem Env.KillStepsCarry.outerWrap {L Φ : Nat → Finset Lifetime} {Ξ : BC.LftCtx} {Ω Ω' : Env}
    {π : Path} (hk : k < vs.length)
    (hr : EnvRead Ω π (.adt T n false h τs vs ηs ζ φ))
    (hw : EnvWrite Ω π (.adt T n false h τs (vs.set k (.bot (some vs[k]) τ_b)) ηs ζ φ) Ω')
    (hK : Env.hctx Ξ Ω = Env.hctx Ξ Ω') :
    Env.KillStepsCarry D Δ L Φ Ξ Ω Ξ Ω' :=
  Env.KillStepsCarry.one_write hr hw
    (fun _ => by rw [Value.toBC_fold_content h vs]; exact BC.Subtype.refl' _) hK
    fun k' _ _ hk' π' hp hq => by
      obtain ⟨hr', hw'⟩ := EnvWrite.iterate_outFrames_at hr hw k' hp hq
      obtain ⟨p, Q⟩ := π'
      exact Env.CallerKillStepsBelow.of_wrap hk hk'.toRun hr' hw'

/-- **The outer-view kill-steps carry across an outer ⊥-wrap** (any frame). -/
theorem Env.KillStepsCarryV.outerWrap {L Φ : Nat → Finset Lifetime} {Ξ : BC.LftCtx} {Ω Ω' : Env}
    {π : Path} (hk : k < vs.length)
    (hr : EnvRead Ω π (.adt T n false h τs vs ηs ζ φ))
    (hw : EnvWrite Ω π (.adt T n false h τs (vs.set k (.bot (some vs[k]) τ_b)) ηs ζ φ) Ω')
    (hW : Env.hctx Ξ.thaw Ω' = Env.hctx Ξ.thaw Ω) :
    Env.KillStepsCarryV D Δ L Φ Ξ Ω Ξ Ω' := fun k' _ _ _ _ hk' => by
  rw [hW]
  refine Env.CallerKillStepsV.iterate_write k' hr hw
    (fun _ => by rw [Value.toBC_fold_content h vs]; exact BC.Subtype.refl' _)
    (fun π' hp hq _ => ?_) hk'
  obtain ⟨hr', hw'⟩ := EnvWrite.iterate_outFrames_at hr hw k' hp hq
  obtain ⟨p, Q⟩ := π'
  exact Env.CallerKillStepsVBelow.of_wrap hk hk' hr' hw'

/-- **The covers of the tracked nodes across an outer ⊥-wrap**, in one environment. No tracked
    node lies below the new `⊥` along a path free of forgettability sources; a tracked node of
    another field of `K` keeps its cover, which lies in the field, or at or above `K`, whose BC
    view is kept. -/
theorem Env.RevealPayload.outerWrap {G : BC.LftCtx} {F : Finset Lifetime} {E : Env} {i : Nat}
    {root root' : Value} {Q : PathElems} (hk : k < vs.length)
    (hp : Env.RevealPayload D Δ G F E) (hl : E.lookup i = some root)
    (hrK : Read root Q (.adt T n false h τs vs ηs ζ φ))
    (hw : Write root Q (.adt T n false h τs (vs.set k (.bot (some vs[k]) τ_b)) ηs ζ φ) root') :
    Env.RevealPayload D Δ G F (E.update i root') := by
  have hQ' := hw.readback
  have hct : (Value.adt T n false h τs vs ηs ζ φ).IsContentContainer := by
    simp [Value.IsContentContainer]
  have hsub : ∀ Α, BC.SubtypeM D Δ.toBC G Α .regular
      (Value.adt T n false h τs (vs.set k (.bot (some vs[k]) τ_b)) ηs ζ φ).toBC
      (Value.adt T n false h τs vs ηs ζ φ).toBC := fun _ => by
    rw [Value.toBC_fold_content h vs]
    exact BC.Subtype.refl' _
  have hpre := Write.forgettable_pre hrK hsub
  have hchild : ∀ {j : Nat}, j ≠ k → (vs.set k (.bot (some vs[k]) τ_b))[j]? = vs[j]? :=
    fun hjk => List.getElem?_set_ne (Ne.symm hjk)
  have hffback : ∀ {j : Nat} {T' : PathElems}, j ≠ k →
      root'.ForgetFreeAlong (Q ++ .field j :: T') → root.ForgetFreeAlong (Q ++ .field j :: T') := by
    intro j T' hjk hff
    refine Value.ForgetFreeAlong.append (Write.forgetFreeAlong_back_above hw (fun e S h' => by
      have := congrArg List.length h'
      simp at this) hff.of_append) fun u hu => ?_
    obtain rfl := Read.det hu hrK
    have hK' := Value.forgetFreeAlong_append_read hff hQ'
    refine ⟨by simp [Value.forgetSourceAt], fun c hc => hK'.2 c ?_⟩
    simpa [Value.childAt, hchild hjk] using hc
  /- a tracked node below the wrapped value lies in a field other than `k` -/
  have hnode : ∀ {T₀ : PathElems} {u : Value}, Read root' (Q ++ T₀) u →
      root'.ForgetFreeAlong (Q ++ T₀) → (∃ a ∈ u.hardInitLfts, a ∈ F) →
      ∃ j T' v, T₀ = .field j :: T' ∧ j ≠ k ∧ vs[j]? = some v ∧ Read v T' u := by
    rintro T₀ u hu hff ⟨a, ha, -⟩
    obtain ⟨m, hm, hmT⟩ := Read.split hu
    obtain rfl := Read.det hm hQ'
    cases T₀ with
    | nil =>
        obtain rfl := Read.det hmT (.base rfl rfl)
        simp [Value.hardInitLfts] at ha
    | cons e T' =>
        obtain ⟨c, hc, hcT⟩ := Read.cons_iff.mp hmT
        cases e with
        | field j =>
            by_cases hjk : j = k
            · subst hjk
              simp only [Value.childAt, List.getElem?_set_self hk, Option.some.injEq] at hc
              subst hc
              cases T' with
              | nil =>
                  obtain rfl := Read.det hcT (.base rfl rfl)
                  simp [Value.hardInitLfts] at ha
              | cons r T'' =>
                  obtain ⟨d, hd, -⟩ := Read.cons_iff.mp hcT
                  cases r <;> simp only [Value.childAt, reduceCtorEq] at hd
                  have hbot := Value.forgetFreeAlong_append_read (A := Q ++ [.field j])
                    (by simpa using hff)
                    (hQ'.append (Read.cons_iff.mpr ⟨_, by
                      simp only [Value.childAt]; exact List.getElem?_set_self hk, .base rfl rfl⟩))
                  simp [Value.ForgetFreeAlong, Value.forgetSourceAt] at hbot
            · simp only [Value.childAt, hchild hjk] at hc
              exact ⟨j, T', c, rfl, hjk, hc, hcT⟩
        | _ => simp [Value.childAt] at hc
  refine hp.write hl hrK hw hsub ?_
  intro x Q₀ e R y' c' u' _ hmem₀ hvis hy' hct' hyc hu hfree hmb hob hPZ
  left
  obtain ⟨T₀, hZ⟩ := hPZ
  have hZu : Read root' (Q ++ T₀) u' := by
    rw [hZ]
    exact hy'.append (Read.cons_iff.mpr ⟨c', hyc, hu⟩)
  obtain ⟨j, T', v, rfl, hjk, hvj, hvu⟩ := hnode hZu (by rw [hZ]; exact hfree) hob
  have hffQ := hffback hjk (by rw [hZ]; exact hfree)
  have hKc : (Value.adt T n false h τs vs ηs ζ φ).childAt (.field j) = some v := by
    simp [Value.childAt, hvj]
  have hK'c : (Value.adt T n false h τs (vs.set k (.bot (some vs[k]) τ_b)) ηs ζ φ).childAt
      (.field j) = some v := by
    simp [Value.childAt, hchild hjk, hvj]
  /- the container is `K'` itself -/
  have hatK : Q₀ = Q → ∃ R₁ R₂ w, R = R₁ ++ R₂ ∧ Read c' R₁ w ∧
      ∃ Α inside, BC.Forgettable D Δ.toBC G Α inside w.toBC := by
    intro hQ₀
    subst hQ₀
    obtain rfl := Read.det hy' hQ'
    simp only [List.append_cancel_left_eq, List.cons.injEq] at hZ
    obtain ⟨rfl, rfl⟩ := hZ
    rw [hK'c] at hyc
    cases hyc
    exact hp x root _ (.field j) T' _ _ u' hmem₀
      ((Write.visibleAlong_iff hw Q₀ fun e S h' => by
        have := congrArg List.length h'
        simp at this).mp hvis) hrK hct hKc hvu hffQ hmb hob
  rcases List.append_eq_append_iff.mp hZ with ⟨a', hQ₀, hS⟩ | ⟨c₀, hQ, hS⟩
  · cases a' with
    | nil => exact hatK (by simpa using hQ₀)
    | cons e₁ a'' =>
        exfalso
        subst hQ₀
        have h' := ((Read.visibleAlong_append hQ' _).mp hvis).2
        simp [Value.VisibleAlong] at h'
  · cases c₀ with
    | nil => exact hatK (by simpa using hQ.symm)
    | cons e₁ W =>
        simp only [List.cons_append, List.cons.injEq] at hS
        obtain ⟨rfl, rfl⟩ := hS
        subst hQ
        obtain ⟨y, y₁', hy, hwy, hwQ₀⟩ := Write.split hw
        obtain rfl := Read.det hy' hwQ₀.readback
        obtain ⟨c, c₁, hc, hwc, hwe⟩ := Write.split (π₀ := [e]) hwy
        obtain ⟨c₂, hc₂, hc₂r⟩ := Read.cons_iff.mp hwe.readback
        obtain rfl := Read.det hc₂r (.base rfl rfl)
        obtain rfl := Option.some.inj (hc₂.symm.trans hyc)
        obtain ⟨c₃, hyc₀, hc₃⟩ := Read.cons_iff.mp hc
        obtain rfl := Read.det hc₃ (.base rfl rfl)
        have hcty : y.IsContentContainer := (hwy.isContentContainer_cons).mp hct'
        obtain ⟨y₂, hy₂, hrest⟩ := (show Read root (Q₀ ++ e :: W) _ from hrK).split
        obtain rfl := Read.det hy hy₂
        obtain ⟨c₄, hc₄, hcK⟩ := Read.cons_iff.mp hrest
        obtain rfl := Option.some.inj (hc₄.symm.trans hyc₀)
        have hu₀ : Read c₄ (W ++ .field j :: T') u' :=
          hcK.append (Read.cons_iff.mpr ⟨v, hKc, hvu⟩)
        have hvis₀ : root.VisibleAlong Q₀ :=
          (Write.visibleAlong_iff hw Q₀ fun e' S h' => by
            have := congrArg List.length h'
            simp at this).mp hvis
        obtain ⟨R₁, R₂, w, hR, hw₁, Α, inside, hf⟩ := hp x root Q₀ e (W ++ .field j :: T') y c₄
          u' hmem₀ hvis₀ hy hcty hyc₀ hu₀ (by simpa using hffQ) hmb hob
        by_cases hstrict : ∃ e' S', R₁ = W ++ e' :: S'
        · obtain ⟨e', S', rfl⟩ := hstrict
          simp only [List.append_assoc, List.cons_append, List.append_cancel_left_eq,
            List.cons.injEq] at hR
          obtain ⟨rfl, rfl⟩ := hR
          obtain ⟨m, hm, hmS⟩ := Read.split hw₁
          obtain rfl := Read.det hm hcK
          obtain ⟨v₁, hv₁, hv₁S⟩ := Read.cons_iff.mp hmS
          obtain rfl := Option.some.inj (hv₁.symm.trans hKc)
          exact ⟨W ++ .field j :: S', R₂, w, by simp,
            hwc.readback.append (Read.cons_iff.mpr ⟨v₁, hK'c, hv₁S⟩), Α, inside, hf⟩
        · obtain ⟨w', hw', hf'⟩ := Write.cover_fwd hw hpre hy' hyc
            (fun e' S h' => hstrict ⟨e', S, by
              simp only [List.append_assoc, List.cons_append] at h'
              exact (List.cons.inj (List.append_cancel_left h')).2⟩)
            (hy.append (Read.cons_iff.mpr ⟨c₄, hyc₀, hw₁⟩)) hf
          exact ⟨R₁, R₂, w', hR, hw', Α, inside, hf'⟩

/-- **`Env.RevealCarry` across an outer ⊥-wrap** (any frame). -/
theorem Env.RevealCarry.outerWrap {L : Nat → Finset Lifetime} {Ξ : BC.LftCtx} {Ω Ω' : Env}
    {π : Path} (hk : k < vs.length)
    (hr : EnvRead Ω π (.adt T n false h τs vs ηs ζ φ))
    (hw : EnvWrite Ω π (.adt T n false h τs (vs.set k (.bot (some vs[k]) τ_b)) ηs ζ φ) Ω')
    (hW : Env.hctx Ξ.thaw Ω' = Env.hctx Ξ.thaw Ω) :
    Env.RevealCarry D Δ L Ξ Ω Ξ Ω' :=
  Env.RevealCarry.of_write hr hw (by rw [hW]; exact BC.Ctx.Le.refl _)
    fun _ _ _ _ _ _ hr' hw' hp => Env.RevealPayload.envWrite hr' hw'
      fun _ _ hl hrd hwr => hp.outerWrap hk hl hrd hwr

/-- **`Env.KillCarry` across an outer ⊥-wrap** (any frame): the kill-steps, the outer-view
    kill-steps and the covers of the tracked nodes are the source's (`Env.KillStepsCarry.outerWrap`,
    `Env.KillStepsCarryV.outerWrap`, `Env.RevealCarry.outerWrap`); the frozen hidden lifetimes are
    kept (`Env.FrzCarry.walk`). No hypothesis on the tracked lifetimes is needed. -/
theorem Env.KillCarry.outerWrap {L Φ : Nat → Finset Lifetime} {Ξ : BC.LftCtx} {Ω Ω' : Env}
    {π : Path} (hk : k < vs.length)
    (hr : EnvRead Ω π (.adt T n false h τs vs ηs ζ φ))
    (hw : EnvWrite Ω π (.adt T n false h τs (vs.set k (.bot (some vs[k]) τ_b)) ηs ζ φ) Ω')
    (hh : Ω'.hidden = Ω.hidden) (ha : Ω'.anchors = Ω.anchors) :
    Env.KillCarry D Δ L Φ Ξ Ω Ξ Ω' := by
  have hctx : ∀ Θ : BC.LftCtx, Env.hctx Θ Ω' = Env.hctx Θ Ω := fun Θ =>
    Env.hctx_congr (fun a => by rw [hh]) (fun p => by rw [ha])
  exact ⟨Env.KillStepsCarry.outerWrap hk hr hw (hctx Ξ).symm,
    Env.RevealCarry.outerWrap hk hr hw (hctx Ξ.thaw),
    Env.FrzCarry.walk hr (by simp [Value.IsContentContainer]) hw (fun p hp => by rw [ha]; exact hp),
    .ofReal (Env.KillStepsCarryV.outerWrap hk hr hw (hctx Ξ.thaw))⟩

/-! ### The carried kill-steps across an outer ⊥-wrap at depth

A wrap at depth writes `⊥(some c, τ_b)` over the node `c` at the box/tuple/borrow path `P` of the
`k`-th field of a folded value `K`. Seen from the binding, it inserts the `⊥` above `c`
(`EnvWrite.insertBot_back`): a mutable borrow below the new `⊥` is a source borrow one `⊥`
shallower; a mutable borrow strictly above it on the path (crossed by the wrap) keeps its
position and has its content wrapped, which the crossing fact (`WrapCross`, R5.3) retypes. -/

private theorem Path.ne_append_cons_self (π : Path) (e : PathElem) (S : PathElems) :
    π ≠ π ++ (e :: S) := by
  intro h
  have h' : π.projs = π.projs ++ e :: S := congrArg Path.projs h
  have := congrArg List.length h'
  simp at this

/-- Inside a folded value, no position is visible. -/
theorem Env.not_visiblePath_field {E : Env} {p : Nat} {Q : PathElems}
    (hr : EnvRead E ⟨p, Q⟩ (.adt T n false h τs vs ηs ζ φ)) (j : Nat) (R : PathElems) :
    ¬ E.VisiblePath ⟨p, Q ++ .field j :: R⟩ := by
  rintro ⟨x, v, hv, hvis⟩
  obtain ⟨hl, hrd⟩ := hr
  change E.bindings[p]? = _ at hv
  have hl' : E.lookup p = some v := by simp [Env.lookup, hv]
  obtain rfl := Option.some.inj (hl'.symm.trans hl)
  have h' := ((Read.visibleAlong_append hrd _).mp hvis).2
  simp [Value.VisibleAlong] at h'

/-- A box/tuple/borrow path read in two pieces. -/
theorem Value.BoxBorrowAlong.of_append {v u : Value} :
    ∀ {A B : PathElems}, v.BoxBorrowAlong (A ++ B) → Read v A u → u.BoxBorrowAlong B
  | [], _, hP, hr => by
      obtain rfl := Read.det hr (.base rfl rfl)
      simpa using hP
  | e :: A, B, hP, hr => by
      obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hr
      cases v with
      | box v₀ =>
          cases e with
          | deref =>
              simp only [Value.childAt, Option.some.injEq] at hc
              subst hc
              exact Value.BoxBorrowAlong.of_append
                (by simpa only [Value.BoxBorrowAlong, List.cons_append] using hP) hcr
          | _ => simp [Value.childAt] at hc
      | mutBorrow ℓ α₀ α τ₀ τ₁ v₀ =>
          cases e with
          | deref =>
              simp only [Value.childAt, Option.some.injEq] at hc
              subst hc
              exact Value.BoxBorrowAlong.of_append
                (by simpa only [Value.BoxBorrowAlong, List.cons_append] using hP) hcr
          | _ => simp [Value.childAt] at hc
      | tuple us =>
          cases e with
          | field i =>
              simp only [Value.BoxBorrowAlong, List.cons_append] at hP
              obtain ⟨v₀, hv₀, hP'⟩ := hP
              simp only [Value.childAt] at hc
              rw [hv₀] at hc
              cases hc
              exact Value.BoxBorrowAlong.of_append hP' hcr
          | _ => simp [Value.childAt] at hc
      | _ => simp [Value.BoxBorrowAlong] at hP

/-- Below a ⊥ inserted at `π`, the folded ancestors hiding a lifetime are the source's. -/
theorem EnvWrite.insideFoldedHiding_insertBot {E E' : Env} {π : Path} {c : Value}
    (hr : EnvRead E π c) (hw : EnvWrite E π (.bot (some c) τ_b) E') {T' : PathElems}
    {a : Lifetime} (hi : E.InsideFoldedHiding (π ++ T') a) :
    E'.InsideFoldedHiding (π ++ (PathElem.bot :: T')) a := by
  rcases hi.append_cases hr with hi | ⟨a', e, S, r, rfl, hra, hf⟩
  · exact ((hw.insideFoldedHiding_iff π (Path.ne_append_cons_self π)).mpr hi).append _
  · have h₀ := Env.InsideFoldedHiding.of_read hw.read_written (a := PathElem.bot :: a') (e := e)
      (S := S) (Read.cons_iff.mpr ⟨c, rfl, hra⟩) hf
    simpa using h₀

/-- Below a ⊥ inserted at `π`, no position is inside a folded value not hiding a lifetime: the
    `⊥` has no child visible up to folded values. -/
theorem EnvWrite.not_insideFoldedNotHiding_insertBot {E E' : Env} {π : Path} {c : Value}
    (hw : EnvWrite E π (.bot (some c) τ_b) E') (T' : PathElems) (a : Lifetime) :
    ¬ E'.InsideFoldedNotHiding (π ++ (PathElem.bot :: T')) a := by
  intro hi
  obtain ⟨x, v, hv, hvis⟩ := hi.visiblePathUpToFolded
  obtain ⟨hl, hrd⟩ := hw.read_written
  change E'.bindings[π.pos]? = _ at hv
  have hl' : E'.lookup π.pos = some v := by simp [Env.lookup, hv]
  obtain rfl := Option.some.inj (hl'.symm.trans hl)
  change v.VisibleAlongUpToFolded (π.projs ++ PathElem.bot :: T') at hvis
  have h' := ((Read.visibleAlongUpToFolded_append hrd _).mp hvis).2
  simp [Value.VisibleAlongUpToFolded] at h'

/-- **A mutable borrow across a ⊥-insertion** (environment level): `E'` is `E` with
    `⊥(some c, τ_b)` written over the node `c` at `π`. A mutable borrow of `E'` is either below the
    new `⊥`, and then one of `E` with the same value one `⊥` shallower (its folded ancestors
    hiding a lifetime kept, inside no folded value not hiding a lifetime), or at a position not
    strictly below `π`, where `E` has a mutable borrow with the same lifetimes and promise whose
    content is the same or, for a borrow crossed by `π`, has the `⊥` written below it. -/
theorem EnvWrite.insertBot_back {E E' : Env} {π : Path} {c : Value}
    (hr : EnvRead E π c) (hw : EnvWrite E π (.bot (some c) τ_b) E')
    {q : Path} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty}
    {w' : Value} (hx : EnvRead E' q (.mutBorrow ℓ α₀ α τ_p_0 τ_p w')) :
    (∃ T', q = π ++ (PathElem.bot :: T') ∧
      EnvRead E (π ++ T') (.mutBorrow ℓ α₀ α τ_p_0 τ_p w') ∧
      (∀ a, E.InsideFoldedHiding (π ++ T') a → E'.InsideFoldedHiding q a) ∧
      (∀ a, ¬ E'.InsideFoldedNotHiding q a)) ∨
    ((∀ (e : PathElem) (S : PathElems), q ≠ π ++ (e :: S)) ∧ ∃ w, EnvRead E q (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) ∧
      (w' = w ∨ ∃ P₂, π = q ++ (PathElem.deref :: P₂) ∧ Write w P₂ (.bot (some c) τ_b) w')) := by
  rcases EnvWrite.read_cases hw hx with ⟨hd, hrE⟩ | ⟨S, rfl, hS⟩ | ⟨S, hπ, hne, old, hold, hwo⟩
  · refine .inr ⟨fun e S hq => hd.1 ?_, w', hrE, .inl rfl⟩
    subst hq
    exact ⟨rfl, List.prefix_append _ _⟩
  · cases S with
    | nil => cases Read.det hS (.base rfl rfl)
    | cons e S =>
        obtain ⟨c', hc', hc'S⟩ := Read.cons_iff.mp hS
        cases e with
        | bot =>
            simp only [Value.childAt, Option.some.injEq] at hc'
            subst hc'
            refine .inl ⟨S, rfl, ?_, fun a hi => EnvWrite.insideFoldedHiding_insertBot hr hw hi,
              fun a => EnvWrite.not_insideFoldedNotHiding_insertBot hw S a⟩
            obtain ⟨p, P⟩ := π
            exact EnvRead.append hr hc'S
        | _ => simp [Value.childAt] at hc'
  · subst hπ
    refine .inr ⟨fun e S' hq => ?_, ?_⟩
    · have := congrArg (fun π : Path => π.projs.length) hq
      change q.projs.length = (q.projs ++ S ++ e :: S').length at this
      simp only [List.length_append, List.length_cons] at this
      omega
    · cases S with
      | nil => exact absurd rfl hne
      | cons e S =>
          cases hwo with
          | derefMutBorrow hv hp hout hw' =>
              cases hv
              cases hout
              simp only [List.cons.injEq] at hp
              obtain ⟨rfl, rfl⟩ := hp
              exact ⟨_, hold, .inr ⟨S, rfl, hw'⟩⟩
          | base hp _ => cases hp
          | _ => simp_all

/-- The wrap at depth, seen from the binding: a `⊥` inserted over `c` at `Q ++ .field k :: P`. -/
theorem EnvWrite.wrapAt_insert {E E' : Env} {p : Nat} {Q P : PathElems} {c f' : Value}
    (hk : k < vs.length) (hr : EnvRead E ⟨p, Q⟩ (.adt T n false h τs vs ηs ζ φ))
    (hw : EnvWrite E ⟨p, Q⟩ (.adt T n false h τs (vs.set k f') ηs ζ φ) E')
    (hrc : Read vs[k] P c) (hwP : Write vs[k] P (.bot (some c) τ_b) f') :
    EnvRead E ⟨p, Q ++ .field k :: P⟩ c ∧
      EnvWrite E ⟨p, Q ++ .field k :: P⟩ (.bot (some c) τ_b) E' := by
  have hkc : Read (.adt T n false h τs vs ηs ζ φ) (.field k :: P) c :=
    Read.cons_iff.mpr ⟨vs[k], by simp [Value.childAt, hk], hrc⟩
  refine ⟨EnvRead.append hr hkc, ?_⟩
  obtain ⟨hl, hwr, hE⟩ := hw
  obtain ⟨hl', hrK⟩ := hr
  obtain rfl := Option.some.inj (hl'.symm.trans hl)
  exact .base hl (Write.append hrK (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl rfl hwP) hwr)
    hE

/-- **The positions of a mutable borrow across an outer ⊥-wrap at depth**: a mutable borrow
    below the wrapped folded value `K` is one of the source, at a position BC does not see, as far
    out of the current frame, whose folded ancestors hiding a lifetime remain, inside a folded
    value not hiding a lifetime only if the source is; its content is the source's, or, if the
    wrap crosses it, the source's with the `⊥` written below. -/
theorem EnvWrite.wrapAt_back {E E' : Env} {p : Nat} {Q P : PathElems} {c f' : Value}
    (hk : k < vs.length) (hr : EnvRead E ⟨p, Q⟩ (.adt T n false h τs vs ηs ζ φ))
    (hw : EnvWrite E ⟨p, Q⟩ (.adt T n false h τs (vs.set k f') ηs ζ φ) E')
    (hrc : Read vs[k] P c) (hwP : Write vs[k] P (.bot (some c) τ_b) f')
    {S : PathElems} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty}
    {w : Value} (hx : EnvRead E' ((⟨p, Q⟩ : Path) ++ S) (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    (hnv : ¬ E'.VisiblePath ((⟨p, Q⟩ : Path) ++ S)) :
    ∃ (S' : PathElems) (w₀ : Value),
      EnvRead E ((⟨p, Q⟩ : Path) ++ S') (.mutBorrow ℓ α₀ α τ_p_0 τ_p w₀) ∧
      ¬ E.VisiblePath ((⟨p, Q⟩ : Path) ++ S') ∧
      (E'.OutsideCurFrame ((⟨p, Q⟩ : Path) ++ S) → E.OutsideCurFrame ((⟨p, Q⟩ : Path) ++ S')) ∧
      (∀ a, E.InsideFoldedHiding ((⟨p, Q⟩ : Path) ++ S') a →
        E'.InsideFoldedHiding ((⟨p, Q⟩ : Path) ++ S) a) ∧
      (∀ a, E'.InsideFoldedNotHiding ((⟨p, Q⟩ : Path) ++ S) a →
        E.InsideFoldedNotHiding ((⟨p, Q⟩ : Path) ++ S') a) ∧
      (w = w₀ ∨ ∃ P₁ P₂, P = P₁ ++ .deref :: P₂ ∧
        Read vs[k] P₁ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w₀) ∧ Write w₀ P₂ (.bot (some c) τ_b) w) := by
  obtain ⟨hrW, hwW⟩ := EnvWrite.wrapAt_insert hk hr hw hrc hwP
  have hlen : E'.curFrame.bindings.length = E.curFrame.bindings.length := by
    obtain ⟨-, -, hE⟩ := hw
    rw [hE, Env.curFrame_bindings_length_update]
  have hout : ∀ R R' : PathElems, E'.OutsideCurFrame ⟨p, R⟩ → E.OutsideCurFrame ⟨p, R'⟩ := by
    intro R R' ho
    unfold Env.OutsideCurFrame at ho ⊢
    rw [hlen] at ho
    exact ho
  rcases EnvWrite.insertBot_back hrW hwW hx with ⟨T', hq, hx₀, hIFH, hIFNH⟩ |
    ⟨hne, w₀, hx₀, hw₀⟩
  · have hS : S = .field k :: (P ++ .bot :: T') := by
      have := congrArg Path.projs hq
      change Q ++ S = (Q ++ .field k :: P) ++ .bot :: T' at this
      simpa using this
    subst hS
    have hx₀' : EnvRead E ((⟨p, Q⟩ : Path) ++ PathElem.field k :: (P ++ T'))
        (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) := by
      change EnvRead E ⟨p, (Q ++ .field k :: P) ++ T'⟩ _ at hx₀
      change EnvRead E ⟨p, Q ++ .field k :: (P ++ T')⟩ _
      simpa using hx₀
    refine ⟨.field k :: (P ++ T'), w, hx₀', ?_, hout _ _, fun a hi => hIFH a ?_,
      fun a hi => absurd hi (hIFNH a), .inl rfl⟩
    · exact Env.not_visiblePath_field hr k (P ++ T')
    · change E.InsideFoldedHiding ⟨p, Q ++ .field k :: (P ++ T')⟩ a at hi
      change E.InsideFoldedHiding ⟨p, (Q ++ .field k :: P) ++ T'⟩ a
      simpa using hi
  · refine ⟨S, w₀, hx₀, fun hv => hnv ((EnvWrite.visiblePath_iff hwW _ hne).mpr hv), hout _ _,
      fun a hi => (EnvWrite.insideFoldedHiding_iff hwW _ hne).mpr hi,
      fun a hi => (EnvWrite.insideFoldedNotHiding_iff hwW _ hne).mp hi, ?_⟩
    rcases hw₀ with rfl | ⟨P₂, hπ, hwr⟩
    · exact .inl rfl
    · have hS : PathElem.field k :: P = S ++ .deref :: P₂ := by
        have := congrArg Path.projs hπ
        change Q ++ .field k :: P = (Q ++ S) ++ .deref :: P₂ at this
        simpa using this
      cases S with
      | nil => simp at hS
      | cons e₁ P₁ =>
          simp only [List.cons_append, List.cons.injEq] at hS
          obtain ⟨rfl, rfl⟩ := hS
          obtain ⟨K', hK', hKr⟩ := EnvRead.split (π₀ := Q) (π₁ := .field k :: P₁) hx₀
          obtain rfl := EnvRead.det hK' hr
          obtain ⟨u, hu, huP⟩ := Read.cons_iff.mp hKr
          simp only [Value.childAt, List.getElem?_eq_getElem hk, Option.some.injEq] at hu
          subst hu
          exact .inr ⟨P₁, P₂, rfl, huP, hwr⟩

/-- **The clauses below a folded value wrapped at depth**, from the source's
    (`EnvWrite.wrapAt_back`): a borrow crossed by the wrap is retyped by `hcross` (the crossing
    fact, R5.3). -/
theorem Env.CallerKillStepsBelow.of_wrapAt {Γ : BC.LftCtx} {F : Finset Lifetime}
    {X : List Lifetime} {E E' : Env} {p : Nat} {Q P : PathElems} {c f' : Value}
    (hk : k < vs.length) (hpre : Env.KillStepsOutside D Δ Γ F X E)
    (hr : EnvRead E ⟨p, Q⟩ (.adt T n false h τs vs ηs ζ φ))
    (hw : EnvWrite E ⟨p, Q⟩ (.adt T n false h τs (vs.set k f') ηs ζ φ) E')
    (hrc : Read vs[k] P c) (hwP : Write vs[k] P (.bot (some c) τ_b) f')
    (hcross : ∀ (P₁ P₂ : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
      (τ_p_0 τ_p : BC.Ty) (w w' : Value), P = P₁ ++ .deref :: P₂ →
      Read vs[k] P₁ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) → Write w P₂ (.bot (some c) τ_b) w' →
      α₀ ∈ F → ∀ G : BC.LftCtx, HasType D Δ G ∅ w τ_p → HasType D Δ G ∅ w' τ_p) :
    Env.CallerKillStepsBelow D Δ Γ F X E' ⟨p, Q⟩ := by
  intro S ℓ α₀ α τ_p_0 τ_p w hx hnv hout hF hfr hfold
  obtain ⟨S', w₀, hx₀, hnv₀, hout₀, hIFH, hIFNH, hcase⟩ :=
    EnvWrite.wrapAt_back hk hr hw hrc hwP hx hnv
  obtain ⟨hlive, hkill⟩ := hpre _ ℓ α₀ α τ_p_0 τ_p w₀ hx₀ hnv₀ (hout₀ hout) hF hfr
    (hfold.imp_right fun hn hi => hn (hIFH α₀ hi))
  have htr : ∀ G : BC.LftCtx, HasType D Δ G ∅ w₀ τ_p → HasType D Δ G ∅ w τ_p := by
    rcases hcase with rfl | ⟨P₁, P₂, hP, hr₁, hw₁⟩
    · exact fun _ h => h
    · exact hcross P₁ P₂ ℓ α₀ α τ_p_0 τ_p w₀ w hP hr₁ hw₁ hF
  exact ⟨fun hc => htr _ (hlive (hc.imp_right (hIFNH α₀))), fun ha => htr _ (hkill ha)⟩

/-- **The outer-view clauses below a folded value wrapped at depth**, from the source's. -/
theorem Env.CallerKillStepsVBelow.of_wrapAt {Pr : Lifetime → Lifetime → Prop} {Θ : BC.LftCtx}
    {E E' : Env} {p : Nat} {Q P : PathElems} {c f' : Value}
    (hk : k < vs.length) (hpre : Env.CallerKillStepsV D Δ Pr Θ E)
    (hr : EnvRead E ⟨p, Q⟩ (.adt T n false h τs vs ηs ζ φ))
    (hw : EnvWrite E ⟨p, Q⟩ (.adt T n false h τs (vs.set k f') ηs ζ φ) E')
    (hrc : Read vs[k] P c) (hwP : Write vs[k] P (.bot (some c) τ_b) f')
    (hcross : ∀ (P₁ P₂ : PathElems) (ℓ : LoanId) (α₀ a : Lifetime)
      (τ_p_0 τ_p : BC.Ty) (w w' : Value), P = P₁ ++ .deref :: P₂ →
      Read vs[k] P₁ (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) → Write w P₂ (.bot (some c) τ_b) w' →
      Pr α₀ a → ∀ G : BC.LftCtx, HasType D Δ G ∅ w τ_p → HasType D Δ G ∅ w' τ_p) :
    Env.CallerKillStepsVBelow D Δ Pr Θ E' ⟨p, Q⟩ := by
  intro S ℓ α₀ a τ_p_0 τ_p w hx hnv hout hP
  obtain ⟨S', w₀, hx₀, hnv₀, hout₀, -, -, hcase⟩ := EnvWrite.wrapAt_back hk hr hw hrc hwP hx hnv
  have h₀ := hpre _ ℓ α₀ a τ_p_0 τ_p w₀ hx₀ hnv₀ (hout₀ hout) hP
  rcases hcase with rfl | ⟨P₁, P₂, hP', hr₁, hw₁⟩
  · exact h₀
  · exact hcross P₁ P₂ ℓ α₀ a τ_p_0 τ_p w₀ w hP' hr₁ hw₁ hP _ h₀

/-- **The kill-steps carry across an outer ⊥-wrap at depth** (any frame), given the crossing
    transfer of the crossed borrows whose initial lifetime satisfies `Tr`, which covers the
    tracked lifetimes `L`. -/
theorem Env.KillStepsCarry.outerWrapAt {L Φ : Nat → Finset Lifetime} {Ξ : BC.LftCtx}
    {Ω Ω' : Env} {p : Nat} {Q P : PathElems} {c f' : Value} {Tr : Lifetime → Prop}
    (hk : k < vs.length) (hr : EnvRead Ω ⟨p, Q⟩ (.adt T n false h τs vs ηs ζ φ))
    (hw : EnvWrite Ω ⟨p, Q⟩ (.adt T n false h τs (vs.set k f') ηs ζ φ) Ω')
    (hrc : Read vs[k] P c) (hwP : Write vs[k] P (.bot (some c) τ_b) f')
    (hK : Env.hctx Ξ Ω = Env.hctx Ξ Ω')
    (hcross : ∀ (P₁ P₂ : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
      (τ_p_0 τ_p : BC.Ty) (w w' : Value), P = P₁ ++ .deref :: P₂ →
      Read vs[k] P₁ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) → Write w P₂ (.bot (some c) τ_b) w' →
      Tr α₀ → ∀ G : BC.LftCtx, HasType D Δ G ∅ w τ_p → HasType D Δ G ∅ w' τ_p)
    (hL : ∀ k' a, a ∈ L k' → Tr a) :
    Env.KillStepsCarry D Δ L Φ Ξ Ω Ξ Ω' :=
  Env.KillStepsCarry.one_write hr hw
    (fun _ => by rw [Value.toBC_fold_content h vs]; exact BC.Subtype.refl' _) hK
    fun k' F hF hk' π' hp hq => by
      obtain ⟨hr', hw'⟩ := EnvWrite.iterate_outFrames_at hr hw k' hp hq
      obtain ⟨p', Q'⟩ := π'
      change Q' = Q at hq
      subst hq
      exact Env.CallerKillStepsBelow.of_wrapAt hk hk'.toRun hr' hw' hrc hwP
        fun P₁ P₂ ℓ α₀ α τ_p_0 τ_p w w' hP h₁ h₂ hF₀ => hcross P₁ P₂ ℓ α₀ α τ_p_0 τ_p w w' hP h₁ h₂
          (hL k' α₀ (Finset.mem_sdiff.mp (hF hF₀)).1)

/-- **The outer-view kill-steps carry across an outer ⊥-wrap at depth** (any frame). -/
theorem Env.KillStepsCarryV.outerWrapAt {L Φ : Nat → Finset Lifetime} {Ξ : BC.LftCtx}
    {Ω Ω' : Env} {p : Nat} {Q P : PathElems} {c f' : Value} {Tr : Lifetime → Prop}
    (hk : k < vs.length) (hr : EnvRead Ω ⟨p, Q⟩ (.adt T n false h τs vs ηs ζ φ))
    (hw : EnvWrite Ω ⟨p, Q⟩ (.adt T n false h τs (vs.set k f') ηs ζ φ) Ω')
    (hrc : Read vs[k] P c) (hwP : Write vs[k] P (.bot (some c) τ_b) f')
    (hW : Env.hctx Ξ.thaw Ω' = Env.hctx Ξ.thaw Ω)
    (hcross : ∀ (P₁ P₂ : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
      (τ_p_0 τ_p : BC.Ty) (w w' : Value), P = P₁ ++ .deref :: P₂ →
      Read vs[k] P₁ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) → Write w P₂ (.bot (some c) τ_b) w' →
      Tr α₀ → ∀ G : BC.LftCtx, HasType D Δ G ∅ w τ_p → HasType D Δ G ∅ w' τ_p)
    (hL : ∀ k' a, a ∈ L k' → Tr a) :
    Env.KillStepsCarryV D Δ L Φ Ξ Ω Ξ Ω' := fun k' Z _ hZ _ hk' => by
  rw [hW]
  refine Env.CallerKillStepsV.iterate_write k' hr hw
    (fun _ => by rw [Value.toBC_fold_content h vs]; exact BC.Subtype.refl' _)
    (fun π' hp hq _ => ?_) hk'
  obtain ⟨hr', hw'⟩ := EnvWrite.iterate_outFrames_at hr hw k' hp hq
  obtain ⟨p', Q'⟩ := π'
  change Q' = Q at hq
  subst hq
  exact Env.CallerKillStepsVBelow.of_wrapAt hk hk' hr' hw' hrc hwP
    fun P₁ P₂ ℓ α₀ a τ_p_0 τ_p w w' hP h₁ h₂ hPr => hcross P₁ P₂ ℓ α₀ (some a) τ_p_0 τ_p w w' hP h₁
      h₂ (hL k' α₀ (hZ hPr.1))

/-- **Forgettability across a ⊥-wrap at depth**: a forgettable value stays forgettable once the
    node at a box/tuple/borrow path `P` is wrapped under `⊥`, given that every borrow `P` crosses
    keeps its content typed against its promise (`hcross`): inversion along `P`
    (`BC.Forgettable.forgetHead`), Forgettable-Box/Tuple/MutableBorrow back, Forgettable-Bot at
    the `⊥`. -/
theorem Value.forgettable_wrapAt {G : BC.LftCtx} {c : Value} (hD : D.WellFormed) :
    ∀ (P : PathElems) {v v' : Value} {Α : BC.LftSet} {inside : Bool},
      v.BoxBorrowAlong P → v.WeakWellFormed D Δ → Write v P (.bot (some c) τ_b) v' →
      (∀ (P₁ P₂ : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
        (τ_p_0 τ_p : BC.Ty) (w w' : Value), P = P₁ ++ .deref :: P₂ →
        Read v P₁ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) → Write w P₂ (.bot (some c) τ_b) w' →
        ∀ G' : BC.LftCtx, HasType D Δ G' ∅ w τ_p → HasType D Δ G' ∅ w' τ_p) →
      BC.Forgettable D Δ.toBC G Α inside v.toBC → BC.Forgettable D Δ.toBC G Α inside v'.toBC
  | [], v, v', Α, inside, _, _, hw, _, _ => by
      cases hw with
      | base _ hout =>
          subst hout
          simp only [Value.toBC]
          exact .bot rfl
      | _ => simp_all
  | e :: P, v, v', Α, inside, hP, hwf, hw, hcross, hf => by
      cases hw with
      | base hp _ => cases hp
      | derefBox hv hp hout hw' =>
          subst hv hout
          simp only [List.cons.injEq] at hp
          obtain ⟨rfl, rfl⟩ := hp
          have hhead := hf.forgetHead hD hwf.toBCWF
          simp only [Value.toBC, BC.ForgetHead] at hhead ⊢
          refine .box rfl (Value.forgettable_wrapAt hD P hP hwf hw' ?_ hhead)
          intro P₁ P₂ ℓ α₀ α τ_p_0 τ_p w w' hPe h₁
          exact hcross (.deref :: P₁) P₂ ℓ α₀ α τ_p_0 τ_p w w' (by rw [hPe]; rfl)
            (Read.cons_iff.mpr ⟨_, rfl, h₁⟩)
      | derefMutBorrow hv hp hout hw' =>
          subst hv hout
          simp only [List.cons.injEq] at hp
          obtain ⟨rfl, rfl⟩ := hp
          have hwfB := hwf.toBCWF
          simp only [Value.toBC] at hwfB hf ⊢
          obtain ⟨hsub, hfc⟩ := BC.Forgettable.mutBorrow_inv hD hwfB hf
          have hsub' := hcross [] P _ _ _ _ _ _ _ rfl (.base rfl rfl) hw' _ hsub
          refine .mutBorrow rfl hsub' (Value.forgettable_wrapAt hD P hP hwf.2.1 hw' ?_ hfc)
          intro P₁ P₂ ℓ α₀ α τ_p_0 τ_p w w' hPe h₁
          exact hcross (.deref :: P₁) P₂ ℓ α₀ α τ_p_0 τ_p w w' (by rw [hPe]; rfl)
            (Read.cons_iff.mpr ⟨_, rfl, h₁⟩)
      | fieldTuple hv hget hp hout hw' =>
          subst hv hout
          simp only [List.cons.injEq] at hp
          obtain ⟨he, rfl⟩ := hp
          subst he
          obtain ⟨u, hu, hPu⟩ := hP
          obtain rfl : u = _ := Option.some.inj (hu.symm.trans hget)
          have hwfi : Value.WeakWellFormed D Δ u := Values.WeakWellFormed.get hwf hu
          have hhead := hf.forgetHead hD hwf.toBCWF
          simp only [Value.toBC, BC.ForgetHead] at hhead ⊢
          have ih := Value.forgettable_wrapAt hD P hPu hwfi hw' (fun P₁ P₂ ℓ α₀ α τ_p_0 τ_p w w'
            hPe h₁ => hcross (_ :: P₁) P₂ ℓ α₀ α τ_p_0 τ_p w w' (by rw [hPe]; rfl)
              (Read.cons_iff.mpr ⟨u, by simpa [Value.childAt] using hu, h₁⟩))
            (hhead _ (List.mem_map.mpr ⟨u, List.mem_of_getElem? hu, rfl⟩))
          refine .tuple rfl fun j hj => ?_
          simp only [List.getElem_map, List.getElem_set]
          split_ifs with hji
          · exact ih
          · exact hhead _ (List.mem_map.mpr ⟨_, List.getElem_mem _, rfl⟩)
      | _ => simp_all [Value.BoxBorrowAlong]

/-- **The covers of the tracked nodes across a rewrite of a field of a folded value**, in one
    environment: `K`'s field `k` becomes `f'`, whose tracked nodes (`hfield`) are nodes of the
    source field at the same path, each ancestor-or-self cover of which has a forgettable
    counterpart in `f'`. The other fields and the nodes at or above `K` keep their covers (the
    BC view of `K` is kept), as in `Env.RevealPayload.outerWrap`. -/
theorem Env.RevealPayload.fieldRewrite {G : BC.LftCtx} {F : Finset Lifetime} {E : Env} {i : Nat}
    {root root' f' : Value} {Q : PathElems} (hk : k < vs.length)
    (hp : Env.RevealPayload D Δ G F E) (hl : E.lookup i = some root)
    (hrK : Read root Q (.adt T n false h τs vs ηs ζ φ))
    (hw : Write root Q (.adt T n false h τs (vs.set k f') ηs ζ φ) root')
    (hfield : ∀ {T' : PathElems} {u : Value}, Read f' T' u → f'.ForgetFreeAlong T' →
      (∃ a ∈ u.hardInitLfts, a ∈ F) → (∀ ℓ α₀ α τ_p_0 τ_p w, u ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
      Read vs[k] T' u ∧ vs[k].ForgetFreeAlong T' ∧
        ∀ (R₁ : PathElems) (w : Value) (Α : BC.LftSet) (inside : Bool), R₁ <+: T' →
          Read vs[k] R₁ w → BC.Forgettable D Δ.toBC G Α inside w.toBC →
          ∃ w', Read f' R₁ w' ∧ BC.Forgettable D Δ.toBC G Α inside w'.toBC) :
    Env.RevealPayload D Δ G F (E.update i root') := by
  have hQ' := hw.readback
  have hct : (Value.adt T n false h τs vs ηs ζ φ).IsContentContainer := by
    simp [Value.IsContentContainer]
  have hsub : ∀ Α, BC.SubtypeM D Δ.toBC G Α .regular
      (Value.adt T n false h τs (vs.set k f') ηs ζ φ).toBC
      (Value.adt T n false h τs vs ηs ζ φ).toBC := fun _ => by
    rw [Value.toBC_fold_content h vs]
    exact BC.Subtype.refl' _
  have hpre := Write.forgettable_pre hrK hsub
  /- a tracked node below the rewritten value: a source node of field `j`, the covers of its
     ancestors carried into the new field -/
  have hnode : ∀ {T₀ : PathElems} {u : Value}, Read root' (Q ++ T₀) u →
      root'.ForgetFreeAlong (Q ++ T₀) → (∃ a ∈ u.hardInitLfts, a ∈ F) →
      (∀ ℓ α₀ α τ_p_0 τ_p w, u ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
      ∃ j T' v v', T₀ = .field j :: T' ∧ vs[j]? = some v ∧ (vs.set k f')[j]? = some v' ∧
        Read v T' u ∧ v.ForgetFreeAlong T' ∧
        ∀ (R₁ : PathElems) (w : Value) (Α : BC.LftSet) (inside : Bool), R₁ <+: T' →
          Read v R₁ w → BC.Forgettable D Δ.toBC G Α inside w.toBC →
          ∃ w', Read v' R₁ w' ∧ BC.Forgettable D Δ.toBC G Α inside w'.toBC := by
    intro T₀ u hu hff hob hmb
    obtain ⟨m, hm, hmT⟩ := Read.split hu
    obtain rfl := Read.det hm hQ'
    have hK' := Value.forgetFreeAlong_append_read hff hQ'
    cases T₀ with
    | nil =>
        obtain rfl := Read.det hmT (.base rfl rfl)
        obtain ⟨a, ha, -⟩ := hob
        simp [Value.hardInitLfts] at ha
    | cons e T' =>
        obtain ⟨c, hc, hcT⟩ := Read.cons_iff.mp hmT
        have hcf : c.ForgetFreeAlong T' := hK'.2 c hc
        cases e with
        | field j =>
            simp only [Value.childAt] at hc
            by_cases hjk : j = k
            · subst hjk
              rw [List.getElem?_set_self hk, Option.some.injEq] at hc
              subst hc
              obtain ⟨hrd, hff', hcov⟩ := hfield hcT hcf hob hmb
              exact ⟨j, T', vs[j], f', rfl, List.getElem?_eq_getElem hk,
                List.getElem?_set_self hk, hrd, hff', hcov⟩
            · rw [List.getElem?_set_ne (Ne.symm hjk)] at hc
              exact ⟨j, T', c, c, rfl, hc, by rw [List.getElem?_set_ne (Ne.symm hjk)]; exact hc,
                hcT, hcf, fun R₁ w Α inside _ hw₁ hf => ⟨w, hw₁, hf⟩⟩
        | _ => simp [Value.childAt] at hc
  have hffback : ∀ {j : Nat} {T' : PathElems} {v : Value}, vs[j]? = some v →
      v.ForgetFreeAlong T' → root'.ForgetFreeAlong (Q ++ .field j :: T') →
      root.ForgetFreeAlong (Q ++ .field j :: T') := by
    intro j T' v hv hvf hff
    refine Value.ForgetFreeAlong.append (Write.forgetFreeAlong_back_above hw (fun e S h' => by
      have := congrArg List.length h'
      simp at this) hff.of_append) fun u hu => ?_
    obtain rfl := Read.det hu hrK
    refine ⟨by simp [Value.forgetSourceAt], fun c hc => ?_⟩
    simp only [Value.childAt, hv, Option.some.injEq] at hc
    subst hc
    exact hvf
  refine hp.write hl hrK hw hsub ?_
  intro x Q₀ e R y' c' u' _ hmem₀ hvis hy' hct' hyc hu hfree hmb hob hPZ
  left
  obtain ⟨T₀, hZ⟩ := hPZ
  have hZu : Read root' (Q ++ T₀) u' := by
    rw [hZ]
    exact hy'.append (Read.cons_iff.mpr ⟨c', hyc, hu⟩)
  obtain ⟨j, T', v, v', rfl, hvj, hvj', hvu, hvf, hcov⟩ :=
    hnode hZu (by rw [hZ]; exact hfree) hob hmb
  have hffQ := hffback hvj hvf (by rw [hZ]; exact hfree)
  have hKc : (Value.adt T n false h τs vs ηs ζ φ).childAt (.field j) = some v := by
    simp [Value.childAt, hvj]
  have hK'c : (Value.adt T n false h τs (vs.set k f') ηs ζ φ).childAt (.field j) = some v' := by
    simp [Value.childAt, hvj']
  /- the container is `K'` itself -/
  have hatK : Q₀ = Q → ∃ R₁ R₂ w, R = R₁ ++ R₂ ∧ Read c' R₁ w ∧
      ∃ Α inside, BC.Forgettable D Δ.toBC G Α inside w.toBC := by
    intro hQ₀
    subst hQ₀
    obtain rfl := Read.det hy' hQ'
    simp only [List.append_cancel_left_eq, List.cons.injEq] at hZ
    obtain ⟨rfl, rfl⟩ := hZ
    rw [hK'c] at hyc
    cases hyc
    obtain ⟨R₁, R₂, w, hR, hw₁, Α, inside, hf⟩ := hp x root _ (.field j) T' _ _ u' hmem₀
      ((Write.visibleAlong_iff hw Q₀ fun e S h' => by
        have := congrArg List.length h'
        simp at this).mp hvis) hrK hct hKc hvu hffQ hmb hob
    obtain ⟨w', hw', hf'⟩ := hcov R₁ w Α inside ⟨R₂, hR.symm⟩ hw₁ hf
    exact ⟨R₁, R₂, w', hR, hw', Α, inside, hf'⟩
  rcases List.append_eq_append_iff.mp hZ with ⟨a', hQ₀, hS⟩ | ⟨c₀, hQ, hS⟩
  · cases a' with
    | nil => exact hatK (by simpa using hQ₀)
    | cons e₁ a'' =>
        exfalso
        subst hQ₀
        have h' := ((Read.visibleAlong_append hQ' _).mp hvis).2
        simp [Value.VisibleAlong] at h'
  · cases c₀ with
    | nil => exact hatK (by simpa using hQ.symm)
    | cons e₁ W =>
        simp only [List.cons_append, List.cons.injEq] at hS
        obtain ⟨rfl, rfl⟩ := hS
        subst hQ
        obtain ⟨y, y₁', hy, hwy, hwQ₀⟩ := Write.split hw
        obtain rfl := Read.det hy' hwQ₀.readback
        obtain ⟨c, c₁, hc, hwc, hwe⟩ := Write.split (π₀ := [e]) hwy
        obtain ⟨c₂, hc₂, hc₂r⟩ := Read.cons_iff.mp hwe.readback
        obtain rfl := Read.det hc₂r (.base rfl rfl)
        obtain rfl := Option.some.inj (hc₂.symm.trans hyc)
        obtain ⟨c₃, hyc₀, hc₃⟩ := Read.cons_iff.mp hc
        obtain rfl := Read.det hc₃ (.base rfl rfl)
        have hcty : y.IsContentContainer := (hwy.isContentContainer_cons).mp hct'
        obtain ⟨y₂, hy₂, hrest⟩ := (show Read root (Q₀ ++ e :: W) _ from hrK).split
        obtain rfl := Read.det hy hy₂
        obtain ⟨c₄, hc₄, hcK⟩ := Read.cons_iff.mp hrest
        obtain rfl := Option.some.inj (hc₄.symm.trans hyc₀)
        have hu₀ : Read c₄ (W ++ .field j :: T') u' :=
          hcK.append (Read.cons_iff.mpr ⟨v, hKc, hvu⟩)
        have hvis₀ : root.VisibleAlong Q₀ :=
          (Write.visibleAlong_iff hw Q₀ fun e' S h' => by
            have := congrArg List.length h'
            simp at this).mp hvis
        obtain ⟨R₁, R₂, w, hR, hw₁, Α, inside, hf⟩ := hp x root Q₀ e (W ++ .field j :: T') y c₄
          u' hmem₀ hvis₀ hy hcty hyc₀ hu₀ (by simpa using hffQ) hmb hob
        by_cases hstrict : ∃ e' S', R₁ = W ++ e' :: S'
        · obtain ⟨e', S', rfl⟩ := hstrict
          simp only [List.append_assoc, List.cons_append, List.append_cancel_left_eq,
            List.cons.injEq] at hR
          obtain ⟨rfl, hT'⟩ := hR
          obtain ⟨m, hm, hmS⟩ := Read.split hw₁
          obtain rfl := Read.det hm hcK
          obtain ⟨v₁, hv₁, hv₁S⟩ := Read.cons_iff.mp hmS
          obtain rfl := Option.some.inj (hv₁.symm.trans hKc)
          obtain ⟨w', hw', hf'⟩ := hcov S' w Α inside ⟨R₂, hT'.symm⟩ hv₁S hf
          exact ⟨W ++ .field j :: S', R₂, w', by simp [hT'],
            hwc.readback.append (Read.cons_iff.mpr ⟨v', hK'c, hw'⟩), Α, inside, hf'⟩
        · obtain ⟨w', hw', hf'⟩ := Write.cover_fwd hw hpre hy' hyc
            (fun e' S h' => hstrict ⟨e', S, by
              simp only [List.append_assoc, List.cons_append] at h'
              exact (List.cons.inj (List.append_cancel_left h')).2⟩)
            (hy.append (Read.cons_iff.mpr ⟨c₄, hyc₀, hw₁⟩)) hf
          exact ⟨R₁, R₂, w', hR, hw', Α, inside, hf'⟩

/-- Strictly above the written node, a box/tuple/borrow path writes boxes, tuples and mutable
    borrows: no hard initial lifetime. -/
theorem Write.boxBorrow_hardInitLfts {x u nv : Value} :
    ∀ {T : PathElems}, T ≠ [] → x.BoxBorrowAlong T → Write x T nv u → u.hardInitLfts = ∅
  | [], hT, _, _ => absurd rfl hT
  | _ :: _, _, hP, hw => by
      cases hw with
      | base hp _ => cases hp
      | derefBox _ _ hout _ =>
          subst hout
          rfl
      | derefMutBorrow _ _ hout _ =>
          subst hout
          rfl
      | fieldTuple _ _ _ hout _ =>
          subst hout
          rfl
      | _ => simp_all [Value.BoxBorrowAlong]

/-- **The tracked nodes of a field wrapped at depth** (`Env.RevealPayload.fieldRewrite`'s
    premise): a node of `f'` with a hard initial lifetime, other than a mutable borrow, read
    along a path free of forgettability sources, is a node of `f` off the wrapped path (below the
    new `⊥` no path is free of forgettability sources; on the path the nodes are boxes, tuples
    and mutable borrows). Each forgettable ancestor-or-self of it stays forgettable: unchanged
    off the path, by `Value.forgettable_wrapAt` on the path. -/
theorem Value.wrapAt_trackedNodes {G : BC.LftCtx} {F : Finset Lifetime} {f c f' : Value}
    {P : PathElems} (hD : D.WellFormed) (hwfv : f.WeakWellFormed D Δ) (hP : f.BoxBorrowAlong P)
    (hrc : Read f P c) (hwP : Write f P (.bot (some c) τ_b) f')
    (hcross : ∀ (P₁ P₂ : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
      (τ_p_0 τ_p : BC.Ty) (w w' : Value), P = P₁ ++ .deref :: P₂ →
      Read f P₁ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) → Write w P₂ (.bot (some c) τ_b) w' →
      ∀ G' : BC.LftCtx, HasType D Δ G' ∅ w τ_p → HasType D Δ G' ∅ w' τ_p) :
    ∀ {T' : PathElems} {u : Value}, Read f' T' u → f'.ForgetFreeAlong T' →
      (∃ a ∈ u.hardInitLfts, a ∈ F) → (∀ ℓ α₀ α τ_p_0 τ_p w, u ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
      Read f T' u ∧ f.ForgetFreeAlong T' ∧
        ∀ (R₁ : PathElems) (w : Value) (Α : BC.LftSet) (inside : Bool), R₁ <+: T' →
          Read f R₁ w → BC.Forgettable D Δ.toBC G Α inside w.toBC →
          ∃ w', Read f' R₁ w' ∧ BC.Forgettable D Δ.toBC G Α inside w'.toBC := by
  intro T' u hu hff hob _
  have hkk : ∀ e c', (Value.bot (some c) τ_b).childAt e = some c' → e = .bot ∧ c' = c := by
    intro e c' he
    cases e with
    | bot =>
        simp only [Value.childAt, Option.some.injEq] at he
        exact ⟨rfl, he.symm⟩
    | _ => simp [Value.childAt] at he
  rcases Write.read_back_insert hwP hkk hrc hu with ⟨rfl, rfl⟩ | ⟨T, rfl, -⟩ |
    ⟨hPT, x, hx, hxu⟩
  · obtain ⟨a, ha, -⟩ := hob
    simp [Value.hardInitLfts] at ha
  · exfalso
    have hb := Value.forgetFreeAlong_append_read hff hwP.readback
    simp [Value.ForgetFreeAlong, Value.forgetSourceAt] at hb
  · rcases hxu with rfl | ⟨T, hT, hPe, hwx⟩
    · refine ⟨hx, Write.forgetFreeAlong_back_above hwP (fun e S h' => hPT ⟨e :: S, h'.symm⟩)
        hff, ?_⟩
      intro R₁ w Α inside hR hw₁ hf
      by_cases hRP : R₁ <+: P
      · obtain ⟨T, rfl⟩ := hRP
        obtain ⟨w₀, w₀', hw₀, hwT, hwR⟩ := Write.split hwP
        obtain rfl := Read.det hw₀ hw₁
        refine ⟨w₀', hwR.readback, Value.forgettable_wrapAt hD T
          (Value.BoxBorrowAlong.of_append hP hw₁) (hwfv.read hw₁) hwT ?_ hf⟩
        intro P₁ P₂ ℓ α₀ α τ_p_0 τ_p w w' hPe h₁
        exact hcross (R₁ ++ P₁) P₂ ℓ α₀ α τ_p_0 τ_p w w' (by rw [hPe]; simp) (hw₁.append h₁)
      · have hPR : ¬ P <+: R₁ := fun h' => hPT (h'.trans hR)
        exact ⟨w, (Write.read_disjoint_value hwP ⟨hPR, hRP⟩).mpr hw₁, hf⟩
    · exfalso
      obtain ⟨a, ha, -⟩ := hob
      have hP' := hP
      rw [hPe] at hP'
      rw [Write.boxBorrow_hardInitLfts hT (Value.BoxBorrowAlong.of_append hP' hx) hwx] at ha
      simp at ha

/-- **The covers of the tracked nodes across an outer ⊥-wrap at depth** (any frame): the crossed
    borrows retyped (`hcross`, the crossing fact R5.3 for every crossed borrow, tracked or not),
    `Env.RevealPayload.fieldRewrite` with `Value.wrapAt_trackedNodes`. -/
theorem Env.RevealCarry.outerWrapAt {L : Nat → Finset Lifetime} {Ξ : BC.LftCtx}
    {Ω Ω' : Env} {p : Nat} {Q P : PathElems} {c f' : Value} (hD : D.WellFormed)
    (hk : k < vs.length) (hr : EnvRead Ω ⟨p, Q⟩ (.adt T n false h τs vs ηs ζ φ))
    (hw : EnvWrite Ω ⟨p, Q⟩ (.adt T n false h τs (vs.set k f') ηs ζ φ) Ω')
    (hwfv : vs[k].WeakWellFormed D Δ) (hP : vs[k].BoxBorrowAlong P) (hrc : Read vs[k] P c)
    (hwP : Write vs[k] P (.bot (some c) τ_b) f')
    (hW : Env.hctx Ξ.thaw Ω' = Env.hctx Ξ.thaw Ω)
    (hcross : ∀ (P₁ P₂ : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
      (τ_p_0 τ_p : BC.Ty) (w w' : Value), P = P₁ ++ .deref :: P₂ →
      Read vs[k] P₁ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) → Write w P₂ (.bot (some c) τ_b) w' →
      ∀ G : BC.LftCtx, HasType D Δ G ∅ w τ_p → HasType D Δ G ∅ w' τ_p) :
    Env.RevealCarry D Δ L Ξ Ω Ξ Ω' :=
  Env.RevealCarry.of_write hr hw (by rw [hW]; exact BC.Ctx.Le.refl _)
    fun _ _ _ _ _ _ hr' hw' hp => Env.RevealPayload.envWrite hr' hw'
      fun _ _ hl hrd hwr => hp.fieldRewrite hk hl hrd hwr
        (Value.wrapAt_trackedNodes hD hwfv hP hrc hwP hcross)

/-- **`Env.KillCarry` across an outer ⊥-wrap at depth** (any frame), every crossed borrow being
    retyped (`hcross`). -/
theorem Env.KillCarry.outerWrapAt {L Φ : Nat → Finset Lifetime} {Ξ : BC.LftCtx}
    {Ω Ω' : Env} {p : Nat} {Q P : PathElems} {c f' : Value}
    (hD : D.WellFormed) (hk : k < vs.length)
    (hr : EnvRead Ω ⟨p, Q⟩ (.adt T n false h τs vs ηs ζ φ))
    (hw : EnvWrite Ω ⟨p, Q⟩ (.adt T n false h τs (vs.set k f') ηs ζ φ) Ω')
    (hwfv : vs[k].WeakWellFormed D Δ) (hP : vs[k].BoxBorrowAlong P) (hrc : Read vs[k] P c)
    (hwP : Write vs[k] P (.bot (some c) τ_b) f')
    (hh : Ω'.hidden = Ω.hidden) (ha : Ω'.anchors = Ω.anchors)
    (hcross : ∀ (P₁ P₂ : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
      (τ_p_0 τ_p : BC.Ty) (w w' : Value), P = P₁ ++ .deref :: P₂ →
      Read vs[k] P₁ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) → Write w P₂ (.bot (some c) τ_b) w' →
      ∀ G : BC.LftCtx, HasType D Δ G ∅ w τ_p → HasType D Δ G ∅ w' τ_p) :
    Env.KillCarry D Δ L Φ Ξ Ω Ξ Ω' := by
  have hctx : ∀ Θ : BC.LftCtx, Env.hctx Θ Ω' = Env.hctx Θ Ω := fun Θ =>
    Env.hctx_congr (fun a => by rw [hh]) (fun p => by rw [ha])
  have hcross' : ∀ (P₁ P₂ : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
      (τ_p_0 τ_p : BC.Ty) (w w' : Value), P = P₁ ++ .deref :: P₂ →
      Read vs[k] P₁ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) → Write w P₂ (.bot (some c) τ_b) w' →
      True → ∀ G : BC.LftCtx, HasType D Δ G ∅ w τ_p → HasType D Δ G ∅ w' τ_p :=
    fun P₁ P₂ ℓ α₀ α τ_p_0 τ_p w w' hPe h₁ h₂ _ => hcross P₁ P₂ ℓ α₀ α τ_p_0 τ_p w w' hPe h₁ h₂
  exact ⟨Env.KillStepsCarry.outerWrapAt hk hr hw hrc hwP (hctx Ξ).symm hcross'
      (fun _ _ _ => trivial),
    Env.RevealCarry.outerWrapAt hD hk hr hw hwfv hP hrc hwP (hctx Ξ.thaw) hcross,
    Env.FrzCarry.walk hr (by simp [Value.IsContentContainer]) hw (fun p hp => by rw [ha]; exact hp),
    .ofReal (Env.KillStepsCarryV.outerWrapAt hk hr hw hrc hwP (hctx Ξ.thaw) hcross'
      (fun _ _ _ => trivial))⟩

end Call

/-- A rewrite of a binding keeping its BC view and its initial lifetimes transports every
    binding. -/
theorem Call.FrameTransport.of_update {E : Env} {i : Nat} {root out : Value}
    (hl : E.lookup i = some root) (hto : out.toBC = root.toBC)
    (hin : out.initLfts = root.initLfts) : Call.FrameTransport E (E.update i out) := by
  obtain ⟨⟨b, w₀⟩, hg, heq⟩ := Option.map_eq_some_iff.mp hl
  change w₀ = root at heq
  subst w₀
  refine ⟨(Env.frames_update _ _ _).symm, ?_⟩
  rw [Env.bindings_update _ _ _ hg]
  apply List.forall₂_iff_get.mpr
  refine ⟨by simp, ?_⟩
  intro j hj hj'
  simp only [List.get_eq_getElem]
  by_cases hpos : j = i
  · subst j
    simp only [List.getElem_set_self]
    rw [(List.getElem?_eq_some_iff.mp hg).2]
    exact Call.NamedImage.of_eq hto hin
  · simp only [List.getElem_set_ne (Ne.symm hpos)]
    exact Call.NamedImage.refl _

/-- An outer ⊥-wrap step transports the outer frames. -/
theorem Env.OuterWrapStep.frameTransport {Ω Ω' : Env} (h : Env.OuterWrapStep Ω Ω') :
    Call.FrameTransport Ω Ω' := by
  obtain ⟨i, x, root, out, -, -, -, -, -, hget, -, -, -, -, -, hto, hin, rfl⟩ := h
  exact Call.FrameTransport.of_update (by simp [Env.lookup, hget]) hto hin

/-- Proof-only: `Cross(E)` (`WrapCross`, R5.3) for every mutable borrow `E` of `f` crossed by
    the path `P`. -/
def Value.WrapCrossAlong (D : BC.DeclCtx) (f : Value) (P : PathElems) (τ_b : BC.Ty) : Prop :=
  ∀ (P₁ P₂ : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
    (τ_p_0 τ_p : BC.Ty) (w : Value), P = P₁ ++ .deref :: P₂ →
    Read f P₁ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) → WrapCross D τ_p P₂ τ_b

/-- A BC structural position strictly above a `deref` of the BC view of a box/tuple/borrow path
    is the BC view of a node read along a prefix of the path. -/
theorem Value.structAt_toBCBB_back {Q₂ : BC.PathElems} {s : BC.Ty} :
    ∀ (P : PathElems) (Q₁ : BC.PathElems) {f : Value}, f.BoxBorrowAlong P →
      PathElems.toBCBB P = Q₁ ++ .deref :: Q₂ → BC.Ty.StructAt f.toBC Q₁ s →
      ∃ P₁ P₂ x, P = P₁ ++ .deref :: P₂ ∧ PathElems.toBCBB P₂ = Q₂ ∧ Read f P₁ x ∧ x.toBC = s
  | [], Q₁, _, _, hPQ, _ => by
      simp [PathElems.toBCBB] at hPQ
  | e :: P, Q₁, f, hP, hPQ, hs => by
      cases f with
      | box v =>
          cases e with
          | deref =>
              simp only [Value.BoxBorrowAlong] at hP
              cases Q₁ with
              | nil =>
                  simp only [Value.toBC] at hs
                  cases hs
                  simp only [PathElems.toBCBB, List.nil_append, List.cons.injEq] at hPQ
                  exact ⟨[], P, .box v, rfl, hPQ.2, .base rfl rfl, by simp [Value.toBC]⟩
              | cons q Q₁ =>
                  simp only [PathElems.toBCBB, List.cons_append, List.cons.injEq] at hPQ
                  obtain ⟨rfl, hPQ⟩ := hPQ
                  simp only [Value.toBC] at hs
                  cases hs with
                  | box hs' =>
                      obtain ⟨P₁, P₂, x, rfl, h₂, hx, hxs⟩ :=
                        Value.structAt_toBCBB_back P Q₁ hP hPQ hs'
                      exact ⟨.deref :: P₁, P₂, x, rfl, h₂,
                        Read.cons_iff.mpr ⟨v, by simp [Value.childAt], hx⟩, hxs⟩
          | _ => simp [Value.BoxBorrowAlong] at hP
      | mutBorrow ℓ α₀ α τ_p_0 τ_p v =>
          cases e with
          | deref =>
              simp only [Value.BoxBorrowAlong] at hP
              cases Q₁ with
              | nil =>
                  simp only [Value.toBC] at hs
                  cases hs
                  simp only [PathElems.toBCBB, List.nil_append, List.cons.injEq] at hPQ
                  exact ⟨[], P, .mutBorrow ℓ α₀ α τ_p_0 τ_p v, rfl, hPQ.2, .base rfl rfl,
                    by simp [Value.toBC]⟩
              | cons q Q₁ =>
                  simp only [PathElems.toBCBB, List.cons_append, List.cons.injEq] at hPQ
                  obtain ⟨rfl, hPQ⟩ := hPQ
                  simp only [Value.toBC] at hs
                  cases hs with
                  | mutBorrow hs' =>
                      obtain ⟨P₁, P₂, x, rfl, h₂, hx, hxs⟩ :=
                        Value.structAt_toBCBB_back P Q₁ hP hPQ hs'
                      exact ⟨.deref :: P₁, P₂, x, rfl, h₂,
                        Read.cons_iff.mpr ⟨v, by simp [Value.childAt], hx⟩, hxs⟩
          | _ => simp [Value.BoxBorrowAlong] at hP
      | tuple vs =>
          cases e with
          | field i =>
              obtain ⟨v, hv, hPv⟩ := hP
              cases Q₁ with
              | nil => simp [PathElems.toBCBB] at hPQ
              | cons q Q₁ =>
                  simp only [PathElems.toBCBB, List.cons_append, List.cons.injEq] at hPQ
                  obtain ⟨rfl, hPQ⟩ := hPQ
                  simp only [Value.toBC] at hs
                  cases hs with
                  | tuple hget hs' =>
                      simp only [List.getElem?_map, hv, Option.map_some,
                        Option.some.injEq] at hget
                      subst hget
                      obtain ⟨P₁, P₂, x, rfl, h₂, hx, hxs⟩ :=
                        Value.structAt_toBCBB_back P Q₁ hPv hPQ hs'
                      exact ⟨.field i :: P₁, P₂, x, rfl, h₂,
                        Read.cons_iff.mpr ⟨v, by simp [Value.childAt, hv], hx⟩, hxs⟩
          | _ => simp [Value.BoxBorrowAlong] at hP
      | _ =>
          cases e with
          | _ => simp [Value.BoxBorrowAlong] at hP

/-- **The retyping across a depth wrap from the crossing facts** (design v17.5 R5.3): if the wrap
    of `f` at the box/tuple/borrow path `P` crosses only borrows satisfying `Cross(E)`
    (`Value.WrapCrossAlong`), a typing of `f` against a type `ρ` with `⊥ A` exactly at the image
    of `P`, `Compat A (⊥ τ_b)`, is kept by the wrapped value, in any context.
    `BC.Subtype.replace_botAtOf`: below a dead mutable borrow of `ρ` (Subtype-MutableBorrow-Dead-
    Right) the source node stays forgettable (`Call.Value.forgettable_wrapAt`, the crossed
    borrows below it retyped by induction on the length of the path) and compatible. -/
theorem Value.WrapCrossAlong.retype {Δ : TyVarCtx} {τ_b : BC.Ty} {c : Value}
    (hD : D.WellFormed) (hcomp : CompatType D c τ_b) :
    ∀ (N : Nat) {f f' : Value} {P : PathElems}, P.length < N → f.WrapCrossAlong D P τ_b →
      f.WeakWellFormed D Δ → f.BoxBorrowAlong P → Read f P c →
      Write f P (.bot (some c) τ_b) f' →
      ∀ {G : BC.LftCtx} {Α : BC.LftSet} {ρ A : BC.Ty}, BC.Subtype D Δ.toBC G Α f.toBC ρ →
        ρ.WellFormed D Δ.toBC → BC.Ty.StructAt ρ (PathElems.toBCBB P) (.bot A) →
        BC.Compat D A (.bot τ_b) → BC.Subtype D Δ.toBC G Α f'.toBC ρ
  | 0, _, _, _, hN, _, _, _, _, _ => absurd hN (Nat.not_lt_zero _)
  | N + 1, f, f', P, hN, hcr, hwf, hP, hrc, hwP => by
      intro h hwfρ hst hcA
      have hrep := Write.toBC_replaceAt P hP hrc hwP
      simp only [Value.toBC] at hrep
      refine BC.Subtype.replace_botAtOf hD h hwf.toBCWF hwfρ hrep hst hcA ?_
      intro Q₁ Q₂ s s' Α' β τp τc hPQ hs hrs _ _ hf
      obtain ⟨P₁, P₂, x, rfl, hQ₂, hx, rfl⟩ := Value.structAt_toBCBB_back P Q₁ hP hPQ hs
      obtain ⟨x₀, x', hx₀, hwx, -⟩ := Write.split hwP
      obtain rfl := Read.det hx₀ hx
      obtain ⟨m, hm, hmc⟩ := Read.split hrc
      obtain rfl := Read.det hm hx₀
      have hbb := Call.Value.BoxBorrowAlong.of_append (B := .deref :: P₂) hP hx₀
      have hrepx := Write.toBC_replaceAt (.deref :: P₂) hbb hmc hwx
      simp only [Value.toBC, PathElems.toBCBB, hQ₂] at hrepx
      obtain rfl := BC.Ty.ReplaceAt.det hrs hrepx
      refine ⟨Call.Value.forgettable_wrapAt hD (.deref :: P₂) hbb (hwf.read hx₀) hwx ?_ hf,
        Compat.write_boxBorrow (.deref :: P₂) hbb hmc hwx (Compat.bot_wrap hcomp)⟩
      intro R₁ R₂ ℓ α₀ α τ_p_0 τ_p w w' hR h₁ h₂ G' hty
      have hlen : R₂.length < N := by
        have := congrArg List.length hR
        simp only [List.length_append, List.length_cons] at this hN
        omega
      obtain ⟨A', hst', hc'⟩ := hcr (P₁ ++ R₁) R₂ ℓ α₀ α τ_p_0 τ_p w (by rw [hR]; simp)
        (hx₀.append h₁)
      have hwfE := (hwf.read hx₀).read h₁
      have hdw : Read (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) [.deref] w :=
        Read.cons_iff.mpr ⟨w, by simp [Value.childAt], .base rfl rfl⟩
      have hwfw := hwfE.read hdw
      have hwfBC := hwfE.toBCWF
      simp only [Value.toBC] at hwfBC
      have hwfτ : τ_p.WellFormed D Δ.toBC := (BC.Ty.WellFormed.mutBorrow_iff.mp hwfBC).2.1
      have hbbx := hbb
      rw [hR] at hbbx
      have hbbE := Call.Value.BoxBorrowAlong.of_append hbbx h₁
      have hbbw : w.BoxBorrowAlong R₂ := by
        simpa [Value.BoxBorrowAlong] using hbbE
      have hmc' := hmc
      rw [hR] at hmc'
      obtain ⟨m', hm', hm'c⟩ := Read.split hmc'
      obtain rfl := Read.det hm' h₁
      obtain ⟨w₁, hw₁, hrcw⟩ := Read.cons_iff.mp hm'c
      simp only [Value.childAt, Option.some.injEq] at hw₁
      subst hw₁
      have hcrw : w.WrapCrossAlong D R₂ τ_b := by
        intro S₁ S₂ ℓ' α₀' α' τ_p_0' τ_p' w₀ hS hr
        refine hcr (P₁ ++ R₁ ++ .deref :: S₁) S₂ ℓ' α₀' α' τ_p_0' τ_p' w₀ ?_
          ((hx₀.append h₁).append (Read.cons_iff.mpr ⟨_, by simp [Value.childAt], hr⟩))
        rw [hR, hS]
        simp
      exact Value.WrapCrossAlong.retype hD hcomp N hlen hcrw hwfw hbbw hrcw h₂ hty hwfτ hst' hc'

/-- **The crossing transfer from `Cross(E)`** (`Value.WrapCrossAlong.retype`): the content of
    every crossed borrow of a well-formed `f`, typed against its promise in some context, stays
    typed once wrapped. -/
theorem Value.WrapCrossAlong.transfer {Δ : TyVarCtx} {Γ₀ : BC.LftCtx} {Α₀ : BC.LftSet}
    {allowDead : Bool} {f c : Value} {P : PathElems} {τ_b : BC.Ty}
    (hD : D.WellFormed) (hcr : f.WrapCrossAlong D P τ_b)
    (hwf : f.WellFormed D Δ Γ₀ Α₀ allowDead) (hP : f.BoxBorrowAlong P) (hrc : Read f P c)
    (hcomp : CompatType D c τ_b) :
    ∀ (P₁ P₂ : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
      (τ_p_0 τ_p : BC.Ty) (w w' : Value), P = P₁ ++ .deref :: P₂ →
      Read f P₁ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) → Write w P₂ (.bot (some c) τ_b) w' →
      ∀ G : BC.LftCtx, HasType D Δ G ∅ w τ_p → HasType D Δ G ∅ w' τ_p := by
  intro P₁ P₂ ℓ α₀ α τ_p_0 τ_p w w' hPe h₁ h₂ G hty
  obtain ⟨A, hst, hc⟩ := hcr P₁ P₂ ℓ α₀ α τ_p_0 τ_p w hPe h₁
  subst hPe
  have hwfE := hwf.read_at h₁
  obtain ⟨-, -, -, hwfw, hwfτ⟩ := hwfE
  have hbb : w.BoxBorrowAlong P₂ := by
    simpa [Value.BoxBorrowAlong] using Call.Value.BoxBorrowAlong.of_append hP h₁
  obtain ⟨m, hm, hmc⟩ := Read.split hrc
  obtain rfl := Read.det hm h₁
  obtain ⟨w₁, hw₁, hw₁c⟩ := Read.cons_iff.mp hmc
  simp only [Value.childAt, Option.some.injEq] at hw₁
  subst hw₁
  have hcrw : w.WrapCrossAlong D P₂ τ_b := by
    intro S₁ S₂ ℓ' α₀' α' τ_p_0' τ_p' w₀ hS hr
    refine hcr (P₁ ++ .deref :: S₁) S₂ ℓ' α₀' α' τ_p_0' τ_p' w₀ (by rw [hS]; simp)
      (h₁.append (Read.cons_iff.mpr ⟨_, by simp [Value.childAt], hr⟩))
  exact Value.WrapCrossAlong.retype hD hcomp _ (Nat.lt_succ_self _) hcrw (hwfw.weak hD) hbb
    hw₁c h₂ hty hwfτ hst hc

/-- Proof-only: **one outer ⊥-wrap at depth below folded values** (OWRAP, design v17.1 §3.0,
    v17.6 R6.2): `Env.WrapStepAtDepthF` at a named binding outside the current frame, with the
    crossing fact (R5.3 `Cross(E)`, G-17) for every mutable borrow the wrap crosses. The crossing
    fact is a premise of the step: it is discharged where the walk is built
    (`Env.postPhaseWrap`). -/
def Env.OuterWrapStepAtDepthF (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω Ω' : Env) :
    Prop :=
  ∃ (i : Nat) (x : String) (root out : Value) (Q : PathElems) (T : String) (n : Nat)
    (αs : List (Option Lifetime)) (θ₀ : BC.Ty) (τs : List BC.Ty) (vs : List Value)
    (ηs : List Lifetime) (ζ : Option Lifetime) (φ : Bool) (k : Nat) (hk : k < vs.length)
    (P : PathElems) (c : Value) (τ_b A : BC.Ty) (f' : Value),
    Ω.curFrame.bindings.length ≤ i ∧ vs[k].WrapCrossAlong D P τ_b ∧
    Ω.bindings[i]? = some (.named x, root) ∧
    root.FoldedSpineAlong Q ∧ Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ) ∧
    Write root Q (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ) out ∧
    (Value.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ).WellFormed D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) ∧
    vs[k].BoxBorrowAlong P ∧ Read vs[k] P c ∧ Write vs[k] P (.bot (some c) τ_b) f' ∧
    (∀ T_d, D.HasTypeDecl T T_d →
      ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
        BC.Ty.StructAt (T_d.fieldTypesExists n αs τs (ηs.map some))[k] (PathElems.toBCBB P)
          (.bot A) ∧
        (T_d.fieldTypesExists n αs τs (ηs.map some))[k].WellFormed D Δ.toBC) ∧
    BC.Compat D A (.bot τ_b) ∧
    c.WellFormed D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) vs[k] P) ∧
    Forgettable D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) vs[k] P) false c ∧
    CompatType D c τ_b ∧ BC.Ty.WellFormed D Δ.toBC τ_b ∧
    Ω' = Ω.update i out

theorem Env.OuterWrapStepAtDepthF.toWrapStepAtDepthF {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} (h : Env.OuterWrapStepAtDepthF D Δ Γ Ω Ω') : Env.WrapStepAtDepthF D Δ Γ Ω Ω' := by
  obtain ⟨i, x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, c, τ_b, A, f', -, -, h₁,
    h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂, h₁₃, h₁₄, h₁₅⟩ := h
  exact ⟨i, x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, c, τ_b, A, f', h₁, h₂, h₃,
    h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂, h₁₃, h₁₄, h₁₅⟩

/-- **An outer ⊥-wrap at depth below folded values is a `Reorg-Subtype`** keeping the structural
    invariants, the BC view, the hidden lifetimes, the anchor pairs and the current frame; on the
    outer frames it is an `Env.OuterWrapStep` (the walk of `Value.walkTree_wrapAt`). -/
theorem Env.OuterWrapStepAtDepthF.reorg {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hacyc : Ω.BorrowDepAcyclic) (hcc : Ω.ClosedCycles)
    (h : Env.OuterWrapStepAtDepthF D Δ Γ Ω Ω') :
    Reorg D Δ Γ Ω Γ Ω' ∧ Env.WellFormedAndLive D Δ Γ Ω' ∧ Ω'.BorrowDepAcyclic ∧
      Ω'.ClosedCycles ∧ Ω'.toBC = Ω.toBC ∧ Ω'.hidden = Ω.hidden ∧ Ω'.anchors = Ω.anchors ∧
      Ω'.curFrame.bindings = Ω.curFrame.bindings ∧ Env.OuterWrapStep Ω.outFrames Ω'.outFrames := by
  obtain ⟨i, x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, c, τ_b, A, f', hout, hcr,
    hget, hQ, hK, hw, hwfK, hP, hrc, hwP, hbot, hcA, hcwf, hforg, hcomp, hτb, rfl⟩ := h
  have hD : D.WellFormed := hwf.declsWf
  have hwff := (hwfK.foldedField hk).1
  have hrt : ∀ T_d, D.HasTypeDecl T T_d →
      ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length) (Α : BC.LftSet),
        BC.Subtype D Δ.toBC ((Env.hctx Γ Ω).killOpt ζ) Α vs[k].toBC
          (T_d.fieldTypesExists n αs τs (ηs.map some))[k] →
        BC.Subtype D Δ.toBC ((Env.hctx Γ Ω).killOpt ζ) Α f'.toBC
          (T_d.fieldTypesExists n αs τs (ηs.map some))[k] := by
    intro T_d hT hk' Α htf
    obtain ⟨hst, hwfτ⟩ := hbot T_d hT hk'
    exact Value.WrapCrossAlong.retype hD hcomp _ (Nat.lt_succ_self _) hcr (hwff.weak hD) hP hrc
      hwP htf hwfτ hst hcA
  obtain ⟨hr, hwf', hacyc', hcc', hto, -, hh, ha⟩ := Env.wrapAtDepthF_reorg hwf hacyc hcc hk hget
    hQ hK hw hwfK hP hrc hwP hcwf hforg hcomp hτb hrt
  refine ⟨hr, hwf', hacyc', hcc', hto, hh, ha, ?_⟩
  refine ⟨Env.curFrame_bindings_update_of_none Ω i out (List.getElem?_eq_none hout), ?_⟩
  have hctK : (Value.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ).IsContentContainer := by
    simp [Value.IsContentContainer]
  have hwe : Write root (Q ++ [.field k]) f' out :=
    Write.append hK (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl rfl (.base rfl rfl)) hw
  refine ⟨i - Ω.curFrame.bindings.length, x, root, out, _, vs[k], f', Q, .field k,
    by rw [Env.outFrames_getElem?_of_ge hout]; exact hget, hK, hctK,
    by simp [Value.childAt, hk], hwe, Value.walkTree_wrapAt τ_b P hP hrc hwP,
    Write.toBC_through hwe hK hctK,
    Write.initLfts_congr hw hK (by rw [Value.IsContentContainer.initLfts_eq hctK,
      Value.IsContentContainer.initLfts_eq (by simp [Value.IsContentContainer])]),
    Env.outFrames_update_of_ge Ω i out hout⟩

/-- **`Env.KillCarry` across an outer ⊥-wrap at depth** (`Call.Env.KillCarry.outerWrapAt`, the
    crossed borrows retyped from the step's crossing fact). -/
theorem Env.OuterWrapStepAtDepthF.killCarry {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) (h : Env.OuterWrapStepAtDepthF D Δ Γ Ω Ω')
    (hh : Ω'.hidden = Ω.hidden) (ha : Ω'.anchors = Ω.anchors)
    (L Φ : Nat → Finset Lifetime) (Ξ : BC.LftCtx) : Call.Env.KillCarry D Δ L Φ Ξ Ω Ξ Ω' := by
  obtain ⟨i, x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, c, τ_b, A, f', -, hcr,
    hget, -, hrK, hw, hwfK, hP, hrc, hwP, -, -, -, -, hcomp, -, rfl⟩ := h
  have hwff := (hwfK.foldedField hk).1
  exact Call.Env.KillCarry.outerWrapAt hwf.declsWf hk (p := i) (Q := Q)
    (.base (by simp [Env.lookup, hget]) hrK) (.base (by simp [Env.lookup, hget]) hw rfl)
    (hwff.weak hwf.declsWf) hP hrc hwP hh ha (hcr.transfer hwf.declsWf hwff hP hrc hcomp)

/-- Proof-only: a walk of outer ⊥-wraps, at a field (`Env.OuterWrapStepAt`) or at depth
    (`Env.OuterWrapStepAtDepthF`). -/
def Env.OuterWrapWalkAt (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) : Env → Env → Prop :=
  Relation.ReflTransGen fun Ω Ω' =>
    Env.OuterWrapStepAt D Δ Γ Ω Ω' ∨ Env.OuterWrapStepAtDepthF D Δ Γ Ω Ω'

/-- **The OWRAP half of the post-phase wrap** (design v17.1 §3.3 (O), consumed by
    `Env.postPhaseWrap`): a walk of outer ⊥-wraps (at a field, or at depth with the crossing fact
    of every crossed borrow) from a well-formed state is a composite `Reorg-Subtype` (BC image
    `Reorg-Refl`) keeping the structural invariants, the BC view, the hidden lifetimes and anchor
    pairs, and the current frame. Its outer frames are related by outer ⊥-wraps
    (`Env.OuterWrapped`), hence transported (`FrameTransport`), and it carries the kill-steps of
    every tracked set of lifetimes (`Env.KillCarry`). -/
theorem Env.postPhaseWrap_outer {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω_w : Env}
    (hwalk : Env.OuterWrapWalkAt D Δ Γ Ω Ω_w) (hwf : Env.WellFormedAndLive D Δ Γ Ω)
    (hacyc : Ω.BorrowDepAcyclic) (hcc : Ω.ClosedCycles) :
    Reorg D Δ Γ Ω Γ Ω_w ∧ Env.WellFormedAndLive D Δ Γ Ω_w ∧ Ω_w.BorrowDepAcyclic ∧
      Ω_w.ClosedCycles ∧ Ω_w.toBC = Ω.toBC ∧ Ω_w.hidden = Ω.hidden ∧
      Ω_w.anchors = Ω.anchors ∧ Ω_w.curFrame.bindings = Ω.curFrame.bindings ∧
      Env.OuterWrapped Ω Ω_w ∧ Call.FrameTransport Ω.outFrames Ω_w.outFrames ∧
      ∀ (L Φ : Nat → Finset Lifetime) (Ξ : BC.LftCtx), Call.Env.KillCarry D Δ L Φ Ξ Ω Ξ Ω_w := by
  induction hwalk with
  | refl =>
      exact ⟨.refl, hwf, hacyc, hcc, rfl, rfl, rfl, rfl, .refl, Call.FrameTransport.refl _,
        fun _ _ Ξ => Call.Env.KillCarry.refl Ξ _⟩
  | tail _ hstep ih =>
      obtain ⟨hr₁, hwf₁, hacyc₁, hcc₁, ht₁, hh₁, ha₁, hc₁, hO₁, hF₁, hK₁⟩ := ih
      rcases hstep with hstep | hstep
      · obtain ⟨hr₂, hwf₂, hacyc₂, hcc₂, ht₂, hh₂, ha₂, hc₂, hO₂⟩ := hstep.reorg hwf₁ hacyc₁ hcc₁
        refine ⟨hr₁.trans hr₂, hwf₂, hacyc₂, hcc₂, ht₂.trans ht₁, hh₂.trans hh₁, ha₂.trans ha₁,
          hc₂.trans hc₁, hO₁.tail hO₂, hF₁.trans hO₂.frameTransport, fun L Φ Ξ => ?_⟩
        obtain ⟨i, x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, φ, k, τ_b, hk, -, hget, hrK, hw, -,
          -, -, -, -, rfl⟩ := hstep
        exact (hK₁ L Φ Ξ).trans (Call.Env.KillCarry.outerWrap hk
          (π := ⟨i, Q⟩) (.base (by simp [Env.lookup, hget]) hrK.toRead)
          (.base (by simp [Env.lookup, hget]) hw rfl) hh₂ ha₂)
      · obtain ⟨hr₂, hwf₂, hacyc₂, hcc₂, ht₂, hh₂, ha₂, hc₂, hO₂⟩ := hstep.reorg hwf₁ hacyc₁ hcc₁
        exact ⟨hr₁.trans hr₂, hwf₂, hacyc₂, hcc₂, ht₂.trans ht₁, hh₂.trans hh₁, ha₂.trans ha₁,
          hc₂.trans hc₁, hO₁.tail hO₂, hF₁.trans hO₂.frameTransport,
          fun L Φ Ξ => (hK₁ L Φ Ξ).trans (hstep.killCarry hwf₁ hh₂ ha₂ L Φ Ξ)⟩

end BorrowCheck.LLBCA

end
