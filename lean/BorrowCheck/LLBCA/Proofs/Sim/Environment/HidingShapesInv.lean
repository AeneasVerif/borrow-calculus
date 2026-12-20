module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HidingShapesSees
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldLandingKit

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.LLBCA.HidingShapes

/-! # The landing invariants restated with the hiding shapes (rounds m65D, m67D; design, not adopted)

`reports/bc3-wD-m65.md`, corrected after the attack `reports/bc3-atk-ec.md` (round m67D,
`reports/bc3-wD-m67.md`). Additive: nothing here replaces a conjunct of `Env.SimInvariant`.

Design **LL-HS/EC** (hiding shapes at rest in the current frame, realized before a call):
* the hidden clause of `loans_landed` is asked, **in the current frame**, with the hiding-shape
  disjunct (`Value.LandedAtHS_m62D`, read in `Env.hctx Γ Ω`); it then follows from
  `Env.WellFormed` and `Env.HiddenWf` (`Env.loansLandedHS_of_outer_m65D`);
* the clause of the **frames below the current one** keeps `Value.LandedAt`, for hidden subjects
  too; `Env.OuterLoansLandedD`, `Env.DyingOuterLanded`, the give-back slots, P3-X, TCP-S and the
  walk are unchanged;
* `promise_landed` likewise: in the current frame, hidden subjects may be landed by a hiding shape
  read **from the root** (`Value.PromiseLandedHS_m65D`; a shape read within the content is not
  enough, crate PA of `bc3-wD-m65.md`); the frames below keep `Value.PromiseLanded`. Its
  current-frame clause follows from well-formedness **with no residue**
  (`Env.promiseLandedHS_cur_m67D`, the attacker's `promiseLandedHS_cur_noResidue`). The m65
  residue `Env.PromiseAboveBot_m65D` was FALSE as stated (crate PAB2) and is deleted;
* before a call the derivation first *realizes* the hiding shapes above the hidden subjects of
  the current frame (**REAL**, `Env.CallRealize_m67D`, not proved), which gives back the present
  `Env.LoansLanded` (`Env.LoansLandedHS_m65D.toOld`) and `Env.PromiseLandedInv`
  (`Env.PromiseLandedInvHS_m65D.toOld`) for `Env.LoansLanded.callEntry_tuD`. Two corrections of
  `bc3-atk-ec.md` to the m65 text:
  - REAL is a **block-level `Reorg`** run in front of the call statement (the `Reorg` premise of
    `EvalBlock.seqContinue` / `seqExit`, or `callPtr`'s own `Reorg`), i.e. before the operands are
    evaluated. It is **not** a chain inside the call rule: the family `Ωs` of the call rules is the
    family of environments after each operand, and the call rule's only `EnvSubtype` is taken
    after the push and changes the callee frame only;
  - besides the dead-borrow wrap (Subtype-MutableBorrow-Dead-Right, for `deadMut` / `deadRes`) and
    the de-reservation (`FoldResFlip`, for `resAct` / `resDead` / `resGone`), REAL must include a
    **`bot` realization**: the value-level Subtype-Bot at the outermost type-level `⊥` of an
    anchor's field type below an exposed borrow of hidden lifetime or view (crate PAB2: the
    promise half fails without it).

The alternative **LL-HS/T** (the hiding shape transported in the frames below, as sketched in
`reports/bc3-atk-llhs.md`) is stated at the end for the record
(`Env.LoansLandedHST_m65D`, `Env.OuterLoansLandedDHS_m65D`); `bc3-wD-m65.md` explains why it is
not recommended. -/

variable {D : BC.DeclCtx}

/-! ## `loans_landed` -/

/-- **`loans_landed`, restated (LL-HS/EC).** A landing subject of a named binding of the current
    frame whose lifetime is hidden is landed or below a hiding shape of the binding's BC view
    (`Value.LandedAtHS_m62D`, in `Γ^Ω`); a landing subject of a named binding outside the current
    frame whose lifetime is hidden or not frozen is landed (`Value.LandedAt`, as today). -/
def Env.LoansLandedHS_m65D (D : BC.DeclCtx) (Γ : BC.LftCtx) (Ω : Env) : Prop :=
  (∀ (i : Nat) (x : String) (root : Value) (P : PathElems) (α₀ : Lifetime),
    Ω.bindings[i]? = some (.named x, root) → root.LandSubjectAt P α₀ →
    i < Ω.curFrame.bindings.length → α₀ ∈ Ω.hidden →
    root.LandedAtHS_m62D D (Env.hctx Γ Ω) Ω P α₀) ∧
  ∀ (i : Nat) (x : String) (root : Value) (P : PathElems) (α₀ : Lifetime),
    Ω.bindings[i]? = some (.named x, root) → root.LandSubjectAt P α₀ →
    Ω.curFrame.bindings.length ≤ i → (α₀ ∈ Ω.hidden ∨ α₀ ∉ Γ.frozen) →
    root.LandedAt D Ω P α₀

/-- **The hidden subjects of the current frame are realized**: each is landed by a disjunct of
    `Value.LandedAt` (no hiding shape is needed). The target of the call-entry realization pass. -/
def Env.HiddenRealized_m65D (D : BC.DeclCtx) (Ω : Env) : Prop :=
  ∀ (i : Nat) (x : String) (root : Value) (P : PathElems) (α₀ : Lifetime),
    Ω.bindings[i]? = some (.named x, root) → root.LandSubjectAt P α₀ →
    i < Ω.curFrame.bindings.length → α₀ ∈ Ω.hidden → root.LandedAt D Ω P α₀

/-- The present `loans_landed` gives the restated one. -/
theorem Env.LoansLanded.toHS_m65D {Γ : BC.LftCtx} {Ω : Env} (h : Env.LoansLanded D Γ Ω) :
    Env.LoansLandedHS_m65D D Γ Ω :=
  ⟨fun i x root P α₀ hb hs _ hh => .inl (h i x root P α₀ hb hs (.inl hh)),
    fun i x root P α₀ hb hs ho hc => by
      rcases hc with hh | hf
      · exact h i x root P α₀ hb hs (.inl hh)
      · exact h i x root P α₀ hb hs (.inr ⟨ho, hf⟩)⟩

/-- **After the realization pass the present `loans_landed` holds** (what
    `Env.LoansLanded.callEntry_tuD` consumes at a call). -/
theorem Env.LoansLandedHS_m65D.toOld {Γ : BC.LftCtx} {Ω : Env}
    (h : Env.LoansLandedHS_m65D D Γ Ω) (hr : Env.HiddenRealized_m65D D Ω) :
    Env.LoansLanded D Γ Ω := by
  intro i x root P α₀ hb hs hc
  by_cases hi : i < Ω.curFrame.bindings.length
  · rcases hc with hh | ⟨ho, -⟩
    · exact hr i x root P α₀ hb hs hi hh
    · omega
  · have ho : Ω.curFrame.bindings.length ≤ i := Nat.le_of_not_lt hi
    rcases hc with hh | ⟨-, hf⟩
    · exact h.2 i x root P α₀ hb hs ho (.inl hh)
    · exact h.2 i x root P α₀ hb hs ho (.inr hf)

/-- The clause of the frames below the current one, alone (the part of
    `Env.LoansLandedHS_m65D` that is carried). -/
def Env.OuterLanded_m65D (D : BC.DeclCtx) (Γ : BC.LftCtx) (Ω : Env) : Prop :=
  ∀ (i : Nat) (x : String) (root : Value) (P : PathElems) (α₀ : Lifetime),
    Ω.bindings[i]? = some (.named x, root) → root.LandSubjectAt P α₀ →
    Ω.curFrame.bindings.length ≤ i → (α₀ ∈ Ω.hidden ∨ α₀ ∉ Γ.frozen) →
    root.LandedAt D Ω P α₀

/-- **The restated `loans_landed` from well-formedness and the clause of the frames below.** The
    current-frame clause is `Env.loansLandedHidden_m62D`, which needs no hypothesis since round
    m67D (H1 `AdtFieldsMono_m61D` discharged, H2 `Env.SeesHiddenLanded_m62D` proved:
    `Env.seesHiddenLanded_m67D`). So a step only has to transport `Env.OuterLanded_m65D`. -/
theorem Env.loansLandedHS_of_outer_m65D {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {ad : Bool}
    (hwf : Env.WellFormed D Δ Γ Ω ad)
    (hhw : Env.HiddenWf Γ Ω)
    (hup : Env.UpWf Γ Ω)
    (ho : Env.OuterLanded_m65D D Γ Ω) : Env.LoansLandedHS_m65D D Γ Ω :=
  ⟨fun _ _ _ _ _ hb hs _ hh => Env.loansLandedHidden_m62D hwf hhw hup hb hs hh, ho⟩

/-- No frame below the current one: the restated `loans_landed` is a consequence of
    well-formedness (top-level function bodies). -/
theorem Env.loansLandedHS_of_noOuter_m65D {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {ad : Bool}
    (hwf : Env.WellFormed D Δ Γ Ω ad)
    (hhw : Env.HiddenWf Γ Ω)
    (hup : Env.UpWf Γ Ω)
    (hno : Ω.bindings.length ≤ Ω.curFrame.bindings.length) : Env.LoansLandedHS_m65D D Γ Ω :=
  Env.loansLandedHS_of_outer_m65D hwf hhw hup fun i _ _ _ _ hb _ ho _ => by
    have hlt : i < Ω.bindings.length := (List.getElem?_eq_some_iff.mp hb).1
    omega

/-! ## `promise_landed` -/

/-- **Promise landing with the hiding-shape disjunct, read from the root**: the content subject at
    `X` of the borrow at `S` is promise-landed (`Value.PromiseLanded`) or its root path
    `S ++ deref :: X` passes a hiding shape of the root's BC view. The shape may lie above the
    borrow: a shape read within the content `w` only is not enough (crate PA). -/
def Value.PromiseLandedHS_m65D (D : BC.DeclCtx) (Γh : BC.LftCtx) (E : Env) (root : Value)
    (S : PathElems) (w : Value) (τ_p : BC.Ty) (X : PathElems) (a : Lifetime) : Prop :=
  Value.PromiseLanded D E root S w τ_p X a ∨ root.HidBelow_m62D D Γh (S ++ .deref :: X)

/-- **`promise_landed`, restated (LL-HS/EC).** In the current frame, a borrow of hidden initial
    lifetime or view on an exposed position has each content subject of a hidden lifetime
    promise-landed or below a hiding shape read from the root; outside the current frame the
    present clause is kept. -/
def Env.PromiseLandedInvHS_m65D (D : BC.DeclCtx) (Γ : BC.LftCtx) (Ω : Env) : Prop :=
  (∀ (i : Nat) (x : String) (root : Value) (S : PathElems) (ℓ : LoanId) (α₀ : Lifetime)
    (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value) (X : PathElems) (a : Lifetime),
    Ω.bindings[i]? = some (.named x, root) → Read root S (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
    i < Ω.curFrame.bindings.length → (α₀ ∈ Ω.hidden ∨ ∃ b, α = some b ∧ b ∈ Ω.hidden) →
    root.ExposedMB D S → w.LandSubjectAt X a → a ∈ Ω.hidden →
    Value.PromiseLandedHS_m65D D (Env.hctx Γ Ω) Ω root S w τ_p X a) ∧
  ∀ (i : Nat) (x : String) (root : Value) (S : PathElems) (ℓ : LoanId) (α₀ : Lifetime)
    (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value) (X : PathElems) (a : Lifetime),
    Ω.bindings[i]? = some (.named x, root) → Read root S (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
    Ω.curFrame.bindings.length ≤ i → Env.PromiseSubject Γ Ω i α₀ α → root.ExposedMB D S →
    w.LandSubjectAt X a → (a ∈ Ω.hidden ∨ a ∉ Γ.frozen) →
    Value.PromiseLanded D Ω root S w τ_p X a

/-- **The hidden promise subjects of the current frame are realized** (the second target of the
    call-entry realization pass). -/
def Env.PromiseRealized_m65D (D : BC.DeclCtx) (Ω : Env) : Prop :=
  ∀ (i : Nat) (x : String) (root : Value) (S : PathElems) (ℓ : LoanId) (α₀ : Lifetime)
    (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value) (X : PathElems) (a : Lifetime),
    Ω.bindings[i]? = some (.named x, root) → Read root S (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
    i < Ω.curFrame.bindings.length → (α₀ ∈ Ω.hidden ∨ ∃ b, α = some b ∧ b ∈ Ω.hidden) →
    root.ExposedMB D S → w.LandSubjectAt X a → a ∈ Ω.hidden →
    Value.PromiseLanded D Ω root S w τ_p X a

/-- The present `promise_landed` gives the restated one. -/
theorem Env.PromiseLandedInv.toHS_m65D {Γ : BC.LftCtx} {Ω : Env}
    (h : Env.PromiseLandedInv D Γ Ω) : Env.PromiseLandedInvHS_m65D D Γ Ω :=
  ⟨fun i x root S ℓ α₀ α τ_p_0 τ_p w X a hb hr _ hs hx hl ha =>
      .inl (h i x root S ℓ α₀ α τ_p_0 τ_p w X a hb hr (.inl hs) hx hl (.inl ha)),
    fun i x root S ℓ α₀ α τ_p_0 τ_p w X a hb hr ho hs hx hl ha => by
      rcases ha with hh | hf
      · exact h i x root S ℓ α₀ α τ_p_0 τ_p w X a hb hr hs hx hl (.inl hh)
      · exact h i x root S ℓ α₀ α τ_p_0 τ_p w X a hb hr hs hx hl (.inr ⟨ho, hf⟩)⟩

/-- **After the realization pass the present `promise_landed` holds.** -/
theorem Env.PromiseLandedInvHS_m65D.toOld {Γ : BC.LftCtx} {Ω : Env}
    (h : Env.PromiseLandedInvHS_m65D D Γ Ω) (hr : Env.PromiseRealized_m65D D Ω) :
    Env.PromiseLandedInv D Γ Ω := by
  intro i x root S ℓ α₀ α τ_p_0 τ_p w X a hb hrd hs hx hl ha
  by_cases hi : i < Ω.curFrame.bindings.length
  · have hah : a ∈ Ω.hidden := by
      rcases ha with hh | ⟨ho, -⟩
      · exact hh
      · omega
    have hsh : α₀ ∈ Ω.hidden ∨ ∃ b, α = some b ∧ b ∈ Ω.hidden := by
      rcases hs with hh | ⟨ho, -⟩
      · exact hh
      · omega
    exact hr i x root S ℓ α₀ α τ_p_0 τ_p w X a hb hrd hi hsh hx hl hah
  · have ho : Ω.curFrame.bindings.length ≤ i := Nat.le_of_not_lt hi
    have ha' : a ∈ Ω.hidden ∨ a ∉ Γ.frozen := by
      rcases ha with hh | ⟨-, hf⟩
      · exact .inl hh
      · exact .inr hf
    exact h.2 i x root S ℓ α₀ α τ_p_0 τ_p w X a hb hrd ho hs hx hl ha'

/-- **Promise landing from the root's landing, with the hiding shapes**: the split of
    `Value.PromiseLanded.of_landed_m56D`, the hiding-shape case kept as it is. The case left is
    the same as today's: a `⊥` reached from an anchor above the borrow (`habove`), which is not
    always promise-landed (crate PAB2 of `bc3-atk-ec.md`); the current-frame clause is therefore
    derived by `Env.promiseLandedHS_cur_m67D`, not through this lemma. -/
theorem Value.PromiseLandedHS_m65D.of_landedHS {Γh : BC.LftCtx} {E : Env} {r w : Value}
    {S X : PathElems} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty}
    {a : Lifetime} (hrS : Read r S (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) (hexp : r.ExposedMB D S)
    (hL : r.LandedAtHS_m62D D Γh E (S ++ .deref :: X) a)
    (habove : r.BelowBotD D (S ++ .deref :: X) → ¬ w.BelowBotD D X →
      Value.PromiseLanded D E r S w τ_p X a) :
    Value.PromiseLandedHS_m65D D Γh E r S w τ_p X a := by
  rcases hL with hl | hh
  · exact .inl (Value.PromiseLanded.of_landed_m56D hrS hexp hl habove)
  · exact .inr hh

/-- **The current-frame clause of the restated `promise_landed` from well-formedness, with no
    residue** (round m67D; the kernel-checked lemma `promiseLandedHS_cur_noResidue` of
    `reports/bc3-atk-ec.md`, ported). Off the folded spine or in activated content the subject is
    promise-landed (`Value.PromiseLanded.of_lite_m20`); otherwise the value bridge
    `Value.landSubject_seesOrHid_m62D` gives either `Sees_m61D` (then `Env.seesHiddenLanded_m67D`
    gives the hiding-chain disjunct of `Value.PromiseLanded`) or `HidAt_m61D` on the root path (the
    root-relative disjunct). No hypothesis (H1, H2 of `reports/bc3-wD-m65.md` are discharged in
    round m67D).

    It replaces the m65 derivation through `Value.LandedAt`, which needed the residue
    `Env.PromiseAboveBot_m65D` (a `⊥` reached from an anchor above the borrow). That residue was
    FALSE as stated (crate PAB2, `bc3-atk-ec.md` checkpoint 2) and is deleted. The statement does
    not need the borrow to be of the current frame or of hidden lifetime; the current-frame clause
    of `Env.PromiseLandedInvHS_m65D` is its instance (`Env.promiseLandedInvHS_cur_m67D`). -/
theorem Env.promiseLandedHS_cur_m67D {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {ad : Bool}
    (hwf : Env.WellFormed D Δ Γ Ω ad)
    (hhw : Env.HiddenWf Γ Ω)
    (hup : Env.UpWf Γ Ω)
    {i : Nat} {x : String} {root : Value} {S : PathElems}
    {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    {X : PathElems} {a : Lifetime} (hb : Ω.bindings[i]? = some (.named x, root))
    (hrS : Read root S (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) (hexp : root.ExposedMB D S)
    (hlX : w.LandSubjectAt X a) (ha : a ∈ Ω.hidden) :
    Value.PromiseLandedHS_m65D D (Env.hctx Γ Ω) Ω root S w τ_p X a := by
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hb
  have hlr : root.LandSubjectAt (S ++ .deref :: X) a := by
    obtain ⟨y, hy, hyn⟩ := Value.LandSubjectAt.split_tuD hlX
    exact Value.LandSubjectAt.of_read_tuD (by simpa using (Read.mb_content_m20 hrS).append hy) hyn
  by_cases hsp : root.FoldedSpineAlong (S ++ .deref :: X)
  · by_cases harl : root.InArlArbContent (S ++ .deref :: X)
    · exact .inl (Value.PromiseLanded.of_lite_m20 hrS hexp (.inr harl))
    · obtain ⟨π, u, hπ, hn, hs | hh⟩ :=
        Value.landSubject_seesOrHid_m62D hwf.declsWf (hwf.bindingsWf _ hmem) (hhw.2.2.2 _ root hmem)
          hlr hsp harl (BC.Ctx.Le.refl _)
      · exact .inl (.inr (.inr (.inr (.inr (Env.seesHiddenLanded_m67D (D := D) hhw hup i x root u _ π a hb hπ hn ha hs)))))
      · exact .inr ⟨π, u, hπ, hh⟩
  · exact .inl (Value.PromiseLanded.of_lite_m20 hrS hexp (.inl hsp))

/-- **The current-frame clause of `Env.PromiseLandedInvHS_m65D` is a consequence of
    well-formedness** (no residue, no hypothesis). -/
theorem Env.promiseLandedInvHS_cur_m67D {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {ad : Bool}
    (hwf : Env.WellFormed D Δ Γ Ω ad)
    (hhw : Env.HiddenWf Γ Ω)
    (hup : Env.UpWf Γ Ω) :
    ∀ (i : Nat) (x : String) (root : Value) (S : PathElems) (ℓ : LoanId) (α₀ : Lifetime)
      (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value) (X : PathElems) (a : Lifetime),
      Ω.bindings[i]? = some (.named x, root) → Read root S (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
      i < Ω.curFrame.bindings.length → (α₀ ∈ Ω.hidden ∨ ∃ b, α = some b ∧ b ∈ Ω.hidden) →
      root.ExposedMB D S → w.LandSubjectAt X a → a ∈ Ω.hidden →
      Value.PromiseLandedHS_m65D D (Env.hctx Γ Ω) Ω root S w τ_p X a :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ hb hrS _ _ hexp hlX ha =>
    Env.promiseLandedHS_cur_m67D hwf hhw hup hb hrS hexp hlX ha

/-- **The restated `promise_landed` from well-formedness and the clause of the frames below**
    (the promise twin of `Env.loansLandedHS_of_outer_m65D`). -/
theorem Env.promiseLandedInvHS_of_outer_m67D {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    {ad : Bool} (hwf : Env.WellFormed D Δ Γ Ω ad)
    (hhw : Env.HiddenWf Γ Ω)
    (hup : Env.UpWf Γ Ω)
    (ho : ∀ (i : Nat) (x : String) (root : Value) (S : PathElems) (ℓ : LoanId) (α₀ : Lifetime)
      (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value) (X : PathElems) (a : Lifetime),
      Ω.bindings[i]? = some (.named x, root) → Read root S (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
      Ω.curFrame.bindings.length ≤ i → Env.PromiseSubject Γ Ω i α₀ α → root.ExposedMB D S →
      w.LandSubjectAt X a → (a ∈ Ω.hidden ∨ a ∉ Γ.frozen) →
      Value.PromiseLanded D Ω root S w τ_p X a) :
    Env.PromiseLandedInvHS_m65D D Γ Ω :=
  ⟨Env.promiseLandedInvHS_cur_m67D hwf hhw hup, ho⟩

/-! ## REAL, the realization before a call (statement only) -/

/-- **REAL (statement only; not proved, not used).** From a state of the current frame, a
    block-level reorganization (the `Reorg` premise in front of a call statement, see the module
    docstring) reaches a state in which the hidden landing subjects and the hidden promise
    subjects of the current frame are realized, i.e. landed without a hiding shape. The
    realization steps are Reorg-Subtype steps whose value-level rules are the images of the shapes'
    BC rules: Subtype-MutableBorrow-Dead-Right (`deadMut`, `deadRes`), the de-reservation of
    `FoldResFlip` (`resAct`, `resDead`, `resGone`) and Subtype-Bot (`bot`, needed by the promise
    half, crate PAB2).

    What the simulation additionally owes at the realized state, and what this statement leaves
    out: `sim_inv` (in particular P3-X across the dead-borrow wrap, the residue `hXp` of
    `runtime_fold_framed`) and a BC environment related to the source's. Verdict: UNKNOWN
    (TRUE-argued per rule, `bc3-wD-m65.md` attack 7; not refuted by `bc3-atk-ec.md`). -/
def Env.CallRealize_m67D (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env) : Prop :=
  ∃ (Γ' : BC.LftCtx) (Ω' : Env), Reorg D Δ Γ Ω Γ' Ω' ∧
    Env.HiddenRealized_m65D D Ω' ∧ Env.PromiseRealized_m65D D Ω'

/-! ## Held twins -/

/-- **`held_loans_landed`, restated**: a landing subject of a held value whose lifetime is hidden
    is landed relative to the held root or below a hiding shape of the held value's BC view. -/
def Env.HeldLoansLandedHS_m65D (D : BC.DeclCtx) (Γ : BC.LftCtx) (held : List Value)
    (Ω : Env) : Prop :=
  ∀ (k : Nat) (v : Value) (P : PathElems) (α₀ : Lifetime),
    held[k]? = some v → v.LandSubjectAt P α₀ → α₀ ∈ (Env.consAnonList held Ω).hidden →
    v.LandedAtHS_m62D D (Env.hctx Γ (Env.consAnonList held Ω)) (Env.consAnonList held Ω) P α₀

/-- **`held_promise_landed`, restated** (hiding shape read from the held root). -/
def Env.HeldPromiseLandedHS_m65D (D : BC.DeclCtx) (Γ : BC.LftCtx) (held : List Value)
    (Ω : Env) : Prop :=
  ∀ (k : Nat) (v : Value) (S : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
    (τ_p_0 τ_p : BC.Ty) (w : Value) (X : PathElems) (a : Lifetime),
    held[k]? = some v → Read v S (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
    (α₀ ∈ (Env.consAnonList held Ω).hidden ∨
      ∃ b, α = some b ∧ b ∈ (Env.consAnonList held Ω).hidden) →
    v.ExposedMB D S → w.LandSubjectAt X a → a ∈ (Env.consAnonList held Ω).hidden →
    Value.PromiseLandedHS_m65D D (Env.hctx Γ (Env.consAnonList held Ω))
      (Env.consAnonList held Ω) v S w τ_p X a

/-- The present held clauses give the restated ones. -/
theorem Env.HeldLoansLanded.toHS_m65D {Γ : BC.LftCtx} {held : List Value} {Ω : Env}
    (h : Env.HeldLoansLanded D held Ω) : Env.HeldLoansLandedHS_m65D D Γ held Ω :=
  fun k v P α₀ hk hs hh => .inl (h k v P α₀ hk hs hh)

theorem Env.HeldPromiseLanded.toHS_m65D {Γ : BC.LftCtx} {held : List Value} {Ω : Env}
    (h : Env.HeldPromiseLanded D held Ω) : Env.HeldPromiseLandedHS_m65D D Γ held Ω :=
  fun k v S ℓ α₀ α τ_p_0 τ_p w X a hk hr hs hx hl ha =>
    .inl (h k v S ℓ α₀ α τ_p_0 τ_p w X a hk hr hs hx hl ha)

/-- No held value: the restated held clauses are vacuous. -/
theorem Env.HeldLoansLandedHS_m65D.nil (D : BC.DeclCtx) (Γ : BC.LftCtx) (Ω : Env) :
    Env.HeldLoansLandedHS_m65D D Γ [] Ω :=
  fun _ _ _ _ h => by simp at h

/-! ## The alternative LL-HS/T (hiding shapes transported in the frames below; not recommended) -/

/-- **`loans_landed` with the hiding-shape disjunct in both clauses** (LL-HS/T, the extension
    sketched in `reports/bc3-atk-llhs.md`). Its clause for the frames below is not a consequence
    of well-formedness for a subject a callee revealed; it has to be transported. -/
def Env.LoansLandedHST_m65D (D : BC.DeclCtx) (Γ : BC.LftCtx) (Ω : Env) : Prop :=
  ∀ (i : Nat) (x : String) (root : Value) (P : PathElems) (α₀ : Lifetime),
    Ω.bindings[i]? = some (.named x, root) → root.LandSubjectAt P α₀ →
    (α₀ ∈ Ω.hidden ∨ (Ω.curFrame.bindings.length ≤ i ∧ α₀ ∉ Γ.frozen)) →
    root.LandedAtHS_m62D D (Env.hctx Γ Ω) Ω P α₀

/-- **Per-depth landing with the hiding-shape disjunct** (LL-HS/T), the shape read in `Γh` (the
    hidden-closed context of the whole environment at the use site). -/
def Env.OuterLoansLandedDHS_m65D (D : BC.DeclCtx) (Γh : BC.LftCtx)
    (Φ : Nat → Finset Lifetime) (Ω : Env) : Prop :=
  ∀ (k : Nat) (π : Path) (x : String) (root : Value) (α₀ : Lifetime),
    (Env.outFrames^[k] Ω).OutsideCurFrame π →
    (Env.outFrames^[k] Ω).bindings[π.pos]? = some (.named x, root) →
    root.LandSubjectAt π.projs α₀ → α₀ ∉ Φ k → root.LandedAtHS_m62D D Γh Ω π.projs α₀

/-- **A give-back slot under LL-HS/T**: landed chain-free (the three disjuncts of
    `Value.LandedFreeD`) or below a hiding shape. Arrivals below a slot of the last kind stay
    exposed (`Value.ExposedMB` is unchanged). -/
def Value.LandedFreeHS_m65D (D : BC.DeclCtx) (Γh : BC.LftCtx) (root : Value)
    (P : PathElems) : Prop :=
  (¬ root.FoldedSpineAlong P ∨ root.BelowBotD D P ∨ root.InArlArbContent P) ∨
    root.HidBelow_m62D D Γh P

/-- LL-HS/EC is stronger than LL-HS/T. -/
theorem Env.LoansLandedHS_m65D.toT {Γ : BC.LftCtx} {Ω : Env}
    (h : Env.LoansLandedHS_m65D D Γ Ω) : Env.LoansLandedHST_m65D D Γ Ω := by
  intro i x root P α₀ hb hs hc
  by_cases hi : i < Ω.curFrame.bindings.length
  · rcases hc with hh | ⟨ho, -⟩
    · exact h.1 i x root P α₀ hb hs hi hh
    · omega
  · have ho : Ω.curFrame.bindings.length ≤ i := Nat.le_of_not_lt hi
    rcases hc with hh | ⟨-, hf⟩
    · exact .inl (h.2 i x root P α₀ hb hs ho (.inl hh))
    · exact .inl (h.2 i x root P α₀ hb hs ho (.inr hf))

end BorrowCheck.LLBCA

end
