module

public import BorrowCheck.BC.Proofs.StructPathInv
public import BorrowCheck.LLBCA.Proofs.Typing.BotRegionPin
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.WrapWalkEnv
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.FoldedFieldsAtEmpty
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HiddenTransport
public import BorrowCheck.LLBCA.Proofs.StrongToWeak

/-!
# Path inversion: the typing of a sub-value below a folded field (library lemma)

`reports/bc3-w3-carry-run554.md` Checkpoint 8. A sub-value `u` of a binding has no typing of its
own: BC sees a folded value only through its header, so the only typing source below a fold is
the field typing of the innermost folded value `K` crossed on the path (`Value.WellFormed`'s ADT
clause: `HasType (Γ.killOpt ζ) Α vs[k] τf[k]`). Below the field, the path to `u` is structural
(boxes, tuples, constructor values, mutable-borrow currents: `Value.StructAlong`), the BC view of
the field reads `u.toBC` there (`Read.structAt_toBC`), and BC's trans-free structural inversion
(`BC.SubtypeTF.structPath_inv`) gives `u`'s typing against the image of the field type, or the
field type leaves the structural heads strictly above `u` (a `⊥`, a loan, a header).

* **`Value.foldPathInversion`** — any well-formed folded value, field context `Γ.killOpt ζ`, at the
  index of the fold's well-formedness;
* **`Value.foldPathInversion_empty`** — the same at index `∅`, from the field typing at `∅`
  (`Value.FoldedFieldsLocal`, R10.3), or from a fold index all of whose members are dead;
* **`Env.pathInversion`** — the stable entry point for a binding of `Ω` in `Γ^Ω`: a folded value
  read along a `⊥`-free path has no anchor (`hidden_wf`), so the field context is `Γ^Ω` itself
  (the anchor-closed context, `Value.AnchorClosed.extend_eq`, is trivial there); the index is
  `Value.alphaAt Γ^Ω ∅ root Q`;
* **`Env.pathInversion_empty`** — the same at index `∅`.

The continuation through a reserved loan's current (loan contents) is
`BC.SubtypeTF.resLoan_future_inv` (`PathInversionDemote.lean`). Proof-only; no rule changed.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx} {Δ : TyVarCtx}

/-- **Structural inversion of an LLBCα typing**: from `HasType Θ Α c τ`, a structural path `R` of
    `c` reading `u` gives `u`'s typing against `τ`'s image at `R` (index `alphaS`), with the
    replacement congruence, or `τ` leaves the structural heads strictly above `u`. -/
theorem HasType.structPathInv (hD : D.WellFormed) {Θ : BC.LftCtx} {Α : BC.LftSet} {c u : Value}
    {τ : BC.Ty} {R : PathElems} (h : HasType D Δ Θ Α c τ)
    (hwfc : c.toBC.WellFormed D Δ.toBC) (hR : c.StructAlong R) (hru : Read c R u) :
    BC.SubtypeTF.StructPathInv D Δ.toBC Θ Α c.toBC τ (PathElems.toBCS R) u.toBC :=
  BC.SubtypeTF.structPath_inv (Read.structAt_toBC hru hR) hwfc (h.toTransFree hD hwfc)

/-- **Path inversion below a folded field** (any well-formed folded value): the field `k` is typed
    against its declared type in the field context `Γ.killOpt ζ` at the fold's index `Α`, and a
    structural path `R` of the field reading `u` inverts it (`HasType.structPathInv`). -/
theorem Value.foldPathInversion (hD : D.WellFormed) {Γ : BC.LftCtx} {Α : BC.LftSet} {ad : Bool}
    {T : String} {n : Nat} {αs : List (Option Lifetime)} {θ₀ : BC.Ty} {τs : List BC.Ty}
    {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool}
    (hwfK : (Value.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ).WellFormed D Δ Γ Α ad)
    {T_d : BC.TypeDecl} (hT : D.HasTypeDecl T T_d) {k : Nat} (hk : k < vs.length)
    (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length) {R : PathElems} {u : Value}
    (hR : vs[k].StructAlong R) (hru : Read vs[k] R u) :
    vs[k].WellFormed D Δ Γ Α ad ∧
      HasType D Δ (Γ.killOpt ζ) Α vs[k] (T_d.fieldTypesExists n αs τs (ηs.map some))[k] ∧
      BC.SubtypeTF.StructPathInv D Δ.toBC (Γ.killOpt ζ) Α vs[k].toBC
        (T_d.fieldTypesExists n αs τs (ηs.map some))[k] (PathElems.toBCS R) u.toBC := by
  obtain ⟨hwff, hfield⟩ := hwfK.foldedField hk
  obtain ⟨-, hty⟩ := hfield T_d hT hk'
  exact ⟨hwff, hty, hty.structPathInv hD ((hwff.weak hD).toBCWF) hR hru⟩

/-- The field typing of a folded value at index `∅`: from the R10.3 node fact
    (`Value.FoldedFieldsLocal`), or from the well-formedness index when all its members are dead
    in the field context (`BC.Subtype.to_empty_alpha`). -/
theorem Value.foldFieldTyping_empty {Γ : BC.LftCtx} {Α : BC.LftSet} {ad : Bool}
    {T : String} {n : Nat} {αs : List (Option Lifetime)} {θ₀ : BC.Ty} {τs : List BC.Ty}
    {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool}
    (hwfK : (Value.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ).WellFormed D Δ Γ Α ad)
    (hsrc : (Value.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ).FoldedFieldsLocal D Δ Γ ∨
      ∀ β ∈ Α, BC.LftDead (Γ.killOpt ζ) β)
    {T_d : BC.TypeDecl} (hT : D.HasTypeDecl T T_d) {k : Nat} (hk : k < vs.length)
    (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length) :
    HasType D Δ (Γ.killOpt ζ) ∅ vs[k] (T_d.fieldTypesExists n αs τs (ηs.map some))[k] := by
  rcases hsrc with hloc | hdead
  · exact hloc T n αs θ₀ τs vs ηs ζ φ T_d rfl hT k hk hk'
  · obtain ⟨-, hfield⟩ := hwfK.foldedField hk
    exact BC.Subtype.to_empty_alpha (hfield T_d hT hk').2 hdead

/-- **Path inversion below a folded field at index `∅`**: as `Value.foldPathInversion`, from the
    field typing at `∅` (`Value.foldFieldTyping_empty`); the image index stays `∅`
    (`BC.Ty.alphaS_empty`). -/
theorem Value.foldPathInversion_empty (hD : D.WellFormed) {Γ : BC.LftCtx} {Α : BC.LftSet}
    {ad : Bool} {T : String} {n : Nat} {αs : List (Option Lifetime)} {θ₀ : BC.Ty}
    {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool}
    (hwfK : (Value.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ).WellFormed D Δ Γ Α ad)
    (hsrc : (Value.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ).FoldedFieldsLocal D Δ Γ ∨
      ∀ β ∈ Α, BC.LftDead (Γ.killOpt ζ) β)
    {T_d : BC.TypeDecl} (hT : D.HasTypeDecl T T_d) {k : Nat} (hk : k < vs.length)
    (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length) {R : PathElems} {u : Value}
    (hR : vs[k].StructAlong R) (hru : Read vs[k] R u) :
    HasType D Δ (Γ.killOpt ζ) ∅ vs[k] (T_d.fieldTypesExists n αs τs (ηs.map some))[k] ∧
      ((∃ τu, BC.Ty.StructAt (T_d.fieldTypesExists n αs τs (ηs.map some))[k] (PathElems.toBCS R) τu ∧
          BC.SubtypeTF D Δ.toBC (Γ.killOpt ζ) ∅ u.toBC τu ∧
          ∀ w σ', BC.Ty.ReplaceAt vs[k].toBC (PathElems.toBCS R) u.toBC w σ' →
            BC.SubtypeTF D Δ.toBC (Γ.killOpt ζ) ∅ w τu →
            BC.SubtypeTF D Δ.toBC (Γ.killOpt ζ) ∅ σ' (T_d.fieldTypesExists n αs τs (ηs.map some))[k]) ∨
        (∃ Q₁ e Q₂ τ₁, PathElems.toBCS R = Q₁ ++ e :: Q₂ ∧
          BC.Ty.StructAt (T_d.fieldTypesExists n αs τs (ηs.map some))[k] Q₁ τ₁ ∧ ¬ τ₁.StructHead) ∨
        BC.SubtypeTF.DeadRightAlong D Δ.toBC (Γ.killOpt ζ) ∅ vs[k].toBC
          (T_d.fieldTypesExists n αs τs (ηs.map some))[k] (PathElems.toBCS R)) := by
  have hty := Value.foldFieldTyping_empty hwfK hsrc hT hk hk'
  obtain ⟨hwff, -⟩ := hwfK.foldedField hk
  refine ⟨hty, ?_⟩
  rcases hty.structPathInv hD ((hwff.weak hD).toBCWF) hR hru with
    ⟨τu, hst, hsub, hc⟩ | hout
  · rw [BC.Ty.alphaS_empty] at hsub hc
    exact .inl ⟨τu, hst, hsub, hc⟩
  · exact .inr hout

/-- A folded value read in a binding of `Ω` along a `⊥`-free path has no anchor (`hidden_wf`):
    its field context `Γ.killOpt ζ` is the context itself. -/
theorem Env.fold_anchor_none {Γ : BC.LftCtx} {Ω : Env} (hhw : Env.HiddenWf Γ Ω) {i : Nat}
    {b : Binder} {root : Value} (hget : Ω.bindings[i]? = some (b, root)) {Q : PathElems}
    (hbot : PathElem.bot ∉ Q) {T : String} {n : Nat} {cons : Bool} {hdr : Option AdtHeader}
    {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool}
    (hrK : Read root Q (.adt T n cons hdr τs vs ηs ζ φ)) : ζ = none := by
  have hah := hrK.anchorsHidden hbot (hhw.2.2.2 b root (List.mem_of_getElem? hget))
  exact hah.1

/-- **Path inversion in `Γ^Ω`** (the stable entry point, R10.3/KI-d): in a binding of `Ω` read
    along a `⊥`-free path `Q` to a folded value `K` (header `(αs, θ₀)`), the field `k` is typed in
    `Γ^Ω` itself (no anchor) at the index `Value.alphaAt Γ^Ω ∅ root Q` of its position, and a
    structural path `R` of the field reading `u` inverts it: `u`'s BC view is below the image of
    the declared field type at `R`, with the replacement congruence, or the field type leaves the
    structural heads strictly above `u`. -/
theorem Env.pathInversion (hD : D.WellFormed) {Γ : BC.LftCtx} {Ω : Env}
    (hhw : Env.HiddenWf Γ Ω) {i : Nat} {b : Binder} {root : Value}
    (hget : Ω.bindings[i]? = some (b, root)) {ad : Bool}
    (hwf : root.WellFormed D Δ (Env.hctx Γ Ω) ∅ ad) {Q : PathElems} (hbot : PathElem.bot ∉ Q)
    {T : String} {n : Nat} {αs : List (Option Lifetime)} {θ₀ : BC.Ty} {τs : List BC.Ty}
    {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool}
    (hrK : Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ))
    {T_d : BC.TypeDecl} (hT : D.HasTypeDecl T T_d) {k : Nat} (hk : k < vs.length)
    (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length) {R : PathElems} {u : Value}
    (hR : vs[k].StructAlong R) (hru : Read vs[k] R u) :
    ζ = none ∧
      vs[k].WellFormed D Δ (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) true ∧
      HasType D Δ (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) vs[k]
        (T_d.fieldTypesExists n αs τs (ηs.map some))[k] ∧
      BC.SubtypeTF.StructPathInv D Δ.toBC (Env.hctx Γ Ω)
        (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) vs[k].toBC (T_d.fieldTypesExists n αs τs (ηs.map some))[k]
        (PathElems.toBCS R) u.toBC := by
  have hζ := Env.fold_anchor_none hhw hget hbot hrK
  subst hζ
  have hwfK := hwf.read_at hrK
  have hkill : (Env.hctx Γ Ω).killOpt none = Env.hctx Γ Ω := BC.LftCtx.kill_eq_of_dead (.emptyDead rfl)
  obtain ⟨hwff, hty, hinv⟩ := Value.foldPathInversion hD hwfK hT hk hk' hR hru
  rw [hkill] at hty hinv
  exact ⟨rfl, hwff, hty, hinv⟩

/-- **Path inversion in `Γ^Ω` at index `∅`**: `Env.pathInversion` from the field typing at `∅`
    of `K` (the R10.3 node fact `Value.FoldedFieldsLocal`, e.g. from the carry
    `Env.FoldedFieldsAtEmpty`), or from a position index all of whose members are dead. -/
theorem Env.pathInversion_empty (hD : D.WellFormed) {Γ : BC.LftCtx} {Ω : Env}
    (hhw : Env.HiddenWf Γ Ω) {i : Nat} {b : Binder} {root : Value}
    (hget : Ω.bindings[i]? = some (b, root)) {ad : Bool}
    (hwf : root.WellFormed D Δ (Env.hctx Γ Ω) ∅ ad) {Q : PathElems} (hbot : PathElem.bot ∉ Q)
    {T : String} {n : Nat} {αs : List (Option Lifetime)} {θ₀ : BC.Ty} {τs : List BC.Ty}
    {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool}
    (hrK : Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ))
    (hsrc : (Value.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ).FoldedFieldsLocal D Δ
        (Env.hctx Γ Ω) ∨
      ∀ β ∈ Value.alphaAt (Env.hctx Γ Ω) ∅ root Q, BC.LftDead (Env.hctx Γ Ω) β)
    {T_d : BC.TypeDecl} (hT : D.HasTypeDecl T T_d) {k : Nat} (hk : k < vs.length)
    (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length) {R : PathElems} {u : Value}
    (hR : vs[k].StructAlong R) (hru : Read vs[k] R u) :
    ζ = none ∧ HasType D Δ (Env.hctx Γ Ω) ∅ vs[k] (T_d.fieldTypesExists n αs τs (ηs.map some))[k] ∧
      ((∃ τu, BC.Ty.StructAt (T_d.fieldTypesExists n αs τs (ηs.map some))[k] (PathElems.toBCS R) τu ∧
          BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) ∅ u.toBC τu ∧
          ∀ w σ', BC.Ty.ReplaceAt vs[k].toBC (PathElems.toBCS R) u.toBC w σ' →
            BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) ∅ w τu →
            BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) ∅ σ' (T_d.fieldTypesExists n αs τs (ηs.map some))[k]) ∨
        (∃ Q₁ e Q₂ τ₁, PathElems.toBCS R = Q₁ ++ e :: Q₂ ∧
          BC.Ty.StructAt (T_d.fieldTypesExists n αs τs (ηs.map some))[k] Q₁ τ₁ ∧ ¬ τ₁.StructHead) ∨
        BC.SubtypeTF.DeadRightAlong D Δ.toBC (Env.hctx Γ Ω) ∅ vs[k].toBC
          (T_d.fieldTypesExists n αs τs (ηs.map some))[k] (PathElems.toBCS R)) := by
  have hζ := Env.fold_anchor_none hhw hget hbot hrK
  subst hζ
  have hkill : (Env.hctx Γ Ω).killOpt none = Env.hctx Γ Ω := BC.LftCtx.kill_eq_of_dead (.emptyDead rfl)
  have hsrc' : (Value.adt T n false (some (αs, θ₀)) τs vs ηs none φ).FoldedFieldsLocal D Δ
        (Env.hctx Γ Ω) ∨
      ∀ β ∈ Value.alphaAt (Env.hctx Γ Ω) ∅ root Q, BC.LftDead ((Env.hctx Γ Ω).killOpt none) β := by
    rw [hkill]
    exact hsrc
  have h := Value.foldPathInversion_empty hD (hwf.read_at hrK) hsrc' hT hk hk' hR hru
  rw [hkill] at h
  exact ⟨rfl, h⟩

end BorrowCheck.LLBCA

end
