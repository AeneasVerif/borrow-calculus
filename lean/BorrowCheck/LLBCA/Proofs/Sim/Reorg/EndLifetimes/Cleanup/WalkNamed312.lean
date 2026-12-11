module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.PostWalk
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.TrackedFree312
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.FoldedFieldsAtEmpty
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.LandingSiteAbs
public import BorrowCheck.BC.Proofs.FullLifetimes

/-!
# F1: the walk clause `Env.WalkNamed_m312A` at the direct producers (round m312A)

`reports/bc3-wA-m312.md`; F1 of `reports/bc3-wC-m308.md` cp. 4–5. A walk write step's leaf path
names no lifetime that it did not name before:
* `Value.StructAtD.lifetimes_m312A`: the value-guided walk along a loan spine reads only lifetimes
  of the type it starts from (a loan spine crosses constructor applications only, whose
  existentials are `[]`; the value-guided twin of `m139A_structAt_lifetimes`);
* `Env.walkNamedVml_of_mem_m312A`: a VML leaf whose `ρ` is a lifetime of the anchor's field type at
  its own header is hidden (an existential of the anchor) or named by the anchor (m308C's
  `named_of_route`);
* `Env.WalkNamed_m312A.of_direct_m312A`: the clause at a direct leaf in a field of the anchor
  (its chain half is vacuous: the step is the plain leaf write).

Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx}

/-- **The value-guided walk along a loan spine reads only lifetimes of its starting type** (the
    twin of `m139A_structAt_lifetimes`): a loan spine crosses constructor applications only, whose
    field types carry no existential. -/
theorem Value.StructAtD.lifetimes_m312A {lt : Bool} {v : Value} {τ : BC.Ty} {P : PathElems}
    {u : BC.Ty} (h : Value.StructAtD D lt v τ P u) :
    v.LoanSpineAlong false P → u.lifetimes ⊆ τ.lifetimes := by
  induction h with
  | nil => exact fun _ _ hx => hx
  | tyIte _ _ _ => exact fun _ x hx => by simp [BC.Ty.lifetimes] at hx
  | botBelow _ => exact fun _ x hx => by simp [BC.Ty.lifetimes] at hx
  | tyMutLoan _ _ ih | tyShrLoan _ _ ih | tyMutLoanE _ ih | tyShrLoanE _ ih =>
      intro hsp x hx
      simp only [BC.Ty.lifetimes, Finset.mem_union]
      exact .inr (ih hsp hx)
  | tyResLoan _ _ _ ih =>
      intro hsp x hx
      simp only [BC.Ty.lifetimes, Finset.mem_union]
      exact .inr (ih hsp hx)
  | resLoanCur _ _ ih =>
      intro hsp x hx
      simp only [BC.Ty.lifetimes, Finset.mem_union]
      exact .inl (.inl (.inr (ih hsp hx)))
  | @ite s b w τ_i_0 τ' τ₀ τ₁ u P _ ih =>
      intro hsp x hx
      have hx' := ih hsp hx
      simp only [BC.Ty.lifetimes, Finset.mem_union]
      cases b with
      | true => exact .inl hx'
      | false => exact .inr hx'
  | vIte _ ih => exact fun hsp => ih hsp
  | vLoan hc _ _ _ ih => exact fun hsp => ih (hsp.child hc).1
  | box _ ih =>
      intro hsp x hx
      simp only [BC.Ty.lifetimes]
      exact ih hsp hx
  | mutBorrow _ ih =>
      intro hsp x hx
      simp only [BC.Ty.lifetimes, Finset.mem_union]
      exact .inr (ih hsp hx)
  | resBorrow _ _ ih =>
      intro hsp x hx
      simp only [BC.Ty.lifetimes, Finset.mem_union]
      exact .inl (.inl (.inr (ih hsp hx)))
  | @tuple ws τs i w τ u P hw hτ _ ih =>
      intro hsp x hx
      obtain ⟨w', hw', hsp'⟩ := hsp
      obtain rfl : w' = w := Option.some.inj (hw'.symm.trans hw)
      simp only [BC.Ty.lifetimes]
      exact BC.Tys.mem_foldl_union_iff.mpr (.inr ⟨τ, List.mem_of_getElem? hτ, ih hsp' hx⟩)
  | @cons T n c h τs' vs ηs ζ φ τs υs k w υ u P hw hυ _ ih =>
      intro hsp x hx
      cases c with
      | false => exact absurd hsp (by simp [Value.LoanSpineAlong])
      | true =>
          obtain ⟨w', hw', hsp'⟩ := hsp
          obtain rfl : w' = w := Option.some.inj (hw'.symm.trans hw)
          simp only [BC.Ty.lifetimes]
          exact BC.Tys.mem_foldl_union_iff.mpr (.inr ⟨υ, List.mem_of_getElem? hυ, ih hsp' hx⟩)
  | @variants T n c h τs' vs ηs ζ φ τs Vv υs k w υ u P hltV hnV hw hυ _ ih =>
      intro hsp x hx
      cases c with
      | false => exact absurd hsp (by simp [Value.LoanSpineAlong])
      | true =>
          obtain ⟨w', hw', hsp'⟩ := hsp
          obtain rfl : w' = w := Option.some.inj (hw'.symm.trans hw)
          exact BC.Ty.mem_lifetimes_variants.mpr
            ⟨υs, BC.Variants.lookup_mem hnV, υ, List.mem_of_getElem? hυ, ih hsp' hx⟩
  | @vField T n τsF vs VF τF k w υ u P hltV hw hυ _ ih =>
      intro hsp x hx
      obtain ⟨w', hw', hsp'⟩ := hsp
      obtain rfl : w' = w := Option.some.inj (hw'.symm.trans hw)
      have hx' := ih hsp' hx
      cases hυ with
      | variants hn hυk =>
          exact BC.Ty.mem_lifetimes_variants.mpr
            ⟨_, BC.Variants.lookup_mem hn, υ, List.mem_of_getElem? hυk, hx'⟩
      | cons hυk =>
          simp only [BC.Ty.lifetimes]
          exact BC.Tys.mem_foldl_union_iff.mpr (.inr ⟨υ, List.mem_of_getElem? hυk, hx'⟩)
      | adt _ hτk =>
          rw [Value.fieldTypes_getElem?_nil_m637S] at hτk
          rcases ABS.mem_fieldTypes_lifetimes hτk hx' with h' | h'
          · exact h'
          · simp at h'
  | @adt T n c h τs' vs ηs ζ φ T_d αsT τsT k w τ u P _ hw hτ _ ih =>
      intro hsp x hx
      cases c with
      | false => exact absurd hsp (by simp [Value.LoanSpineAlong])
      | true =>
          obtain ⟨w', hw', hsp'⟩ := hsp
          obtain rfl : w' = w := Option.some.inj (hw'.symm.trans hw)
          rcases ABS.mem_fieldTypes_lifetimes hτ (ih hsp' hx) with h' | h'
          · exact h'
          · simp at h'

/-- A lifetime of a header's BC view is a lifetime argument or a lifetime of a type argument
    (m308C's `hdr_mem`). -/
theorem Value.hdr_mem_m312A {x : Lifetime} {T : String} {αs : List (Option Lifetime)}
    {τs : List BC.Ty} (h : x ∈ (BC.Ty.adt T (αs.map BC.LftVar.ofOpt) τs).lifetimes) :
    some x ∈ αs ∨ ∃ τ ∈ τs, x ∈ τ.lifetimes := by
  simp only [BC.Ty.lifetimes, Finset.mem_union, List.mem_toFinset, List.mem_flatMap,
    List.mem_map] at h
  rcases h with ⟨_, ⟨o, ho, rfl⟩, hx⟩ | h
  · left
    cases o with
    | none => simp [BC.LftVar.ofOpt, BC.LftVar.toFree?] at hx
    | some y =>
        simp [BC.LftVar.ofOpt, BC.LftVar.toFree?] at hx
        subst hx
        exact ho
  · right
    rcases BC.Tys.mem_foldl_union_iff.mp h with h | h
    · simp at h
    · exact h

/-- **The VML half of the clause from the field type** (m308C's `named_of_route`): a lifetime `ρ`
    of the field type of the anchor at its own header is an existential of the anchor (`hηh`:
    hidden) or a lifetime of its header, which the anchor (a strict prefix of the leaf path)
    names. -/
theorem Env.walkNamedVml_of_mem_m312A {Ω : Env} {root : Value} {Qf Q₁ : PathElems}
    {T : String} {n : Nat} {αs : List (Option Lifetime)} {θ₀ : BC.Ty} {τs : List BC.Ty}
    {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool} {k : Nat}
    {ρ : Lifetime} {T_d : BC.TypeDecl}
    (hrK : Read root Qf (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ))
    (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length)
    (hρ : ρ ∈ (T_d.fieldTypesExists n αs τs (ηs.map some))[k].lifetimes)
    (hηh : ρ ∈ ηs → ρ ∈ Ω.hidden) :
    ρ ∈ Ω.hidden ∨ ∃ (L₁ S : PathElems) (v : Value), Qf ++ .field k :: Q₁ = L₁ ++ S ∧ S ≠ [] ∧
      Read root L₁ v ∧ v.SpineNames_m312A ρ := by
  rcases ABS.mem_fieldTypes_lifetimes (T := T) (List.getElem?_eq_getElem hk') hρ with h | h
  · exact .inr ⟨Qf, .field k :: Q₁, _, rfl, by simp, hrK, Value.hdr_mem_m312A h⟩
  · exact .inl (hηh (by simpa using h))

/-- The VML half of the clause from the value-guided walk of the field type along the leaf's
    loan-spine path (the realization of `Env.ProgressOpen.realizeRFFold`). -/
theorem Env.walkNamedVml_of_structAtD_m312A {Ω : Env} {root : Value} {Qf Q₁ : PathElems}
    {T : String} {n : Nat} {αs : List (Option Lifetime)} {θ₀ : BC.Ty} {τs : List BC.Ty}
    {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool} {k : Nat}
    (hk : k < vs.length) {ρ : Lifetime} {T_d : BC.TypeDecl} {τ' : BC.Ty}
    (hrK : Read root Qf (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ))
    (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length)
    (hst : Value.StructAtD D true vs[k] (T_d.fieldTypesExists n αs τs (ηs.map some))[k] Q₁
      (.mutLoan (some (.free ρ)) τ'))
    (hP : vs[k].LoanSpineAlong false Q₁) (hηh : ρ ∈ ηs → ρ ∈ Ω.hidden) :
    ρ ∈ Ω.hidden ∨ ∃ (L₁ S : PathElems) (v : Value), Qf ++ .field k :: Q₁ = L₁ ++ S ∧ S ≠ [] ∧
      Read root L₁ v ∧ v.SpineNames_m312A ρ :=
  Env.walkNamedVml_of_mem_m312A hrK hk'
    (hst.lifetimes_m312A hP (by simp [BC.Ty.lifetimes, BC.LftVar.freeLifetimes,
      BC.LftVar.toFree?])) hηh

/-- **The clause at a direct leaf in a field of the anchor** (`of_vml_m10w3`, `of_deres_m9w3`,
    `of_arl_m10w3`): the node of `root` at `Q` is the anchor; its field `k` is rewritten at `P`
    by the leaf node, so the step IS the plain leaf write and the chain half is vacuous. The VML
    half is the hypothesis `hvml`. -/
theorem Env.WalkNamed_m312A.of_direct_m312A {Ω : Env} {i : Nat} {root out : Value}
    {Q : PathElems} {T : String} {n : Nat} {h : Option AdtHeader} {τs : List BC.Ty}
    {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool} {k : Nat}
    (hk : k < vs.length) {P : PathElems} {c f' : Value} {lf : Value.WrapLeaf}
    (hrK : Read root Q (.adt T n false h τs vs ηs ζ φ)) (hwP : Write vs[k] P (lf.node c) f')
    (hwK : Write root Q (.adt T n false h τs (vs.set k f') ηs ζ φ) out)
    (hvml : Ω.curFrame.bindings.length ≤ i → ∀ ρ τ_N, lf = .vml ρ τ_N → ρ ∈ Ω.hidden ∨
      ∃ (L₁ S : PathElems) (v : Value), Q ++ .field k :: P = L₁ ++ S ∧ S ≠ [] ∧
        Read root L₁ v ∧ v.SpineNames_m312A ρ) :
    Env.WalkNamed_m312A D Ω i root out (Q ++ .field k :: P) lf c := by
  have hkc : (Value.adt T n false h τs vs ηs ζ φ).childAt (.field k) = some vs[k] := by
    simp [Value.childAt, hk]
  have hw : Write root (Q ++ .field k :: P) (lf.node c) out :=
    Write.append hrK (Write.of_cons_tuD hkc hwP) (by simpa only [Value.setChildTuD] using hwK)
  exact fun hi => ⟨hvml hi, fun hn => absurd hw hn⟩

/-- The clause for a leaf other than a VML at a direct position. -/
theorem Env.WalkNamed_m312A.of_direct_not_vml_m312A {Ω : Env} {i : Nat} {root out : Value}
    {Q : PathElems} {T : String} {n : Nat} {h : Option AdtHeader} {τs : List BC.Ty}
    {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool} {k : Nat}
    (hk : k < vs.length) {P : PathElems} {c f' : Value} {lf : Value.WrapLeaf}
    (hrK : Read root Q (.adt T n false h τs vs ηs ζ φ)) (hwP : Write vs[k] P (lf.node c) f')
    (hwK : Write root Q (.adt T n false h τs (vs.set k f') ηs ζ φ) out)
    (hnv : ∀ ρ τ_N, lf ≠ .vml ρ τ_N) :
    Env.WalkNamed_m312A D Ω i root out (Q ++ .field k :: P) lf c :=
  Env.WalkNamed_m312A.of_direct_m312A hk hrK hwP hwK fun _ ρ τ_N he => absurd he (hnv ρ τ_N)

end BorrowCheck.LLBCA

end
