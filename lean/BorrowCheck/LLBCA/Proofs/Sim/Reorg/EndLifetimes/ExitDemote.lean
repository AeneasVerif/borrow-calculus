module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ExitActLower

/-!
# P-DEMOTE: demoting a crossed reserved loan below a folded value

R27.14 §1, R27.11.1 (KI-d): inside the field `k` of a folded value `K` read at `Q` along a folded
spine, a reserved loan with a current `RL(true, ℓ, α₀, α, τ_p, v_c, vis, β₀, β, τ_f, τ⃗)` at a loan
spine `P` is demoted to `RL(false, ℓ, α₀, ∅, τ_p, v_c, true, β₀, β, τ_f, τ⃗)` (LLBCα
Subtype-ReservedLoan with `res′ = false`, `α′ = ∅`; its premises come from the node's own field
typing, `Value.demote_of_fieldTyping`). BC sees only `K`'s header, so the step keeps the BC view;
the new field is re-checked against `K`'s field type (the premise, as for LOWER). The step applies
only when the forms of the borrows it crosses survive the demotion (the crossing premise: no
crossed borrow's promise records the reserved loan at its image, `BC.SubtypeTF.demotePath`);
otherwise P-RELAX applies first (the fold pass). After the demotion the node blocks pinnability
(`Value.pinBlocks_resLoan_false`). Proof-side.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

/-- **P-DEMOTE below a folded value** (R27.14 §1): in the named binding `i`, the folded value `K`
    is read at `Q` along a folded spine; inside its field `k`, the reserved loan with a current at
    the loan spine `P` is demoted (`res = false`, `α = ∅`, `vis = true`) by Subtype-ReservedLoan
    at the index of its position (the leaf subtyping and well-formedness premises,
    `Value.demote_of_fieldTyping`). Every borrow crossed on `P` keeps its forms across the
    demotion of its content (the crossing premise). In an OUTER frame, the nodes on `P`, the
    reserved loan included, with a hard initial lifetime have it frozen or hidden (P37, guarded to
    outer frames in round m449B, R1 of `reports/bc3-wI-m444.md` / `reports/bc3-wC-m445.md`: its only
    reader, `Env.RetargetFacts.demoteStepAtDepthF`, needs it only for the outer frames' covers; a
    two-phase reservation of the current function has local hard initial lifetimes, neither frozen
    nor hidden). The field re-check of the new field against `K`'s field type is the premise (as
    for `Env.LowerStepAtDepthF`). -/
def Env.DemoteStepAtDepthF (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (i : Nat)
    (Ω Ω' : Env) : Prop :=
  ∃ (x : String) (root out : Value) (Q : PathElems) (T : String) (n : Nat)
    (αs : List (Option Lifetime)) (θ₀ : BC.Ty) (τs : List BC.Ty) (vs : List Value)
    (ηs : List Lifetime) (ζ : Option Lifetime) (φ : Bool) (k : Nat) (hk : k < vs.length)
    (P : PathElems) (ℓ : LoanId) (α₀ β₀ : Lifetime) (α β : Option Lifetime) (τ_p : BC.Ty)
    (v_c : Value) (vis : Bool) (τ_f : BC.Ty) (τs_f : List BC.Ty) (f' : Value),
    Ω.bindings[i]? = some (.named x, root) ∧
    root.FoldedSpineAlong Q ∧ Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ) ∧
    Write root Q (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ) out ∧
    (Value.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ).WellFormed D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) ∧
    vs[k].LoanSpineAlong false P ∧
    Read vs[k] P (.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_f) ∧
    Write vs[k] P (.resLoan false ℓ α₀ none τ_p v_c true β₀ β τ_f τs_f) f' ∧
    (∀ Λ, Subtype D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) vs[k] P) Λ
      (.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_f)
      (.resLoan false ℓ α₀ none τ_p v_c true β₀ β τ_f τs_f)) ∧
    (Value.resLoan false ℓ α₀ none τ_p v_c true β₀ β τ_f τs_f).WellFormed D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) vs[k] P) ∧
    (∀ P₁ P₂ ℓ' α₀' α' τ_p_0' τ_p' w' w'', P = P₁ ++ .deref :: P₂ →
      Read vs[k] P₁ (.mutBorrow ℓ' α₀' α' τ_p_0' τ_p' w') →
      Write w' P₂ (.resLoan false ℓ α₀ none τ_p v_c true β₀ β τ_f τs_f) w'' →
      ∀ Θ, HasType D Δ Θ ∅ w' τ_p' → HasType D Δ Θ ∅ w'' τ_p') ∧
    (Ω.curFrame.bindings.length ≤ i → ∀ P' S x, P = P' ++ S → Read vs[k] P' x →
      vs[k].ForgetFreeAlong P' → ∀ a ∈ x.hardInitLfts, a ∈ Γ.frozen ∨ a ∈ Ω.hidden) ∧
    (∀ T_d, D.HasTypeDecl T T_d →
      ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
        BC.Subtype D Δ.toBC ((Env.hctx Γ Ω).killOpt ζ) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q)
          f'.toBC (T_d.fieldTypesExists n αs τs (ηs.map some))[k]) ∧
    Ω' = Ω.update i out

/-- **P-DEMOTE of the End exit's cascade** (round m110A, `reports/bc3-wA-m110.md`, task 2):
    `Env.DemoteStepAtDepthF` (whose other users, the fold pass and the walk measure, are
    unchanged) plus, in an outer frame, the covers clause: the demotion keeps the forgettability
    of the strict ancestors of the demoted loan on `P` (`Value.ForgetKeptAbove_m110A`, in the
    thawed hidden extension). The step's crossing premise covers the crossed mutable borrows
    only; a crossed live reservation above the demoted loan whose promise records it loses its
    forgettability (`Tests/M110ADemoteCoverScratch.lean`), which the clause excludes. Whether the
    walk can always meet the clause is UNKNOWN (round m118A, `reports/bc3-wI-m115.md`
    Checkpoint 2: P-RELAX does not change a reservation's promise; see residue
    `Env.exitLiveWalk_folded_otherRes`). Read by `Env.DemoteStepAtDepthFC.killCarry_m110A`.
    Round m437A (`reports/bc3-wA-m437.md` (a)): in the CURRENT frame, (CF) at the demoted loan's
    position (`Env.CrossNonSubj_m230I`: no subject of the walk's cover strictly above it; the
    producer has it from the walk's violator), read by `Env.ExitCascadeStep.cov_m437A` (P-DEMOTE
    raises the BC view of its ancestors inside the fold field). -/
def Env.DemoteStepAtDepthFC (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (i : Nat)
    (Ω Ω' : Env) : Prop :=
  ∃ (x : String) (root out : Value) (Q : PathElems) (T : String) (n : Nat)
    (αs : List (Option Lifetime)) (θ₀ : BC.Ty) (τs : List BC.Ty) (vs : List Value)
    (ηs : List Lifetime) (ζ : Option Lifetime) (φ : Bool) (k : Nat) (hk : k < vs.length)
    (P : PathElems) (ℓ : LoanId) (α₀ β₀ : Lifetime) (α β : Option Lifetime) (τ_p : BC.Ty)
    (v_c : Value) (vis : Bool) (τ_f : BC.Ty) (τs_f : List BC.Ty) (f' : Value),
    Ω.bindings[i]? = some (.named x, root) ∧
    root.FoldedSpineAlong Q ∧ Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ) ∧
    Write root Q (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ) out ∧
    (Value.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ).WellFormed D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) ∧
    vs[k].LoanSpineAlong false P ∧
    Read vs[k] P (.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_f) ∧
    Write vs[k] P (.resLoan false ℓ α₀ none τ_p v_c true β₀ β τ_f τs_f) f' ∧
    (∀ Λ, Subtype D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) vs[k] P) Λ
      (.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_f)
      (.resLoan false ℓ α₀ none τ_p v_c true β₀ β τ_f τs_f)) ∧
    (Value.resLoan false ℓ α₀ none τ_p v_c true β₀ β τ_f τs_f).WellFormed D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) vs[k] P) ∧
    (∀ P₁ P₂ ℓ' α₀' α' τ_p_0' τ_p' w' w'', P = P₁ ++ .deref :: P₂ →
      Read vs[k] P₁ (.mutBorrow ℓ' α₀' α' τ_p_0' τ_p' w') →
      Write w' P₂ (.resLoan false ℓ α₀ none τ_p v_c true β₀ β τ_f τs_f) w'' →
      ∀ Θ, HasType D Δ Θ ∅ w' τ_p' → HasType D Δ Θ ∅ w'' τ_p') ∧
    (Ω.curFrame.bindings.length ≤ i → ∀ P' S x, P = P' ++ S → Read vs[k] P' x →
      vs[k].ForgetFreeAlong P' → ∀ a ∈ x.hardInitLfts, a ∈ Γ.frozen ∨ a ∈ Ω.hidden) ∧
    (∀ T_d, D.HasTypeDecl T T_d →
      ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
        BC.Subtype D Δ.toBC ((Env.hctx Γ Ω).killOpt ζ) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q)
          f'.toBC (T_d.fieldTypesExists n αs τs (ηs.map some))[k]) ∧
    (Ω.curFrame.bindings.length ≤ i →
      Value.ForgetKeptAbove_m110A D Δ (Env.hctx Γ.thaw Ω) vs[k] P
        (.resLoan false ℓ α₀ none τ_p v_c true β₀ β τ_f τs_f)) ∧
    (¬ Ω.curFrame.bindings.length ≤ i →
      Env.CrossNonSubj_m230I Γ Ω ⟨i, Q ++ .field k :: P⟩) ∧
    Ω' = Ω.update i out

/-- The cascade's P-DEMOTE is a P-DEMOTE. -/
theorem Env.DemoteStepAtDepthFC.toF {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {i : Nat}
    {Ω Ω' : Env} (h : Env.DemoteStepAtDepthFC D Δ Γ i Ω Ω') :
    Env.DemoteStepAtDepthF D Δ Γ i Ω Ω' := by
  obtain ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, ℓ, α₀, β₀, α, β, τ_p, v_c,
    vis, τ_f, τs_f, f', h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂, h₁₃, -, -, h₁₄⟩ := h
  exact ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, ℓ, α₀, β₀, α, β, τ_p, v_c,
    vis, τ_f, τs_f, f', h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂, h₁₃, h₁₄⟩

private theorem demote_vav_getElem {Γ : BC.LftCtx} :
    ∀ {vs : List Value}, Values.AllValidLifetimes Γ vs →
      ∀ k (hk : k < vs.length), vs[k].AllValidLifetimes Γ
  | [], _, k, hk => by simp at hk
  | _ :: _, h, 0, _ => h.1
  | _ :: _, h, k + 1, hk => demote_vav_getElem h.2 k (by simpa using hk)

private theorem demote_vav_set {Γ : BC.LftCtx} {w : Value} (hw : w.AllValidLifetimes Γ) :
    ∀ {vs : List Value}, Values.AllValidLifetimes Γ vs → ∀ k,
      Values.AllValidLifetimes Γ (vs.set k w)
  | [], _, _ => by simp [Values.AllValidLifetimes]
  | _ :: _, h, 0 => ⟨hw, h.2⟩
  | _ :: _, h, k + 1 => ⟨h.1, demote_vav_set hw h.2 k⟩

/-- **One P-DEMOTE is a `Reorg-Subtype`** keeping the structural invariants and the BC view (as
    `Env.LowerStepAtDepthF.reorg`, with the leaf Subtype-ReservedLoan). -/
theorem Env.DemoteStepAtDepthF.reorg {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {i : Nat}
    {Ω Ω' : Env}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hhw : Env.HiddenWf Γ Ω) (hacyc : Ω.BorrowDepAcyclic)
    (hcc : Ω.ClosedCycles)
    (h : Env.DemoteStepAtDepthF D Δ Γ i Ω Ω') :
    Reorg D Δ Γ Ω Γ Ω' ∧ Env.WellFormedAndLive D Δ Γ Ω' ∧ Ω'.BorrowDepAcyclic ∧
      Ω'.ClosedCycles ∧ Ω'.toBC = Ω.toBC ∧
      RetargetedBindings D Δ Γ Ω Ω.loanSet Ω.bindings Ω'.bindings ∧
      Ω'.hidden = Ω.hidden ∧ Ω'.anchors = Ω.anchors := by
  obtain ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, ℓ, α₀, β₀, α, β, τ_p, v_c,
    vis, τ_f, τs_f, f', hget, hQ, hrK, hwK, hwfK, hP, hrc, hwP, hleafSub, hleafWf, -, -, hfre,
    rfl⟩ := h
  have hD : D.WellFormed := hwf.declsWf
  set Γh := Env.hctx Γ Ω
  set ΑK := Value.alphaAt Γh ∅ root Q
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hrootRead : EnvRead Ω ⟨i, []⟩ root := .base hl (.base rfl rfl)
  have hwfRoot := hwf.bindingsWf _ hmem
  have halRoot : root.AllValidLifetimes Γh := hwf.allLive_read_hctx hrootRead
  have hHL : root.HiddenLive Γh := fun η hη =>
    (Env.hctx_live_mem_iff Γ Ω η).mpr (.inr (hrootRead.hidden_subset η hη))
  have hrf : EnvRead Ω ⟨i, Q ++ [.field k]⟩ vs[k] :=
    EnvRead.append (EnvRead.base (π := ⟨i, Q⟩) hl hrK)
      (Read.cons_iff.mpr ⟨vs[k], by simp [Value.childAt, hk], .base rfl rfl⟩)
  have hHLf : vs[k].HiddenLive Γh := fun η hη =>
    (Env.hctx_live_mem_iff Γ Ω η).mpr (.inr (hrf.hidden_subset η hη))
  obtain ⟨hwff, hfield⟩ := hwfK.foldedField hk
  -- the field: LLBCα subtyping and well-formedness
  have hsubf : ∀ Λ', Ω.loanSet ⊆ Λ' → Subtype D Δ Γh ΑK Λ' vs[k] f' := fun Λ' hΛ' =>
    Subtype.write_spine hD P hP (fun h _ => by cases h) hwff hrc hwP
      (hrf.loanSet_subset.trans hΛ') fun Λ'' _ => hleafSub Λ''
  have hwff' : f'.WellFormed D Δ Γh ΑK :=
    hwP.wellFormed_strict hwff (hwff.subtype (hHL := hHLf) hD (hsubf _ subset_rfl)) hleafWf
  have hfty : ∀ T_d, D.HasTypeDecl T T_d →
      ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
        BC.Compat D f'.toBC (T_d.fieldTypesExists n αs τs (ηs.map some))[k] ∧
        BC.Subtype D Δ.toBC (Γh.killOpt ζ) ΑK f'.toBC (T_d.fieldTypesExists n αs τs (ηs.map some))[k] := by
    intro T_d hT hk'
    obtain ⟨hcf, -⟩ := hfield T_d hT hk'
    exact ⟨.trans (BC.Compat.symm
      (Subtype.weak_compat (hsubf _ subset_rfl) hD (hwff.weak hD)).2) hcf, hfre T_d hT hk'⟩
  obtain ⟨hwfK', -⟩ := Value.WellFormed.replaceFoldedField (Λ := Ω.loanSet) hwfK hk hfty
    hwff' hsubf
  -- the root
  have hto : (Value.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ).toBC =
      (Value.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ).toBC := Value.toBC_wrapFoldedField k _
  have hs : Subtype D Δ Γh ∅ Ω.loanSet root out :=
    Subtype.congr_of_toBC_eq hD Q hQ hrK hwK hto hwfRoot.to_allowDead (fun Λ' hΛ' =>
      (Value.WellFormed.replaceFoldedField (Λ := Λ') hwfK hk hfty hwff'
        fun Λ'' h => hsubf Λ'' (hΛ'.trans h)).2) _ subset_rfl
  have hwfOut := hwK.wellFormed_strict hwfRoot (hwfRoot.subtype (hHL := hHL) hD hs) hwfK'
  have halK : (Value.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ).AllValidLifetimes Γh :=
    halRoot.read hrK
  obtain ⟨ha₁, ha₂, ha₃, ha₄, ha₅⟩ := halK
  have half : vs[k].AllValidLifetimes Γh := demote_vav_getElem ha₅ k hk
  have half' : f'.AllValidLifetimes Γh := half.write hwP (by
    obtain ⟨h1, -, h3, h4, h5, h6, h7, h8⟩ := half.read hrc
    exact ⟨h1, by simp, h3, h4, h5, h6, h7, h8⟩)
  have halOut := halRoot.write hwK
    (show (Value.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ).AllValidLifetimes Γh from
      ⟨ha₁, ha₂, ha₃, ha₄, demote_vav_set half' ha₅ k⟩)
  -- linkage
  have hmbK : (Value.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ).MutBorrowLinked D Δ Γh Ω :=
    hwf.mutBorrowLinked_hctx_of_envRead (EnvRead.base (π := ⟨i, Q⟩) hl hrK)
  have hsbK : (Value.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ).SharedBorrowLinked D Δ Γh Ω :=
    hwf.sharedBorrowLinked_hctx_of_envRead (EnvRead.base (π := ⟨i, Q⟩) hl hrK)
  have hmbf : vs[k].MutBorrowLinked D Δ Γh Ω := hwf.mutBorrowLinked_hctx_of_envRead hrf
  have hsbf : vs[k].SharedBorrowLinked D Δ Γh Ω := hwf.sharedBorrowLinked_hctx_of_envRead hrf
  have hrcE : EnvRead Ω ⟨i, (Q ++ [.field k]) ++ P⟩
      (.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_f) :=
    EnvRead.append hrf hrc
  have hch : ∀ e, (Value.resLoan false ℓ α₀ none τ_p v_c true β₀ β τ_f τs_f).childAt e =
      (Value.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_f).childAt e := fun e => by
    cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl
  have hmbf' : f'.MutBorrowLinked D Δ Γh Ω := hwP.mutBorrowLinked hmbf
    (Value.mutBorrowLinked_sameChildren hch (fun _ _ _ _ _ _ h => by cases h)
      (hwf.mutBorrowLinked_hctx_of_envRead hrcE))
  have hsbf' : f'.SharedBorrowLinked D Δ Γh Ω := hwP.sharedBorrowLinked hsbf
    (Value.sharedBorrowLinked_sameChildren hch (fun _ _ _ _ _ h => by cases h)
      (hwf.sharedBorrowLinked_hctx_of_envRead hrcE))
  have hmbK' : (Value.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ).MutBorrowLinked
      D Δ Γh Ω := fun hr => by
    rcases Read.of_replaceFoldedField hk hr (fun _ _ _ _ _ _ _ _ _ h => by cases h) with
      ⟨Q', hQ'⟩ | ⟨R, hR⟩
    · exact hmbK hQ'
    · exact hmbf' hR
  have hsbK' : (Value.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ).SharedBorrowLinked
      D Δ Γh Ω := fun hr => by
    rcases Read.of_replaceFoldedField hk hr (fun _ _ _ _ _ _ _ _ _ h => by cases h) with
      ⟨Q', hQ'⟩ | ⟨R, hR⟩
    · exact hsbK hQ'
    · exact hsbf' hR
  have hmbOut : out.MutBorrowLinked D Δ Γh Ω :=
    hwK.mutBorrowLinked (hwf.mutBorrowLinked_hctx_of_envRead hrootRead) hmbK'
  have hsbOut : out.SharedBorrowLinked D Δ Γh Ω :=
    hwK.sharedBorrowLinked (hwf.sharedBorrowLinked_hctx_of_envRead hrootRead) hsbK'
  have hb := RetargetedBindings.updateNamed hwf hget rfl hs halOut hwfOut hmbOut hsbOut
    (Value.ACKept.of_anchors (hwK.anchors_of_anchors hrK
      (Value.anchors_setField hk (hwP.anchors_of_anchors hrc ⟨id, id⟩))))
  have hwf' := hb.wellFormedAndLive_of_hidden_eq hD (hwf.mono_allowDead)
  have hvv := Env.VariantsValid.update_of_hiddenWf_m637 hwf'.allLive hhw hget hb.hidden_eq
    (hwK.toBC_congr hrK hto)
  exact ⟨Reorg.single (DirectReorg.subtype rfl (hb.envSubtype (Env.frames_update _ _ _).symm)
      hwf'.allLive hvv),
    hwf', hb.borrowDepAcyclic hD hwf.toWellFormed hwf'.toWellFormed hacyc,
    hcc.update_subtype hl hs, Env.toBC_update_of_toBC hl (hwK.toBC_congr hrK hto),
    hb, hb.hidden_eq, hb.anchors_eq⟩

/-- A P-DEMOTE inside the field `k` of a folded value read at `Q` keeps the unreserved loans (it
    adds the demoted one). -/
theorem Write.resKept_demoteAtDepth {root out f' v_c : Value} {Q P : PathElems} {T : String}
    {n : Nat} {αs : List (Option Lifetime)} {θ₀ : BC.Ty} {τs : List BC.Ty}
    {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool} {k : Nat}
    {ℓ : LoanId} {α₀ β₀ : Lifetime} {α β : Option Lifetime} {τ_p τ_f : BC.Ty}
    {vis : Bool} {τs_f : List BC.Ty} (hk : k < vs.length)
    (hrK : Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ))
    (hwK : Write root Q (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ) out)
    (hrc : Read vs[k] P (.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_f))
    (hwP : Write vs[k] P (.resLoan false ℓ α₀ none τ_p v_c true β₀ β τ_f τs_f) f') :
    root.ResKept out := by
  have hget : vs[k]? = some vs[k] := List.getElem?_eq_getElem hk
  have hwK' : Write (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ) (.field k :: P)
      (.resLoan false ℓ α₀ none τ_p v_c true β₀ β τ_f τs_f)
      (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ) :=
    .fieldAdt rfl hget rfl rfl hwP
  have hrK' : Read (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ) (.field k :: P)
      (.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_f) := .fieldAdt rfl hget rfl hrc
  exact hwK.resKept_of fun r hr => by
    obtain rfl := hr.det hrK
    exact hwK'.resKept_of fun r' hr' x hx => by
      obtain rfl := hr'.det hrK'
      simp only [Value.resFalseLoans, Bool.false_eq_true, ↓reduceIte, List.nil_append,
        List.singleton_append, List.mem_cons] at hx ⊢
      exact .inr hx

/-- **P-DEMOTE in any frame, retarget data** (as `Env.RetargetFacts.lowerStepAtDepthF`): in the
    current frame the outer frames are untouched (`Env.OuterRevealedCovered.of_outFrames_hctx`, as
    `Env.RetargetFacts.leafStepAtDepthF`); in an outer frame the walk crosses the loan spine and
    stops at the demoted node, a new forgettability source; the crossed nodes with a hard initial
    lifetime, the demoted node included, have it frozen or hidden (the step's guarded P37). -/
theorem Env.RetargetFacts.demoteStepAtDepthF {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {i : Nat} {Ω Ω' : Env} (hinv : Env.SimInvariantCore D Δ Γ Ω)
    (h : Env.DemoteStepAtDepthF D Δ Γ i Ω Ω') :
    Reorg D Δ Γ Ω Γ Ω' ∧ Env.RetargetFacts D Δ Γ Ω Ω' ∧ Ω'.toBC = Ω.toBC ∧
      Ω'.anchors = Ω.anchors := by
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  obtain ⟨hr, -, -, -, hto, hb, hh, ha⟩ :=
    h.reorg hwf hinv.hiddenWf hinv.borrowDepAcyclic hinv.closedCycles
  obtain ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, ℓ, α₀, β₀, α, β, τ_p, v_c,
    vis, τ_f, τs_f, f', hget, -, hrK, hwK, -, hP, hrc, hwP, -, -, -, hP37, -, rfl⟩ := h
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hctK : (Value.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ).IsContentContainer := by
    simp [Value.IsContentContainer]
  have hKc : (Value.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ).childAt (.field k) =
      some vs[k] := by simp [Value.childAt, hk]
  have hwe : Write root (Q ++ [.field k]) f' out :=
    Write.append hrK (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl rfl (.base rfl rfl)) hwK
  have hto' : out.toBC = root.toBC := Write.toBC_through hwe hrK hctK
  have hin' : out.initLfts = root.initLfts :=
    Write.initLfts_congr hwK hrK (by rw [Value.IsContentContainer.initLfts_eq hctK,
      Value.IsContentContainer.initLfts_eq (by simp [Value.IsContentContainer])])
  have hleaf : Nonempty {t : Value.WalkTree (.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_f)
      (.resLoan false ℓ α₀ none τ_p v_c true β₀ β τ_f τs_f) // t.SpineGood []} :=
    ⟨⟨.stop (.inr ⟨.loan, v_c, rfl⟩) (by simp [Value.hardInitLfts]),
      fun _ _ hcr _ => by
        cases hcr
        exact .inr ⟨[], rfl⟩⟩⟩
  obtain ⟨⟨t, ht⟩⟩ := Value.walkTree_writeAt_spine hleaf P hP hrc hwP
  have horc : Env.OuterRevealedCovered D Δ Γ (Ω.update i out) := by
    by_cases hcur : i < Ω.curFrame.bindings.length
    · exact hinv.outerRevealedCovered.of_outFrames_hctx
        (fun p hp => by rwa [Env.outFrames_update_of_lt Ω i out hcur] at hp)
        (fun a => by rw [hh]) hb.hctx_eq
    refine Env.OuterRevealedCovered.walk hinv.outerRevealedCovered hwf hinv.hiddenWf hl hrK
      hctK hKc hwe t (fun P' y hcr hy hff a' ha' => ?_) (fun a => by rw [hh]) hb.hctx_eq
    rcases ht P' y hcr hy with h0 | ⟨S, hS⟩
    · rw [h0] at ha'
      exact absurd ha' (Finset.notMem_empty a')
    · exact hP37 (Nat.le_of_not_lt hcur) P' S y hS hy hff a' ha'
  exact ⟨hr, Env.RetargetFacts.updateAny hinv.hiddenWf hget hb hh hto' hin'
    (Write.resKept_demoteAtDepth hk hrK hwK hrc hwP) horc
    (fun _ => Value.AnchStep_m155I.fold_m158I hrK hwK), hto, ha⟩

/-- **P-DEMOTE keeps the FKS-free part of `sim_inv` in any frame** (as
    `Env.LowerStepAtDepthF.simInvariantCore_outer`). -/
theorem Env.DemoteStepAtDepthF.simInvariantCore_outer {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {i : Nat} {Ω Ω' : Env} (hinv : Env.SimInvariantCore D Δ Γ Ω)
    (h : Env.DemoteStepAtDepthF D Δ Γ i Ω Ω') :
    Reorg D Δ Γ Ω Γ Ω' ∧ Env.SimInvariantCore D Δ Γ Ω' ∧ Ω'.toBC = Ω.toBC ∧
      Ω'.hidden = Ω.hidden ∧ Ω'.anchors = Ω.anchors := by
  obtain ⟨hr, hf, hto, ha⟩ := Env.RetargetFacts.demoteStepAtDepthF hinv h
  exact ⟨hr, hf.simInvariantCore hinv, hto, hf.hidden, ha⟩

end BorrowCheck.LLBCA

end
