module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldPassRetype
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldPassLoanSpine
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldDeadRight
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldPassNorm
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldLeafStep
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ExitNRaiseNorm414

/-!
# The fold pass's P-RELAX chain analysed at the current state (round m435A)

The pass twin of the End exit's NRAISE-L chain (`Env.exitLiveWalk_chainAt_m432A`, round m432A):
a VISIBLE fold `K₀`, then a chain of `≥ 0` unanchored folds, each reached along a structural path
of its parent's field and the image header of the parent's field type there
(`Env.ExitChainFP_m432A`), the pass's subject structural below the last one. Each level is
analysed at the CURRENT state of the pass, after the P-RELAX steps of the levels above
(`Env.chainRelax_m432A`): a Dead-Right crossing of the parent's field typing along the path is a
DEAD-RIGHT-F (`Env.FoldDeadRightStep.of_deadRightAlong`); otherwise P-RELAX of the fold's header
to the image (`Env.RelaxStepAtDepthF`, any ADT: the structure round trip included). At the last
level NORM applies or a Dead-Right crossing at / above the subject is a DEAD-RIGHT-F
(`Value.normReadyAlong_of_normOK`). Unlike `fold_pass_chain` (`Env.FoldChainFP`), no congruence of
the deeper levels is asked of the initial state.

Proof-only; no rule or invariant changed.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

/-- **One P-RELAX level from the chain's inversion data** (round m435A; `fold_pass_relax_level_of`
    with the data of `Env.chainRelax_m432A` along a STRUCTURAL path `R`): in a current-frame
    binding, with `K₀` read at `P` on the subject's path and the unanchored fold `K` at the
    structural path `R` of its field `k₀`, the relax data of `K ↦ K'` give a P-RELAX step keeping
    the subject's borrow (read, pin path, pinnability), and the index at `K'` is the index along
    `R`, still safe for the view `a`. -/
theorem fold_pass_relaxS_m435A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx} {Ω : Env}
    (hinv : Env.SimInvariant D Δ Γ₀ [] Ω) {π_b : Path} {x : String} {root : Value} {ℓ : LoanId}
    {α₀ a : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hcur : π_b.pos < Ω.curFrame.bindings.length)
    (hget : Ω.bindings[π_b.pos]? = some (.named x, root))
    (hrr : Read root π_b.projs (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w)) (hpa : root.PinAlong π_b.projs)
    (hpin : Ω.PinnablePath α₀ π_b) {P R Q : PathElems} {k₀ k : Nat}
    {T₀ : String} {n₀ : Nat} {αs₀ : List (Option Lifetime)} {θ₀ : BC.Ty} {τs₀ : List BC.Ty}
    {vs₀ : List Value} {ηs₀ : List Lifetime} {φ₀ : Bool} {T : String} {n : Nat}
    {αs αs' : List (Option Lifetime)} {θ : BC.Ty} {τs τs' : List BC.Ty} {vs : List Value}
    {ηs : List Lifetime} {φ : Bool}
    (hP : π_b.projs = P ++ .field k₀ :: (R ++ .field k :: Q))
    (hK₀ : Read root P (.adt T₀ n₀ false (some (αs₀, θ₀)) τs₀ vs₀ ηs₀ none φ₀))
    (hk₀ : k₀ < vs₀.length) (hR : vs₀[k₀].StructAlong R)
    (hK : Read vs₀[k₀] R (.adt T n false (some (αs, θ)) τs vs ηs none φ))
    {T_d : BC.TypeDecl} {f₀' : Value} (hT : D.HasTypeDecl T T_d)
    (hdata : Env.RelaxHeaderData D Δ (Env.hctx Γ₀ Ω)
      (Value.alphaAt (Env.hctx Γ₀ Ω) (Value.alphaAt (Env.hctx Γ₀ Ω) ∅ root P) vs₀[k₀] R)
      T T_d n αs αs' τs τs' ηs)
    (hτval : ∀ v ∈ τs', v.ValidLifetimes (Env.hctx Γ₀ Ω))
    (hαval : ∀ a ∈ αs', BC.LftValid (Env.hctx Γ₀ Ω) a)
    (hwP : Write vs₀[k₀] R (.adt T n false (some (αs', θ)) τs' vs ηs none φ) f₀')
    (hre : ∀ T_d₀', D.HasTypeDecl T₀ T_d₀' →
      ∀ (hk' : k₀ < (T_d₀'.fieldTypesExists n₀ αs₀ τs₀ (ηs₀.map some)).length),
        BC.Subtype D Δ.toBC (Env.hctx Γ₀ Ω) (Value.alphaAt (Env.hctx Γ₀ Ω) ∅ root P)
          f₀'.toBC (T_d₀'.fieldTypesExists n₀ αs₀ τs₀ (ηs₀.map some))[k₀])
    (hΑ : BC.NormIdxOK (Env.hctx Γ₀ Ω) a (Value.alphaAt (Env.hctx Γ₀ Ω) ∅ root P)) :
    ∃ out, Env.RelaxStepAtDepthF D Δ Γ₀ π_b.pos Ω (Ω.update π_b.pos out) ∧
      (Ω.update π_b.pos out).bindings[π_b.pos]? = some (.named x, out) ∧
      Read out π_b.projs (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) ∧ out.PinAlong π_b.projs ∧
      (Ω.update π_b.pos out).PinnablePath α₀ π_b ∧
      Read out (P ++ .field k₀ :: R) (.adt T n false (some (αs', θ)) τs' vs ηs none φ) ∧
      Value.alphaAt (Env.hctx Γ₀ Ω) ∅ out (P ++ .field k₀ :: R) =
        Value.alphaAt (Env.hctx Γ₀ Ω) (Value.alphaAt (Env.hctx Γ₀ Ω) ∅ root P) vs₀[k₀] R ∧
      BC.NormIdxOK (Env.hctx Γ₀ Ω) a (Value.alphaAt (Env.hctx Γ₀ Ω) ∅ out (P ++ .field k₀ :: R)) ∧
      (T_d.NonStruct_m529B →
        Env.RelaxStepGoodS_m529B D Δ Γ₀ π_b Ω (Ω.update π_b.pos out)) := by
  have hcons : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
  have hwf : Env.WellFormedAndLive D Δ Γ₀ Ω := hcons ▸ hinv.core.wellFormedAndLive
  have hD : D.WellFormed := hwf.declsWf
  have hmemΩ : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hwfR := hwf.bindingsWf _ hmemΩ
  have hP' : π_b.projs = (P ++ .field k₀ :: R) ++ (.field k :: Q) := by simp [hP]
  have hrK : Read root (P ++ .field k₀ :: R) (.adt T n false (some (αs, θ)) τs vs ηs none φ) :=
    hK₀.append (.fieldAdt rfl (List.getElem?_eq_getElem hk₀) rfl hK)
  have hpa' := hpa
  rw [hP'] at hpa'
  have hspK := Value.PinAlong.foldedSpine _ (Value.PinAlong.prefix_of_append _ hpa')
  have hspK₀ : root.FoldedSpineAlong P := by
    have hpa₀ := hpa
    rw [hP] at hpa₀
    exact Value.PinAlong.foldedSpine P (Value.PinAlong.prefix_of_append P hpa₀)
  have hwfK₀ := Value.WellFormed.read_at_spine hK₀ hwfR hspK₀
  have hwfK := Value.WellFormed.read_at_spine hrK hwfR hspK
  set Γh := Env.hctx Γ₀ Ω with hΓh
  have hkill : Γh.killOpt none = Γh := BC.LftCtx.kill_eq_of_dead (.emptyDead rfl)
  obtain ⟨out, hwK⟩ := read_write_exists hK₀
    (.adt T₀ n₀ false (some (αs₀, θ₀)) τs₀ (vs₀.set k₀ f₀') ηs₀ none φ₀)
  have hwAll : Write root (P ++ .field k₀ :: R)
      (.adt T n false (some (αs', θ)) τs' vs ηs none φ) out :=
    Write.append hK₀ (.fieldAdt rfl (List.getElem?_eq_getElem hk₀) rfl rfl hwP) hwK
  have hwfK' : (Value.adt T n false (some (αs, θ)) τs vs ηs none φ).WellFormed D Δ Γh
      (Value.alphaAt Γh (Value.alphaAt Γh ∅ root P) vs₀[k₀] R) := by
    rw [Value.alphaAt_append hK₀] at hwfK
    simpa only [Value.alphaAt, List.getElem?_eq_getElem hk₀] using hwfK
  have hre' : ∀ T_d₀', D.HasTypeDecl T₀ T_d₀' →
      ∀ (hk' : k₀ < (T_d₀'.fieldTypesExists n₀ αs₀ τs₀ (ηs₀.map some)).length),
        BC.Subtype D Δ.toBC (Γh.killOpt none) (Value.alphaAt Γh ∅ root P)
          f₀'.toBC (T_d₀'.fieldTypesExists n₀ αs₀ τs₀ (ηs₀.map some))[k₀] := by
    intro T_d' hT' hk'
    rw [hkill]
    exact hre T_d' hT' hk'
  have hrelax : Env.RelaxStepAtDepthF D Δ Γ₀ π_b.pos Ω (Ω.update π_b.pos out) :=
    ⟨x, root, out, P, T₀, n₀, αs₀, θ₀, τs₀, vs₀, ηs₀, none, φ₀, k₀, hk₀, R, T, n, αs, αs',
      θ, τs, τs', vs, ηs, φ, T_d, f₀', hget, hspK₀, hK₀, hwK, hwfK₀,
      hR.loanSpine, hK, hwP, hT, hdata, hαval, hτval,
      fun h => absurd h (Nat.not_le.mpr hcur), hwfK', hre', rfl⟩
  /- round m533B: the data of a carried P-RELAX (`Env.RelaxStepGood_m529B.ff`) -/
  have hgood : T_d.NonStruct_m529B →
      Env.RelaxStepGoodS_m529B D Δ Γ₀ π_b Ω (Ω.update π_b.pos out) := fun hns =>
    ⟨x, root, out, P, T₀, n₀, αs₀, θ₀, τs₀, vs₀, ηs₀, none, φ₀, k₀, hk₀, R, .field k :: Q, T, n,
      αs, αs', θ, τs, τs', vs, ηs, φ, T_d, f₀', hget, hspK₀, hK₀, hwK, hR, hP, hK, hwP, hT, hns,
      hdata, hwfK', hre', rfl⟩
  obtain ⟨-, -, -, hhid₁, hanc₁⟩ := (hrelax.toLeaf hD).simInvariant_cur hinv hcur
  obtain ⟨-, hchain⟩ := Env.FoldPassCarry.hctx_chain_eq (Γ₀ := Γ₀) hhid₁ (fun q => by rw [hanc₁])
  have hget₁ : (Ω.update π_b.pos out).bindings[π_b.pos]? = some (.named x, out) := by
    rw [Env.bindings_update Ω π_b.pos out hget]
    simp [(List.getElem?_eq_some_iff.mp hget).1]
  have hch : ∀ e, (Value.adt T n false (some (αs', θ)) τs' vs ηs none φ).childAt e =
      (Value.adt T n false (some (αs, θ)) τs vs ηs none φ).childAt e := fun e => by
    cases e with
    | _ => rfl
  have hrr₁ : Read out π_b.projs (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) := by
    rw [hP'] at hrr ⊢
    exact Write.read_below_foldPass hrK hwAll hch (by simp) hrr
  have hpin₁ : (Ω.update π_b.pos out).PinnablePath α₀ π_b := by
    obtain ⟨x', root', hget', hpa₀⟩ := hpin
    rw [hget] at hget'
    cases hget'
    refine ⟨x, out, hget₁, ?_⟩
    have hpa₀' : root.PinnableAlong (fun η => η = α₀ ∨ η ∈ Ω.chain α₀) π_b.projs := hpa₀
    rw [hP'] at hpa₀' ⊢
    have h := Write.pinnableAlong_header_foldPass hrK hwAll hch id hpa₀'
    intro P₁ e P₂ y hs hy hb
    refine h P₁ e P₂ y hs hy ?_
    simpa only [hchain] using hb
  have hpa₁ : out.PinAlong π_b.projs := by
    obtain ⟨_, _, hg, hpp⟩ := hpin₁
    rw [hget₁] at hg
    cases hg
    exact Value.PinnableAlong.pinAlong hrr₁ hpp hpa.var_not_mem
  have hrK₀₁ : Read out P (.adt T₀ n₀ false (some (αs₀, θ₀)) τs₀ (vs₀.set k₀ f₀') ηs₀ none φ₀) :=
    hwK.readback
  have hidx : Value.alphaAt Γh ∅ out (P ++ .field k₀ :: R) =
      Value.alphaAt Γh (Value.alphaAt Γh ∅ root P) vs₀[k₀] R := by
    rw [Value.alphaAt_append hrK₀₁]
    simp only [Value.alphaAt, List.getElem?_set_self hk₀]
    rw [Value.alphaAt_write_self hwP]
    have hnp' : ¬ (P ++ .field k₀ :: R) <+: P := fun h => by
      have := h.length_le
      simp only [List.length_append, List.length_cons] at this
      omega
    rw [Value.alphaAt_write hwAll hnp']
  refine ⟨out, hrelax, hget₁, hrr₁, hpa₁, hpin₁, hwAll.readback, hidx, ?_, hgood⟩
  rw [hidx]
  exact Value.alphaAt_good_struct_m420A (G := fun μ => ¬ BC.NormBad Γh a μ)
    (fun _ _ hxb hb hbad => hb (hbad.mono_foldPassL hxb)) R hR hΑ

/-- **The P-RELAX chain from the current state** (round m435A; the pass twin of the End exit's
    `Env.exitLiveWalk_chainAt_m432A`): the pass's subject (view `a`, current frame) below a parent
    fold `K₀` read at `P` whose field `k` is a chain `Env.ExitChainFP_m432A` against its declared
    field type `τ`, no lifetime of `τ` and no member of `K₀`'s index `NormBad` for `a`, has a run
    of pass steps keeping both counts to a state where NORM is ready (guarded: current frame) or
    DEAD-RIGHT-F applies. By induction on the chain, outermost first:
    * `leaf`: NORM at `K₀` (`Value.normReadyAlong_of_normOK`) or a Dead-Right crossing at / above
      the subject (`Env.FoldDeadRightStep.of_deadRightAlong`);
    * `step`: the inversion at `K₀` (`Env.chainRelax_m432A`): a Dead-Right crossing along `R`
      (DEAD-RIGHT-F at `K₀`), or P-RELAX of `K` to the image `K'` (`fold_pass_relaxS_m435A`),
      then the chain at `K'` (its field type's lifetimes are header lifetimes of `K'`, lifetimes
      of `τ`, or existentials of `K`: `Env.foldPass_fieldType_not_normBad`; its index is the one
      along the structural `R`). -/
theorem fold_pass_chainS_m435A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {γs : List Lifetime} (hh : HideCtx Γ γs) {A : Lifetime → Prop} {π_b : Path} {ℓ : LoanId}
    {α₀ a : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value} (hA : A α₀) :
    ∀ {f : Value} {τ : BC.Ty} {rest : PathElems},
      Env.ExitChainFP_m432A D f τ rest →
      ∀ {Ω : Env} {x : String} {root : Value} {P : PathElems} {T : String} {n : Nat}
        {αs : List (Option Lifetime)} {θ : BC.Ty} {τs : List BC.Ty} {vs : List Value}
        {ηs : List Lifetime} {φ : Bool} {k : Nat} {T_d : BC.TypeDecl},
      Env.SimInvariant D Δ (hideBase Γ γs) [] Ω →
      (∀ c ∈ Ω.upConstraints, c.longer ∉ γs) →
      Env.DeadVisiblePinnedP A Ω →
      (∀ a, A a → a ∈ γs ∨ a ∈ Ω.hidden) →
      (∀ a, A a → a ∈ γs ∨ ∃ γ ∈ γs, Relation.TransGen
        (fun x y => (x, y) ∈ Ω.anchors ∧ (x ∈ Ω.hidden ∨ x ∈ γs)) γ a) →
      ¬ Ω.ProtAfterHide Γ γs α₀ →
      π_b.pos < Ω.curFrame.bindings.length →
      Ω.bindings[π_b.pos]? = some (.named x, root) →
      Read root π_b.projs (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) → root.PinAlong π_b.projs →
      Ω.PinnablePath α₀ π_b → π_b.projs = P ++ .field k :: rest →
      Read root P (.adt T n false (some (αs, θ)) τs vs ηs none φ) → vs[k]? = some f →
      D.HasTypeDecl T T_d → ∀ (hk : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
      (T_d.fieldTypesExists n αs τs (ηs.map some))[k] = τ →
      BC.NormIdxOK (Env.hctx (hideBase Γ γs) Ω) a
        (Value.alphaAt (Env.hctx (hideBase Γ γs) Ω) ∅ root P) →
      (∀ y ∈ τ.lifetimes, ¬ BC.NormBad (Env.hctx (hideBase Γ γs) Ω) a (some y)) →
      ∃ Ω₁, Env.FoldPassStep D Δ (hideBase Γ γs) A Ω Ω₁ ∧
        Ω₁.rlTrueCount = Ω.rlTrueCount ∧ Ω₁.openMbCount = Ω.openMbCount ∧
        ∃ x₁ root₁, Ω₁.bindings[π_b.pos]? = some (.named x₁, root₁) ∧
          Read root₁ π_b.projs (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) ∧ root₁.PinAlong π_b.projs ∧
          ¬ Ω₁.VisiblePath π_b ∧ Ω₁.PinnablePath α₀ π_b ∧
          (root₁.NormReadyGuarded_m171C D Δ (hideBase Γ γs) Ω₁ π_b.pos
            (fun a => Ω₁.curFrame.bindings.length ≤ π_b.pos → a ∈ (hideBase Γ γs).frozen ∨
              a ∈ Ω₁.hidden) π_b.projs (.mutBorrow ℓ α₀ none τ_p_0 τ_p w) ∨
            ∃ Ω₂, Env.FoldDeadRightStep D Δ (hideBase Γ γs) Ω₁ Ω₂) := by
  intro f τ rest hch
  induction hch with
  | @leaf f τ Q β τ'_p τ'_c hQ hst =>
      intro Ω x root P T n αs θ τs vs ηs φ k T_d hinv _ hdvp _ _ _ hcur hget hrr hpa hpin hP hK
        hf hT hk hτ hΑ hτok
      subst hτ
      have hcons : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
      have hwf : Env.WellFormedAndLive D Δ (hideBase Γ γs) Ω := hcons ▸ hinv.core.wellFormedAndLive
      have hl : Ω.lookup π_b.pos = some root := by simp [Env.lookup, hget]
      refine ⟨Ω, ⟨.refl, hinv, rfl, hdvp, rfl, fun _ => Iff.rfl, .refl _,
        fun _ _ _ _ _ _ _ => Env.FoldPassCarryX.refl Ω, .refl, .inl id⟩, rfl, rfl, x, root, hget,
        hrr, hpa, ?_, hpin, ?_⟩
      · have h := Call.Env.not_visiblePath_field (E := Ω) (p := π_b.pos) (Q := P)
          (.base hl hK) k Q
        obtain ⟨pos, projs⟩ := π_b
        simp only at hP
        subst hP
        exact h
      · refine (Value.normReadyAlong_of_normOK hwf.declsWf
          (hwf.bindingsWf _ (List.mem_of_getElem? hget)) hpa hrr hP hK hf hQ hΑ
          fun T_d' hT' hk' => ?_).imp (Value.NormReadyGuarded_m171C.of_cur hcur)
          fun ⟨hQd, T_d', hT', hk', hdr⟩ => ?_
        rotate_left
        · obtain ⟨hkv, rfl⟩ := List.getElem?_eq_some_iff.mp hf
          have hhw : Env.HiddenWf (hideBase Γ γs) Ω := hcons ▸ hinv.hiddenWf
          have hpa₀ := hpa
          rw [hP] at hpa₀
          rw [BC.LftCtx.kill_eq_of_dead (.emptyDead rfl)] at hdr
          obtain ⟨o, hdrs⟩ := Env.FoldDeadRightStep.of_deadRightAlong hwf hhw hcur hget
            (Value.PinAlong.foldedSpine P (Value.PinAlong.prefix_of_append P hpa₀)) hK hkv hQd hT'
            hk' hdr
          exact ⟨_, hdrs⟩
        cases hT'.unique hT
        refine ⟨β, τ'_p, τ'_c, hst, fun y hy => ?_⟩
        subst hy
        refine hτok y (hst.lifetimes_subset ?_)
        simp only [BC.Ty.lifetimes]
        exact Finset.mem_union_left _ (Finset.mem_union_left _ BC.mem_freeLifetimes_some)
  | @step f τ R S k₁ T₁ n₁ αs₁ αs₁' θ₁ τs₁ τs₁' vs₁ ηs₁ φ₁ f₁ T_d₁ hR hK₁ hst' _ hf₁ hT₁ hk₁
      _ ih =>
      intro Ω x root P T n αs θ τs vs ηs φ k T_d hinv hγ_up hdvp hAh hAr hnp hcur hget hrr hpa hpin
        hP hK hf hT hk hτ hΑ hτok
      subst hτ
      obtain ⟨hkv, rfl⟩ := List.getElem?_eq_some_iff.mp hf
      have hcons : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
      have hwf : Env.WellFormedAndLive D Δ (hideBase Γ γs) Ω := hcons ▸ hinv.core.wellFormedAndLive
      have hhw : Env.HiddenWf (hideBase Γ γs) Ω := hcons ▸ hinv.hiddenWf
      have hD : D.WellFormed := hwf.declsWf
      have hl : Ω.lookup π_b.pos = some root := by simp [Env.lookup, hget]
      have hpa₀ := hpa
      rw [hP] at hpa₀
      have hQ₀s : root.FoldedSpineAlong P :=
        Value.PinAlong.foldedSpine P (Value.PinAlong.prefix_of_append P hpa₀)
      have hbot : PathElem.bot ∉ P := fun hb => hpa.bot_not_mem (by
        rw [hP]
        exact List.mem_append_left _ hb)
      have hnv : ¬ Ω.VisiblePath π_b := by
        have h := Call.Env.not_visiblePath_field (E := Ω) (p := π_b.pos) (Q := P)
          (.base hl hK) k (R ++ .field k₁ :: S)
        obtain ⟨pos, projs⟩ := π_b
        simp only at hP
        subst hP
        exact h
      rcases Env.chainRelax_m432A hwf hhw hget hQ₀s hbot hK hkv hT hk hR hK₁ hst' with
        hdr | ⟨T_d', f₀', hT', hdata, hτval, hαval, hwP, hre⟩
      · -- a Dead-Right crossing of `K₀`'s field typing along `R`: DEAD-RIGHT-F at `K₀`
        obtain ⟨o, hdrs⟩ := Env.FoldDeadRightStep.of_deadRightAlong hwf hhw hcur hget hQ₀s hK hkv
          hR hT hk hdr
        exact ⟨Ω, ⟨.refl, hinv, rfl, hdvp, rfl, fun _ => Iff.rfl, .refl _,
          fun _ _ _ _ _ _ _ => Env.FoldPassCarryX.refl Ω, .refl, .inl id⟩, rfl, rfl, x, root, hget,
          hrr, hpa, hnv, hpin, .inr ⟨_, hdrs⟩⟩
      cases hT'.unique hT₁
      have hP' : π_b.projs = P ++ .field k :: (R ++ .field k₁ :: S) := hP
      obtain ⟨out, hrelax, hget₁, hrr₁, hpa₁, hpin₁, hrK₁, hidx, hΑ₁, -⟩ :=
        fold_pass_relaxS_m435A hinv hcur hget hrr hpa hpin hP' hK hkv hR hK₁ hT₁ hdata hτval
          hαval hwP hre hΑ
      obtain ⟨hstep₁, hmb₁⟩ := fold_pass_leaf (A := A) hinv hdvp (hrelax.toLeaf hD) hcur
      have hhid₁ := hstep₁.2.2.2.2.1
      have hanc₁ := hstep₁.2.2.2.2.2.1
      have hAh₁ : ∀ a, A a → a ∈ γs ∨ a ∈ (Ω.update π_b.pos out).hidden := by
        rw [hhid₁]
        exact hAh
      have hAr₁ : ∀ a, A a → a ∈ γs ∨ ∃ γ ∈ γs, Relation.TransGen
          (fun x y => (x, y) ∈ (Ω.update π_b.pos out).anchors ∧
            (x ∈ (Ω.update π_b.pos out).hidden ∨ x ∈ γs)) γ a := by
        simp only [hhid₁, hanc₁]
        exact hAr
      have hnp₁ : ¬ (Ω.update π_b.pos out).ProtAfterHide Γ γs α₀ := by
        rw [Env.protAfterHide_congr hhid₁ hanc₁]
        exact hnp
      have hΘ₁ := (Env.FoldPassCarry.hctx_chain_eq (Γ₀ := hideBase Γ γs) hhid₁ hanc₁).1
      have hcur₁ : π_b.pos < (Ω.update π_b.pos out).curFrame.bindings.length := by
        rw [Env.curFrame_bindings_length_update]
        exact hcur
      have hP₁ : π_b.projs = (P ++ .field k :: R) ++ .field k₁ :: S := by simp [hP]
      -- no lifetime of the next field type is bad
      have hrK : Read root (P ++ .field k :: R)
          (.adt T₁ n₁ false (some (αs₁, θ₁)) τs₁ vs₁ ηs₁ none φ₁) :=
        hK.append (.fieldAdt rfl (List.getElem?_eq_getElem hkv) rfl hK₁)
      have hfoldsK : (ηs₁, none) ∈ Ω.folds :=
        EnvRead.mem_folds (π := ⟨π_b.pos, P ++ .field k :: R⟩) (.base hl hrK)
      have haα : BC.LftLe (Env.hctx (hideBase Γ γs) Ω) (some a) (some α₀) :=
        hwf.toWellFormed.view_le_init (.base hl hrr)
      have hupper : ∀ y ∈ (Value.adt T₁ n₁ false (some (αs₁', θ₁)) τs₁' vs₁ ηs₁ none φ₁).toBC.lifetimes,
          ¬ BC.NormBad (Env.hctx (hideBase Γ γs) Ω) a (some y) :=
        fun y hy => hτok y (hst'.lifetimes_subset hy)
      have hτok₁ := Env.foldPass_fieldType_not_normBad hh hhw (hcons ▸ hinv.upWf) hγ_up
        (hAr α₀ hA) hnp haα hfoldsK hupper hk₁
      rw [← hΘ₁] at hτok₁ hΑ₁
      obtain ⟨Ω₂, hstep₂, hrl₂, hmb₂, hrest⟩ := ih hstep₁.2.1
        (by simpa only [Env.upConstraints_update] using hγ_up) hstep₁.2.2.2.1 hAh₁ hAr₁ hnp₁ hcur₁
        hget₁ hrr₁ hpa₁ hpin₁ hP₁ hrK₁ hf₁ hT₁ hk₁ rfl hΑ₁ hτok₁
      refine ⟨Ω₂, hstep₁.trans hstep₂, ?_, ?_, hrest⟩
      · rw [hrl₂, hrelax.rlTrueCount_eq]
      · rw [hmb₂, hmb₁]

end BorrowCheck.LLBCA

end
