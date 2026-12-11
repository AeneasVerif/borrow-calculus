module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.MembersExit243

/-!
# The member fact across the post-phase walk, chain steps included (round m252B)

The chain step of the post-phase walk (`Value.RaiseWrap.step`, corrected in round m244B: a
between-raise with clause 4 of the fold pass's certificate, `Value.RaiseLocal_m224B`, at the
raised inner fold) keeps every position deep below `⊥` off the leaf. Round m243A had this as the
hypothesis `Env.WalkChainKB_m243A`; here it is a theorem:
* `Value.RaiseWrap.hdrChainKB_m252B`: a raise is its leaf write followed by a chain of header
  writes each certified by clause 4 (`Value.HdrChainKB_m252B`; the top header is the walk step's
  anchor, whose header `Env.PostWalkStepW` keeps);
* `Value.HdrChainKB_m252B.belowBotD`: deep `⊥` along a certified chain
  (`Value.BelowBotD.write_raise_m252B`, the m224B lemma for a raised fold of any `ζ`);
* `Env.PostWalkStepW.tuN_m252B`, `Env.PostWalkStep.tuN_m252B`: P3-N (every family) across a walk
  step with no hypothesis; `Env.MembersUnexposed_m210C.postWalkStep_m252B`: the member fact
  `outer_unexposed` across it (anchors kept, `Env.PostWalkCarry`).

Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx}

/-- `Value.TypeAnchor.write_raise_m224B` for a raised fold of any `ζ`. -/
theorem Value.TypeAnchor.write_raise_m252B {root root' v : Value} {W Q : PathElems} {τ : BC.Ty}
    {T₁ : String} {n₁ : Nat} {αs₁ αs'₁ : List (Option Lifetime)} {θ₁ : BC.Ty}
    {τs₁ τs'₁ : List BC.Ty} {vs₁ : List Value} {ηs₁ : List Lifetime} {ζ₁ : Option Lifetime}
    {φ₁ : Bool}
    (h : root.TypeAnchor D Q v τ)
    (hw : Write root W (.adt T₁ n₁ false (some (αs'₁, θ₁)) τs'₁ vs₁ ηs₁ ζ₁ φ₁) root')
    (hr : Read root W (.adt T₁ n₁ false (some (αs₁, θ₁)) τs₁ vs₁ ηs₁ ζ₁ φ₁))
    (hloc : Value.RaiseLocal_m224B D T₁ n₁ αs₁ αs'₁ τs₁ τs'₁ vs₁ ηs₁)
    {P : PathElems} {A : BC.Ty} (hst : Value.StructAtD D true v τ P (.bot A)) :
    ∃ (v' : Value) (τ' : BC.Ty) (P₁ P₂ : PathElems) (A' : BC.Ty), P = P₁ ++ P₂ ∧
      root'.TypeAnchor D Q v' τ' ∧ Value.StructAtD D true v' τ' P₁ (.bot A') := by
  have hH : Value.WalkHeadEqTuD (.adt T₁ n₁ false (some (αs₁, θ₁)) τs₁ vs₁ ηs₁ ζ₁ φ₁)
      (.adt T₁ n₁ false (some (αs'₁, θ₁)) τs'₁ vs₁ ηs₁ ζ₁ φ₁) := Value.walkHeadEq_adtHdr_m224B
  obtain ⟨Q₀, hsp, hrQ, hcase⟩ := h
  have hsp' := Value.FoldedSpineAlong.write_same_tuD hsp hw hr hH
  obtain ⟨v', hrQ', hv'⟩ := Write.read_same_tuD hw hr hH.1 hrQ
  have hwalk : Value.StructAtD D true v' τ P (.bot A) := by
    rcases hv' with ⟨rfl, rfl, rfl⟩ | rfl | ⟨Z, rfl, -, hwZ⟩
    · exact hst.of_headEq_tuD hH
    · exact hst
    · obtain ⟨m, hrm, hrest⟩ := Read.split hr
      obtain rfl := Read.det hrm hrQ
      exact hst.write_same_tuD hwZ hrest hH
  rcases hcase with ⟨k, T, m, αs, θ₀, τs, vs, ηs, ζ, φ, T_d, rfl, hrK, hT, hτ⟩ |
      ⟨α, τ_p, β, τ_f, c, rfl, hrB, hτe⟩ | ⟨α, τ_p, τ_c, β, τ_f, c, rfl, hrL, hcs, hres, hτe⟩
  · obtain ⟨n', hrn', hn'⟩ := Write.read_same_tuD hw hr hH.1 hrK
    rcases hn' with ⟨hWQ, hne, rfl⟩ | rfl | ⟨Z, -, hZ, hwZ⟩
    · /- the anchor is a field of the raised fold: the anchor-local clause -/
      subst hWQ
      cases hne
      have hv'v : v' = v := by
        rcases hv' with ⟨hWW, -, -⟩ | rfl | ⟨Z, hWZ, -, -⟩
        · have := congrArg List.length hWW
          simp at this
        · rfl
        · have := congrArg List.length hWZ
          simp at this
      subst hv'v
      have hvk : vs₁[k]? = some v' := by
        obtain ⟨d, hd, hdx⟩ := Read.split hrQ
        obtain rfl := Read.det hd hr
        obtain ⟨c₂, hc₂, hrc₂⟩ := Read.cons_iff.mp hdx
        obtain rfl := Read.det hrc₂ (.base rfl rfl)
        simpa [Value.childAt] using hc₂
      obtain ⟨τ', S₁a, S₁b, A', rfl, hτ', hst'⟩ := hloc T_d k v' τ P A hT hvk hτ hst
      exact ⟨v', τ', S₁a, S₁b, A', rfl, ⟨W, hsp', hrQ', .inl ⟨k, T₁, n₁, αs'₁, θ₁, τs'₁, vs₁, ηs₁,
        ζ₁, φ₁, T_d, rfl, hrn', hT, hτ'⟩⟩, hst'⟩
    · exact ⟨v', τ, P, [], A, by simp, ⟨Q₀, hsp', hrQ', .inl ⟨k, T, m, αs, θ₀, τs, vs, ηs, ζ,
        φ, T_d, rfl, hrn', hT, hτ⟩⟩, hwalk⟩
    · obtain ⟨vs', rfl⟩ := Write.adt_fwd_tuD hwZ hZ
      exact ⟨v', τ, P, [], A, by simp, ⟨Q₀, hsp', hrQ', .inl ⟨k, T, m, αs, θ₀, τs, vs', ηs, ζ,
        φ, T_d, rfl, hrn', hT, hτ⟩⟩, hwalk⟩
  · obtain ⟨n', hrn', hn'⟩ := Write.read_same_tuD hw hr hH.1 hrB
    obtain ⟨c', rfl⟩ : ∃ c', n' = .activatedResBorrow α τ_p β τ_f c' := by
      rcases hn' with ⟨-, he, -⟩ | rfl | ⟨Z, -, hZ, hwZ⟩
      · cases he
      · exact ⟨c, rfl⟩
      · exact Write.arb_fwd_tuD hwZ hZ
    exact ⟨v', τ, P, [], A, by simp, ⟨Q₀, hsp', hrQ', .inr (.inl ⟨α, τ_p, β, τ_f, c', rfl, hrn',
      hτe⟩)⟩, hwalk⟩
  · obtain ⟨n', hrn', hn'⟩ := Write.read_same_tuD hw hr hH.1 hrL
    obtain ⟨c₁, rfl⟩ : ∃ c₁, n' = .activatedResLoan α τ_p τ_c β τ_f c₁ := by
      rcases hn' with ⟨-, he, -⟩ | rfl | ⟨Z, -, hZ, hwZ⟩
      · cases he
      · exact ⟨c, rfl⟩
      · exact Write.arl_fwd_tuD hwZ hZ
    have hrc : Read root (Q₀ ++ [.loan]) c := hrL.append (Read.cons_iff.mpr ⟨c, rfl, .base rfl rfl⟩)
    obtain ⟨c₂, hrc₂, hc₂⟩ := Write.read_same_tuD hw hr hH.1 hrc
    have hrc₁ : Read root' (Q₀ ++ [.loan]) c₁ :=
      hrn'.append (Read.cons_iff.mpr ⟨c₁, rfl, .base rfl rfl⟩)
    obtain rfl := Read.det hrc₂ hrc₁
    refine ⟨v', τ, P, [], A, by simp, ⟨Q₀, hsp', hrQ', .inr (.inr ⟨α, τ_p, τ_c, β, τ_f, c₂, rfl,
      hrn', ?_, ?_, hτe⟩)⟩, hwalk⟩
    · rcases hc₂ with ⟨-, rfl, rfl⟩ | rfl | ⟨Z, -, hZ, hwZ⟩
      · exact hH.2.1 _ hcs
      · exact hcs
      · cases Z with
        | nil => exact absurd rfl hZ
        | cons e₁ Z => exact (Write.foldedSpineAlong_single hwZ .loan).mpr hcs
    · rcases hc₂ with ⟨-, rfl, rfl⟩ | rfl | ⟨Z, hWZ, -, hwZ⟩
      · exact fun h => hres (hH.2.2.2.2.2.2.2.2.2.1 h)
      · exact hres
      · refine fun h => hres (Write.holdsLiveRes_back hwZ (fun hx m hm => ?_) h)
        obtain rfl := Read.det (hWZ ▸ hr) (hrc.append hm)
        exact hH.2.2.2.2.2.2.2.2.2.1 hx

/-- `Value.BelowBotD.write_raise_m224B` for a raised fold of any `ζ`. -/
theorem Value.BelowBotD.write_raise_m252B {root root' : Value} {W S : PathElems}
    {T₁ : String} {n₁ : Nat} {αs₁ αs'₁ : List (Option Lifetime)} {θ₁ : BC.Ty}
    {τs₁ τs'₁ : List BC.Ty} {vs₁ : List Value} {ηs₁ : List Lifetime} {ζ₁ : Option Lifetime}
    {φ₁ : Bool} (h : root.BelowBotD D S)
    (hw : Write root W (.adt T₁ n₁ false (some (αs'₁, θ₁)) τs'₁ vs₁ ηs₁ ζ₁ φ₁) root')
    (hr : Read root W (.adt T₁ n₁ false (some (αs₁, θ₁)) τs₁ vs₁ ηs₁ ζ₁ φ₁))
    (hloc : Value.RaiseLocal_m224B D T₁ n₁ αs₁ αs'₁ τs₁ τs'₁ vs₁ ηs₁) : root'.BelowBotD D S := by
  obtain ⟨Q, v, τ, S₁, S₂, A, rfl, hanc, hst⟩ := h
  obtain ⟨v', τ', P₁, P₂, A', rfl, hanc', hst'⟩ := hanc.write_raise_m252B hw hr hloc hst
  exact ⟨Q, v', τ', P₁, P₂ ++ S₂, A', by simp only [List.append_assoc], hanc', hst'⟩

/-- Proof-only (round m252B): **a chain of header writes, each certified by clause 4**
    (`Value.RaiseLocal_m224B`, read at the raised fold's children as written). -/
inductive Value.HdrChainKB_m252B (D : BC.DeclCtx) : Value → Value → Prop
  | refl (v : Value) : Value.HdrChainKB_m252B D v v
  | step {v v₁ v' : Value} {Z : PathElems} {T : String} {n : Nat}
      {αs : List (Option Lifetime)} {θ : BC.Ty} {τs τs' : List BC.Ty} {vs : List Value}
      {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool} :
      Read v Z (.adt T n false (some (αs, θ)) τs vs ηs ζ φ) →
      Value.RaiseLocal_m224B D T n αs αs τs τs' vs ηs →
      Write v Z (.adt T n false (some (αs, θ)) τs' vs ηs ζ φ) v₁ →
      Value.HdrChainKB_m252B D v₁ v' → Value.HdrChainKB_m252B D v v'

theorem Value.HdrChainKB_m252B.trans {v v' v'' : Value} (h : Value.HdrChainKB_m252B D v v')
    (h' : Value.HdrChainKB_m252B D v' v'') : Value.HdrChainKB_m252B D v v'' := by
  induction h with
  | refl => exact h'
  | step hr hl hw _ ih => exact .step hr hl hw (ih h')

/-- A certified chain is a chain of header writes. -/
theorem Value.HdrChainKB_m252B.toHdrChain {v v' : Value} (h : Value.HdrChainKB_m252B D v v') :
    Value.HdrChain v v' := by
  induction h with
  | refl v => exact .refl v
  | step hr _ hw _ ih => exact .step hr ⟨_, _, _, _, _, _, _, _, _, rfl, rfl⟩ hw ih

/-- **A certified chain inside a node is one in its context** (`Value.HdrChain.lift`). -/
theorem Value.HdrChainKB_m252B.lift {a a' : Value} (h : Value.HdrChainKB_m252B D a a') :
    ∀ {w w' : Value} {R : PathElems}, Read w R a → Write w R a' w' →
      Value.HdrChainKB_m252B D w w' := by
  induction h with
  | refl a =>
      intro w w' R hr hw
      obtain rfl := Write.self_eq_hdr hr hw
      exact .refl _
  | @step a a₁ a' Z _ _ _ _ _ _ _ _ _ _ hrZ hl hwZ _ ih =>
      intro w w' R hr hw
      obtain ⟨w₁, hw₁⟩ := read_write_exists hr a₁
      exact .step (hr.append hrZ) hl (Write.append hr hwZ hw₁)
        (ih hw₁.readback (Write.overwrite hw₁ hw))

/-- **Deep `⊥` is kept along a certified chain** (`Value.BelowBotD.write_raise_m252B`). -/
theorem Value.HdrChainKB_m252B.belowBotD {v v' : Value} (h : Value.HdrChainKB_m252B D v v')
    {S : PathElems} (hb : v.BelowBotD D S) : v'.BelowBotD D S := by
  induction h with
  | refl => exact hb
  | step hr hl hw _ ih => exact ih (hb.write_raise_m252B hw hr hl)

/-- A raise's two ends are folded values with a header. -/
theorem Value.RaiseWrap.shape_m252B {Δ : TyVarCtx} {Γ : BC.LftCtx} {Α : BC.LftSet}
    {K K' : Value} {P : PathElems} {c : Value} {lf : Value.WrapLeaf}
    (h : Value.RaiseWrap D Δ Γ Α K K' P c lf) :
    ∃ (T : String) (n : Nat) (αs : List (Option Lifetime)) (θ : BC.Ty) (τs τs' : List BC.Ty)
      (vs vs' : List Value) (ηs : List Lifetime) (ζ : Option Lifetime) (φ : Bool),
      K = .adt T n false (some (αs, θ)) τs vs ηs ζ φ ∧
      K' = .adt T n false (some (αs, θ)) τs' vs' ηs ζ φ := by
  cases h with
  | leafBot => exact ⟨_, _, _, _, _, _, _, _, _, _, _, rfl, rfl⟩
  | leafVml => exact ⟨_, _, _, _, _, _, _, _, _, _, _, rfl, rfl⟩
  | leafRes => exact ⟨_, _, _, _, _, _, _, _, _, _, _, rfl, rfl⟩
  | leafArl => exact ⟨_, _, _, _, _, _, _, _, _, _, _, rfl, rfl⟩
  | step => exact ⟨_, _, _, _, _, _, _, _, _, _, _, rfl, rfl⟩

/-- **The decomposition of a raise with its certificates** (round m252B; `Value.RaiseWrap.hdrChain`
    with clause 4 at every inner header write): the leaf's write, then a certified chain up to the
    raised value with the TOP header kept. -/
theorem Value.RaiseWrap.hdrChainKB_m252B {Δ : TyVarCtx} {Γ : BC.LftCtx} {Α : BC.LftSet}
    {K K' : Value} {P : PathElems} {c : Value} {lf : Value.WrapLeaf}
    (h : Value.RaiseWrap D Δ Γ Α K K' P c lf) :
    ∀ (T : String) (n : Nat) (αs : List (Option Lifetime)) (θ : BC.Ty) (τs τs' : List BC.Ty)
      (vs vs' : List Value) (ηs : List Lifetime) (ζ : Option Lifetime) (φ : Bool),
      K = .adt T n false (some (αs, θ)) τs vs ηs ζ φ →
      K' = .adt T n false (some (αs, θ)) τs' vs' ηs ζ φ →
      ∃ K'', Write K P (lf.node c) K'' ∧
        Value.HdrChainKB_m252B D K'' (.adt T n false (some (αs, θ)) τs vs' ηs ζ φ) := by
  induction h with
  | @leafBot _ T n αs θ τs τs' vs ηs ζ φ k hk P c f' τ_b _ _ _ _ _ _ _ hwP =>
      intro T₀ n₀ αs₀ θ₀ τs₀ τs₀' vs₀ vs₀' ηs₀ ζ₀ φ₀ hK hK'
      simp only [Value.adt.injEq, Option.some.injEq, Prod.mk.injEq] at hK hK'
      obtain ⟨rfl, rfl, -, ⟨rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl⟩ := hK
      obtain ⟨-, -, -, -, -, rfl, -, -, -⟩ := hK'
      exact ⟨_, Write.of_cons_tuD (by simp [Value.childAt, hk]) hwP, .refl _⟩
  | @leafVml _ T n αs θ τs τs' vs ηs ζ φ k hk P N f' ρ τ_N _ _ _ _ _ _ hwP =>
      intro T₀ n₀ αs₀ θ₀ τs₀ τs₀' vs₀ vs₀' ηs₀ ζ₀ φ₀ hK hK'
      simp only [Value.adt.injEq, Option.some.injEq, Prod.mk.injEq] at hK hK'
      obtain ⟨rfl, rfl, -, ⟨rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl⟩ := hK
      obtain ⟨-, -, -, -, -, rfl, -, -, -⟩ := hK'
      exact ⟨_, Write.of_cons_tuD (by simp [Value.childAt, hk]) hwP, .refl _⟩
  | @leafRes _ T n αs θ τs τs' vs ηs ζ φ k hk P f' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hwP =>
      intro T₀ n₀ αs₀ θ₀ τs₀ τs₀' vs₀ vs₀' ηs₀ ζ₀ φ₀ hK hK'
      simp only [Value.adt.injEq, Option.some.injEq, Prod.mk.injEq] at hK hK'
      obtain ⟨rfl, rfl, -, ⟨rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl⟩ := hK
      obtain ⟨-, -, -, -, -, rfl, -, -, -⟩ := hK'
      exact ⟨_, Write.of_cons_tuD (by simp [Value.childAt, hk]) hwP, .refl _⟩
  | @leafArl _ T n αs θ τs τs' vs ηs ζ φ k hk P N f' _ _ _ _ _ _ _ _ _ _ _ hwP =>
      intro T₀ n₀ αs₀ θ₀ τs₀ τs₀' vs₀ vs₀' ηs₀ ζ₀ φ₀ hK hK'
      simp only [Value.adt.injEq, Option.some.injEq, Prod.mk.injEq] at hK hK'
      obtain ⟨rfl, rfl, -, ⟨rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl⟩ := hK
      obtain ⟨-, -, -, -, -, rfl, -, -, -⟩ := hK'
      exact ⟨_, Write.of_cons_tuD (by simp [Value.childAt, hk]) hwP, .refl _⟩
  | @step _ T n αs θ τs τs' vs ηs ζ φ k hk R P₁ K₁ K₁' f' c lf _ _ _ _ _ hrK₁ hraise hwR _ _
      hloc ih =>
      intro T₀ n₀ αs₀ θ₀ τs₀ τs₀' vs₀ vs₀' ηs₀ ζ₀ φ₀ hK hK'
      simp only [Value.adt.injEq, Option.some.injEq, Prod.mk.injEq] at hK hK'
      obtain ⟨rfl, rfl, -, ⟨rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl⟩ := hK
      obtain ⟨-, -, -, -, -, rfl, -, -, -⟩ := hK'
      obtain ⟨T₁, n₁, αs₁, θ₁, τs₁, τs₁', vs₁, vs₁', ηs₁, ζ₁, φ₁, rfl, rfl⟩ := hraise.shape_m252B
      obtain ⟨K₁'', hw₁, hch₁⟩ := ih T₁ n₁ αs₁ θ₁ τs₁ τs₁' vs₁ vs₁' ηs₁ ζ₁ φ₁ rfl rfl
      have hch₁' : Value.HdrChainKB_m252B D K₁''
          (.adt T₁ n₁ false (some (αs₁, θ₁)) τs₁' vs₁' ηs₁ ζ₁ φ₁) :=
        hch₁.trans (.step (.base rfl rfl) (hloc T₁ n₁ αs₁ θ₁ τs₁ τs₁' vs₁ vs₁' ηs₁ ζ₁ φ₁ rfl rfl)
          (.base rfl rfl) (.refl _))
      obtain ⟨f'', hf''⟩ := read_write_exists hrK₁ K₁''
      have hkc : (Value.adt T n false (some (αs, θ)) τs vs ηs ζ φ).childAt (.field k) =
          some vs[k] := by simp [Value.childAt, hk]
      refine ⟨.adt T n false (some (αs, θ)) τs (vs.set k f'') ηs ζ φ,
        Write.of_cons_tuD hkc (Write.append hrK₁ hw₁ hf''), ?_⟩
      have hkc'' : (Value.adt T n false (some (αs, θ)) τs (vs.set k f'') ηs ζ φ).childAt
          (.field k) = some f'' := by simp [Value.childAt, hk]
      have hw := Write.of_cons_tuD hkc'' (Write.overwrite hf'' hwR)
      simp only [Value.setChildTuD, List.set_set] at hw
      exact hch₁'.lift (Read.cons_iff.mpr ⟨f'', hkc'', hf''.readback⟩) hw

/-- A walk leaf's node holds no live reservation. -/
theorem Value.WrapLeaf.not_holdsLiveRes_m252B (lf : Value.WrapLeaf) (c : Value) :
    ¬ (lf.node c).HoldsLiveRes := by
  cases lf with
  | bot => simp [Value.WrapLeaf.node, Value.HoldsLiveRes]
  | vml => simp [Value.WrapLeaf.node, Value.HoldsLiveRes]
  | res => simp [Value.WrapLeaf.node, Value.HoldsLiveRes]
  | arl => simp [Value.WrapLeaf.node, Value.HoldsLiveRes]

/-- **P3-N across a W step of the post-phase walk, with no hypothesis** (round m252B): the
    step's raise is its leaf write followed by a chain of header writes certified by clause 4 of
    the corrected `Value.RaiseWrap.step` (`Value.RaiseWrap.hdrChainKB_m252B`), so a position deep
    below `⊥` off the leaf stays so (`Value.BelowBotD.write_tuD`, then
    `Value.HdrChainKB_m252B.belowBotD`); `Env.TrackedUnexposed.raiseWrite_m243A` concludes. -/
theorem Env.PostWalkStepW.tuN_m252B {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Tr : Nat → Lifetime → Prop} {Ω Ω' : Env} (h : Env.PostWalkStepW D Δ Γ Tr Ω Ω')
    (L Φ : Nat → Finset Lifetime)
    (hP3 : Env.TrackedUnexposed D L Φ Ω) : Env.TrackedUnexposed D L Φ Ω' := by
  obtain ⟨i, x, root, out, Q, T, n, αs, θ₀, τs, vs, vs', ηs, ζ, φ, P, c, lf, hget, -, hrK, hrw,
    -, -, -, -, -, -, -, hwK, rfl, -⟩ := h
  obtain ⟨K'', hwKK, hchK⟩ := hrw.hdrChainKB_m252B T n αs θ₀ τs τs vs vs' ηs ζ φ rfl rfl
  obtain ⟨r, hwr⟩ := read_write_exists hrK K''
  have hwl : Write root (Q ++ P) (lf.node c) r := Write.append hrK hwKK hwr
  have hch : Value.HdrChainKB_m252B D r out := hchK.lift hwr.readback (Write.overwrite hwr hwK)
  exact hP3.raiseWrite_m243A hget hwl hch.toHdrChain fun S hWS hb =>
    hch.belowBotD (hb.write_tuD hwl hWS fun hx => absurd hx (lf.not_holdsLiveRes_m252B c))

/-- **P3-N across a step of the post-phase walk, with no hypothesis** (round m252B): W
    (`Env.PostWalkStepW.tuN_m252B`), gated DEAD-RIGHT-F, ARL-LIFT. -/
theorem Env.PostWalkStep.tuN_m252B {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Tr : Nat → Lifetime → Prop} {Ω Ω' : Env} (h : Env.PostWalkStep D Δ Γ Tr Ω Ω')
    (L Φ : Nat → Finset Lifetime) (hP3 : Env.TrackedUnexposed D L Φ Ω) :
    Env.TrackedUnexposed D L Φ Ω' := by
  rcases h with hW | hDR | hAL | hAW | hRD | hFF | hRC
  · exact hW.tuN_m252B L Φ hP3
  · exact hDR.tuN_m243A L Φ hP3
  · exact hAL.tuN_m243A L Φ hP3
  · exact hP3.of_outFrames_eq_m244B hAW.outFrames_eq
  · exact hP3.of_outFrames_eq_m244B hRD.outFrames_eq
  · exact hP3.of_outFrames_eq_m244B hFF.outFrames_eq
  · exact hP3.of_outFrames_eq_m244B hRC.outFrames_eq

/-- **The member fact across a step of the post-phase walk** (round m252B; no chain clause): the
    anchor pairs are kept (`Env.PostWalkCarry`). -/
theorem Env.MembersUnexposed_m210C.postWalkStep_m252B {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Tr : Nat → Lifetime → Prop} {Ω Ω' : Env} (h : Env.MembersUnexposed_m210C D Γ Ω)
    (hs : Env.PostWalkStep D Δ Γ Tr Ω Ω') (ha : Ω'.anchors = Ω.anchors) :
    Env.MembersUnexposed_m210C D Γ Ω' :=
  h.of_tuN_m243A (fun L Φ => hs.tuN_m252B L Φ) ha

end BorrowCheck.LLBCA

end
