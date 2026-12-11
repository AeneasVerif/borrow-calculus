module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.TrackedUncrossableDWrite

@[expose] public section

/-! # The `StructAtD` kit across node-wise value maps (proof layer)

Round 36 (`reports/bc3-w1-r36.md`); design R27.36 §4's `StructAtD` kit, the part needed by the
P3D transports. A node-wise map `F` of values together with a map `f` of BC types
(`Value.NodeMapTuD`: `F` keeps every node's constructor and the data the structural walk reads,
maps the children by `F`, and maps a folded header's field types by `f`) carries every structural
walk forward (`Value.StructAtD.map_tuD`), and every crossing walk back
(`Value.StructAtD.map_back_tuD`). The instances are the erasure of the cyclic sets
(`Value.eraseCyclicSets`, `f = id`) and a lifetime substitution (`Value.substLifetimes σ`,
`f = BC.Ty.substLifetimes σ`). -/

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx}

/-- Proof-only: **`F` is a node-wise map of values over the type map `f`**: it keeps every node's
    constructor and what the structural walk reads there, maps children by `F`, and maps the types
    the walk enters by `f` (commuting with a declaration's field types). -/
structure Value.NodeMapTuD (D : BC.DeclCtx) (F : Value → Value) (f : BC.Ty → BC.Ty) :
    Prop where
  childAt : ∀ v e, (F v).childAt e = (v.childAt e).map F
  spine : ∀ v e, (F v).FoldedSpineAlong [e] ↔ v.FoldedSpineAlong [e]
  iteF : ∀ s b w a t, ∃ a' t', F (.ifThenElse s b w a t) = .ifThenElse s b (F w) a' t'
  iteB : ∀ v s b w' a' t', F v = .ifThenElse s b w' a' t' → ∃ w a t, v = .ifThenElse s b w a t
  boxF : ∀ w, F (.box w) = .box (F w)
  boxB : ∀ v w', F v = .box w' → ∃ w, v = .box w
  mbF : ∀ ℓ α₀ α p0 p w, ∃ ℓ' α₀' α' p0' p',
    F (.mutBorrow ℓ α₀ α p0 p w) = .mutBorrow ℓ' α₀' α' p0' p' (F w)
  mbB : ∀ v ℓ α₀ α p0 p w', F v = .mutBorrow ℓ α₀ α p0 p w' →
    ∃ ℓ' α₀' α' p0' p' w, v = .mutBorrow ℓ' α₀' α' p0' p' w
  tupF : ∀ ws, F (.tuple ws) = .tuple (ws.map F)
  tupB : ∀ v ws', F v = .tuple ws' → ∃ ws, v = .tuple ws
  adtF : ∀ T n c h τs vs ηs ζ φ, ∃ h' τs' ηs' ζ' φ',
    F (.adt T n c h τs vs ηs ζ φ) = .adt T n c h' τs' (vs.map F) ηs' ζ' φ' ∧
    ∀ (T_d : BC.TypeDecl) (αsT : List (Option Lifetime)) (τsT : List BC.Ty),
      ∃ αsT' : List (Option Lifetime),
        f (.adt T (αsT.map BC.LftVar.ofOpt) τsT) = .adt T (αsT'.map BC.LftVar.ofOpt) (τsT.map f) ∧
        T_d.fieldTypesExists n αsT' (τsT.map f) (if c then [] else ηs'.map some) =
          (T_d.fieldTypesExists n αsT τsT (if c then [] else ηs.map some)).map f
  adtB : ∀ v T n c h τs' vs' ηs' ζ' φ', F v = .adt T n c h τs' vs' ηs' ζ' φ' →
    ∃ h₀ τs vs ηs ζ φ, v = .adt T n c h₀ τs vs ηs ζ φ
  tIte : ∀ s a b, f (.ifThenElse s a b) = .ifThenElse s (f a) (f b)
  tMutLoan : ∀ α τ, ∃ α', f (.mutLoan α τ) = .mutLoan α' (f τ)
  tShrLoan : ∀ α τ, ∃ α', f (.shrLoan α τ) = .shrLoan α' (f τ)
  tBox : ∀ τ, f (.box τ) = .box (f τ)
  tMB : ∀ β p c, ∃ β' p', f (.mutBorrow β p c) = .mutBorrow β' p' (f c)
  tTup : ∀ τs, f (.tuple τs) = .tuple (τs.map f)
  tCons : ∀ T n τs υs, ∃ τs', f (.cons T n τs υs) = .cons T n τs' (υs.map f)
  tBot : ∀ A, ∃ A', f (.bot A) = .bot A'
  tBotB : ∀ τ A', f τ = .bot A' → ∃ A, τ = .bot A
  tIteB : ∀ τ s a' b', f τ = .ifThenElse s a' b' → ∃ a b, τ = .ifThenElse s a b
  tBoxB : ∀ τ x, f τ = .box x → ∃ τ₀, τ = .box τ₀
  tMBB : ∀ τ β' p' c', f τ = .mutBorrow β' p' c' → ∃ β p c, τ = .mutBorrow β p c
  tTupB : ∀ τ xs, f τ = .tuple xs → ∃ τs, τ = .tuple τs
  tConsB : ∀ τ T n τs' xs, f τ = .cons T n τs' xs → ∃ τs υs, τ = .cons T n τs υs
  tAdtB : ∀ (τ : BC.Ty) (T : String) (αs' : List (Option Lifetime)) (τs' : List BC.Ty),
    f τ = .adt T (αs'.map BC.LftVar.ofOpt) τs' →
    ∃ (αs : List (Option Lifetime)) (τs : List BC.Ty), τ = .adt T (αs.map BC.LftVar.ofOpt) τs
  /-- (F6″) live reservations are kept both ways. -/
  liveIff : ∀ v, (F v).IsLiveRes ↔ v.IsLiveRes
  /-- (fix T) holding a live reservation is kept both ways (subtree-level). -/
  holdsLiveIff : ∀ v, (F v).HoldsLiveRes ↔ v.HoldsLiveRes
  /-- (F6″, F-WKC2′) `∅` type-level loan layers. -/
  tMutLoanE : ∀ τ, f (.mutLoan none τ) = .mutLoan none (f τ)
  tShrLoanE : ∀ τ, f (.shrLoan none τ) = .shrLoan none (f τ)
  tMutLoanEB : ∀ τ x, f τ = .mutLoan none x → ∃ τ₀, τ = .mutLoan none τ₀
  tShrLoanEB : ∀ τ x, f τ = .shrLoan none x → ∃ τ₀, τ = .shrLoan none τ₀
  /-- (F6″) reserved-loan and reserved-borrow types. -/
  tResLoan : ∀ α τ_p τ_c β τ_f, ∃ α' τ_p' β',
    f (.resLoan α τ_p τ_c β τ_f) = .resLoan α' τ_p' (f τ_c) β' (f τ_f)
  tResLoanB : ∀ τ α' τ_p' τ_c' β' τ_f', f τ = .resLoan α' τ_p' τ_c' β' τ_f' →
    ∃ α τ_p τ_c β τ_f, τ = .resLoan α τ_p τ_c β τ_f
  tResBorrow : ∀ α τ_c β τ_f, ∃ α' β' τ_f',
    f (.resBorrow α τ_c β τ_f) = .resBorrow α' (f τ_c) β' τ_f'
  tResBorrowB : ∀ τ α' τ_c' β' τ_f', f τ = .resBorrow α' τ_c' β' τ_f' →
    ∃ α τ_c β τ_f, τ = .resBorrow α τ_c β τ_f
  /-- (Merge with sets of variants) set-of-variants values and types, and the declared field
      types of an ADT type (without existentials). -/
  varF : ∀ T n τs vs V, ∃ τs' V', F (.variants T n τs vs V) = .variants T n τs' (vs.map F) V'
  varB : ∀ v T n τs' vs' V', F v = .variants T n τs' vs' V' →
    ∃ τs vs V, v = .variants T n τs vs V
  tVar : ∀ T τs W, ∃ τs', f (.variants T τs W) = .variants T τs' (W.map (Option.map (List.map f)))
  tVarB : ∀ τ T τs' W', f τ = .variants T τs' W' → ∃ τs W, τ = .variants T τs W
  tAdtFields : ∀ (T_d : BC.TypeDecl) (T : String) (n : Nat) (αsT : List (Option Lifetime))
    (τsT : List BC.Ty), ∃ αsT' : List (Option Lifetime),
      f (.adt T (αsT.map BC.LftVar.ofOpt) τsT) = .adt T (αsT'.map BC.LftVar.ofOpt) (τsT.map f) ∧
      T_d.fieldTypes n αsT' (τsT.map f) = (T_d.fieldTypes n αsT τsT).map f

/-- A node-wise map sends a live reservation to one with the image content. -/
theorem Value.NodeMapTuD.rlF_tuD {F : Value → Value} {f : BC.Ty → BC.Ty}
    (hM : Value.NodeMapTuD D F f) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
    (τp : BC.Ty) (w : Value) (vis : Bool) (β₀ : Lifetime) (β : Option Lifetime)
    (τf : BC.Ty) (τs : List BC.Ty) :
    ∃ ℓ' α₀' α' τp' vis' β₀' β' τf' τs',
      F (.resLoan true ℓ α₀ α τp w vis β₀ β τf τs) =
        .resLoan true ℓ' α₀' α' τp' (F w) vis' β₀' β' τf' τs' := by
  obtain ⟨ℓ', α₀', α', τp', w', vis', β₀', β', τf', τs', he⟩ :=
    Value.IsLiveRes.eq_tuD ((hM.liveIff (.resLoan true ℓ α₀ α τp w vis β₀ β τf τs)).mpr trivial)
  have hc := hM.childAt (.resLoan true ℓ α₀ α τp w vis β₀ β τf τs) .loan
  rw [he] at hc
  simp only [Value.childAt, Option.map_some, Option.some.injEq] at hc
  subst hc
  exact ⟨ℓ', α₀', α', τp', vis', β₀', β', τf', τs', he⟩

/-- **The structural walk is carried forward by a node-wise map.** -/
theorem Value.StructAtD.map_tuD {F : Value → Value} {f : BC.Ty → BC.Ty}
    (hM : Value.NodeMapTuD D F f) {lt : Bool} {v : Value} {τ u : BC.Ty} {P : PathElems}
    (h : Value.StructAtD D lt v τ P u) : Value.StructAtD D lt (F v) (f τ) P (f u) := by
  induction h with
  | nil => exact .nil
  | @tyIte v₀ s τ₀ τ₁ A₀ A₁ P hlt _ _ ih₀ ih₁ =>
      rw [hM.tIte]
      obtain ⟨A₀', h₀⟩ := hM.tBot A₀
      obtain ⟨A₁', h₁⟩ := hM.tBot A₁
      rw [h₀] at ih₀ ⊢
      rw [h₁] at ih₁
      exact .tyIte hlt ih₀ ih₁
  | @botBelow v₀ A P hlt =>
      obtain ⟨A', h₀⟩ := hM.tBot A
      rw [h₀]
      exact .botBelow hlt
  | tyMutLoanE _ ih =>
      rw [hM.tMutLoanE]
      exact .tyMutLoanE ih
  | tyShrLoanE _ ih =>
      rw [hM.tShrLoanE]
      exact .tyShrLoanE ih
  | @tyResLoan v₀ α τ_p τ_c β τ_f u P hlt hres _ ih =>
      obtain ⟨α', τ_p', β', he⟩ := hM.tResLoan α τ_p τ_c β τ_f
      rw [he]
      exact .tyResLoan hlt (fun h => hres ((hM.holdsLiveIff _).mp h)) ih
  | @resLoanCur ℓ α₀ α τp w vis β₀ β τf τs α' τ_p τ_c β' τ_f u P hlt _ ih =>
      obtain ⟨ℓ₁, α₀₁, α₁, τp₁, vis₁, β₀₁, β₁, τf₁, τs₁, he⟩ :=
        hM.rlF_tuD ℓ α₀ α τp w vis β₀ β τf τs
      obtain ⟨α₂, τ_p₂, β₂, hτ⟩ := hM.tResLoan α' τ_p τ_c β' τ_f
      rw [he, hτ]
      exact .resLoanCur hlt ih
  | @resBorrow ℓ α₀ α τp0 τp w α' τ_c β τ_f u P hlt _ ih =>
      obtain ⟨ℓ', α₀', α₁, p0', p', he⟩ := hM.mbF ℓ α₀ α τp0 τp w
      obtain ⟨α₂, β₂, τ_f₂, hτ⟩ := hM.tResBorrow α' τ_c β τ_f
      rw [he, hτ]
      exact .resBorrow hlt ih
  | tyMutLoan hlt _ ih =>
      obtain ⟨α', he⟩ := hM.tMutLoan _ _
      rw [he]
      exact .tyMutLoan hlt ih
  | tyShrLoan hlt _ ih =>
      obtain ⟨α', he⟩ := hM.tShrLoan _ _
      rw [he]
      exact .tyShrLoan hlt ih
  | @ite s b w τ_i_0 τ' τ₀ τ₁ u P _ ih =>
      obtain ⟨a', t', he⟩ := hM.iteF s b w τ_i_0 τ'
      rw [he, hM.tIte]
      refine .ite ?_
      cases b with
      | true => exact ih
      | false => exact ih
  | @vIte s b w τ_i_0 τ' τ u P _ ih =>
      obtain ⟨a', t', he⟩ := hM.iteF s b w τ_i_0 τ'
      rw [he]
      exact .vIte ih
  | @vLoan v₀ w τ u P hl hsp hres _ ih =>
      exact .vLoan (by rw [hM.childAt, hl]; rfl) (fun hlt => (hM.spine _ _).mpr (hsp hlt))
        (fun h => hres ((hM.liveIff _).mp h)) ih
  | box _ ih =>
      rw [hM.boxF, hM.tBox]
      exact .box ih
  | @mutBorrow ℓ α₀ α τp0 τp w β τ_p τ_c u P _ ih =>
      obtain ⟨ℓ', α₀', α', p0', p', he⟩ := hM.mbF ℓ α₀ α τp0 τp w
      obtain ⟨β', q', hq⟩ := hM.tMB β τ_p τ_c
      rw [he, hq]
      exact .mutBorrow ih
  | tuple hw hτ _ ih =>
      rw [hM.tupF, hM.tTup]
      exact .tuple (by rw [List.getElem?_map, hw]; rfl) (by rw [List.getElem?_map, hτ]; rfl) ih
  | @cons T n c h τs' vs ηs ζ φ τs υs k w υ u P hw hυ _ ih =>
      obtain ⟨h', τs'', ηs', ζ', φ', he, -⟩ := hM.adtF T n c h τs' vs ηs ζ φ
      obtain ⟨τs₁, hc⟩ := hM.tCons T n τs υs
      rw [he, hc]
      exact .cons (by rw [List.getElem?_map, hw]; rfl) (by rw [List.getElem?_map, hυ]; rfl) ih
  | @variants T n c h τs' vs ηs ζ φ τs Vv υs k w υ u P hltV hnV hw hυ _ ih =>
      obtain ⟨h', τs'', ηs', ζ', φ', he, -⟩ := hM.adtF T n c h τs' vs ηs ζ φ
      obtain ⟨τs₁, hc⟩ := hM.tVar T τs Vv
      rw [he, hc]
      exact .variants hltV (by rw [BC.Variants.lookup_map_optMap, hnV]; rfl)
        (by rw [List.getElem?_map, hw]; rfl) (by rw [List.getElem?_map, hυ]; rfl) ih
  | @vField T n τsF vs VF τF k w υ u P hltV hw hυ _ ih =>
      obtain ⟨τs', V', he⟩ := hM.varF T n τsF vs VF
      rw [he]
      have hw' : (vs.map F)[k]? = some (F w) := by rw [List.getElem?_map, hw]; rfl
      cases hυ with
      | @variants τs W υs υ hnV hυk =>
          obtain ⟨τs₁, hc⟩ := hM.tVar T τs W
          rw [hc]
          exact .vField hltV hw' (.variants (by rw [BC.Variants.lookup_map_optMap, hnV]; rfl)
            (by rw [List.getElem?_map, hυk]; rfl)) ih
      | @cons τs υs υ hυk =>
          obtain ⟨τs₁, hc⟩ := hM.tCons T n τs υs
          rw [hc]
          exact .vField hltV hw' (.cons (by rw [List.getElem?_map, hυk]; rfl)) ih
      | @adt T_d αsT τsT υ hT hτk =>
          obtain ⟨αsT', hfa, hft⟩ := hM.tAdtFields T_d T n αsT τsT
          rw [hfa]
          exact .vField hltV hw' (.adt hT (by rw [hft, List.getElem?_map, hτk]; rfl)) ih
  | @adt T n c h τs' vs ηs ζ φ T_d αsT τsT k w τ u P hT hw hτ _ ih =>
      obtain ⟨h', τs'', ηs', ζ', φ', he, hfd⟩ := hM.adtF T n c h τs' vs ηs ζ φ
      obtain ⟨αsT', hfa, hft⟩ := hfd T_d αsT τsT
      rw [he, hfa]
      exact .adt hT (by rw [List.getElem?_map, hw]; rfl)
        (by rw [hft, List.getElem?_map, hτ]; rfl) ih

/-- `LftVar.ofOpt` is injective, hence so is its list map. -/
theorem List.map_ofOpt_inj_tuD {αs αs' : List (Option Lifetime)}
    (h : αs.map BC.LftVar.ofOpt = αs'.map BC.LftVar.ofOpt) : αs = αs' := by
  refine List.map_injective_iff.mpr (fun a b hab => ?_) h
  cases a with
  | none => cases b with
    | none => rfl
    | some b => simp [BC.LftVar.ofOpt] at hab
  | some a => cases b with
    | none => simp [BC.LftVar.ofOpt] at hab
    | some b => simpa [BC.LftVar.ofOpt] using hab

/-- Proof-only: the type map `f` is injective and reflects type-level loans (`id`): what a
    landing walk's type-only steps need to be pulled back. -/
def BC.Ty.TyReflectTuD (f : BC.Ty → BC.Ty) : Prop :=
  (∀ a b, f a = f b → a = b) ∧
  (∀ τ α' x, f τ = .mutLoan α' x → ∃ α τ₀, τ = .mutLoan α τ₀) ∧
  (∀ τ α' x, f τ = .shrLoan α' x → ∃ α τ₀, τ = .shrLoan α τ₀)

/-- The identity reflects types. -/
theorem BC.Ty.tyReflect_id_tuD : BC.Ty.TyReflectTuD id :=
  ⟨fun _ _ h => h, fun _ _ _ h => ⟨_, _, h⟩, fun _ _ _ h => ⟨_, _, h⟩⟩

/-- **A walk of the image pulls back along a node-wise map**: every crossing walk, and every
    landing walk when `f` reflects types (`hlt`). -/
theorem Value.StructAtD.map_back_tuD {F : Value → Value} {f : BC.Ty → BC.Ty}
    (hM : Value.NodeMapTuD D F f) {lt : Bool} (hlt : lt = false ∨ BC.Ty.TyReflectTuD f)
    {v' : Value} {τ' u' : BC.Ty} {P : PathElems}
    (h : Value.StructAtD D lt v' τ' P u') :
    ∀ {v : Value} {τ : BC.Ty}, F v = v' → f τ = τ' →
      ∃ u, Value.StructAtD D lt v τ P u ∧ f u = u' := by
  induction h with
  | nil => exact fun _ hτ => ⟨_, .nil, hτ⟩
  | @tyIte v₂ s τ₀' τ₁' A₀' A₁' P hlt' _ _ ih₀ ih₁ =>
      intro v τ hv hτ
      obtain ⟨a, b, rfl⟩ := hM.tIteB τ s τ₀' τ₁' hτ
      rw [hM.tIte] at hτ
      simp only [BC.Ty.ifThenElse.injEq] at hτ
      obtain ⟨-, rfl, rfl⟩ := hτ
      obtain ⟨u₀, hu₀, hf₀⟩ := ih₀ hv rfl
      obtain ⟨u₁, hu₁, hf₁⟩ := ih₁ hv rfl
      obtain ⟨A₀, rfl⟩ := hM.tBotB u₀ A₀' hf₀
      obtain ⟨A₁, rfl⟩ := hM.tBotB u₁ A₁' hf₁
      exact ⟨_, .tyIte hlt' hu₀ hu₁, hf₀⟩
  | @botBelow v₂ A' P hlt' =>
      intro v τ hv hτ
      obtain ⟨A, rfl⟩ := hM.tBotB τ A' hτ
      exact ⟨_, .botBelow hlt', hτ⟩
  | @tyMutLoanE v₂ x u' P _ ih =>
      intro v τ hv hτ
      obtain ⟨τ₀, rfl⟩ := hM.tMutLoanEB τ x hτ
      rw [hM.tMutLoanE] at hτ
      obtain rfl : f τ₀ = x := (BC.Ty.mutLoan.inj hτ).2
      obtain ⟨u, hu, hfu⟩ := ih hv rfl
      exact ⟨u, .tyMutLoanE hu, hfu⟩
  | @tyShrLoanE v₂ x u' P _ ih =>
      intro v τ hv hτ
      obtain ⟨τ₀, rfl⟩ := hM.tShrLoanEB τ x hτ
      rw [hM.tShrLoanE] at hτ
      obtain rfl : f τ₀ = x := (BC.Ty.shrLoan.inj hτ).2
      obtain ⟨u, hu, hfu⟩ := ih hv rfl
      exact ⟨u, .tyShrLoanE hu, hfu⟩
  | @tyResLoan v₂ α τ_p τ_c β τ_f u' P hlt' hres _ ih =>
      intro v τ hv hτ
      obtain ⟨α₀, τ_p₀, τ_c₀, β₀, τ_f₀, rfl⟩ := hM.tResLoanB τ α τ_p τ_c β τ_f hτ
      obtain ⟨α₁, τ_p₁, β₁, he⟩ := hM.tResLoan α₀ τ_p₀ τ_c₀ β₀ τ_f₀
      rw [he] at hτ
      simp only [BC.Ty.resLoan.injEq] at hτ
      obtain ⟨-, -, -, -, rfl⟩ := hτ
      obtain ⟨u, hu, hfu⟩ := ih hv rfl
      refine ⟨u, .tyResLoan hlt' (fun h => hres ?_) hu, hfu⟩
      rw [← hv]
      exact (hM.holdsLiveIff _).mpr h
  | @resLoanCur ℓ α₀ α τp w' vis β₀ β τf τs α' τ_p τ_c β' τ_f u' P hlt' _ ih =>
      intro v τ hv hτ
      obtain ⟨ℓ₀, α₀₀, α₁, τp₀, w, vis₀, β₀₀, β₁, τf₀, τs₀, rfl⟩ :=
        Value.IsLiveRes.eq_tuD ((hM.liveIff v).mp (by rw [hv]; trivial))
      obtain ⟨ℓ₂, α₀₂, α₂, τp₂, vis₂, β₀₂, β₂, τf₂, τs₂, he⟩ :=
        hM.rlF_tuD ℓ₀ α₀₀ α₁ τp₀ w vis₀ β₀₀ β₁ τf₀ τs₀
      rw [he] at hv
      simp only [Value.resLoan.injEq] at hv
      obtain ⟨-, -, -, -, -, rfl, -⟩ := hv
      obtain ⟨α₃, τ_p₃, τ_c₃, β₃, τ_f₃, rfl⟩ := hM.tResLoanB τ α' τ_p τ_c β' τ_f hτ
      obtain ⟨α₄, τ_p₄, β₄, hτ₄⟩ := hM.tResLoan α₃ τ_p₃ τ_c₃ β₃ τ_f₃
      rw [hτ₄] at hτ
      simp only [BC.Ty.resLoan.injEq] at hτ
      obtain ⟨-, -, rfl, -, -⟩ := hτ
      obtain ⟨u, hu, hfu⟩ := ih (v := w) rfl rfl
      exact ⟨u, .resLoanCur hlt' hu, hfu⟩
  | @resBorrow ℓ α₀ α τp0 τp w' α' τ_c β τ_f u' P hlt' _ ih =>
      intro v τ hv hτ
      obtain ⟨ℓ₁, α₀₁, α₁, p0₁, p₁, w, rfl⟩ := hM.mbB v ℓ α₀ α τp0 τp w' hv
      obtain ⟨ℓ₂, α₀₂, α₂, p0₂, p₂, he⟩ := hM.mbF ℓ₁ α₀₁ α₁ p0₁ p₁ w
      rw [he] at hv
      simp only [Value.mutBorrow.injEq] at hv
      obtain ⟨-, -, -, -, -, rfl⟩ := hv
      obtain ⟨α₃, τ_c₃, β₃, τ_f₃, rfl⟩ := hM.tResBorrowB τ α' τ_c β τ_f hτ
      obtain ⟨α₄, β₄, τ_f₄, hτ₄⟩ := hM.tResBorrow α₃ τ_c₃ β₃ τ_f₃
      rw [hτ₄] at hτ
      simp only [BC.Ty.resBorrow.injEq] at hτ
      obtain ⟨-, rfl, -, -⟩ := hτ
      obtain ⟨u, hu, hfu⟩ := ih (v := w) rfl rfl
      exact ⟨u, .resBorrow hlt' hu, hfu⟩
  | @tyMutLoan v₂ α x u' P hlt' _ ih =>
      intro v τ hv hτ
      have hr : BC.Ty.TyReflectTuD f := by
        rcases hlt with hl | hr
        · exact absurd (hl ▸ hlt') Bool.false_ne_true
        · exact hr
      obtain ⟨α₀, τ₀, rfl⟩ := hr.2.1 τ α x hτ
      obtain ⟨α₁, he⟩ := hM.tMutLoan α₀ τ₀
      rw [he] at hτ
      simp only [BC.Ty.mutLoan.injEq] at hτ
      obtain ⟨-, rfl⟩ := hτ
      obtain ⟨u, hu, hfu⟩ := ih hv rfl
      exact ⟨u, .tyMutLoan hlt' hu, hfu⟩
  | @tyShrLoan v₂ α x u' P hlt' _ ih =>
      intro v τ hv hτ
      have hr : BC.Ty.TyReflectTuD f := by
        rcases hlt with hl | hr
        · exact absurd (hl ▸ hlt') Bool.false_ne_true
        · exact hr
      obtain ⟨α₀, τ₀, rfl⟩ := hr.2.2 τ α x hτ
      obtain ⟨α₁, he⟩ := hM.tShrLoan α₀ τ₀
      rw [he] at hτ
      simp only [BC.Ty.shrLoan.injEq] at hτ
      obtain ⟨-, rfl⟩ := hτ
      obtain ⟨u, hu, hfu⟩ := ih hv rfl
      exact ⟨u, .tyShrLoan hlt' hu, hfu⟩
  | @ite s b w' τ_i_0 τ'' τ₀' τ₁' u' P _ ih =>
      intro v τ hv hτ
      obtain ⟨w, a, t, rfl⟩ := hM.iteB v s b w' τ_i_0 τ'' hv
      obtain ⟨a', t', he⟩ := hM.iteF s b w a t
      rw [he] at hv
      simp only [Value.ifThenElse.injEq] at hv
      obtain ⟨-, -, rfl, -, -⟩ := hv
      obtain ⟨σ₀, σ₁, rfl⟩ := hM.tIteB τ s τ₀' τ₁' hτ
      rw [hM.tIte] at hτ
      simp only [BC.Ty.ifThenElse.injEq] at hτ
      obtain ⟨-, rfl, rfl⟩ := hτ
      have hb : f (if b then σ₀ else σ₁) = if b then f σ₀ else f σ₁ := by
        cases b with
        | true => rfl
        | false => rfl
      obtain ⟨u, hu, hfu⟩ := ih (v := w) (τ := if b then σ₀ else σ₁) rfl hb
      exact ⟨u, .ite hu, hfu⟩
  | @vIte s b w' τ_i_0 τ'' τ₂ u' P _ ih =>
      intro v τ hv hτ
      obtain ⟨w, a, t, rfl⟩ := hM.iteB v s b w' τ_i_0 τ'' hv
      obtain ⟨a', t', he⟩ := hM.iteF s b w a t
      rw [he] at hv
      simp only [Value.ifThenElse.injEq] at hv
      obtain ⟨-, -, rfl, -, -⟩ := hv
      obtain ⟨u, hu, hfu⟩ := ih (v := w) rfl hτ
      exact ⟨u, .vIte hu, hfu⟩
  | @vLoan v₀ w' τ₂ u' P hl hsp hres _ ih =>
      intro v τ hv hτ
      subst hv
      rw [hM.childAt] at hl
      obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.mp hl
      obtain ⟨u, hu, hfu⟩ := ih (v := w) rfl hτ
      exact ⟨u, .vLoan hw (fun hl₀ => (hM.spine _ _).mp (hsp hl₀))
        (fun h => hres ((hM.liveIff _).mpr h)) hu, hfu⟩
  | @box w' τ₂ u' P _ ih =>
      intro v τ hv hτ
      obtain ⟨w, rfl⟩ := hM.boxB v w' hv
      rw [hM.boxF] at hv
      obtain rfl : F w = w' := Value.box.inj hv
      obtain ⟨τ₀, rfl⟩ := hM.tBoxB τ τ₂ hτ
      rw [hM.tBox] at hτ
      obtain rfl : f τ₀ = τ₂ := BC.Ty.box.inj hτ
      obtain ⟨u, hu, hfu⟩ := ih (v := w) (τ := τ₀) rfl rfl
      exact ⟨u, .box hu, hfu⟩
  | @mutBorrow ℓ α₀ α τp0 τp w' β τ_p τ_c u' P _ ih =>
      intro v τ hv hτ
      obtain ⟨ℓ₁, α₀₁, α₁, p0₁, p₁, w, rfl⟩ := hM.mbB v ℓ α₀ α τp0 τp w' hv
      obtain ⟨ℓ₂, α₀₂, α₂, p0₂, p₂, he⟩ := hM.mbF ℓ₁ α₀₁ α₁ p0₁ p₁ w
      rw [he] at hv
      simp only [Value.mutBorrow.injEq] at hv
      obtain ⟨-, -, -, -, -, rfl⟩ := hv
      obtain ⟨β₀, p₀, c₀, rfl⟩ := hM.tMBB τ β τ_p τ_c hτ
      obtain ⟨β', q', hq⟩ := hM.tMB β₀ p₀ c₀
      rw [hq] at hτ
      simp only [BC.Ty.mutBorrow.injEq] at hτ
      obtain ⟨-, -, rfl⟩ := hτ
      obtain ⟨u, hu, hfu⟩ := ih (v := w) (τ := c₀) rfl rfl
      exact ⟨u, .mutBorrow hu, hfu⟩
  | @tuple ws' τs' i w' τ₂ u' P hw hτ₂ _ ih =>
      intro v τ hv hτ
      obtain ⟨ws, rfl⟩ := hM.tupB v ws' hv
      rw [hM.tupF] at hv
      obtain rfl : ws.map F = ws' := Value.tuple.inj hv
      rw [List.getElem?_map] at hw
      obtain ⟨w, hwi, rfl⟩ := Option.map_eq_some_iff.mp hw
      obtain ⟨τs, rfl⟩ := hM.tTupB τ τs' hτ
      rw [hM.tTup] at hτ
      obtain rfl : τs.map f = τs' := BC.Ty.tuple.inj hτ
      rw [List.getElem?_map] at hτ₂
      obtain ⟨τ₀, hτi, rfl⟩ := Option.map_eq_some_iff.mp hτ₂
      obtain ⟨u, hu, hfu⟩ := ih (v := w) (τ := τ₀) rfl rfl
      exact ⟨u, .tuple hwi hτi hu, hfu⟩
  | @cons T n c h τs₂ vs' ηs ζ φ τs υs' k w' υ u' P hw hυ _ ih =>
      intro v τ hv hτ
      obtain ⟨h₀, τs₀, vs, ηs₀, ζ₀, φ₀, rfl⟩ := hM.adtB v T n c h τs₂ vs' ηs ζ φ hv
      obtain ⟨h₁, τs₁, ηs₁, ζ₁, φ₁, he, -⟩ := hM.adtF T n c h₀ τs₀ vs ηs₀ ζ₀ φ₀
      rw [he] at hv
      simp only [Value.adt.injEq] at hv
      obtain ⟨-, -, -, -, -, rfl, -⟩ := hv
      rw [List.getElem?_map] at hw
      obtain ⟨w, hwi, rfl⟩ := Option.map_eq_some_iff.mp hw
      obtain ⟨τs₃, υs, rfl⟩ := hM.tConsB τ T n τs υs' hτ
      obtain ⟨τs₄, hc⟩ := hM.tCons T n τs₃ υs
      rw [hc] at hτ
      simp only [BC.Ty.cons.injEq] at hτ
      obtain ⟨-, -, -, rfl⟩ := hτ
      rw [List.getElem?_map] at hυ
      obtain ⟨υ₀, hυi, rfl⟩ := Option.map_eq_some_iff.mp hυ
      obtain ⟨u, hu, hfu⟩ := ih (v := w) (τ := υ₀) rfl rfl
      exact ⟨u, .cons hwi hυi hu, hfu⟩
  | @variants T n c h τs₂ vs' ηs ζ φ τs Vv υs' k w' υ u' P hltV hnV hw hυ _ ih =>
      intro v τ hv hτ
      obtain ⟨h₀, τs₀, vs, ηs₀, ζ₀, φ₀, rfl⟩ := hM.adtB v T n c h τs₂ vs' ηs ζ φ hv
      obtain ⟨h₁, τs₁, ηs₁, ζ₁, φ₁, he, -⟩ := hM.adtF T n c h₀ τs₀ vs ηs₀ ζ₀ φ₀
      rw [he] at hv
      simp only [Value.adt.injEq] at hv
      obtain ⟨-, -, -, -, -, rfl, -⟩ := hv
      rw [List.getElem?_map] at hw
      obtain ⟨w, hwi, rfl⟩ := Option.map_eq_some_iff.mp hw
      obtain ⟨τs₃, W, rfl⟩ := hM.tVarB τ T τs Vv hτ
      obtain ⟨τs₄, hc⟩ := hM.tVar T τs₃ W
      rw [hc] at hτ
      simp only [BC.Ty.variants.injEq] at hτ
      obtain ⟨-, -, rfl⟩ := hτ
      obtain ⟨υs, hnV₀, rfl⟩ := BC.Variants.lookup_map_optMap_eq_some.mp hnV
      rw [List.getElem?_map] at hυ
      obtain ⟨υ₀, hυi, rfl⟩ := Option.map_eq_some_iff.mp hυ
      obtain ⟨u, hu, hfu⟩ := ih (v := w) (τ := υ₀) rfl rfl
      exact ⟨u, .variants hltV hnV₀ hwi hυi hu, hfu⟩
  | @vField T n τsF vs' VF τF k w' υ u' P hltV hw hυ _ ih =>
      intro v τ hv hτ
      obtain ⟨τs₀, vs, V₀, rfl⟩ := hM.varB v T n τsF vs' VF hv
      obtain ⟨τs₁, V₁, he⟩ := hM.varF T n τs₀ vs V₀
      rw [he] at hv
      simp only [Value.variants.injEq] at hv
      obtain ⟨-, -, -, rfl, -⟩ := hv
      rw [List.getElem?_map] at hw
      obtain ⟨w, hwi, rfl⟩ := Option.map_eq_some_iff.mp hw
      cases hυ with
      | @variants τs W' υs' υ' hnV hυk =>
          obtain ⟨τs₃, W, rfl⟩ := hM.tVarB τ T τs W' hτ
          obtain ⟨τs₄, hc⟩ := hM.tVar T τs₃ W
          rw [hc] at hτ
          simp only [BC.Ty.variants.injEq] at hτ
          obtain ⟨-, -, rfl⟩ := hτ
          obtain ⟨υs, hnV₀, rfl⟩ := BC.Variants.lookup_map_optMap_eq_some.mp hnV
          rw [List.getElem?_map] at hυk
          obtain ⟨υ₀, hυi, rfl⟩ := Option.map_eq_some_iff.mp hυk
          obtain ⟨u, hu, hfu⟩ := ih (v := w) (τ := υ₀) rfl rfl
          exact ⟨u, .vField hltV hwi (.variants hnV₀ hυi) hu, hfu⟩
      | @cons τs υs' υ' hυk =>
          obtain ⟨τs₃, υs, rfl⟩ := hM.tConsB τ T n τs υs' hτ
          obtain ⟨τs₄, hc⟩ := hM.tCons T n τs₃ υs
          rw [hc] at hτ
          simp only [BC.Ty.cons.injEq] at hτ
          obtain ⟨-, -, -, rfl⟩ := hτ
          rw [List.getElem?_map] at hυk
          obtain ⟨υ₀, hυi, rfl⟩ := Option.map_eq_some_iff.mp hυk
          obtain ⟨u, hu, hfu⟩ := ih (v := w) (τ := υ₀) rfl rfl
          exact ⟨u, .vField hltV hwi (.cons hυi) hu, hfu⟩
      | @adt T_d αsT' τsT' υ' hT hτk =>
          obtain ⟨αsT, τsT, rfl⟩ := hM.tAdtB τ T αsT' τsT' hτ
          obtain ⟨αsT₁, hfa, hft⟩ := hM.tAdtFields T_d T n αsT τsT
          rw [hfa] at hτ
          simp only [BC.Ty.adt.injEq] at hτ
          obtain ⟨-, hα, rfl⟩ := hτ
          obtain rfl := List.map_ofOpt_inj_tuD hα
          rw [hft, List.getElem?_map] at hτk
          obtain ⟨τ₀, hτi, rfl⟩ := Option.map_eq_some_iff.mp hτk
          obtain ⟨u, hu, hfu⟩ := ih (v := w) (τ := τ₀) rfl rfl
          exact ⟨u, .vField hltV hwi (.adt hT hτi) hu, hfu⟩
  | @adt T n c h τs₂ vs' ηs' ζ φ T_d αsT' τsT' k w' τ₂ u' P hT hw hτ₂ _ ih =>
      intro v τ hv hτ
      obtain ⟨h₀, τs₀, vs, ηs₀, ζ₀, φ₀, rfl⟩ := hM.adtB v T n c h τs₂ vs' ηs' ζ φ hv
      obtain ⟨h₁, τs₁, ηs₁, ζ₁, φ₁, he, hfd⟩ := hM.adtF T n c h₀ τs₀ vs ηs₀ ζ₀ φ₀
      rw [he] at hv
      simp only [Value.adt.injEq] at hv
      obtain ⟨-, -, -, -, -, rfl, rfl, -⟩ := hv
      rw [List.getElem?_map] at hw
      obtain ⟨w, hwi, rfl⟩ := Option.map_eq_some_iff.mp hw
      obtain ⟨αsT, τsT, rfl⟩ := hM.tAdtB τ T αsT' τsT' hτ
      obtain ⟨αsT₁, hfa, hft⟩ := hfd T_d αsT τsT
      rw [hfa] at hτ
      simp only [BC.Ty.adt.injEq] at hτ
      obtain ⟨-, hα, rfl⟩ := hτ
      obtain rfl := List.map_ofOpt_inj_tuD hα
      rw [hft, List.getElem?_map] at hτ₂
      obtain ⟨τ₀, hτi, rfl⟩ := Option.map_eq_some_iff.mp hτ₂
      obtain ⟨u, hu, hfu⟩ := ih (v := w) (τ := τ₀) rfl rfl
      exact ⟨u, .adt hT hwi hτi hu, hfu⟩

/-- Proof-only: **`F` keeps what typing anchors, loans and borrow heads read**, through the type map
    `f` and the lifetime map `g` of the heads. -/
structure Value.NodeHeadsTuD (F : Value → Value) (f : BC.Ty → BC.Ty)
    (g : Lifetime → Lifetime) : Prop where
  hdrF : ∀ (T : String) (n : Nat) (αs : List (Option Lifetime)) (θ₀ : BC.Ty)
    (τs : List BC.Ty) (vs : List Value) (ηs : List Lifetime) (ζ : Option Lifetime) (φ : Bool),
    ∃ (αs' : List (Option Lifetime)) (θ₀' : BC.Ty) (τs' : List BC.Ty) (ηs' : List Lifetime)
      (ζ' : Option Lifetime) (φ' : Bool),
      F (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ) =
        .adt T n false (some (αs', θ₀')) τs' (vs.map F) ηs' ζ' φ' ∧
      ∀ T_d : BC.TypeDecl, T_d.fieldTypesExists n αs' τs' (ηs'.map some) =
        (T_d.fieldTypesExists n αs τs (ηs.map some)).map f
  hdrB : ∀ v T n (h : Option AdtHeader) τs' vs' ηs' ζ' φ',
    F v = .adt T n false h τs' vs' ηs' ζ' φ' → h.isSome →
    ∃ (αs : List (Option Lifetime)) (θ₀ : BC.Ty) (τs : List BC.Ty) (vs : List Value)
      (ηs : List Lifetime) (ζ : Option Lifetime) (φ : Bool),
      v = .adt T n false (some (αs, θ₀)) τs vs ηs ζ φ
  arbF : ∀ α τ_p β τ_f c, ∃ α' β' τ_f',
    F (.activatedResBorrow α τ_p β τ_f c) = .activatedResBorrow α' (f τ_p) β' τ_f' (F c)
  arbB : ∀ v α τ_p β τ_f c', F v = .activatedResBorrow α τ_p β τ_f c' →
    ∃ α₀ τ_p₀ β₀ τ_f₀ c, v = .activatedResBorrow α₀ τ_p₀ β₀ τ_f₀ c
  arlF : ∀ α τ_p τ_c β τ_f c, ∃ α' τ_p' τ_c' β',
    F (.activatedResLoan α τ_p τ_c β τ_f c) = .activatedResLoan α' τ_p' τ_c' β' (f τ_f) (F c)
  arlB : ∀ v α τ_p τ_c β τ_f c', F v = .activatedResLoan α τ_p τ_c β τ_f c' →
    ∃ α₀ τ_p₀ τ_c₀ β₀ τ_f₀ c, v = .activatedResLoan α₀ τ_p₀ τ_c₀ β₀ τ_f₀ c
  mbHead : ∀ ℓ α₀ α p0 p w, ∃ ℓ' p0' p',
    F (.mutBorrow ℓ α₀ α p0 p w) = .mutBorrow ℓ' (g α₀) (α.map g) p0' p' (F w)
  loanF : ∀ x α₀, x.HardLoanAt [] α₀ → (F x).HardLoanAt [] (g α₀)
  loanB : ∀ x α₀, (F x).HardLoanAt [] α₀ → ∃ α₀', x.HardLoanAt [] α₀' ∧ α₀ = g α₀'
  foldF : ∀ (T : String) (n : Nat) (h : Option AdtHeader) (τs : List BC.Ty) (vs : List Value)
    (ηs : List Lifetime) (ζ : Option Lifetime) (φ : Bool),
    ∃ (h' : Option AdtHeader) (τs' : List BC.Ty) (vs' : List Value) (ζ' : Option Lifetime)
      (φ' : Bool), F (.adt T n false h τs vs ηs ζ φ) = .adt T n false h' τs' vs' (ηs.map g) ζ' φ'
  foldB : ∀ (v : Value) (T : String) (n : Nat) (h : Option AdtHeader) (τs' : List BC.Ty)
    (vs' : List Value) (ηs' : List Lifetime) (ζ' : Option Lifetime) (φ' : Bool),
    F v = .adt T n false h τs' vs' ηs' ζ' φ' →
    ∃ (h₀ : Option AdtHeader) (τs : List BC.Ty) (vs : List Value) (ηs : List Lifetime)
      (ζ : Option Lifetime) (φ : Bool), v = .adt T n false h₀ τs vs ηs ζ φ ∧ ηs' = ηs.map g

/-- The walk to a `⊥` from a mutable-borrow type reads neither its region nor its promise. -/
theorem Value.StructAtD.mutBorrowTy2_tuD {lt : Bool} {v : Value} {β β' : Option BC.LftVar}
    {a a' b A : BC.Ty} {P : PathElems}
    (h : Value.StructAtD D lt v (.mutBorrow β a b) P (.bot A)) :
    Value.StructAtD D lt v (.mutBorrow β' a' b) P (.bot A) := by
  generalize hτ : BC.Ty.mutBorrow β a b = τ at h
  generalize hu : BC.Ty.bot A = u at h
  induction h with
  | nil => subst hu; cases hτ
  | tyIte => cases hτ
  | botBelow => cases hτ
  | tyMutLoan => cases hτ
  | tyShrLoan => cases hτ
  | tyMutLoanE => cases hτ
  | tyShrLoanE => cases hτ
  | tyResLoan => cases hτ
  | resLoanCur => cases hτ
  | ite => cases hτ
  | vIte _ ih => exact .vIte (ih hτ hu)
  | vLoan hc hsp hres _ ih => exact .vLoan hc hsp hres (ih hτ hu)
  | box => cases hτ
  | mutBorrow h' =>
      cases hτ
      subst hu
      exact .mutBorrow h'
  | resBorrow => cases hτ
  | tuple => cases hτ
  | cons => cases hτ
  | variants => cases hτ
  | vField _ _ hty _ =>
      subst hτ
      cases hty
  | adt => cases hτ

section NodeMap

variable {F : Value → Value} {f : BC.Ty → BC.Ty} {g : Lifetime → Lifetime}

/-- Reads are carried by a node-wise map. -/
theorem Value.NodeMapTuD.read (hM : Value.NodeMapTuD D F f) :
    ∀ {P : PathElems} {v n : Value}, Read v P n → Read (F v) P (F n)
  | [], _, _, hr => by
      obtain rfl := Read.det hr (.base rfl rfl)
      exact .base rfl rfl
  | e :: P, v, n, hr => by
      obtain ⟨c, hc, hr'⟩ := Read.cons_iff.mp hr
      exact Read.cons_iff.mpr ⟨F c, by rw [hM.childAt, hc]; rfl, Value.NodeMapTuD.read hM hr'⟩

/-- Reads of the image are images of reads. -/
theorem Value.NodeMapTuD.read_back (hM : Value.NodeMapTuD D F f) :
    ∀ {P : PathElems} {v n' : Value}, Read (F v) P n' → ∃ n, Read v P n ∧ F n = n'
  | [], v, _, hr => by
      obtain rfl := Read.det hr (.base rfl rfl)
      exact ⟨v, .base rfl rfl, rfl⟩
  | e :: P, v, n', hr => by
      obtain ⟨c', hc', hr'⟩ := Read.cons_iff.mp hr
      rw [hM.childAt] at hc'
      obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.mp hc'
      obtain ⟨n, hn, rfl⟩ := Value.NodeMapTuD.read_back hM hr'
      exact ⟨n, Read.cons_iff.mpr ⟨c, hc, hn⟩, rfl⟩

/-- Folded spines are those of the image. -/
theorem Value.NodeMapTuD.spine_iff (hM : Value.NodeMapTuD D F f) :
    ∀ {P : PathElems} {v : Value}, (F v).FoldedSpineAlong P ↔ v.FoldedSpineAlong P
  | [], _ => Iff.rfl
  | e :: P, v => by
      rw [Value.foldedSpineAlong_cons_iff (v := F v), Value.foldedSpineAlong_cons_iff (v := v),
        hM.spine, hM.childAt]
      constructor
      · rintro ⟨hs, c', hc', hP⟩
        obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.mp hc'
        exact ⟨hs, c, hc, (Value.NodeMapTuD.spine_iff hM).mp hP⟩
      · rintro ⟨hs, c, hc, hP⟩
        exact ⟨hs, F c, by rw [hc]; rfl, (Value.NodeMapTuD.spine_iff hM).mpr hP⟩

/-- **A typing anchor is carried by a node-wise map**, with every walk from it to a `⊥`. -/
theorem Value.TypeAnchor.map_tuD (hM : Value.NodeMapTuD D F f) (hH : Value.NodeHeadsTuD F f g)
    {v x : Value} {Q : PathElems} {τ : BC.Ty} (h : v.TypeAnchor D Q x τ) :
    ∃ x' τ', (F v).TypeAnchor D Q x' τ' ∧ ∀ lt P A, Value.StructAtD D lt x τ P (.bot A) →
      ∃ A', Value.StructAtD D lt x' τ' P (.bot A') := by
  obtain ⟨Q₀, hsp, hrQ, hcase⟩ := h
  have hsp' := (hM.spine_iff).mpr hsp
  have hrQ' := hM.read hrQ
  have hwalk : ∀ lt P A, Value.StructAtD D lt x τ P (.bot A) →
      ∃ A', Value.StructAtD D lt (F x) (f τ) P (.bot A') := fun lt P A hst => by
    obtain ⟨A', hA'⟩ := hM.tBot A
    exact ⟨A', hA' ▸ hst.map_tuD hM⟩
  rcases hcase with ⟨k, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, T_d, rfl, hrK, hT, hτ⟩ |
      ⟨α, τ_p, β, τ_f, c, rfl, hrB, rfl⟩ | ⟨α, τ_p, τ_c, β, τ_f, c, rfl, hrL, hcs, hres, rfl⟩
  · obtain ⟨αs', θ₀', τs', ηs', ζ', φ', he, hft⟩ := hH.hdrF T n αs θ₀ τs vs ηs ζ φ
    have hrK' := hM.read hrK
    rw [he] at hrK'
    refine ⟨F x, f τ, ⟨Q₀, hsp', hrQ', .inl ⟨k, T, n, αs', θ₀', τs', vs.map F, ηs', ζ', φ', T_d,
      rfl, hrK', hT, by rw [hft, List.getElem?_map, hτ]; rfl⟩⟩, hwalk⟩
  · obtain ⟨α', β', τ_f', he⟩ := hH.arbF α τ_p β τ_f c
    have hrB' := hM.read hrB
    rw [he] at hrB'
    refine ⟨F x, .mutBorrow β' τ_f' (f τ_p), ⟨Q₀, hsp', hrQ', .inr (.inl ⟨α', f τ_p, β', τ_f',
      F c, rfl, hrB', rfl⟩)⟩, fun lt P A hst => ?_⟩
    obtain ⟨A', hA'⟩ := hwalk lt P A hst
    obtain ⟨β₁, p₁, hq⟩ := hM.tMB β τ_f τ_p
    rw [hq] at hA'
    exact ⟨A', hA'.mutBorrowTy2_tuD⟩
  · obtain ⟨α', τ_p', τ_c', β', he⟩ := hH.arlF α τ_p τ_c β τ c
    have hrL' := hM.read hrL
    rw [he] at hrL'
    exact ⟨F x, f τ, ⟨Q₀, hsp', hrQ', .inr (.inr ⟨α', τ_p', τ_c', β', f τ, F c, rfl, hrL',
      (hM.spine c .loan).mpr hcs, fun h => hres ((hM.holdsLiveIff c).mp h), rfl⟩)⟩, hwalk⟩

/-- **A typing anchor of the image pulls back**, with every crossing walk from it to a `⊥`. -/
theorem Value.TypeAnchor.map_back_tuD (hM : Value.NodeMapTuD D F f)
    (hH : Value.NodeHeadsTuD F f g) {v x' : Value} {Q : PathElems} {τ' : BC.Ty}
    (h : (F v).TypeAnchor D Q x' τ') :
    ∃ x τ, v.TypeAnchor D Q x τ ∧ ∀ lt, (lt = false ∨ BC.Ty.TyReflectTuD f) →
      ∀ P A', Value.StructAtD D lt x' τ' P (.bot A') →
      ∃ A, Value.StructAtD D lt x τ P (.bot A) := by
  obtain ⟨Q₀, hsp', hrQ', hcase⟩ := h
  have hsp := (hM.spine_iff).mp hsp'
  obtain ⟨x, hrQ, rfl⟩ := hM.read_back hrQ'
  have hback : ∀ τ lt, (lt = false ∨ BC.Ty.TyReflectTuD f) → ∀ P A',
      Value.StructAtD D lt (F x) (f τ) P (.bot A') →
      ∃ A, Value.StructAtD D lt x τ P (.bot A) := fun τ lt hlt P A' hst => by
    obtain ⟨u, hu, hfu⟩ := hst.map_back_tuD hM hlt rfl rfl
    obtain ⟨A, rfl⟩ := hM.tBotB u A' hfu
    exact ⟨A, hu⟩
  rcases hcase with ⟨k, T, n, αs', θ₀', τs', vs', ηs', ζ', φ', T_d, rfl, hrK', hT, hτ⟩ |
      ⟨α, τ_p, β, τ_f, c', rfl, hrB', rfl⟩ |
      ⟨α, τ_p, τ_c, β, τ_f, c', rfl, hrL', hcs', hres', rfl⟩
  · obtain ⟨m, hrK, hm⟩ := hM.read_back hrK'
    obtain ⟨αs, θ₀, τs, vs, ηs, ζ, φ, rfl⟩ := hH.hdrB m T n _ τs' vs' ηs' ζ' φ' hm rfl
    obtain ⟨αs₁, θ₁, τs₁, ηs₁, ζ₁, φ₁, he, hft⟩ := hH.hdrF T n αs θ₀ τs vs ηs ζ φ
    rw [he] at hm
    simp only [Value.adt.injEq, Option.some.injEq, Prod.mk.injEq] at hm
    obtain ⟨-, -, -, ⟨rfl, -⟩, rfl, -, rfl, -⟩ := hm
    rw [hft, List.getElem?_map] at hτ
    obtain ⟨τ₀, hτ₀, rfl⟩ := Option.map_eq_some_iff.mp hτ
    exact ⟨x, τ₀, ⟨Q₀, hsp, hrQ, .inl ⟨k, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, T_d, rfl, hrK, hT,
      hτ₀⟩⟩, hback τ₀⟩
  · obtain ⟨m, hrB, hm⟩ := hM.read_back hrB'
    obtain ⟨α₀, τ_p₀, β₀, τ_f₀, c, rfl⟩ := hH.arbB m α τ_p β τ_f c' hm
    obtain ⟨α₁, β₁, τ_f₁, he⟩ := hH.arbF α₀ τ_p₀ β₀ τ_f₀ c
    rw [he] at hm
    simp only [Value.activatedResBorrow.injEq] at hm
    obtain ⟨-, rfl, -, -, -⟩ := hm
    refine ⟨x, .mutBorrow β₀ τ_f₀ τ_p₀, ⟨Q₀, hsp, hrQ, .inr (.inl ⟨α₀, τ_p₀, β₀, τ_f₀, c, rfl, hrB,
      rfl⟩)⟩, fun lt hlt P A' hst => ?_⟩
    obtain ⟨β₂, p₂, hq⟩ := hM.tMB β₀ τ_f₀ τ_p₀
    exact hback _ lt hlt P A' (by rw [hq]; exact hst.mutBorrowTy2_tuD)
  · obtain ⟨m, hrL, hm⟩ := hM.read_back hrL'
    obtain ⟨α₀, τ_p₀, τ_c₀, β₀, τ_f₀, c, rfl⟩ := hH.arlB m α τ_p τ_c β τ' c' hm
    obtain ⟨α₁, τ_p₁, τ_c₁, β₁, he⟩ := hH.arlF α₀ τ_p₀ τ_c₀ β₀ τ_f₀ c
    rw [he] at hm
    simp only [Value.activatedResLoan.injEq] at hm
    obtain ⟨-, -, -, -, rfl, rfl⟩ := hm
    exact ⟨x, τ_f₀, ⟨Q₀, hsp, hrQ, .inr (.inr ⟨α₀, τ_p₀, τ_c₀, β₀, τ_f₀, c, rfl, hrL,
      (hM.spine c .loan).mp hcs', fun h => hres' ((hM.holdsLiveIff c).mpr h), rfl⟩)⟩, hback τ_f₀⟩

/-- **Deep below ⊥ is carried by a node-wise map.** -/
theorem Value.BelowBotD.map_tuD (hM : Value.NodeMapTuD D F f) (hH : Value.NodeHeadsTuD F f g)
    {v : Value} {S : PathElems} (h : v.BelowBotD D S) : (F v).BelowBotD D S := by
  obtain ⟨Q, x, τ, S₁, S₂, A, rfl, hanc, hst⟩ := h
  obtain ⟨x', τ', hanc', hwalk⟩ := hanc.map_tuD hM hH
  obtain ⟨A', hA'⟩ := hwalk true S₁ A hst
  exact ⟨Q, x', τ', S₁, S₂, A', rfl, hanc', hA'⟩

/-- **Activated contents are carried by a node-wise map.** -/
theorem Value.InArlArbContent.map_tuD (hM : Value.NodeMapTuD D F f)
    (hH : Value.NodeHeadsTuD F f g) {v : Value} {P : PathElems} (h : v.InArlArbContent P) :
    (F v).InArlArbContent P := by
  obtain ⟨Q₀, R, u, rfl, hru, hu⟩ := h
  refine ⟨Q₀, R, F u, rfl, hM.read hru, ?_⟩
  rcases hu with ⟨α, τ_p, β, τ_f, c, rfl⟩ | ⟨α, τ_p, τ_c, β, τ_f, c, rfl⟩
  · obtain ⟨α', β', τ_f', he⟩ := hH.arbF α τ_p β τ_f c
    exact .inl ⟨_, _, _, _, _, he⟩
  · obtain ⟨α', τ_p', τ_c', β', he⟩ := hH.arlF α τ_p τ_c β τ_f c
    exact .inr ⟨_, _, _, _, _, _, he⟩

/-- **Crossability of the image pulls back along a node-wise map.** -/
theorem Value.CrossableD.map_back_tuD (hM : Value.NodeMapTuD D F f)
    (hH : Value.NodeHeadsTuD F f g) {v : Value} {S : PathElems} (h : (F v).CrossableD D S) :
    v.CrossableD D S := by
  obtain ⟨Q, x', τ', R, P₂, A', rfl, hanc', hnd, hst⟩ := h
  obtain ⟨x, τ, hanc, hback⟩ := hanc'.map_back_tuD hM hH
  obtain ⟨A, hA⟩ := hback false (.inl rfl) _ A' hst
  exact ⟨Q, x, τ, R, P₂, A, rfl, hanc, fun hb => hnd (hb.map_tuD hM hH), hA⟩

/-- **The hiding-chain fold is carried by a node-wise map**, whose lifetime map carries the
    anchor chains (`hC`). -/
theorem Value.InsideFoldedHidingChainAlong.map_tuD (hM : Value.NodeMapTuD D F f)
    (hH : Value.NodeHeadsTuD F f g) {E E' : Env}
    (hC : ∀ a η, η ∈ Env.chain E a → g η ∈ Env.chain E' (g a)) {v : Value} {P : PathElems}
    {α₀ : Lifetime} (h : v.InsideFoldedHidingChainAlong E P α₀) :
    (F v).InsideFoldedHidingChainAlong E' P (g α₀) := by
  obtain ⟨Q, e, S, T, n, αs, τs, υs, ηs, ζ, φ, rfl, hr, hη⟩ := h
  obtain ⟨h', τs', υs', ζ', φ', he⟩ := hH.foldF T n αs τs υs ηs ζ φ
  have hr' := hM.read hr
  rw [he] at hr'
  refine ⟨Q, e, S, T, n, h', τs', υs', ηs.map g, ζ', φ', rfl, hr', ?_⟩
  rcases hη with hη | ⟨η, hm, hc⟩
  · exact .inl (List.mem_map_of_mem hη)
  · exact .inr ⟨g η, List.mem_map_of_mem hm, hC _ _ hc⟩

/-- **Landing is carried by a node-wise map**, whose lifetime map carries the anchor chains
    (`hC`). -/
theorem Value.LandedAt.map_tuD (hM : Value.NodeMapTuD D F f) (hH : Value.NodeHeadsTuD F f g)
    {E E' : Env} (hC : ∀ a η, η ∈ Env.chain E a → g η ∈ Env.chain E' (g a)) {v : Value}
    {P : PathElems} {α₀ : Lifetime} (h : v.LandedAt D E P α₀) :
    (F v).LandedAt D E' P (g α₀) := by
  rcases h with hns | hbb | harl | hfc
  · exact .inl fun hs => hns ((hM.spine_iff).mp hs)
  · exact .inr (.inl (hbb.map_tuD hM hH))
  · exact .inr (.inr (.inl (harl.map_tuD hM hH)))
  · exact .inr (.inr (.inr (hfc.map_tuD hM hH hC)))

/-- **Deep below ⊥ of the image pulls back** when the type map reflects types. -/
theorem Value.BelowBotD.map_back_tuD (hM : Value.NodeMapTuD D F f)
    (hH : Value.NodeHeadsTuD F f g) (hr : BC.Ty.TyReflectTuD f) {v : Value} {S : PathElems}
    (h : (F v).BelowBotD D S) : v.BelowBotD D S := by
  obtain ⟨Q, x', τ', S₁, S₂, A', rfl, hanc', hst⟩ := h
  obtain ⟨x, τ, hanc, hback⟩ := hanc'.map_back_tuD hM hH
  obtain ⟨A, hA⟩ := hback true (.inr hr) S₁ A' hst
  exact ⟨Q, x, τ, S₁, S₂, A, rfl, hanc, hA⟩

/-- **Crossability is carried by a node-wise map** whose type map reflects types. -/
theorem Value.CrossableD.map_tuD (hM : Value.NodeMapTuD D F f)
    (hH : Value.NodeHeadsTuD F f g) (hr : BC.Ty.TyReflectTuD f) {v : Value} {S : PathElems}
    (h : v.CrossableD D S) : (F v).CrossableD D S := by
  obtain ⟨Q, x, τ, R, P₂, A, rfl, hanc, hnd, hst⟩ := h
  obtain ⟨x', τ', hanc', hwalk⟩ := hanc.map_tuD hM hH
  obtain ⟨A', hA'⟩ := hwalk false _ A hst
  exact ⟨Q, x', τ', R, P₂, A', rfl, hanc', fun hb => hnd (hb.map_back_tuD hM hH hr), hA'⟩

/-- **Activated contents of the image pull back.** -/
theorem Value.InArlArbContent.map_back_tuD (hM : Value.NodeMapTuD D F f)
    (hH : Value.NodeHeadsTuD F f g) {v : Value} {P : PathElems} (h : (F v).InArlArbContent P) :
    v.InArlArbContent P := by
  obtain ⟨Q₀, R, u', rfl, hru', hu'⟩ := h
  obtain ⟨u, hru, rfl⟩ := hM.read_back hru'
  refine ⟨Q₀, R, u, rfl, hru, ?_⟩
  rcases hu' with ⟨α, τ_p, β, τ_f, c, he⟩ | ⟨α, τ_p, τ_c, β, τ_f, c, he⟩
  · obtain ⟨α₀, τ_p₀, β₀, τ_f₀, c₀, rfl⟩ := hH.arbB u α τ_p β τ_f c he
    exact .inl ⟨_, _, _, _, _, rfl⟩
  · obtain ⟨α₀, τ_p₀, τ_c₀, β₀, τ_f₀, c₀, rfl⟩ := hH.arlB u α τ_p τ_c β τ_f c he
    exact .inr ⟨_, _, _, _, _, _, rfl⟩

/-- **The hiding-chain fold of the image pulls back** when the lifetime map reflects the anchor
    chain of the loan (`hC`). -/
theorem Value.InsideFoldedHidingChainAlong.map_back_tuD (hM : Value.NodeMapTuD D F f)
    (hH : Value.NodeHeadsTuD F f g) {E E' : Env} {α₀ : Lifetime}
    (hC : ∀ η, g η = g α₀ ∨ g η ∈ Env.chain E' (g α₀) → η = α₀ ∨ η ∈ Env.chain E α₀)
    {v : Value} {P : PathElems} (h : (F v).InsideFoldedHidingChainAlong E' P (g α₀)) :
    v.InsideFoldedHidingChainAlong E P α₀ := by
  obtain ⟨Q, e, S, T, n, αs', τs', υs', ηs', ζ', φ', rfl, hr', hη⟩ := h
  obtain ⟨x, hr, hx⟩ := hM.read_back hr'
  obtain ⟨h₀, τs, υs, ηs, ζ, φ, rfl, rfl⟩ := hH.foldB x T n αs' τs' υs' ηs' ζ' φ' hx
  have hη' : ∃ η ∈ ηs, g η = g α₀ ∨ g η ∈ Env.chain E' (g α₀) := by
    rcases hη with hη | ⟨η', hm, hc⟩
    · obtain ⟨η, hm, he⟩ := List.mem_map.mp hη
      exact ⟨η, hm, .inl he⟩
    · obtain ⟨η, hm₀, he⟩ := List.mem_map.mp hm
      exact ⟨η, hm₀, .inr (he ▸ hc)⟩
  obtain ⟨η, hm, hc⟩ := hη'
  refine ⟨Q, e, S, T, n, h₀, τs, υs, ηs, ζ, φ, rfl, hr, ?_⟩
  rcases hC η hc with rfl | hc'
  · exact .inl hm
  · exact .inr ⟨η, hm, hc'⟩

/-- **Landing of the image pulls back** when the type map reflects types and the lifetime map
    reflects the anchor chain of the loan (`hC`). -/
theorem Value.LandedAt.map_back_tuD (hM : Value.NodeMapTuD D F f)
    (hH : Value.NodeHeadsTuD F f g) (hr : BC.Ty.TyReflectTuD f) {E E' : Env} {α₀ : Lifetime}
    (hC : ∀ η, g η = g α₀ ∨ g η ∈ Env.chain E' (g α₀) → η = α₀ ∨ η ∈ Env.chain E α₀)
    {v : Value} {P : PathElems} (h : (F v).LandedAt D E' P (g α₀)) : v.LandedAt D E P α₀ := by
  rcases h with hns | hbb | harl | hfc
  · exact .inl fun hs => hns ((hM.spine_iff).mpr hs)
  · exact .inr (.inl (hbb.map_back_tuD hM hH hr))
  · exact .inr (.inr (.inl (harl.map_back_tuD hM hH)))
  · exact .inr (.inr (.inr (hfc.map_back_tuD hM hH hC)))

end NodeMap

end BorrowCheck.LLBCA

end
