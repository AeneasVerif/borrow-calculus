module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Source.SourceAccess
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Framing.Refinement.RefineFraming
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Source.RevealPath

@[expose] public section

namespace BorrowCheck.LLBCA.Call

theorem _root_.BorrowCheck.LLBCA.LftCtx.extendC_empty (Γ : LftCtx) :
    Γ.extendC ∅ = Γ.toLftCtx := by
  simp [LftCtx.extendC, BC.LftCtx.extend, BC.LftCtx.killSet]

/-- `InstExists` without instantiation: the view of the existential lifetimes, with no
    added constraint, keeps the context and the environment (whose hidden constraints are
    closed and valid). -/
theorem _root_.BorrowCheck.LLBCA.InstExists.self {Γ : LftCtx} {Ω : Env} {π : Path} {T : String}
    {n : Nat} {cons : Bool} {αs? : Option (List (Option Lifetime))} {τs : List BC.Value}
    {υs : List Value} {ηs : List Lifetime}
    (hr : EnvRead Ω π (.adt T n cons αs? τs υs ηs)) (hshc : ShcClosed Γ Ω)
    (hhcv : HiddenConstraintsValid Γ Ω) : InstExists Γ Ω π Γ Ω :=
  .view (C_H := ∅) (C'_H := ∅) hr (by simp) (by simp)
    ⟨by rw [Finset.empty_union]; exact (LftCtx.extendC_empty Γ).symm,
      (Finset.inter_eq_left.mpr Γ.hiddenLive).symm⟩ hshc hhcv rfl

/-- A list of locally closed optional lifetimes consists of free lifetimes. -/
theorem lftVars_ofOpt_of_LC {αs : List (Option BC.LftVar)}
    (h : ∀ α ∈ αs, BC.LftVar.ClosedIn [] α) :
    ∃ αs₀ : List (Option Lifetime), αs = αs₀.map BC.LftVar.ofOpt := by
  induction αs with
  | nil => exact ⟨[], rfl⟩
  | cons α αs ih =>
      obtain ⟨a, ha⟩ := BC.LftVar.LC_nil_exists (h α List.mem_cons_self)
      obtain ⟨αs₀, hαs⟩ := ih (fun β hβ => h β (List.mem_cons_of_mem _ hβ))
      exact ⟨a :: αs₀, by rw [ha, hαs, List.map_cons]⟩

/-- The type accessed in the namespace-renamed image of a well-formed environment
    is closed. -/
private theorem access_toBCWithSymbols_closed {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω : Env} {p : BC.Place} {k : BC.Capa} {τ : BC.Value} {π : BC.Path}
    (η : Equiv.Perm SymbolId) (hw : Env.WellFormedAndLive D Δ Γ Ω)
    (ha : BC.EnvAccess Γ (Ω.toBCWithSymbols η) p k τ π) : τ.Closed := by
  have ha₀ : BC.EnvAccess Γ Ω.toBC p k (τ.substSymbols η.symm) π := by
    simpa only [toBCWithSymbols_perm_pullback] using ha.substSymbols η.symm
  have hc : (τ.substSymbols η.symm).Closed := by
    cases ha₀ with
    | base hf hl hacc hp =>
        obtain ⟨i, v, hfind, hlook, hto⟩ := Ω.toBC_resolve hf hl
        obtain ⟨b, hb, he⟩ := Option.map_eq_some_iff.mp hlook
        have hv := hw.bindingsWf b (List.mem_of_getElem? hb)
        rw [he] at hv
        exact hacc.closed (hto ▸ (hv.weak hw.declsWf).toBC_closed)
  have := BC.Value.ClosedIn.substSymbols η hc
  rw [substSymbols_perm_symm] at this
  exact this

/-- Orderings between lifetimes which are not hidden agree in `Γ` and in `toBC(Γ)`. -/
theorem lftLe_iff_toBC_of_not_hidden {Γ : LftCtx} {a b : Option Lifetime}
    (ha : ∀ x, a = some x → x ∉ Γ.hidden) (hb : ∀ x, b = some x → x ∉ Γ.hidden) :
    BC.LftLe Γ a b ↔ BC.LftLe Γ.toBC a b := by
  cases a with
  | none => exact ⟨fun _ => .deadLe .empty, fun _ => .deadLe .empty⟩
  | some x =>
      by_cases hl : BC.LftLive Γ x
      · exact ⟨fun h => LftLe.toBC_of_not_hidden h hl (ha x rfl) hb,
          LftLe.of_toBC_not_hidden (ha x rfl)⟩
      · exact ⟨fun _ => .deadLe (.mem (fun hl' => hl (Finset.mem_sdiff.mp hl').1)),
          fun _ => .deadLe (.mem hl)⟩

/-- The mode reached along a path of the BC image of an environment satisfying the
    invariant, in the lifetime context of `Γ`, is the mode reached along that path of its
    namespace-renamed image, in `toBC(Γ)`: the image mentions no hidden lifetime, and
    orderings between lifetimes which are not hidden agree in both contexts. -/
theorem pathMode_toBCWithSymbols {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {E : Env}
    (hi : Env.SimInvariant D Δ Γ [] E) (ν : SymbolId → SymbolId) {π : BC.Path}
    {m : BC.ExtSubtypeMode} (h : BC.PathMode Γ E.toBC π m) :
    BC.PathMode Γ.toBC (E.toBCWithSymbols ν) π m := by
  have hvalid := hi.image_allValid_toBC_held id
  simp only [Env.toBCWithSymbols, BC.Env.substSymbols_id] at hvalid
  exact (h.congr_ctx (N := fun x => x ∉ Γ.hidden)
    (fun _ _ ha hb => lftLe_iff_toBC_of_not_hidden ha hb)
    (BCEnvHiddenFree.of_toBC hvalid)).substSymbols ν

/-- Observe a folded constructor on the original physical input and refine
    its checked branch under a namespace agreeing on the caller support. -/
theorem source_match_folded
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx} {Γ : LftCtx} {E : Env}
    {ν : SymbolId → SymbolId} {p : BC.Place} {π : BC.Path}
    {T : String} {T_d : BC.TypeDecl}
    {αs : List (Option Lifetime)} {τs : List BC.Value}
    (S : Finset SymbolId) (hD : D.WellFormed)
    (hinj : Function.Injective ν) (hi : Env.SimInvariant D Δ Γ [] E) (hsat : HiddenSaturated Γ E)
    (hv : ∀ b ∈ E.bindings, ∀ {P name w}, Read b.2 P (.var name w) →
      w.Frozen (payloadBase Γ₀ Γ.hidden))
    (haBC : BC.EnvAccess Γ.toBC (E.toBCWithSymbols ν) p .immut
      (.adt T (αs.map BC.LftVar.ofOpt) τs) π)
    (hd : D.HasTypeDecl T T_d) :
    ∃ (c : Nat) (cons : Bool) (αs' : Option (List (Option Lifetime)))
      (τs' : List BC.Value) (vs : List Value) (ηs : List Lifetime) (π_v : Path),
      c < T_d.constructors.length ∧
      Place Γ E p .immut (.adt T c cons αs' τs' vs ηs) π_v ∧
      ∀ γs Ω_r,
        (∀ m, BC.PathMode Γ.toBC (E.toBCWithSymbols ν) π m → T_d.MatchInstMode c γs m) →
        BC.EnvWrite (E.toBCWithSymbols ν) π
          (.cons T c τs (T_d.fieldTypes c αs τs γs)) Ω_r →
        ∃ E' η, Refine D Δ Γ E E' ∧ Env.SimInvariant D Δ Γ [] E' ∧
          Function.Injective η ∧ NamespaceAgrees S ν η ∧
          BC.Env.LayoutEquivalent D (E'.toBCWithSymbols η) Ω_r ∧
          (∀ b ∈ E'.bindings, ∀ {P name w}, Read b.2 P (.var name w) →
            w.Frozen (payloadBase Γ₀ Γ.hidden)) ∧
          FrameTransport E.outFrames E'.outFrames := by
  have ha : BC.EnvAccess Γ (E.toBCWithSymbols ν) p .immut
      (.adt T (αs.map BC.LftVar.ofOpt) τs) π :=
    EnvAccess.of_toBC hi (fun _ hk => by cases hk) haBC
  obtain ⟨η, hinput, hagree⟩ := runtime_namespace_permutation E hinj S
  rw [← hinput] at ha
  have ha₀ := ha.substSymbols η.symm
  simp only [toBCWithSymbols_perm_pullback, BC.Value.substSymbols] at ha₀
  rw [← coeLft_eq_map αs] at ha₀
  obtain ⟨c, cons, αs', τs', vs, ηs, π_v, hc, hp⟩ := matchPlace_adt hi hsat ha₀ hd
  refine ⟨c, cons, αs', τs', vs, ηs, π_v, hc, hp, ?_⟩
  intro γs Ω_r hmode hw
  rw [← hinput] at hw
  have hw₀ := hw.substSymbols η.symm
  rw [toBCWithSymbols_perm_pullback] at hw₀
  have hnew := unfold_cons_rename_layout (γs := γs) η.symm hD hd hc
    (access_toBCWithSymbols_wellFormed η hi.core.wellFormedAndLive ha)
    (access_toBCWithSymbols_closed η hi.core.wellFormedAndLive ha)
  obtain ⟨Ω_c, hwrite, hlayout⟩ := (BC.Env.LayoutEquivalent.refl E.toBC).write hnew hw₀
  obtain ⟨E', href, hi', hb', hv', hf'⟩ :=
    refinePlace_frameTransport hD hi hv ha₀ hd hp hwrite
      (fun m hm => hmode m (pathMode_toBCWithSymbols hi ν hm))
  have hout := env_layout_substSymbols hlayout η
  rw [env_substSymbols_perm_symm] at hout
  refine ⟨E', η, href, hi', η.injective, hagree, ?_, hv', hf'⟩
  simpa only [Env.toBCWithSymbols, hb'] using hout

/-- **The renaming of InstExists-Reveal.** Hidden lists `η⃗` and BC-chosen lifetimes `γ⃗`
    (each duplicate-free, of the same length) are related by a permutation `σ` with
    `σ(η_l) = γ_l`, which moves only lifetimes of `η⃗`, of `γ⃗`, or outside a given finite
    set `F`: `η⃗` is first swapped with lifetimes `δ⃗` fresh for `F`, `η⃗` and `γ⃗`, then `δ⃗`
    with `γ⃗` (this also handles a `γ_l` equal to some `η_k`). -/
theorem exists_reveal_perm {ηs γs : List Lifetime} (hη : ηs.Nodup) (hγ : γs.Nodup)
    (hlen : γs.length = ηs.length) (F : Finset Lifetime) :
    ∃ σ : Equiv.Perm Lifetime,
      (∀ l (hl : l < ηs.length) (hl' : l < γs.length), σ ηs[l] = γs[l]) ∧
      ∀ x, σ x ≠ x → x ∈ ηs ∨ x ∈ γs ∨ x ∉ F := by
  obtain ⟨δs, hδlen, hδnd, hδF⟩ :=
    BC.Lifetime.exists_fresh_list (F ∪ ηs.toFinset ∪ γs.toFinset) ηs.length
  have hηδ : ∀ e ∈ ηs, e ∉ δs := fun e he hd =>
    hδF e hd (by simp [he])
  have hδγ : ∀ d ∈ δs, d ∉ γs := fun d hd hg =>
    hδF d hd (by simp [hg])
  refine ⟨(BC.Lifetime.swapList ηs δs).trans (BC.Lifetime.swapList δs γs), ?_, ?_⟩
  · intro l hl hl'
    simp only [Equiv.trans_apply]
    rw [BC.Lifetime.swapList_getElem hη hδnd hηδ hδlen.symm l hl,
      BC.Lifetime.swapList_getElem hδnd hγ hδγ (hδlen.trans hlen.symm) l (by omega)]
  · intro x hx
    by_cases hxη : x ∈ ηs
    case pos => exact Or.inl hxη
    case neg =>
      by_cases hxγ : x ∈ γs
      case pos => exact Or.inr (Or.inl hxγ)
      case neg =>
        by_cases hxδ : x ∈ δs
        case pos =>
          refine Or.inr (Or.inr fun hF => hδF x hxδ ?_)
          simp [hF]
        case neg =>
          refine (hx ?_).elim
          simp only [Equiv.trans_apply]
          rw [BC.Lifetime.swapList_fix hxη hxδ, BC.Lifetime.swapList_fix hxδ hxγ]

/-- The renaming of `exists_reveal_perm` (with `F ⊇ lifetimes(Γ)`) satisfies the side
    condition of InstExists-Reveal: it moves only hidden or fresh lifetimes, the hidden lists
    being hidden and the BC-chosen lifetimes fresh for `toBC(Γ)`. -/
theorem reveal_perm_side {Γ : LftCtx} {ηs γs : List Lifetime} {F : Finset Lifetime}
    {σ : Lifetime → Lifetime} (hηh : ∀ e ∈ ηs, e ∈ Γ.hidden)
    (hγ : ∀ g ∈ γs, g ∉ Γ.toBC.live) (hF : Γ.live ⊆ F)
    (hmv : ∀ x, σ x ≠ x → x ∈ ηs ∨ x ∈ γs ∨ x ∉ F) :
    ∀ «λ», («λ» ∈ Γ.hidden ∨ Γ.fresh «λ») ∨ σ «λ» = «λ» := by
  intro x
  by_cases hx : σ x = x
  case pos => exact Or.inr hx
  case neg =>
    refine Or.inl ?_
    by_cases hxh : x ∈ Γ.hidden
    case pos => exact Or.inl hxh
    case neg =>
      refine Or.inr (BC.LftCtx.fresh_iff.mpr fun hl => ?_)
      rcases hmv x hx with he | hg | hnF
      · exact hxh (hηh x he)
      · exact hγ x hg (Finset.mem_sdiff.mpr ⟨hl, hxh⟩)
      · exact hnF (hF hl)

/-- **Eval-Match-Adt with existential constructors**: the observed folded constructor `c`
    at `π_v` instantiates its existential lifetimes as BC does (`BC.InstExists` with `γs`,
    reaching `Γc`): LLBCα `InstExists` reaches `Γ_l` with `toBC(Γ_l) = Γc`, after which the
    constructor is unfolded and the checked branch refined, as in `source_match_folded`. -/
theorem source_match_instExists
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx} {Γ : LftCtx} {E : Env}
    {ν : SymbolId → SymbolId} {p : BC.Place} {π : BC.Path}
    {T : String} {T_d : BC.TypeDecl}
    {αs : List (Option Lifetime)} {τs : List BC.Value}
    (S : Finset SymbolId) (hD : D.WellFormed)
    (hinj : Function.Injective ν) (hi : Env.SimInvariant D Δ Γ [] E) (hsat : HiddenSaturated Γ E)
    (hv : ∀ b ∈ E.bindings, ∀ {P name w}, Read b.2 P (.var name w) →
      w.Frozen (payloadBase Γ₀ Γ.hidden))
    (haBC : BC.EnvAccess Γ.toBC (E.toBCWithSymbols ν) p .immut
      (.adt T (αs.map BC.LftVar.ofOpt) τs) π)
    (hd : D.HasTypeDecl T T_d)
    {c : Nat} {cons : Bool} {αs' : Option (List (Option Lifetime))} {τs' : List BC.Value}
    {vs : List Value} {ηs : List Lifetime} {π_v : Path}
    (hc : c < T_d.constructors.length)
    (hplace : Place Γ E p .immut (.adt T c cons αs' τs' vs ηs) π_v)
    {γs : List (Option Lifetime)} {Γc : BC.LftCtx} {Ω_r : BC.Env}
    (hsv : ∀ m, BC.PathMode Γ.toBC (E.toBCWithSymbols ν) π m → m.IsShared →
      T_d.ExistsSharedCovariant D c)
    (hinst : BC.InstExists Γ.toBC (E.toBCWithSymbols ν) π (T_d.ctorExists c).length γs Γc)
    (hwrite : BC.EnvWrite (E.toBCWithSymbols ν) π
      (.cons T c τs (T_d.fieldTypes c αs τs γs)) Ω_r) :
    ∃ Γ_l E₁ E' η, InstExists Γ E π_v Γ_l E₁ ∧ Γ_l.toBC = Γc ∧
      RawRefine D Δ Γ_l E₁ E' ∧ Env.SimInvariant D Δ Γ_l [] E' ∧
      Function.Injective η ∧ NamespaceAgrees S ν η ∧
      BC.Env.LayoutEquivalent D (E'.toBCWithSymbols η) Ω_r ∧
      (∀ b ∈ E'.bindings, ∀ {P name w}, Read b.2 P (.var name w) →
        w.Frozen (payloadBase Γ₀ Γ.hidden)) := by
  /- Without a revealing instantiation (InstExists-View: `γs = ρ^?…`, InstExists-None:
     no existential lifetime), BC keeps its lifetime context: LLBCα InstExists-View with no
     recorded constraint keeps `Γ` and the environment, and the constructor is unfolded and
     the checked branch refined as in `source_match_folded` (at any instantiation `γs`). -/
  have hkeep : Γc = Γ.toBC →
      ∃ Γ_l E₁ E' η, InstExists Γ E π_v Γ_l E₁ ∧ Γ_l.toBC = Γc ∧
        RawRefine D Δ Γ_l E₁ E' ∧ Env.SimInvariant D Δ Γ_l [] E' ∧
        Function.Injective η ∧ NamespaceAgrees S ν η ∧
        BC.Env.LayoutEquivalent D (E'.toBCWithSymbols η) Ω_r ∧
        (∀ b ∈ E'.bindings, ∀ {P name w}, Read b.2 P (.var name w) →
          w.Frozen (payloadBase Γ₀ Γ.hidden)) := by
    intro hΓc
    subst hΓc
    obtain ⟨c', cons', αs'', τs'', vs', ηs', π_v', hc', hplace', hrefine⟩ :=
      source_match_folded S hD hinj hi hsat hv haBC hd
    have hcc : c' = c :=
      hplace'.adt_constructor_eq hi.core.wellFormedAndLive.toWellFormed hplace
    subst hcc
    obtain ⟨E', η, href, hi', hη, hagree, hlayout, hv', -⟩ := hrefine γs Ω_r
      (fun m hm => BC.TypeDecl.MatchInstMode.of_instExists hinst hm) hwrite
    exact ⟨Γ, E, E', η,
      InstExists.self hplace.read_at_output hi.shcClosed hi.hiddenConstraintsValid, rfl,
      href.toRaw hD hi, hi', hη, hagree, hlayout, hv'⟩
  cases hinst with
  | reveal hpm hfresh hγs hC hΓ' hlive =>
      -- TODO(exadt-w2): (WP30) InstExists-Reveal, proof only (no rule or statement change
      -- needed, `reports/exadt-implied-bounds.md` §G). Realize BC's `γs`, `C` by LLBCα
      -- InstExists-Reveal on the observed value `adt T c cons αs' τs' vs ηs` at `π_v`, with
      -- `C_H := ∅`. Available (`Call/Source/RevealPath.lean`, this file):
      -- - the renaming `σ` (`exists_reveal_perm` with `F ⊇ Γ.live ∪ lifetimes(E)`) and its side
      --   condition (`reveal_perm_side`); it fixes the lifetimes BC sees (`reveal_perm_fixes`);
      -- - the record `Γ'` is a context with `toBC(Γ') = toBC(Γ) ∪ {γ⃗, C} = Γc` (`reveal_ctx`,
      --   `reveal_extendKilled`, `extend_leExcept`);
      -- - the premise on the constraints of `σ(Γ)` into `γ⃗` (`reveal_hle`), from BC's `hlive`
      --   and the fact (§G.3) that every hidden constraint `s ≤ η_l` of `Γ`, `η_l ∈ ηs`, has
      --   `s ∉ Γ.hidden` and `toBC(Γ) ⊢ s ≤ ρ` for some `ρ ∈ shared_loans(E, π)`.
      -- Missing:
      -- - that §G.3 fact: BC's regular-mode path `π` and `π_v` follow tree edges from the named
      --   binding (no `bot`, `cycle` or cyclic jump, by `Env.ClosedCycles`); the witness of
      --   `hidden_constraints_valid` then has no jump and its root is a shared loan on `π_v`
      --   (anonymous and bottom roots excluded); `hidden_wf` (named clause), F1 and the local
      --   subsumption of hidden shared loans give the visible `s` and `ρ`; and the visible shared
      --   loans crossed by `π_v` are BC's `shared_loans(E, π)`. This needs a correspondence
      --   between `hplace` and BC's access path `π`, which the hypotheses do not carry (the
      --   folded `cons = false` needed for `γs.length = ηs.length` comes from it too);
      -- - `γs.length = ηs.length`; `toBC(σ_nl(E)) = toBC(E)` (`Env.toBCWithSymbols_substLifetimesNL_eq`);
      --   the read of `σ_nl(E)` at `π_v` with hidden list `γs`;
      -- - `ShcClosed Γ' E₁` and `HiddenConstraintsValid Γ' E₁` for
      --   `E₁ = strip_γs(write(σ_nl(E), π_v, adt … []))`, from those of `σ(Γ)`, `σ_nl(E)`
      --   (`Env.SimInvariant.substLifetimes`, then the layout map at `σ⁻¹`,
      --   `Env.substLifetimesNL_eq_layoutMap_leftInv`) and `σ(Γ) ⊑ Γ'` on orderings (`reveal_hle`);
      -- - the refinement `E₁ → E'` and `SimInvariant Γ' E'`. `source_match_folded` cannot be
      --   reused at `Γ'`: `E₁` breaks the first clause of `hidden_wf` (a folded value of a
      --   constructor with existential lifetimes and an empty hidden list) and its fields are
      --   typed at `γ⃗`, not at the empty list. The unfolding must start from `σ_nl(E)` (where the
      --   value is well formed with hidden list `γs`): `Value.retargetFoldedAdt` there gives fields
      --   typed at `fields(c, α⃗, τ⃗, γ⃗)`, written as `adt T c true none τs outs []` into `E₁`
      --   (Subtype-Adt keeps the empty list); then the invariant at `Γ'` (well-formedness under
      --   the orderings of `Γ'`, `hidden_wf` with `γs` no longer hidden, the stripped retained
      --   lists) and the BC layout equivalence with `hwrite`.
      -- Consumers: `Call.physical_view_frameTransport`, `CheckingBodyMap.statement`.
      sorry
  | view hpm hlen hρ hΓ' => exact hkeep hΓ'
  | none hn hγs hΓ' => exact hkeep hΓ'

end BorrowCheck.LLBCA.Call
