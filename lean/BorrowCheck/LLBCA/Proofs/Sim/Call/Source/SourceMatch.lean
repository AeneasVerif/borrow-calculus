module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Source.SourceAccess
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Framing.Refinement.RefineFraming
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.VariantsValid


@[expose] public section

namespace BorrowCheck.LLBCA.Call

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
private theorem access_toBCWithSymbolicIds_closed {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω : Env} {p : BC.Place} {k : BC.Capa} {τ : BC.Ty} {π : BC.Path}
    (η : Equiv.Perm SymbolicId) (hw : Env.WellFormedAndLive D Δ Γ Ω)
    (ha : BC.Env.PlaceProj Γ (Ω.toBCWithSymbolicIds η) p k τ π) : τ.Closed := by
  have ha₀ : BC.Env.PlaceProj Γ Ω.toBC p k (τ.substSymbolicIds η.symm) π := by
    simpa only [toBCWithSymbolicIds_perm_pullback] using ha.substSymbolicIds η.symm
  have hc : (τ.substSymbolicIds η.symm).Closed := by
    cases ha₀ with
    | base hf hl hacc hp =>
        obtain ⟨i, v, hfind, hlook, hto⟩ := Ω.toBC_resolve hf hl
        obtain ⟨b, hb, he⟩ := Option.map_eq_some_iff.mp hlook
        have hv := hw.bindingsWf b (List.mem_of_getElem? hb)
        rw [he] at hv
        exact hacc.closed (hto ▸ (hv.weak hw.declsWf).toBC_closed)
  have := BC.Ty.ClosedIn.substSymbolicIds η hc
  rw [substSymbolicIds_perm_symm] at this
  exact this

/-- Observe a folded constructor on the original physical input and refine
    its checked branch under a namespace agreeing on the caller support. -/
theorem source_match_folded
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ Γ : BC.LftCtx} {E : Env}
    {ν : SymbolicId → SymbolicId} {p : BC.Place} {π : BC.Path}
    {T : String} {T_d : BC.TypeDecl}
    {αs : List (Option Lifetime)} {τs : List BC.Ty}
    (S : Finset SymbolicId) (hD : D.WellFormed)
    (hinj : Function.Injective ν) (hi : Env.SimInvariant D Δ Γ [] E)
    (hv : ∀ b ∈ E.bindings, ∀ {P name w}, Read b.2 P (.var name w) → w.Frozen Γ₀)
    (ha : BC.Env.PlaceProj Γ (E.toBCWithSymbolicIds ν) p .immut (.adt T (αs.map BC.LftVar.ofOpt) τs) π)
    (hd : D.HasTypeDecl T T_d) :
    ∃ (c : Nat) (v : Value) (π_v : Path),
      c < T_d.constructors.length ∧
      Place Γ E p .immut v π_v ∧
      ((∃ (cons : Bool) (αs' : Option AdtHeader) (τs' : List BC.Ty) (vs : List Value)
          (ηs : List BC.Lifetime) (ζ : Option BC.Lifetime) (φ : Bool),
          v = .adt T c cons αs' τs' vs ηs ζ φ ∧ (T_d.ctorExists c = [] → ηs = [])) ∨
        ∃ (τs' : List BC.Ty) (vs : List Value) (V : List (Option (List BC.Ty))),
          v = .variants T c τs' vs V) ∧
      ∀ Ω_r, T_d.ctorExists c = [] → BC.Env.Write (E.toBCWithSymbolicIds ν) π
        (.cons T c τs (T_d.fieldTypes c αs τs)) Ω_r →
        ∃ E' η, Refine D Δ Γ E E' ∧ Env.SimInvariant D Δ Γ [] E' ∧
          Function.Injective η ∧ NamespaceAgrees S ν η ∧
          BC.Env.LayoutEquivalent D (E'.toBCWithSymbolicIds η) Ω_r ∧
          (∀ b ∈ E'.bindings, ∀ {P name w}, Read b.2 P (.var name w) → w.Frozen Γ₀) ∧
          FrameTransport E.outFrames E'.outFrames ∧
          (∀ L Φ : Nat → Finset Lifetime, (∀ k, L k ⊆ Γ.frozen) → Env.KillCarry D Δ L Φ Γ E Γ E') ∧
          ∀ L : Finset Lifetime, Env.RCarryF_m297A D Δ L Γ E Γ E' := by
  obtain ⟨η, hinput, hagree⟩ := runtime_namespace_permutation E hinj S
  rw [← hinput] at ha
  have ha₀ := ha.substSymbolicIds η.symm
  simp only [toBCWithSymbolicIds_perm_pullback, BC.Ty.substSymbolicIds] at ha₀
  have hco : (do let a ← αs; pure (BC.LftVar.ofOpt a)) = αs.map BC.LftVar.ofOpt := by
    clear ha ha₀
    induction αs with
    | nil => rfl
    | cons a l ih =>
        simp only [List.map_cons, ← ih]
        rfl
  rw [← hco] at ha₀
  have hηs : ∀ {c cons αs' τs' vs π_v ηs ζ φ},
      Place Γ E p .immut (.adt T c cons αs' τs' vs ηs ζ φ) π_v →
      T_d.ctorExists c = [] → ηs = [] := by
    intro c cons αs' τs' vs π_v ηs ζ φ hp hex
    obtain ⟨ρ, hread⟩ := hp.envRead
    have hwfl : Env.WellFormedAndLive D Δ Γ E := by
      simpa only [Env.consAnonList_nil] using hi.core.wellFormedAndLive
    obtain ⟨Α, hwv⟩ := hwfl.wellFormed_of_envRead_hctx hread
    obtain ⟨T_d', hd', -, -, -, -, hcons, hnc, -⟩ := hwv
    obtain rfl := hd.unique hd'
    cases cons with
    | true => exact (hcons rfl).1
    | false =>
        apply List.eq_nil_of_length_eq_zero
        rw [(hnc rfl).1, hex, List.length_nil]
  have hc : ∃ c v π_v, c < T_d.constructors.length ∧ Place Γ E p .immut v π_v ∧
      ((∃ cons αs' τs' vs ηs ζ φ, v = .adt T c cons αs' τs' vs ηs ζ φ ∧
          (T_d.ctorExists c = [] → ηs = [])) ∨
        ∃ τs' vs V, v = .variants T c τs' vs V) := by
    rcases matchPlace_adt hi ha₀ hd with
      ⟨c, cons, αs', τs', vs, π_v, ηs, ζ, φ, hc, hp⟩ | ⟨c, τs', vs, V, π_v, hc, hp, -⟩
    · exact ⟨c, _, π_v, hc, hp, Or.inl ⟨cons, αs', τs', vs, ηs, ζ, φ, rfl, hηs hp⟩⟩
    · exact ⟨c, _, π_v, hc, hp, Or.inr ⟨τs', vs, V, rfl⟩⟩
  obtain ⟨c, v, π_v, hc, hp, hshape⟩ := hc
  refine ⟨c, v, π_v, hc, hp, hshape, ?_⟩
  intro Ω_r hex hw
  rw [← hinput] at hw
  have hw₀ := hw.substSymbolicIds η.symm
  rw [toBCWithSymbolicIds_perm_pullback] at hw₀
  have hnew := unfold_cons_rename_layout (γs := []) η.symm hD hd hc
    (access_toBCWithSymbolicIds_wellFormed η hi.core.wellFormedAndLive ha)
    (access_toBCWithSymbolicIds_closed η hi.core.wellFormedAndLive ha)
  simp only [show ∀ n αs τs, T_d.fieldTypesExists n αs τs [] = T_d.fieldTypes n αs τs from
    fun n αs τs => BC.TypeDecl.fieldTypesExists_replicate_none T_d n αs τs 0] at hnew
  obtain ⟨Ω_c, hwrite, hlayout⟩ := (BC.Env.LayoutEquivalent.refl E.toBC).write hnew hw₀
  obtain ⟨E', href, hi', hb', hv', hf', hk'⟩ : ∃ E', Refine D Δ Γ E E' ∧
      Env.SimInvariant D Δ Γ [] E' ∧ E'.toBC = Ω_c ∧
      (∀ b ∈ E'.bindings, ∀ {Q name w}, Read b.2 Q (.var name w) → w.Frozen Γ₀) ∧
      FrameTransport E.outFrames E'.outFrames ∧
      (∀ L Φ : Nat → Finset Lifetime, (∀ k, L k ⊆ Γ.frozen) → Env.KillCarry D Δ L Φ Γ E Γ E') ∧
      ∀ L : Finset Lifetime, Env.RCarryF_m297A D Δ L Γ E Γ E' := by
    rcases hshape with ⟨cons, αs', τs', vs, ηs, ζ, φ, rfl, -⟩ | ⟨τs', vs, V, rfl⟩
    · exact refinePlace_frameTransport hD hi hv ha₀ hd hex hp hwrite
    · exact refinePlace_frameTransport_variants hD hi hv ha₀ hd hc hex hp hwrite
  have hout := env_layout_substSymbolicIds hlayout η
  rw [env_substSymbolicIds_perm_symm] at hout
  refine ⟨E', η, href, hi', η.injective, hagree, ?_, hv', hf', hk'⟩
  simpa only [Env.toBCWithSymbolicIds, hb'] using hout

/-- Q5: the simulation invariant gives `valid_variants` (all lifetimes valid, and no hidden
    lifetime in a named binding's BC view). -/
theorem simInvariant_variantsValid {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} (hinv : Env.SimInvariant D Δ Γ [] Ω) : Env.VariantsValid Γ Ω := by
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  have hhw : Env.HiddenWf Γ Ω := by simpa only [Env.consAnonList_nil] using hinv.hiddenWf
  exact Env.VariantsValid.of_hidden hwf.allLive hhw.2.2.1

/-- Eval-Match on a scrutinee without hidden lifetimes: nothing is revealed or renamed
    (`γ⃗ = []`), and the branch runs in `Γ` on the refined environment. -/
theorem evalStmt_match_unhidden {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    {n : Nat} {s : BC.Statement} {o : Outcome} {p : BC.Place} {T : String} {c : Nat}
    {cons : Bool} {αs? : Option AdtHeader} {τs : List BC.Ty}
    {vs : List Value} {ζ : Option Lifetime} {φ : Bool} {π : Path} {Ω_l : Env}
    {b_l : BC.Block} {branches : BC.PartialMap Nat BC.Block}
    (hs : s = .match p branches)
    (hp : Place Γ Ω p .immut (.adt T c cons αs? τs vs [] ζ φ) π)
    (hb : branches[c]? = some b_l)
    (hr : RawRefine D Δ Γ Ω Ω_l)
    (heval : EvalBlock D Δ Γ Ω_l n b_l o) (hvv : Env.VariantsValid Γ Ω_l) :
    EvalStmt D Δ Γ Ω n s o := by
  have hU : (Ω.rename (renameMap [] [])).upConstraints.filter
      (fun c => c.shorter ∈ ([] : List Lifetime).toFinset) = ∅ := by
    ext c; simp
  have hΓ : extendUp Γ [] ∅ = Γ := by
    apply BC.LftCtx.ext
    · rw [extendUp_live (by simp)]; simp
    · rw [extendUp_frozen (by simp)]
    · ext c; rw [mem_extendUp_constraints (by simp)]; simp
  have hfresh : BC.Fresh ([] : List Lifetime).length []
      (Γ.lifetimes ∪ (Ω.lifetimesNl \ ([] : List Lifetime).toFinset)) :=
    ⟨rfl, List.nodup_nil, by simp⟩
  exact .match (Ω_r := Ω) hs hp hb (fun h => absurd rfl h) hfresh rfl rfl (by rw [hU, hΓ])
    (fun _ => rfl) (fun h => absurd rfl h) hr heval hvv

end BorrowCheck.LLBCA.Call
