module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldHval
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldPassInvisible
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldContext
public import BorrowCheck.LLBCA.Proofs.Sim.Paths.PlacePrefixAgree
public import BorrowCheck.LLBCA.Proofs.Sim.Paths.Access
public import BorrowCheck.LLBCA.Proofs.Sim.Paths.Write
public import BorrowCheck.LLBCA.Proofs.Sim.Paths.Place
public import BorrowCheck.LLBCA.Proofs.Sim.Core.NamespacePermutation
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.PinnedTransport
public import BorrowCheck.BC.Proofs.Symbols
public import BorrowCheck.BC.Proofs.SymbolsAccess
public import BorrowCheck.BC.Proofs.AllValid
public import BorrowCheck.BC.Proofs.OpenClose

@[expose] public section

namespace BorrowCheck.LLBCA

/-! # W-ACC: the written binding of a Reorg-Fold seen through a leaf write (#15, round 14)

`reports/bc3-w2-r14.md` Checkpoints 3–4. In the fold's pin pass (`FoldPassRun.lean`), a borrow
`π_b` of the current frame not below the place `p` to fold may lie in the binding the Reorg-Fold
writes; there BC's `all_valid(kill(Γ, γ⃗), Ω')` (`Env.FoldHval`) only covers the bindings outside
the folded subtree. `fold_pass_wacc_root` replaces the binding's root by `r'`, the root with a
literal written at the place (`π_b`'s position and `Q₀` are off the place, `Place.below_agree`),
which keeps the read of the folded value `K` at `Q₀`, its visibility and the index `alphaAt`
along `Q₀`, and whose BC view is valid in `kill(Γ, γ⃗)`. Proof-only. -/

/-- A BC read along `P` can be turned into a write of any value along `P`. -/
theorem bcRead_write_exists_w2 {v r : BC.Value} {P : BC.PathElems} (h : BC.Read v P r) :
    ∀ nv, ∃ out, BC.Write v P nv out := by
  induction h with
  | base hp _ => exact fun nv => ⟨nv, .base hp rfl⟩
  | derefBox hv hp _ ih =>
      intro nv
      obtain ⟨o, ho⟩ := ih nv
      exact ⟨_, .derefBox hv hp rfl ho⟩
  | derefMutBorrow hv hp _ ih =>
      intro nv
      obtain ⟨o, ho⟩ := ih nv
      exact ⟨_, .derefMutBorrow hv hp rfl ho⟩
  | mutLoan hv hp _ ih =>
      intro nv
      obtain ⟨o, ho⟩ := ih nv
      exact ⟨_, .mutLoan hv hp rfl ho⟩
  | derefShrBorrow hv hp _ ih =>
      intro nv
      obtain ⟨o, ho⟩ := ih nv
      exact ⟨_, .derefShrBorrow hv hp rfl ho⟩
  | shrLoan hv hp _ ih =>
      intro nv
      obtain ⟨o, ho⟩ := ih nv
      exact ⟨_, .shrLoan hv hp rfl ho⟩
  | resLoan hv hp _ ih =>
      intro nv
      obtain ⟨o, ho⟩ := ih nv
      exact ⟨_, .resLoan hv hp rfl ho⟩
  | fieldTuple hv hg hp _ ih =>
      intro nv
      obtain ⟨o, ho⟩ := ih nv
      exact ⟨_, .fieldTuple hv hg hp rfl ho⟩
  | fieldCons hv hg hp _ ih =>
      intro nv
      obtain ⟨o, ho⟩ := ih nv
      exact ⟨_, .fieldCons hv hg hp rfl ho⟩

/-- Every element of `l.set i a` other than the `i`-th is an element of `l.set i b`. -/
private theorem mem_set_cases_w2 {α : Type} {l : List α} {i : Nat} {a b x : α}
    (hx : x ∈ l.set i a) : x = a ∨ x ∈ l.set i b := by
  obtain ⟨j, hj, hjx⟩ := List.getElem_of_mem hx
  by_cases hji : i = j
  · subst hji
    left
    rw [List.getElem_set_self] at hjx
    exact hjx.symm
  · right
    rw [List.getElem_set_ne hji] at hjx
    have hj' : j < (l.set i b).length := by simpa using hj
    rw [← hjx, ← List.getElem_set_ne (a := b) hji]
    · exact List.getElem_mem hj'

/-- **Two writes along the same path**: the result of writing a valid `n` is valid when the result
    of writing another value `n'` along the same path is. -/
theorem bcWrite_valid_of_write_w2 {Γ : BC.LftCtx} {τ n' out' : BC.Value} {P : BC.PathElems}
    (hw' : BC.Write τ P n' out') (hout' : out'.AllValidLifetimes Γ) :
    ∀ {n out : BC.Value}, BC.Write τ P n out → n.AllValidLifetimes Γ → out.AllValidLifetimes Γ := by
  induction hw' with
  | base hp ho =>
      intro n out hw hn
      cases hw with
      | base _ ho' => subst ho'; exact hn
      | derefBox _ hp' => subst hp; cases hp'
      | derefMutBorrow _ hp' => subst hp; cases hp'
      | mutLoan _ hp' => subst hp; cases hp'
      | derefShrBorrow _ hp' => subst hp; cases hp'
      | shrLoan _ hp' => subst hp; cases hp'
      | resLoan _ hp' => subst hp; cases hp'
      | fieldTuple _ _ hp' => subst hp; cases hp'
      | fieldCons _ _ hp' => subst hp; cases hp'
  | derefBox hv hp ho _ ih =>
      intro n out hw hn
      subst hv hp ho
      rw [BC.Value.AllValidLifetimes_box] at hout'
      cases hw with
      | base hp' => cases hp'
      | derefBox hv' hp' ho' hw =>
          cases hv'
          injection hp' with _ hp'
          subst hp' ho'
          rw [BC.Value.AllValidLifetimes_box]
          exact ih hout' hw hn
      | derefMutBorrow hv' | mutLoan hv' | derefShrBorrow hv' | shrLoan hv' | resLoan hv' | fieldTuple hv' | fieldCons hv' => cases hv'
  | derefMutBorrow hv hp ho _ ih =>
      intro n out hw hn
      subst hv hp ho
      rw [BC.Value.AllValidLifetimes_mutBorrow] at hout'
      cases hw with
      | base hp' => cases hp'
      | derefMutBorrow hv' hp' ho' hw =>
          injection hv' with hα hτp hτc
          subst hτp hτc
          injection hp' with _ hp'
          subst hp' ho'
          rw [← hα]
          rw [BC.Value.AllValidLifetimes_mutBorrow]
          exact ⟨hout'.1, hout'.2.1, ih hout'.2.2 hw hn⟩
      | derefBox hv' | mutLoan hv' | derefShrBorrow hv' | shrLoan hv' | resLoan hv' | fieldTuple hv' | fieldCons hv' => cases hv'
  | mutLoan hv hp ho _ ih =>
      intro n out hw hn
      subst hv hp ho
      rw [BC.Value.AllValidLifetimes_mutLoan] at hout'
      cases hw with
      | base hp' => cases hp'
      | mutLoan hv' hp' ho' hw =>
          injection hv' with hα hτ
          subst hτ
          injection hp' with _ hp'
          subst hp' ho'
          rw [← hα]
          rw [BC.Value.AllValidLifetimes_mutLoan]
          exact ⟨hout'.1, ih hout'.2 hw hn⟩
      | derefBox hv' | derefMutBorrow hv' | derefShrBorrow hv' | shrLoan hv' | resLoan hv' | fieldTuple hv' | fieldCons hv' => cases hv'
  | derefShrBorrow hv hp ho _ ih =>
      intro n out hw hn
      subst hv hp ho
      rw [BC.Value.AllValidLifetimes_shrBorrow] at hout'
      cases hw with
      | base hp' => cases hp'
      | derefShrBorrow hv' hp' ho' hw =>
          injection hv' with hα hτ
          subst hτ
          injection hp' with _ hp'
          subst hp' ho'
          rw [← hα]
          rw [BC.Value.AllValidLifetimes_shrBorrow]
          exact ⟨hout'.1, ih hout'.2 hw hn⟩
      | derefBox hv' | derefMutBorrow hv' | mutLoan hv' | shrLoan hv' | resLoan hv' | fieldTuple hv' | fieldCons hv' => cases hv'
  | shrLoan hv hp ho _ ih =>
      intro n out hw hn
      subst hv hp ho
      rw [BC.Value.AllValidLifetimes_shrLoan] at hout'
      cases hw with
      | base hp' => cases hp'
      | shrLoan hv' hp' ho' hw =>
          injection hv' with hα hτ
          subst hτ
          injection hp' with _ hp'
          subst hp' ho'
          rw [← hα]
          rw [BC.Value.AllValidLifetimes_shrLoan]
          exact ⟨hout'.1, ih hout'.2 hw hn⟩
      | derefBox hv' | derefMutBorrow hv' | mutLoan hv' | derefShrBorrow hv' | resLoan hv' | fieldTuple hv' | fieldCons hv' => cases hv'
  | resLoan hv hp ho _ ih =>
      intro n out hw hn
      subst hv hp ho
      rw [BC.Value.AllValidLifetimes_resLoan] at hout'
      cases hw with
      | base hp' => cases hp'
      | resLoan hv' hp' ho' hw =>
          injection hv' with hα hτp hτc hβ hτf
          subst hτp hτc hτf
          injection hp' with _ hp'
          subst hp' ho'
          rw [← hα, ← hβ]
          rw [BC.Value.AllValidLifetimes_resLoan]
          exact ⟨hout'.1, hout'.2.1, hout'.2.2.1, ih hout'.2.2.2.1 hw hn, hout'.2.2.2.2⟩
      | derefBox hv' | derefMutBorrow hv' | mutLoan hv' | derefShrBorrow hv' | shrLoan hv' | fieldTuple hv' | fieldCons hv' => cases hv'
  | fieldTuple hv hg hp ho _ ih =>
      intro n out hw hn
      subst hv hp ho
      rw [BC.Value.AllValidLifetimes_tuple] at hout'
      cases hw with
      | base hp' => cases hp'
      | fieldTuple hv' hg' hp' ho' hw =>
          cases hv'
          injection hp' with hi hp'
          injection hi with hi
          subst hi hp' ho'
          rw [hg] at hg'
          cases hg'
          rw [BC.Value.AllValidLifetimes_tuple]
          intro x hx
          rcases mem_set_cases_w2 (b := _) hx with rfl | hx
          · refine ih (hout' _ ?_) hw hn
            have hlt := (List.getElem?_eq_some_iff.mp hg).1
            exact List.mem_iff_getElem?.mpr ⟨_, List.getElem?_set_self hlt⟩
          · exact hout' x hx
      | derefBox hv' | derefMutBorrow hv' | mutLoan hv' | derefShrBorrow hv' | shrLoan hv' | resLoan hv' | fieldCons hv' => cases hv'
  | fieldCons hv hg hp ho _ ih =>
      intro n out hw hn
      subst hv hp ho
      rw [BC.Value.AllValidLifetimes_cons] at hout'
      cases hw with
      | base hp' => cases hp'
      | fieldCons hv' hg' hp' ho' hw =>
          cases hv'
          injection hp' with hi hp'
          injection hi with hi
          subst hi hp' ho'
          rw [hg] at hg'
          cases hg'
          rw [BC.Value.AllValidLifetimes_cons]
          intro x hx
          rcases mem_set_cases_w2 (b := _) hx with rfl | hx
          · refine ih (hout' _ ?_) hw hn
            have hlt := (List.getElem?_eq_some_iff.mp hg).1
            exact List.mem_iff_getElem?.mpr ⟨_, List.getElem?_set_self hlt⟩
          · exact hout' x hx
      | derefBox hv' | derefMutBorrow hv' | mutLoan hv' | derefShrBorrow hv' | shrLoan hv' | resLoan hv' | fieldTuple hv' => cases hv'

/-- **Two environment writes along the same path**: the environment after writing a valid `n` is
    valid when the environment after writing another value along the same path is. -/
theorem bcEnvWrite_valid_of_envWrite_w2 {Γ : BC.LftCtx} {E E₁ E₂ : BC.Env} {π : BC.Path}
    {n n' : BC.Value} (h₁ : BC.EnvWrite E π n E₁) (h₂ : BC.EnvWrite E π n' E₂)
    (hv₂ : BC.Env.AllValidLifetimes Γ E₂) (hn : n.AllValidLifetimes Γ) :
    BC.Env.AllValidLifetimes Γ E₁ := by
  cases h₁ with
  | @base τ₁ out₁ hl₁ hw₁ he₁ =>
      cases h₂ with
      | @base τ₂ out₂ hl₂ hw₂ he₂ =>
          rw [hl₁] at hl₂
          cases hl₂
          subst he₁ he₂
          obtain ⟨⟨x, τ₀⟩, hget, he⟩ := Option.map_eq_some_iff.mp hl₁
          simp only at he
          subst he
          unfold BC.Env.update at hv₂ ⊢
          simp only [hget] at hv₂ ⊢
          have hlt : π.pos < E.bindings.length := (List.getElem?_eq_some_iff.mp hget).1
          have hout₂ : out₂.AllValidLifetimes Γ :=
            hv₂ _ (List.mem_iff_getElem?.mpr ⟨_, List.getElem?_set_self hlt⟩)
          have hout₁ := bcWrite_valid_of_write_w2 hw₂ hout₂ hw₁ hn
          intro q hq
          rcases mem_set_cases_w2 (b := (x, out₂)) hq with rfl | hq
          · exact hout₁
          · exact hv₂ q hq

/-- A path that is unfolded cannot enter a field of a folded ADT. -/
theorem Value.UnfoldedPath.not_through_folded_w2 {e : PathElem} {R : PathElems} :
    ∀ {Q₀ : PathElems} {root : Value}, root.UnfoldedPath (Q₀ ++ e :: R) →
      ∀ {T : String} {n : Nat} {hdr : Option AdtHeader} {τs : List BC.Value} {vs : List Value}
        {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool},
        Read root Q₀ (.adt T n false hdr τs vs ηs ζ φ) → False
  | [], root, hu, T, n, hdr, τs, vs, ηs, ζ, φ, hr => by
      obtain rfl := Read.det hr (.base rfl rfl)
      cases e with
      | field f => exact absurd (hu.adt_cons (f := f)) (by simp)
      | _ =>
          cases hu with
          | nil h => simp at h
          | step h hc _ _ =>
              injection h with he _
              subst he
              simp [Value.childAt] at hc
  | e₀ :: Q₀, root, hu, T, n, hdr, τs, vs, ηs, ζ, φ, hr => by
      obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
      exact Value.UnfoldedPath.not_through_folded_w2 (hu.tail hc) hrc

/-- **A BC access on the renamed image is an access on the image** (for an injective renaming):
    the renaming agrees on the symbols of `Ω` with a permutation `η`, whose inverse undoes it. -/
theorem envAccess_toBC_of_withSymbols_w2 {Γ : BC.LftCtx} {Ω : Env} {σ : SymbolId → SymbolId}
    (hinj : Function.Injective σ) {p : BC.Place} {k : BC.Capa} {τ : BC.Value} {π : BC.Path}
    (hacc : BC.EnvAccess Γ (Ω.toBCWithSymbols σ) p k τ π) :
    ∃ τ₀, BC.EnvAccess Γ Ω.toBC p k τ₀ π := by
  obtain ⟨η, hη⟩ := exists_namespace_permutation hinj Ω.symbols
  have he : Ω.toBCWithSymbols σ = Ω.toBCWithSymbols η :=
    Ω.toBCWithSymbols_congr_of_symbols fun s hs => (hη s hs).symm
  rw [he] at hacc
  have h := hacc.substSymbols η.symm
  have hid : (Ω.toBCWithSymbols η).substSymbols η.symm = Ω.toBC := by
    rw [Env.toBCWithSymbols, BC.Env.substSymbols_comp]
    have hc : (η.symm : SymbolId → SymbolId) ∘ η = id := funext η.symm_apply_apply
    rw [hc, BC.Env.substSymbols_id]
  rw [hid] at h
  exact ⟨_, h⟩

/-- **W-ACC: the root of a binding seen through the Reorg-Fold's write** (`fold_pass_wacc_root`).
    In the fold's pass, a borrow `π_b` of the current frame, not below the place `p` to fold
    (`hnU`), below a BC-visible folded value `K` at `Q₀` of its root: the root with a literal
    written at the place (`r'`; the root itself when the place is in another binding) reads `K` at
    `Q₀`, keeps its visibility and index along `Q₀`, and every lifetime of its BC view is live in
    `kill(Γ, γ⃗)` (`Env.FoldHval` read through the BC access `hacc₀`). -/
theorem fold_pass_wacc_root {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {γs : List Lifetime}
    (hh : HideCtx Γ γs) {p : BC.Place} {Ω : Env}
    (hinv : Env.SimInvariant D Δ (hideBase Γ γs) [] Ω)
    {π : BC.Path} {τ' : BC.Value} {σ : SymbolId → SymbolId} (hval : Env.FoldHval Γ γs π τ' σ Ω)
    (hacc₀ : ∃ τ, BC.EnvAccess Γ Ω.toBC p .mut τ π)
    {π_b : Path} {x : String} {root : Value} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
    {τ_p_0 τ_p : BC.Value} {w : Value}
    (hget : Ω.bindings[π_b.pos]? = some (.named x, root))
    (hcur : π_b.pos < Ω.curFrame.bindings.length)
    (hrr : Read root π_b.projs (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    (hnU : ¬ ∀ π_U v, Place (hideBase Γ γs) Ω p .mut v π_U → ∃ S : PathElems, π_b = π_U ++ S)
    {Q₀ Q : PathElems} {k : Nat} {T : String} {n : Nat} {hdr : Option AdtHeader}
    {τs : List BC.Value} {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool}
    (hP : π_b.projs = Q₀ ++ .field k :: Q) (hK : Read root Q₀ (.adt T n false hdr τs vs ηs ζ φ))
    (hvQ₀ : root.VisibleAlong Q₀) :
    ∃ r' : Value, r'.VisibleAlong Q₀ ∧ Read r' Q₀ (.adt T n false hdr τs vs ηs ζ φ) ∧
      (∀ (Θ : BC.LftCtx) (Α : BC.LftSet), Value.alphaAt Θ Α r' Q₀ = Value.alphaAt Θ Α root Q₀) ∧
      ∀ y ∈ r'.toBC.lifetimes, y ∈ (Γ.killSet γs.toFinset).live := by
  have hcons : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
  have hwf : Env.WellFormedAndLive D Δ (hideBase Γ γs) Ω := hcons ▸ hinv.core.wellFormedAndLive
  have hhw : Env.HiddenWf (hideBase Γ γs) Ω := hcons ▸ hinv.hiddenWf
  have hcc : Ω.ClosedCycles := hcons ▸ hinv.closedCycles
  obtain ⟨τ, hacc⟩ := hacc₀
  obtain ⟨i_r, Pi⟩ := π
  have hacc' : BC.EnvAccess (hideBase Γ γs) Ω.toBC p .mut τ ⟨i_r, Pi⟩ :=
    bcEnvAccess_congr_ctx (fun _ => hh.base_live.symm) hh.le_base.2.2 hacc
  obtain ⟨v, i_l, hpl, -, -, hu, hm⟩ := access_toBC_mut_supported hwf hhw hcc hacc'
  -- the LLBCα write of a literal at the place, and its BC image
  let nv : Value := .lit none ⟨true, .bool true⟩
  obtain ⟨Ω', hwl⟩ := writeExists_of_place hpl nv
  obtain ⟨R, hlR, hRd⟩ : ∃ R, Ω.toBC.lookup i_r = some R ∧ BC.Read R Pi τ := by
    cases hacc'.toRead with
    | base hl hrd => exact ⟨_, hl, hrd⟩
  obtain ⟨outR, hwR⟩ := bcRead_write_exists_w2 hRd nv.toBC
  have hwr : BC.EnvWrite Ω.toBC ⟨i_r, Pi⟩ nv.toBC (Ω.toBC.update i_r outR) := .base hlR hwR rfl
  have hto' : Ω'.toBC = Ω.toBC.update i_r outR :=
    envWrite_toBC hpl hacc' hwl hwr rfl hcc hm hu
  -- the BC image of `Ω'` is valid in `kill(Γ, γ⃗)`
  obtain ⟨E_r, hwE, hvalE⟩ := hval
  have hvalΩ' : BC.Env.AllValidLifetimes (Γ.killSet γs.toFinset)
      ((Ω.toBC.update i_r outR).substSymbols σ) :=
    bcEnvWrite_valid_of_envWrite_w2 (hwr.substSymbols σ) hwE hvalE (by
      simp [nv, Value.toBC, BC.Value.substSymbols])
  have hlive' : ∀ {x' : String} {r : Value}, Ω'.bindings[π_b.pos]? = some (.named x', r) →
      ∀ y ∈ r.toBC.lifetimes, y ∈ (Γ.killSet γs.toFinset).live := by
    intro x' r hb' y hy
    have hcur' : π_b.pos < Ω'.curFrame.bindings.length := by
      rw [hwl.curFrame_bindings_length]
      exact hcur
    have hmem : (BC.Binder.named x', r) ∈ Ω'.curFrame.bindings :=
      List.mem_of_getElem? (by rw [Env.curFrame_bindings_getElem? hcur']; exact hb')
    have hmemBC := Env.mem_toBC_of_mem_curFrame hmem
    rw [hto'] at hmemBC
    have hmemσ : (x', r.toBC.substSymbols σ) ∈ ((Ω.toBC.update i_r outR).substSymbols σ).bindings :=
      List.mem_map.mpr ⟨_, hmemBC, rfl⟩
    have hv := (allValidLifetimes_substSymbols _ _ _).mp (hvalΩ' _ hmemσ)
    exact BC.Value.lifetimes_allLive hv y hy
  obtain ⟨b, r₀, out, hb, hb', hW⟩ := hwl.binding_cases
  by_cases hpos : i_l = π_b.pos
  · simp only at hb hb' hW
    rw [hpos, hget] at hb
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
    rw [hpos] at hb'
    -- `π_b` is not below the place: so the place's path is not a prefix of `Q₀`
    have hnotpre : ¬ (BC.PathElems.toLLBCA Pi <+: Q₀) := by
      rintro ⟨S, hS⟩
      obtain ⟨π_U, v_U, hplU, hn⟩ : ∃ π_U v_U, Place (hideBase Γ γs) Ω p .mut v_U π_U ∧
          ¬ ∃ S : PathElems, π_b = π_U ++ S := by
        by_contra hc
        push Not at hc
        exact hnU hc
      have hl : Ω.lookup π_b.pos = some root := by simp [Env.lookup, hget]
      refine hn (Place.below_agree hwf.toWellFormed hcc hplU hpl (.base hl hrr)
        ⟨S ++ .field k :: Q, ?_⟩)
      obtain ⟨bp, bP⟩ := π_b
      simp only at hP hpos
      subst hpos hP
      show (⟨i_l, Q₀ ++ .field k :: Q⟩ : Path) = ⟨i_l, BC.PathElems.toLLBCA Pi ++ (S ++ .field k :: Q)⟩
      rw [← List.append_assoc, hS]
    -- and `Q₀` is not a prefix of it: an unfolded path does not enter the folded `K`
    have hnotpre₂ : ¬ (Q₀ <+: BC.PathElems.toLLBCA Pi) := by
      rintro ⟨S, hS⟩
      cases S with
      | nil => exact hnotpre ⟨[], by simpa using hS.symm⟩
      | cons e S =>
          have hl : Ω.lookup i_l = some root := by rw [hpos]; simp [Env.lookup, hget]
          have hu' := hu root hl
          simp only at hu'
          rw [← hS] at hu'
          exact Value.UnfoldedPath.not_through_folded_w2 hu' hK
    have hnoext : ∀ T', Q₀ ≠ BC.PathElems.toLLBCA Pi ++ T' := fun T' he =>
      hnotpre ⟨T', he.symm⟩
    refine ⟨out, (hW.visibleAlong_nonext hnoext).mpr hvQ₀,
      (Write.read_disjoint_value hW ⟨hnotpre, hnotpre₂⟩).mpr hK,
      fun Θ Α => Value.alphaAt_write hW hnotpre, hlive' hb'⟩
  · refine ⟨root, hvQ₀, hK, fun _ _ => rfl, hlive' (x' := x) ?_⟩
    cases hwl with
    | base hl _ hΩ' =>
        subst hΩ'
        simp only at hb
        rw [Env.bindings_update Ω i_l _ hb, List.getElem?_set_ne hpos]
        exact hget

end BorrowCheck.LLBCA

end
