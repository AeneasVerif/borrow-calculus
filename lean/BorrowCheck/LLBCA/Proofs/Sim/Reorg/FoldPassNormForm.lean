module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldFieldDesc
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldPassForms
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldPassRetype

@[expose] public section

/-! # The form of the normed borrow at a live view: route N1's descent (round 56)

`reports/bc3-inv-normform.md` §2.1, §2.3. At an outer NORM whose normed borrow has a live view,
the re-check of the field `f'` (the field with `MB(∅)` at the normed borrow's path `P`) is
inverted along the BC image `R'` of `P` (`BC.SubtypeTF.fieldDesc_fwv`) to the new node
`&∅ mut(τ_p | toBC w)`:

* a node judgement above it (Subtype-Bot, Subtype-MutableLoan-RightForget) is a forgettability
  that descends to the node (`BC.Forgettable.loanAtFP_kill_nf`,
  `BC.SubtypeTF.loanAtFP_bot_kill_nf`), whose kill-step at `∅` is the full form (K1);
* at the node, the inversion (`BC.SubtypeTF.mutBorrow_none_node_nf`) is again a forgettability
  (Subtype-Bot, -RightForget) or reaches through the target peels a mutable-borrow image
  `&β mut(P' | C')` with `toBC w ≤ C'` and `P' ≤ τ_p` at `∅`; a reflexive image (`C' = P'`)
  gives the full form.

What remains is the residue `Env.NormImageDeadClauseOuter`: the dead clause of a non-reflexive
image, and the paths crossing a reserved loan (`LoanSpineAlong` admits `RL(true)`,
`Value.SLPathFP` does not). Proof-only; no rule or invariant changed. -/

namespace BorrowCheck.BC

/-- **Forgettability descends along a path through loans to a mutable borrow and gives its
    kill-step** (`Forgettable.forgetAt_kill`, with constructor fields and if-then-else
    branches). -/
theorem Forgettable.loanAtFP_kill_nf {D : DeclCtx} {Δ : TyVarCtx} (hD : D.WellFormed) :
    ∀ {u R m}, Ty.LoanAtFP u R m → ∀ {β : Option LftVar} {p c : Ty},
      m = .mutBorrow β p c → ∀ {Γ : LftCtx} {Α : LftSet} {inside : Bool},
      u.WellFormed D Δ → Forgettable D Δ Γ Α inside u →
      Subtype D Δ (Γ.killOpt (LftVar.toFree? β)) ∅ c p := by
  intro u R m h
  induction h with
  | nil =>
      intro β p c hm Γ Α inside hw hf
      subst hm
      have hh := hf.forgetHead hD hw
      simp only [ForgetHead] at hh
      exact hh.1
  | box _ ih =>
      intro β p c hm Γ Α inside hw hf
      have hh := hf.forgetHead hD hw
      simp only [ForgetHead] at hh
      exact ih hm (Ty.WellFormed.box_iff.mp hw) hh
  | tuple hget _ ih =>
      intro β p c hm Γ Α inside hw hf
      have hh := hf.forgetHead hD hw
      simp only [ForgetHead] at hh
      have hmem := List.mem_of_getElem? hget
      exact ih hm (Ty.WellFormed.tuple_iff.mp hw _ hmem) (hh _ hmem)
  | cons hget _ ih =>
      intro β p c hm Γ Α inside hw hf
      have hh := hf.forgetHead hD hw
      simp only [ForgetHead] at hh
      have hmem := List.mem_of_getElem? hget
      exact ih hm ((Ty.WellFormed.cons_iff.mp hw).2.2 _ hmem) (hh _ hmem)
  | mutBorrow _ ih =>
      intro β p c hm Γ Α inside hw hf
      have hh := hf.forgetHead hD hw
      simp only [ForgetHead] at hh
      exact ih hm (Ty.WellFormed.mutBorrow_iff.mp hw).2.2.1 hh.2
  | mutLoan _ ih =>
      intro β p c hm Γ Α inside hw hf
      have hh := hf.forgetHead hD hw
      simp only [ForgetHead] at hh
      exact ih hm (Ty.WellFormed.mutLoan_iff.mp hw).1 hh.2.1
  | shrLoan _ ih =>
      intro β p c hm Γ Α inside hw hf
      have hh := hf.forgetHead hD hw
      simp only [ForgetHead] at hh
      exact ih hm (Ty.WellFormed.shrLoan_iff.mp hw).1 hh.2.1
  | ite0 _ ih =>
      intro β p c hm Γ Α inside hw hf
      have hh := hf.forgetHead hD hw
      simp only [ForgetHead] at hh
      exact ih hm (Ty.WellFormed.ifThenElse_iff.mp hw).2.1 hh.1
  | ite1 _ ih =>
      intro β p c hm Γ Α inside hw hf
      have hh := hf.forgetHead hD hw
      simp only [ForgetHead] at hh
      exact ih hm (Ty.WellFormed.ifThenElse_iff.mp hw).2.2 hh.2

/-- `SubtypeTF.bot_inv_shape`, if-then-else sources included. -/
theorem SubtypeTF.bot_inv_nf {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet}
    {v A : Ty} (h : SubtypeTF D Δ Γ Α v (.bot A))
    (hv : v.ForgetShape ∨ ∃ s τ₀ τ₁, v = .ifThenElse s τ₀ τ₁) :
    Forgettable D Δ Γ Α false v ∨
      ∃ β τ, (v = .mutLoan β τ ∨ v = .shrLoan β τ) ∧ SubtypeTF D Δ Γ Α τ (.bot A) := by
  rcases hv with hv | ⟨s, τ₀, τ₁, rfl⟩
  · exact SubtypeTF.bot_inv_shape h hv
  rcases SubtypeTF.bot_inv h rfl with hf | he | ⟨_, _, he, -⟩ | ⟨_, _, he, -⟩ | ⟨_, _, he⟩ |
      ⟨_, _, _, _, _, he⟩ | ⟨_, _, _, _, he⟩
  · exact .inl hf
  · cases he
  · cases he
  · cases he
  · cases he
  · cases he
  · cases he

/-- **A `⊥` target above a mutable borrow along a path through loans gives its kill-step**
    (Subtype-Bot is a forgettability, `Forgettable.loanAtFP_kill_nf`; the dead or subsumed loans
    peeled by `SubtypeTF.bot_inv` descend). -/
theorem SubtypeTF.loanAtFP_bot_kill_nf {D : DeclCtx} {Δ : TyVarCtx} (hD : D.WellFormed) :
    ∀ {u R m}, Ty.LoanAtFP u R m → ∀ {β : Option LftVar} {p c : Ty},
      m = .mutBorrow β p c → ∀ {Γ : LftCtx} {Α : LftSet} {A : Ty},
      u.WellFormed D Δ → SubtypeTF D Δ Γ Α u (.bot A) →
      Subtype D Δ (Γ.killOpt (LftVar.toFree? β)) ∅ c p := by
  intro u R m h
  induction h with
  | nil =>
      intro β p c hm Γ Α A hw hs
      subst hm
      rcases SubtypeTF.bot_inv_nf hs (.inl trivial) with hf | ⟨_, _, he | he, -⟩
      · exact Forgettable.loanAtFP_kill_nf hD .nil rfl hw hf
      · cases he
      · cases he
  | box h' _ =>
      intro β p c hm Γ Α A hw hs
      rcases SubtypeTF.bot_inv_nf hs (.inl trivial) with hf | ⟨_, _, he | he, -⟩
      · exact Forgettable.loanAtFP_kill_nf hD (.box h') hm hw hf
      · cases he
      · cases he
  | tuple hget h' _ =>
      intro β p c hm Γ Α A hw hs
      rcases SubtypeTF.bot_inv_nf hs (.inl trivial) with hf | ⟨_, _, he | he, -⟩
      · exact Forgettable.loanAtFP_kill_nf hD (.tuple hget h') hm hw hf
      · cases he
      · cases he
  | cons hget h' _ =>
      intro β p c hm Γ Α A hw hs
      rcases SubtypeTF.bot_inv_nf hs (.inl trivial) with hf | ⟨_, _, he | he, -⟩
      · exact Forgettable.loanAtFP_kill_nf hD (.cons hget h') hm hw hf
      · cases he
      · cases he
  | mutBorrow h' _ =>
      intro β p c hm Γ Α A hw hs
      rcases SubtypeTF.bot_inv_nf hs (.inl trivial) with hf | ⟨_, _, he | he, -⟩
      · exact Forgettable.loanAtFP_kill_nf hD (.mutBorrow h') hm hw hf
      · cases he
      · cases he
  | mutLoan h' ih =>
      intro β p c hm Γ Α A hw hs
      rcases SubtypeTF.bot_inv_nf hs (.inl trivial) with hf | ⟨_, _, he | he, hτ⟩
      · exact Forgettable.loanAtFP_kill_nf hD (.mutLoan h') hm hw hf
      · cases he
        exact ih hm (Ty.WellFormed.mutLoan_iff.mp hw).1 hτ
      · cases he
  | shrLoan h' ih =>
      intro β p c hm Γ Α A hw hs
      rcases SubtypeTF.bot_inv_nf hs (.inl trivial) with hf | ⟨_, _, he | he, hτ⟩
      · exact Forgettable.loanAtFP_kill_nf hD (.shrLoan h') hm hw hf
      · cases he
      · cases he
        exact ih hm (Ty.WellFormed.shrLoan_iff.mp hw).1 hτ
  | ite0 h' _ =>
      intro β p c hm Γ Α A hw hs
      rcases SubtypeTF.bot_inv_nf hs (.inr ⟨_, _, _, rfl⟩) with hf | ⟨_, _, he | he, -⟩
      · exact Forgettable.loanAtFP_kill_nf hD (.ite0 h') hm hw hf
      · cases he
      · cases he
  | ite1 h' _ =>
      intro β p c hm Γ Α A hw hs
      rcases SubtypeTF.bot_inv_nf hs (.inr ⟨_, _, _, rfl⟩) with hf | ⟨_, _, he | he, -⟩
      · exact Forgettable.loanAtFP_kill_nf hD (.ite1 h') hm hw hf
      · cases he
      · cases he

/-- Proof-only (round 56): `m` is reached from the target `t` through the target peels of the
    trans-free subtyping (Subtype-MutableLoan-Right, -SharedLoan-Right, -ReservedLoan-Right,
    -ReservedBorrow-Right). -/
inductive Ty.PeelImageNF : Ty → Ty → Prop
  | nil {t : Ty} : Ty.PeelImageNF t t
  | mutLoan {α : Option LftVar} {τ m : Ty} :
      Ty.PeelImageNF τ m → Ty.PeelImageNF (.mutLoan α τ) m
  | shrLoan {α : Option LftVar} {τ m : Ty} :
      Ty.PeelImageNF τ m → Ty.PeelImageNF (.shrLoan α τ) m
  | resLoan {α β : Option LftVar} {τ_p τ_c τ_f m : Ty} :
      Ty.PeelImageNF (.mutLoan β τ_f) m → Ty.PeelImageNF (.resLoan α τ_p τ_c β τ_f) m
  | resBorrow {α β : Option LftVar} {τ_p τ_f : Ty} :
      Ty.PeelImageNF (.resBorrow α τ_p β τ_f) (.mutBorrow β τ_f τ_p)

/-- **Inversion of a trans-free subtyping at a mutable borrow with view `∅`**: Subtype-Bot or
    -RightForget (a forgettability of the borrow), or, through the target peels, a mutable-borrow
    image (Subtype-Refl or Subtype-MutableBorrow). By induction on the target's size. -/
theorem SubtypeTF.mutBorrow_none_node_nf {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p c : Ty} : ∀ (n : Nat) {Α : LftSet} {t : Ty}, t.size < n →
      SubtypeTF D Δ Γ Α (.mutBorrow (none : Option Lifetime) p c) t →
      (∃ (Α' : LftSet) (inside : Bool),
        Forgettable D Δ Γ Α' inside (.mutBorrow (none : Option Lifetime) p c)) ∨
      ∃ (Α' : LftSet) (β : Option Lifetime) (P' C' : Ty),
        Ty.PeelImageNF t (.mutBorrow β P' C') ∧
        SubtypeTF D Δ Γ Α' (.mutBorrow (none : Option Lifetime) p c) (.mutBorrow β P' C') := by
  intro n
  induction n with
  | zero =>
      intro Α t hn
      exact absurd hn (Nat.not_lt_zero _)
  | succ n ih =>
  intro Α t hn h
  cases h with
  | refl he =>
      subst he
      exact .inr ⟨Α, none, p, c, .nil, .refl rfl⟩
  | mutBorrow h0 h1 hge hp hc hwp =>
      subst h1
      exact .inr ⟨Α, _, _, _, .nil, .mutBorrow h0 rfl hge hp hc hwp⟩
  | bot h0 _ hf _ _ =>
      subst h0
      exact .inl ⟨Α, false, hf⟩
  | mutBorrowDeadRight _ _ hf _ _ => exact .inl ⟨Α, false, hf⟩
  | shrBorrowDeadRight _ _ hf _ => exact .inl ⟨Α, false, hf⟩
  | mutLoanRightForget h0 _ _ hf =>
      subst h0
      exact .inl ⟨Α, true, hf⟩
  | mutLoanRight h0 h1 hτ =>
      subst h0 h1
      have hlt : _ := hn
      simp only [Ty.size] at hlt
      rcases ih (by omega) hτ with hf | ⟨Α', β, P', C', him, hm⟩
      · exact .inl hf
      · exact .inr ⟨Α', β, P', C', .mutLoan him, hm⟩
  | shrLoanRight h0 h1 hτ =>
      subst h0 h1
      have hlt : _ := hn
      simp only [Ty.size] at hlt
      rcases ih (by omega) hτ with hf | ⟨Α', β, P', C', him, hm⟩
      · exact .inl hf
      · exact .inr ⟨Α', β, P', C', .shrLoan him, hm⟩
  | resLoanRight h1 _ _ _ hτ _ _ =>
      subst h1
      have hlt : _ := hn
      simp only [Ty.size] at hlt
      rcases ih (by simp only [Ty.size]; omega) hτ with hf | ⟨Α', β, P', C', him, hm⟩
      · exact .inl hf
      · exact .inr ⟨Α', β, P', C', .resLoan him, hm⟩
  | resBorrowRight h1 hτ _ =>
      subst h1
      exact .inr ⟨Α, _, _, _, .resBorrow, hτ⟩
  | _ => simp only [reduceCtorEq] at *

end BorrowCheck.BC

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

variable {D : BC.DeclCtx} {Δ : TyVarCtx}

/-- Proof-only **residue of route N1** (`reports/bc3-inv-normform.md` §2.3, round 56): at an
    outer NORM whose normed borrow has a live view,
    * `rlPath`: the normed borrow's path crosses a reserved loan (no `Value.SLPathFP` image; the
      descent does not apply);
    * `deadClause`: the re-check of the field reaches the new node `&∅ mut(τ_p | toBC w)` by
      congruence, through the target peels, with a non-reflexive mutable-borrow image
      `&β mut(P' | C')`: its dead clause `C' ≤ P'` at `∅`. TRUE-expected (BC's `endable` at the
      End that lowered the region to `∅`, caller era); not carried in outer frames. -/
structure Env.NormImageDeadClauseOuter (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx)
    (A : Lifetime → Prop) (i : Nat) (Ω Ω' : Env) : Prop where
  rlPath : ∀ (x : String) (root out : Value) (Q : PathElems) (T : String) (n : Nat)
    (αs : List (Option Lifetime)) (θ₀ : BC.Ty) (τs : List BC.Ty) (vs : List Value)
    (ηs : List Lifetime) (ζ : Option Lifetime) (φ : Bool) (k : Nat) (hk : k < vs.length)
    (P : PathElems) (ℓ : LoanId) (α₀ a : Lifetime) (τ_p_0 τ_p : BC.Ty) (w f' : Value)
    (act : Bool), A α₀ →
    Env.NormStepAt D Δ Γ i Ω Ω' x root out Q T n αs θ₀ τs vs ηs ζ φ k hk P ℓ α₀ (some a) τ_p_0
      τ_p w f' act →
    Ω.curFrame.bindings.length ≤ i → ¬ BC.LftDead (Env.hctx Γ Ω) (some a) →
    ¬ Ω'.InsideFoldedHidingChain ⟨i, Q ++ .field k :: P⟩ α₀ → α₀ ∈ Ω.hidden →
    (¬ ∃ R', vs[k].SLPathFP P R') → HasType D Δ (Env.hctx Γ.thaw Ω) ∅ w τ_p
  deadClause : ∀ (x : String) (root out : Value) (Q : PathElems) (T : String) (n : Nat)
    (αs : List (Option Lifetime)) (θ₀ : BC.Ty) (τs : List BC.Ty) (vs : List Value)
    (ηs : List Lifetime) (ζ : Option Lifetime) (φ : Bool) (k : Nat) (hk : k < vs.length)
    (P : PathElems) (ℓ : LoanId) (α₀ a : Lifetime) (τ_p_0 τ_p : BC.Ty) (w f' : Value)
    (act : Bool), A α₀ →
    Env.NormStepAt D Δ Γ i Ω Ω' x root out Q T n αs θ₀ τs vs ηs ζ φ k hk P ℓ α₀ (some a) τ_p_0
      τ_p w f' act →
    Ω.curFrame.bindings.length ≤ i → ¬ BC.LftDead (Env.hctx Γ Ω) (some a) →
    ¬ Ω'.InsideFoldedHidingChain ⟨i, Q ++ .field k :: P⟩ α₀ → α₀ ∈ Ω.hidden →
    ∀ (R' : BC.PathElems) (T_d : BC.TypeDecl)
      (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length) (t : BC.Ty)
      (Α' Α'' : BC.LftSet) (β : Option Lifetime) (P' C' : BC.Ty),
    vs[k].SLPathFP P R' → D.HasTypeDecl T T_d →
    BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Α' (.mutBorrow (none : Option Lifetime) τ_p w.toBC) t →
    (∀ w' σ', BC.Ty.LoanReplaceFP f'.toBC R'
        (.mutBorrow (none : Option Lifetime) τ_p w.toBC) w' σ' →
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Α' w' t →
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) σ'
        (T_d.fieldTypesExists n αs τs (ηs.map some))[k]) →
    BC.Ty.PeelImageNF t (.mutBorrow β P' C') →
    BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Α'' (.mutBorrow (none : Option Lifetime) τ_p w.toBC)
      (.mutBorrow β P' C') →
    C' ≠ P' → BC.Subtype D Δ.toBC (Env.hctx Γ Ω) ∅ C' P'

/-- **Route N1's live-view rows** (`reports/bc3-inv-normform.md` §2.1, §2.3): the one-sided
    outcomes of the re-check's descent (K1) and the reflexive images give the full form; the rest
    is the residue `Env.NormImageDeadClauseOuter`. The re-check is in `hctx(Γ, Ω)` (`ζ = none`:
    no `⊥` on the folded spine, `anchors_hidden`). -/
theorem Env.NormNewFormLive.of_residue {Γ : LftCtx} {A : Lifetime → Prop} {i : Nat}
    {Ω Ω' : Env} (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hres : Env.NormImageDeadClauseOuter D Δ Γ A i Ω Ω') :
    Env.NormNewFormLive D Δ Γ A i Ω Ω' := by
  intro x root out Q T n αs θ₀ τs vs ηs ζ φ k hk P ℓ α₀ a τ_p_0 τ_p w f' act hA hs hcur hda
    hex hhid
  by_cases hsl : ∃ R', vs[k].SLPathFP P R'
  swap
  · exact hres.rlPath x root out Q T n αs θ₀ τs vs ηs ζ φ k hk P ℓ α₀ a τ_p_0 τ_p w f' act hA
      hs hcur hda hex hhid hsl
  obtain ⟨R', hsl⟩ := hsl
  have hcons : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := hcons ▸ hinv.core.wellFormedAndLive
  have hhw : Env.HiddenWf Γ Ω := hcons ▸ hinv.hiddenWf
  have hD : D.WellFormed := hwf.declsWf
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings :=
    List.mem_of_getElem? hs.1
  obtain ⟨rfl, -⟩ : ζ = none ∧ _ := hs.2.2.1.anchorsHidden
    (Value.FoldedSpineAlong.bot_not_mem_tuD hs.2.1) (hhw.2.2.2 _ _ hmem)
  have hs₀ := hs
  obtain ⟨hget, -, hrK, -, hwfK, hP, hact, hrc, hwP, -, hcwf, hre, -⟩ := hs
  suffices hsub : BC.Subtype D Δ.toBC (Env.hctx Γ Ω) ∅ w.toBC τ_p by
    refine HasType.mono (Env.hctx_le_thaw Γ Ω) ?_
    unfold HasType
    exact hsub
  -- the re-checked field `f'` is well formed (as in `Env.NormStepAtDepthF.reorg`)
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hrf : EnvRead Ω ⟨i, Q ++ [.field k]⟩ vs[k] :=
    EnvRead.append (EnvRead.base (π := ⟨i, Q⟩) hl hrK)
      (Read.cons_iff.mpr ⟨vs[k], by simp [Value.childAt, hk], .base rfl rfl⟩)
  have hHLf : vs[k].HiddenLive (Env.hctx Γ Ω) := fun η hη =>
    (Env.hctx_live_mem_iff Γ Ω η).mpr (.inr (hrf.hidden_subset η hη))
  obtain ⟨hwff, -⟩ := hwfK.foldedField hk
  have hsubf : Subtype D Δ (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) Ω.loanSet
      vs[k] f' :=
    Subtype.write_spine hD P hP (fun h _ => by
        rw [Value.toBC, Value.toBC]
        exact BC.SubtypeTF.mutBorrow_none_le_dead (hact h) hcwf.2.2.2.2)
      hwff hrc hwP hrf.loanSet_subset fun _ _ =>
        .mutBorrow rfl rfl (BC.LftLe.deadLe (.emptyDead rfl)) (.reflOld rfl) (.refl rfl)
  have hnwf : (Value.mutBorrow ℓ α₀ none τ_p_0 τ_p w).WellFormed D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) vs[k] P) := by
    obtain ⟨-, h2⟩ := hcwf
    exact ⟨BC.LftLe.deadLe (.emptyDead rfl), h2⟩
  have hwff' : f'.WellFormed D Δ (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) :=
    hwP.wellFormed_strict hwff (hwff.subtype (hHL := hHLf) hD hsubf) hnwf
  have hfwf : f'.toBC.WellFormed D Δ.toBC := (hwff'.weak hD).toBCWF
  -- the descent of the re-check along the normed borrow's BC path
  have hsl' : f'.SLPathFP P R' := hsl.write_keep hwP
  have hrN : Read f' P (.mutBorrow ℓ α₀ none τ_p_0 τ_p w) := hwP.readback
  have hnode : (Value.mutBorrow ℓ α₀ none τ_p_0 τ_p w).toBC =
      BC.Ty.mutBorrow (none : Option Lifetime) τ_p w.toBC := by
    rw [Value.toBC]
  have hst := hsl'.read_toBC hrN
  rw [hnode] at hst
  have hwN : (BC.Ty.mutBorrow (none : Option Lifetime) τ_p w.toBC).WellFormed D Δ.toBC :=
    hst.wellFormed hfwf
  obtain ⟨T_d, hT, -, -, -, -, -, -, hlen, -, -, -, -⟩ := hwfK
  simp only [Bool.false_eq_true, if_false, Option.map_some, Option.getD_some] at hlen
  have hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length := hlen ▸ hk
  have hreTF := (hre T_d hT hk').toTransFree hD hfwf
  have hkn : ∀ {Γ' : LftCtx}, BC.Subtype D Δ.toBC
      (Γ'.killOpt (BC.LftVar.toFree? ((none : Option Lifetime) : Option BC.LftVar))) ∅ w.toBC τ_p →
      BC.Subtype D Δ.toBC Γ' ∅ w.toBC τ_p := fun h => by
    simpa [BC.LftVar.toFree?, BC.LftVar.ofOpt, BC.LftCtx.killOpt] using h
  rcases BC.SubtypeTF.fieldDesc_fwv _ _ (Nat.lt_succ_self _) (Nat.lt_succ_self _) hst hfwf
      hreTF with ⟨t, Α', hts, hreb⟩ | ⟨P₁, P₂, u₁, t, Α', hPe, hst₁, hj, -⟩
  · rcases BC.SubtypeTF.mutBorrow_none_node_nf _ (Nat.lt_succ_self _) hts with
      ⟨Α₁, ins, hf⟩ | ⟨Α₁, β, P', C', him, hm⟩
    · exact hkn (BC.Forgettable.loanAtFP_kill_nf hD .nil rfl hwN hf)
    obtain ⟨hc, hp⟩ | ⟨-, hfd, -⟩ := SubtypeTF.mutBorrow_none_inv' hm
    swap
    · exact hkn (BC.Forgettable.loanAtFP_kill_nf hD .nil rfl hwN hfd)
    by_cases hCP : C' = P'
    · subst hCP
      exact BC.Subtype.trans hc hp
    have hdc := hres.deadClause x root out Q T n αs θ₀ τs vs ηs none φ k hk P ℓ α₀ a τ_p_0 τ_p w
      f' act hA hs₀ hcur hda hex hhid R' T_d hk' t Α' Α₁ β P' C' hsl hT hts hreb him hm hCP
    exact BC.Subtype.trans (BC.Subtype.trans hc hdc) hp
  · obtain ⟨R₁, R₂, rfl, hs₁, hrest⟩ := Value.SLPathFP.split_fwv hsl' hPe
    obtain ⟨N, hrN₁, hR₂⟩ := hrN.split
    cases BC.Ty.LoanAtFP.det_fwv hst₁ (hs₁.read_toBC hrN₁)
    have hst₂ := (hrest hrN₁).read_toBC hR₂
    rw [hnode] at hst₂
    have hwN₁ : N.toBC.WellFormed D Δ.toBC := hst₁.wellFormed hfwf
    rcases hj with ⟨A₀, rfl, hb⟩ | ⟨ρ, τ', rfl, -, -, hfg⟩ | ⟨-, hfg, -⟩
    · exact hkn (BC.SubtypeTF.loanAtFP_bot_kill_nf hD hst₂ rfl hwN₁ hb)
    · exact hkn (BC.Forgettable.loanAtFP_kill_nf hD hst₂ rfl hwN₁ hfg)
    · exact hkn (BC.Forgettable.loanAtFP_kill_nf hD hst₂ rfl hwN₁ hfg)

/-- `Env.FoldPassCrossOpen` with its `norm` field owing the residue
    `Env.NormImageDeadClauseOuter` instead of `Env.NormNewFormLive` (round 56): the live-view
    rows are `Env.NormNewFormLive.of_residue`. -/
structure Env.FoldPassCrossOpenR (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ₀ : BC.LftCtx)
    (A : Lifetime → Prop) (Z : Finset Lifetime) (R : Env → Prop) : Prop where
  wrap : ∀ Ω Ω', R Ω → Env.SimInvariant D Δ Γ₀ [] Ω → Env.FoldPassOwnStep A Ω Ω' →
    Env.OuterWrapStepAtDepthF D Δ Γ₀ (fun _ => False) Ω Ω' →
    (Env.OuterWrapStepAtDepthF D Δ Γ₀ (· ∈ Γ₀.frozen) Ω Ω' ∨ Env.FoldPassKillZ D Δ Γ₀ Z Ω Ω') ∧
      Env.OuterWrapCrossH D Δ Ω Ω'
  structWrap : ∀ Ω Ω', R Ω → Env.SimInvariant D Δ Γ₀ [] Ω → Env.FoldPassOwnStep A Ω Ω' →
    Env.WrapStepAtDepthF D Δ Γ₀ Ω Ω' →
    ¬ Env.OuterWrapStepAtDepthF D Δ Γ₀ (fun _ => False) Ω Ω' →
    Env.FoldPassCarryZO D Δ Γ₀ Z Ω Ω' ∧ Env.OuterWrapCrossH D Δ Ω Ω'
  norm : ∀ (i : Nat) (Ω Ω' : Env), R Ω → Env.SimInvariant D Δ Γ₀ [] Ω →
    Env.FoldPassOwnStep A Ω Ω' → Env.NormStepAtDepthFA D Δ Γ₀ A i Ω Ω' →
    Env.FoldPassCarryZO D Δ Γ₀ Z Ω Ω' ∧ Env.NormCrossH D Δ Ω Ω' ∧
      Env.NormImageDeadClauseOuter D Δ Γ₀ A i Ω Ω'
  /-- As `Env.FoldPassCrossOpen.deadRight` (round m5b; UNKNOWN, the G-17 core). -/
  deadRight : ∀ (i : Nat) (Ω Ω' : Env), R Ω → Env.SimInvariant D Δ Γ₀ [] Ω →
    Env.FoldPassOwnStep A Ω Ω' → Ω.curFrame.bindings.length ≤ i →
    Env.FoldDeadRightAt D Δ Γ₀ i Ω Ω' → Env.FoldPassCarryZ D Δ Γ₀ Z Ω Ω'

theorem Env.FoldPassCrossOpenR.toOpen {Γ₀ : BC.LftCtx} {A : Lifetime → Prop}
    {Z : Finset Lifetime} {R : Env → Prop} (h : Env.FoldPassCrossOpenR D Δ Γ₀ A Z R) :
    Env.FoldPassCrossOpen D Δ Γ₀ A Z R where
  wrap := h.wrap
  structWrap := h.structWrap
  deadRight := h.deadRight
  norm i Ω Ω' hR hinv hown hstep :=
    have hn := h.norm i Ω Ω' hR hinv hown hstep
    ⟨hn.1, hn.2.1, Env.NormNewFormLive.of_residue hinv hn.2.2⟩

end BorrowCheck.LLBCA

end
