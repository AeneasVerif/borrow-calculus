module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldPass
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.RevealCarrySpine
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldPassRaise
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldHeaderGood
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.OuterNFSynWrite354
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.OuterMbSynWrite367B
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldPassFF500

/-!
# The fold pass's zero-crossing `⊥`-wraps (round m175A)

The pass's outer `⊥`-wraps cross no mutable borrow of the wrapped field (round m172A, O1′ of
`reports/bc3-wC-m171.md`). At such a step, below a folded value and along any structural path, the
caller-frame carry is proved outright, from kernels already in the build:

* `Env.FoldPassCarryX.wrapZero_m175A`: the kill steps (`Call.Env.KillStepsCarry.outerWrapAt` and its
  outer-view twin, path-generic, their crossing callback void), the covers of the tracked nodes
  (`Call.Env.RevealCarry.outerWrapAt_lsp`, no node strictly above the wrapped one has a hard
  initial lifetime, `Value.StructAlong.hardInit_strict`) and the outer forms
  (`Call.Env.OuterFormsCarry.outerWrapAt_oft`, its crossing fact void).
* `fold_pass_wrap`, `fold_pass_wrap_select_m171C` (moved here from `FoldPass.lean`, which cannot
  import the covers kernel): the pass's WRAP, its outer carry by the lemma above; the fields
  `wrap` / `structWrap` of `Env.FoldPassCrossOpen` are deleted (no reader).

Proof-only; no rule, invariant conjunct or definition of the simulation is changed.
-/

@[expose] public section

/-! ### The kept carry twins (m165C; moved here from `Call/Frame/TrackedNotExposedCross.lean` in
    round m182B, names unchanged: the gated crossing WRAP reads them, and that file is downstream
    of the fold pass) -/

namespace BorrowCheck.LLBCA.Call

variable {D : BC.DeclCtx} {Δ : TyVarCtx}

/-- The kept twin of `Env.KillStepsCarry.outerWrapAt_unc`: the crossed borrows whose initial
    lifetime is tracked keep their typings. -/
theorem Env.KillStepsCarry.outerWrapAt_kept_m165C {L Φ : Nat → Finset Lifetime} {Ξ : BC.LftCtx}
    {Ω Ω' : Env} {p : Nat} {Q P : PathElems} {c f' : Value} {k : Nat} {T : String} {n : Nat}
    {h : Option AdtHeader} {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime}
    {ζ : Option Lifetime} {φ : Bool} {τ_b : BC.Ty}
    (hk : k < vs.length) (hr : EnvRead Ω ⟨p, Q⟩ (.adt T n false h τs vs ηs ζ φ))
    (hw : EnvWrite Ω ⟨p, Q⟩ (.adt T n false h τs (vs.set k f') ηs ζ φ) Ω')
    (hrc : Read vs[k] P c) (hwP : Write vs[k] P (.bot (some c) τ_b) f')
    (hK : Env.hctx Ξ Ω = Env.hctx Ξ Ω')
    (hkept : ∀ d, Env.outOffset (d + 1) Ω ≤ p → ∀ (P₁ P₂ : PathElems) (ℓ : LoanId)
      (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty) (w w' : Value),
      P = P₁ ++ .deref :: P₂ → Read vs[k] P₁ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
      Write w P₂ (.bot (some c) τ_b) w' → α₀ ∈ L d → α₀ ∉ Φ d →
      ∀ G : BC.LftCtx, HasType D Δ G ∅ w τ_p → HasType D Δ G ∅ w' τ_p) :
    Env.KillStepsCarry D Δ L Φ Ξ Ω Ξ Ω' :=
  Env.KillStepsCarry.one_write (hvw := .inr (by rw [Value.toBC_fold_content h vs])) hr hw
    (fun _ => by rw [Value.toBC_fold_content h vs]; exact BC.Subtype.refl' _) hK
    fun k' F hF hk' π' hp hq => by
      obtain ⟨hr', hw'⟩ := EnvWrite.iterate_outFrames_at hr hw k' hp hq
      obtain ⟨p', Q'⟩ := π'
      change Q' = Q at hq
      subst hq
      change p' + Env.outOffset k' Ω = p at hp
      by_cases hlt : p' < (Env.outFrames^[k'] Ω).curFrame.bindings.length
      · exact Env.CallerKillStepsBelow.of_lt_curFrame
          (by rw [EnvWrite.curFrame_length_eq hw']; exact hlt)
      · have hoff : Env.outOffset (k' + 1) Ω ≤ p := by
          rw [Env.outOffset_succ_iterate]
          omega
        exact Env.CallerKillStepsBelow.of_wrapAt hk hk'.toRun hr' hw' hrc hwP
          fun P₁ P₂ ℓ α₀ α τ_p_0 τ_p w w' hP h₁ h₂ hF₀ =>
            hkept k' hoff P₁ P₂ ℓ α₀ α τ_p_0 τ_p w w' hP h₁ h₂ (Finset.mem_sdiff.mp (hF hF₀)).1
              (Finset.mem_sdiff.mp (hF hF₀)).2

/-- The kept twin of `Env.KillStepsCarryV.outerWrapAt_unc`. -/
theorem Env.KillStepsCarryV.outerWrapAt_kept_m165C {L Φ : Nat → Finset Lifetime} {Ξ : BC.LftCtx}
    {Ω Ω' : Env} {p : Nat} {Q P : PathElems} {c f' : Value} {k : Nat} {T : String} {n : Nat}
    {h : Option AdtHeader} {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime}
    {ζ : Option Lifetime} {φ : Bool} {τ_b : BC.Ty}
    (hk : k < vs.length) (hr : EnvRead Ω ⟨p, Q⟩ (.adt T n false h τs vs ηs ζ φ))
    (hw : EnvWrite Ω ⟨p, Q⟩ (.adt T n false h τs (vs.set k f') ηs ζ φ) Ω')
    (hrc : Read vs[k] P c) (hwP : Write vs[k] P (.bot (some c) τ_b) f')
    (hW : Env.hctx Ξ.thaw Ω' = Env.hctx Ξ.thaw Ω)
    (hkept : ∀ d, Env.outOffset (d + 1) Ω ≤ p → ∀ (P₁ P₂ : PathElems) (ℓ : LoanId)
      (α₀ a : Lifetime) (τ_p_0 τ_p : BC.Ty) (w w' : Value),
      P = P₁ ++ .deref :: P₂ → Read vs[k] P₁ (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) →
      Write w P₂ (.bot (some c) τ_b) w' →
      ((α₀ ∈ L d ∧ α₀ ∉ Φ d) ∨ (a ∈ L d ∧ a ∉ Φ d)) →
      ∀ G : BC.LftCtx, HasType D Δ G ∅ w τ_p → HasType D Δ G ∅ w' τ_p) :
    Env.KillStepsCarryV D Δ L Φ Ξ Ω Ξ Ω' :=
  Env.KillStepsCarryV.of_tracked_m290B fun k' Pr hPr hk' => by
  rw [hW]
  refine Env.CallerKillStepsV.iterate_write k' hr hw
    (fun _ => by rw [Value.toBC_fold_content h vs]; exact BC.Subtype.refl' _)
    (.inr (by rw [Value.toBC_fold_content h vs])) (fun π' hp hq _ => ?_) hk'
  obtain ⟨hr', hw'⟩ := EnvWrite.iterate_outFrames_at hr hw k' hp hq
  obtain ⟨p', Q'⟩ := π'
  change Q' = Q at hq
  subst hq
  change p' + Env.outOffset k' Ω = p at hp
  by_cases hlt : p' < (Env.outFrames^[k'] Ω).curFrame.bindings.length
  · exact Env.CallerKillStepsVBelow.of_lt_curFrame
      (by rw [EnvWrite.curFrame_length_eq hw']; exact hlt)
  · have hoff : Env.outOffset (k' + 1) Ω ≤ p := by
      rw [Env.outOffset_succ_iterate]
      omega
    exact Env.CallerKillStepsVBelow.of_wrapAt hk hk' hr' hw' hrc hwP
      fun P₁ P₂ ℓ α₀ a τ_p_0 τ_p w w' hP h₁ h₂ hpr =>
        hkept k' hoff P₁ P₂ ℓ α₀ a τ_p_0 τ_p w w' hP h₁ h₂ (hPr α₀ a hpr)

/-! ### The owed-class twins (round m192B, port of m187I's kernel-checked
    `Tests/M187IOwedCarryScratch.lean`, `reports/bc3-wI-m187.md` cp. 2) -/

variable {T : String} {n : Nat} {h : Option AdtHeader} {τs : List BC.Ty} {vs : List Value}
  {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool} {k : Nat} {τ_b : BC.Ty}

/-- **K-form twin of `Env.CallerKillStepsBelow.of_wrapAt`**: the crossing callback is asked only at
    the two contexts of the clauses, and its full-form half only where the SOURCE owes the full
    form (`α = none`, or some position below the fold is inside a folded value not hiding `α₀`). -/
theorem Env.CallerKillStepsBelow.of_wrapAt_owed_m187I {Γ : BC.LftCtx} {F : Finset Lifetime}
    {X : List Lifetime} {E E' : Env} {p : Nat} {Q P : PathElems} {c f' : Value}
    (hk : k < vs.length) (hpre : Env.KillStepsOutside D Δ Γ F X E)
    (hr : EnvRead E ⟨p, Q⟩ (.adt T n false h τs vs ηs ζ φ))
    (hw : EnvWrite E ⟨p, Q⟩ (.adt T n false h τs (vs.set k f') ηs ζ φ) E')
    (hrc : Read vs[k] P c) (hwP : Write vs[k] P (.bot (some c) τ_b) f')
    (hcross : ∀ (P₁ P₂ : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
      (τ_p_0 τ_p : BC.Ty) (w w' : Value), P = P₁ ++ .deref :: P₂ →
      Read vs[k] P₁ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) → Write w P₂ (.bot (some c) τ_b) w' →
      α₀ ∈ F → α₀ ∉ Γ.frozen →
      ((α = none ∨ ∃ S : PathElems, E.InsideFoldedNotHiding ((⟨p, Q⟩ : Path) ++ S) α₀) →
        HasType D Δ (Γ.extend X []) ∅ w τ_p → HasType D Δ (Γ.extend X []) ∅ w' τ_p) ∧
      (α ≠ none → HasType D Δ ((Γ.extend X []).killOpt (some α₀)) ∅ w τ_p →
        HasType D Δ ((Γ.extend X []).killOpt (some α₀)) ∅ w' τ_p)) :
    Env.CallerKillStepsBelow D Δ Γ F X E' ⟨p, Q⟩ := by
  intro S ℓ α₀ α τ_p_0 τ_p w hx hnv hout hF hfr hfold
  obtain ⟨S', w₀, hx₀, hnv₀, hout₀, hIFH, hIFNH, hcase⟩ :=
    EnvWrite.wrapAt_back hk hr hw hrc hwP hx hnv
  obtain ⟨hlive, hkill⟩ := hpre _ ℓ α₀ α τ_p_0 τ_p w₀ hx₀ hnv₀ (hout₀ hout) hF hfr
    (hfold.imp_right fun hn hi => hn (hIFH α₀ hi))
  rcases hcase with rfl | ⟨P₁, P₂, hP, hr₁, hw₁⟩
  · exact ⟨fun hc => hlive (hc.imp_right (hIFNH α₀)), hkill⟩
  · obtain ⟨hfull, hk0⟩ := hcross P₁ P₂ ℓ α₀ α τ_p_0 τ_p w₀ w hP hr₁ hw₁ hF hfr
    exact ⟨fun hc => hfull (hc.imp_right fun hi => ⟨S', hIFNH α₀ hi⟩)
        (hlive (hc.imp_right (hIFNH α₀))),
      fun ha => hk0 ha (hkill ha)⟩

/-- **K-form twin of `Env.CallerKillStepsVBelow.of_wrapAt`**: the crossing callback is asked only
    at the killed context of the view. -/
theorem Env.CallerKillStepsVBelow.of_wrapAt_owed_m187I {Pr : Lifetime → Lifetime → Prop}
    {Θ : BC.LftCtx} {E E' : Env} {p : Nat} {Q P : PathElems} {c f' : Value}
    (hk : k < vs.length) (hpre : Env.CallerKillStepsV D Δ Pr Θ E)
    (hr : EnvRead E ⟨p, Q⟩ (.adt T n false h τs vs ηs ζ φ))
    (hw : EnvWrite E ⟨p, Q⟩ (.adt T n false h τs (vs.set k f') ηs ζ φ) E')
    (hrc : Read vs[k] P c) (hwP : Write vs[k] P (.bot (some c) τ_b) f')
    (hcross : ∀ (P₁ P₂ : PathElems) (ℓ : LoanId) (α₀ a : Lifetime)
      (τ_p_0 τ_p : BC.Ty) (w w' : Value), P = P₁ ++ .deref :: P₂ →
      Read vs[k] P₁ (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) → Write w P₂ (.bot (some c) τ_b) w' →
      Pr α₀ a → HasType D Δ (Θ.killOpt (some a)) ∅ w τ_p →
        HasType D Δ (Θ.killOpt (some a)) ∅ w' τ_p) :
    Env.CallerKillStepsVBelow D Δ Pr Θ E' ⟨p, Q⟩ := by
  intro S ℓ α₀ a τ_p_0 τ_p w hx hnv hout hP
  obtain ⟨S', w₀, hx₀, hnv₀, hout₀, -, -, hcase⟩ := EnvWrite.wrapAt_back hk hr hw hrc hwP hx hnv
  have h₀ := hpre _ ℓ α₀ a τ_p_0 τ_p w₀ hx₀ hnv₀ (hout₀ hout) hP
  rcases hcase with rfl | ⟨P₁, P₂, hP', hr₁, hw₁⟩
  · exact h₀
  · exact hcross P₁ P₂ ℓ α₀ a τ_p_0 τ_p w₀ w hP' hr₁ hw₁ hP h₀

/-- **The owed class of the carry at a crossed borrow** (family `(L, Φ)`, depth `d`, typing context
    `Ξ`, the frames `E` below depth `d`, the fold at `⟨p, Q⟩` of `E`): the pairs (killed context
    `b`, "is owed"). `b = none` is the full form. -/
def Env.OwCarry_m187I (L Φ : Nat → Finset Lifetime) (d : Nat) (E : Env) (p : Nat)
    (Q : PathElems) (α₀ : Lifetime) (α : Option Lifetime) (b : Option Lifetime) : Prop :=
  (α₀ ∈ L d ∧ α₀ ∉ Φ d ∧
      ((b = none ∧ (α = none ∨ ∃ S : PathElems, E.InsideFoldedNotHiding ((⟨p, Q⟩ : Path) ++ S) α₀)) ∨
        (b = some α₀ ∧ α ≠ none))) ∨
    (∃ a, α = some a ∧ b = some a ∧ ((α₀ ∈ L d ∧ α₀ ∉ Φ d) ∨ (a ∈ L d ∧ a ∉ Φ d)))

/-- **(K) at the owed class of the carry**, for a `⊥`-wrap at `P` in the field `f` of the fold at
    `⟨p, Q⟩` (binding `p` of `Ω`): at every depth `d` whose outer frames contain the binding, a
    crossed borrow keeps its typing at its promise in the owed killed contexts of `Ξ.thaw^Ω`. -/
def Env.CrossOwedKeptCarry_m187I (D : BC.DeclCtx) (Δ : TyVarCtx) (L Φ : Nat → Finset Lifetime)
    (Ξ : BC.LftCtx) (Ω : Env) (p : Nat) (Q : PathElems) (f : Value) (P : PathElems) (c : Value)
    (τ_b : BC.Ty) : Prop :=
  ∀ d, Env.outOffset (d + 1) Ω ≤ p → ∀ (P₁ P₂ : PathElems) (ℓ : LoanId) (α₀ : Lifetime)
    (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty) (w w' : Value), P = P₁ ++ .deref :: P₂ →
    Read f P₁ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) → Write w P₂ (.bot (some c) τ_b) w' →
    ∀ b : Option Lifetime,
      Env.OwCarry_m187I L Φ d (Env.outFrames^[d] Ω) (p - Env.outOffset d Ω) Q α₀ α b →
      HasType D Δ ((Env.hctx Ξ.thaw Ω).killOpt b) ∅ w τ_p →
        HasType D Δ ((Env.hctx Ξ.thaw Ω).killOpt b) ∅ w' τ_p

/-- m165C's kept form (every context) gives the owed form. -/
theorem Env.CrossOwedKeptCarry_m187I.of_kept {L Φ : Nat → Finset Lifetime} {Ξ : BC.LftCtx}
    {Ω : Env} {p : Nat} {Q : PathElems} {f : Value} {P : PathElems} {c : Value} {τ_b : BC.Ty}
    (hkept : ∀ (P₁ P₂ : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
      (τ_p_0 τ_p : BC.Ty) (w w' : Value), P = P₁ ++ .deref :: P₂ →
      Read f P₁ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) → Write w P₂ (.bot (some c) τ_b) w' →
      ∀ G : BC.LftCtx, HasType D Δ G ∅ w τ_p → HasType D Δ G ∅ w' τ_p) :
    Env.CrossOwedKeptCarry_m187I D Δ L Φ Ξ Ω p Q f P c τ_b :=
  fun _ _ P₁ P₂ ℓ α₀ α τ_p_0 τ_p w w' hP h₁ h₂ _ _ =>
    hkept P₁ P₂ ℓ α₀ α τ_p_0 τ_p w w' hP h₁ h₂ _

/-- No crossed borrow is tracked: the owed form is void (m179C's `hnf` case). -/
theorem Env.CrossOwedKeptCarry_m187I.of_untracked {L Φ : Nat → Finset Lifetime} {Ξ : BC.LftCtx}
    {Ω : Env} {p : Nat} {Q : PathElems} {f : Value} {P : PathElems} {c : Value} {τ_b : BC.Ty}
    (hnt : ∀ (P₁ P₂ : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
      (τ_p_0 τ_p : BC.Ty) (w : Value), P = P₁ ++ .deref :: P₂ →
      Read f P₁ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
        ∀ d, ¬ ((α₀ ∈ L d ∧ α₀ ∉ Φ d) ∨ ∃ a, α = some a ∧ a ∈ L d ∧ a ∉ Φ d)) :
    Env.CrossOwedKeptCarry_m187I D Δ L Φ Ξ Ω p Q f P c τ_b := by
  intro d _ P₁ P₂ ℓ α₀ α τ_p_0 τ_p w w' hP h₁ _ b hb
  rcases hb with ⟨hL, hΦ, -⟩ | ⟨a, ha, -, htr⟩
  · exact absurd (.inl ⟨hL, hΦ⟩) (hnt P₁ P₂ ℓ α₀ α τ_p_0 τ_p w hP h₁ d)
  · exact absurd (htr.imp id fun h => ⟨a, ha, h.1, h.2⟩) (hnt P₁ P₂ ℓ α₀ α τ_p_0 τ_p w hP h₁ d)

/-- **The caller kill-steps across an outer `⊥`-wrap, from (K) at the owed class** (K-form twin of
    `Env.KillStepsCarry.outerWrapAt_kept_m165C`). -/
theorem Env.KillStepsCarry.outerWrapAt_owed_m187I {L Φ : Nat → Finset Lifetime} {Ξ : BC.LftCtx}
    {Ω Ω' : Env} {p : Nat} {Q P : PathElems} {c f' : Value}
    (hk : k < vs.length) (hr : EnvRead Ω ⟨p, Q⟩ (.adt T n false h τs vs ηs ζ φ))
    (hw : EnvWrite Ω ⟨p, Q⟩ (.adt T n false h τs (vs.set k f') ηs ζ φ) Ω')
    (hrc : Read vs[k] P c) (hwP : Write vs[k] P (.bot (some c) τ_b) f')
    (hK : Env.hctx Ξ Ω = Env.hctx Ξ Ω')
    (hkept : Env.CrossOwedKeptCarry_m187I D Δ L Φ Ξ Ω p Q vs[k] P c τ_b) :
    Env.KillStepsCarry D Δ L Φ Ξ Ω Ξ Ω' :=
  Env.KillStepsCarry.one_write (hvw := .inr (by rw [Value.toBC_fold_content h vs])) hr hw
    (fun _ => by rw [Value.toBC_fold_content h vs]; exact BC.Subtype.refl' _) hK
    fun k' F hF hk' π' hp hq => by
      obtain ⟨hr', hw'⟩ := EnvWrite.iterate_outFrames_at hr hw k' hp hq
      obtain ⟨p', Q'⟩ := π'
      change Q' = Q at hq
      subst hq
      change p' + Env.outOffset k' Ω = p at hp
      by_cases hlt : p' < (Env.outFrames^[k'] Ω).curFrame.bindings.length
      · exact Env.CallerKillStepsBelow.of_lt_curFrame
          (by rw [EnvWrite.curFrame_length_eq hw']; exact hlt)
      · have hoff : Env.outOffset (k' + 1) Ω ≤ p := by
          rw [Env.outOffset_succ_iterate]
          omega
        have hp' : p - Env.outOffset k' Ω = p' := by omega
        have hle₁ := Env.hctx_thaw_le_run Ξ Ω
        have hle₂ : BC.Ctx.Le ((Env.hctx Ξ Ω).thaw.extend Ω.hidden []) (Env.hctx Ξ.thaw Ω) :=
          Env.hctx_run_le_thaw rfl
        refine Env.CallerKillStepsBelow.of_wrapAt_owed_m187I hk hk'.toRun hr' hw' hrc hwP
          fun P₁ P₂ ℓ α₀ α τ_p_0 τ_p w w' hP h₁ h₂ hF₀ _ => ⟨fun hc ht => ?_, fun ha ht => ?_⟩
        · have hm := Finset.mem_sdiff.mp (hF hF₀)
          have hc' : α = none ∨ ∃ S : PathElems, (Env.outFrames^[k'] Ω).InsideFoldedNotHiding
              ((⟨p - Env.outOffset k' Ω, Q'⟩ : Path) ++ S) α₀ := by
            rw [hp']
            exact hc
          have hOw : Env.OwCarry_m187I L Φ k' (Env.outFrames^[k'] Ω) (p - Env.outOffset k' Ω) Q'
              α₀ α none := Or.inl (And.intro (And.left hm) (And.intro (And.right hm) (Or.inl (And.intro rfl hc'))))
          have := hkept k' hoff P₁ P₂ ℓ α₀ α τ_p_0 τ_p w w' hP h₁ h₂ none hOw
            (HasType.mono hle₂ ht)
          exact HasType.mono hle₁ this
        · have hm := Finset.mem_sdiff.mp (hF hF₀)
          have hOw : Env.OwCarry_m187I L Φ k' (Env.outFrames^[k'] Ω) (p - Env.outOffset k' Ω) Q'
              α₀ α (some α₀) := Or.inl (And.intro (And.left hm) (And.intro (And.right hm) (Or.inr (And.intro rfl ha))))
          have := hkept k' hoff P₁ P₂ ℓ α₀ α τ_p_0 τ_p w w' hP h₁ h₂ (some α₀) hOw
            (HasType.mono (hle₂.kill (some α₀)) ht)
          exact HasType.mono (hle₁.kill (some α₀)) this

/-- **The outer-view kill-steps across an outer `⊥`-wrap, from (K) at the owed class** (K-form twin
    of `Env.KillStepsCarryV.outerWrapAt_kept_m165C`). -/
theorem Env.KillStepsCarryV.outerWrapAt_owed_m187I {L Φ : Nat → Finset Lifetime} {Ξ : BC.LftCtx}
    {Ω Ω' : Env} {p : Nat} {Q P : PathElems} {c f' : Value}
    (hk : k < vs.length) (hr : EnvRead Ω ⟨p, Q⟩ (.adt T n false h τs vs ηs ζ φ))
    (hw : EnvWrite Ω ⟨p, Q⟩ (.adt T n false h τs (vs.set k f') ηs ζ φ) Ω')
    (hrc : Read vs[k] P c) (hwP : Write vs[k] P (.bot (some c) τ_b) f')
    (hW : Env.hctx Ξ.thaw Ω' = Env.hctx Ξ.thaw Ω)
    (hkept : Env.CrossOwedKeptCarry_m187I D Δ L Φ Ξ Ω p Q vs[k] P c τ_b) :
    Env.KillStepsCarryV D Δ L Φ Ξ Ω Ξ Ω' :=
  Env.KillStepsCarryV.of_tracked_m290B fun k' Pr hPr hk' => by
  rw [hW]
  refine Env.CallerKillStepsV.iterate_write k' hr hw
    (fun _ => by rw [Value.toBC_fold_content h vs]; exact BC.Subtype.refl' _)
    (.inr (by rw [Value.toBC_fold_content h vs])) (fun π' hp hq _ => ?_) hk'
  obtain ⟨hr', hw'⟩ := EnvWrite.iterate_outFrames_at hr hw k' hp hq
  obtain ⟨p', Q'⟩ := π'
  change Q' = Q at hq
  subst hq
  change p' + Env.outOffset k' Ω = p at hp
  by_cases hlt : p' < (Env.outFrames^[k'] Ω).curFrame.bindings.length
  · exact Env.CallerKillStepsVBelow.of_lt_curFrame
      (by rw [EnvWrite.curFrame_length_eq hw']; exact hlt)
  · have hoff : Env.outOffset (k' + 1) Ω ≤ p := by
      rw [Env.outOffset_succ_iterate]
      omega
    exact Env.CallerKillStepsVBelow.of_wrapAt_owed_m187I hk hk' hr' hw' hrc hwP
      fun P₁ P₂ ℓ α₀ a τ_p_0 τ_p w w' hP h₁ h₂ hpr =>
        hkept k' hoff P₁ P₂ ℓ α₀ (some a) τ_p_0 τ_p w w' hP h₁ h₂ (some a)
          (Or.inr ⟨a, rfl, rfl, hPr α₀ a hpr⟩)

end BorrowCheck.LLBCA.Call

namespace BorrowCheck.LLBCA

/-- **The caller-frame carry of a zero-crossing `⊥`-wrap below a folded value** (round m175A;
    lemmas f, g, h of `reports/bc3-wC-m171.md` cp. 3.2): in the binding `i`, the folded value read
    at `Q` has its field `k` rewritten by a `⊥`-wrap of the node `c` at the loan-spine path `P`
    (round m180B; before, a structural path: boxes, tuples, mutable borrows, constructed ADT
    fields), whose nodes strictly above `c` have no hard initial lifetime (`hstrict`; on a
    structural path by `Value.StructAlong.hardInit_strict`), and no strict prefix of `P` reads a
    mutable borrow of the field (`Value.ZeroCross_m171C`). Then the kill steps, the covers of the
    tracked nodes, the outer-view kill steps and the outer forms are carried, at every family
    `(L, Φ)`: no crossed borrow needs a retyping, and no node strictly above `c` has a hard initial
    lifetime. -/
theorem Env.FoldPassCarryX.wrapZero_m175A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx}
    {L Φ : Nat → Finset Lifetime} {Ω : Env} {i : Nat} {b : BC.Binder} {root out : Value}
    {Q : PathElems} {T : String} {n : Nat} {h : Option AdtHeader} {τs : List BC.Ty}
    {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool} {k : Nat}
    (hk : k < vs.length) {P : PathElems} {c f' : Value} {τ_b : BC.Ty} (hD : D.WellFormed)
    (hget : Ω.bindings[i]? = some (b, root))
    (hrK : Read root Q (.adt T n false h τs vs ηs ζ φ))
    (hwK : Write root Q (.adt T n false h τs (vs.set k f') ηs ζ φ) out)
    (hwfv : vs[k].WeakWellFormed D Δ) (hP : vs[k].LoanSpineAlong false P)
    (hstrict : ∀ P' S y, P = P' ++ S → S ≠ [] → Read vs[k] P' y → y.hardInitLfts = ∅)
    (hrc : Read vs[k] P c)
    (hwP : Write vs[k] P (.bot (some c) τ_b) f') (hz : vs[k].ZeroCross_m171C P)
    (hh : (Ω.update i out).hidden = Ω.hidden) (ha : (Ω.update i out).anchors = Ω.anchors) :
    Env.FoldPassCarryX D Δ Γ₀ L Φ Ω (Ω.update i out) := by
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hr : EnvRead Ω ⟨i, Q⟩ (.adt T n false h τs vs ηs ζ φ) := .base hl hrK
  have hw : EnvWrite Ω ⟨i, Q⟩ (.adt T n false h τs (vs.set k f') ηs ζ φ) (Ω.update i out) :=
    .base hl hwK rfl
  have hctx : ∀ Θ : BC.LftCtx, Env.hctx Θ (Ω.update i out) = Env.hctx Θ Ω := fun Θ =>
    Env.hctx_congr (fun a => by rw [hh]) (fun q => by rw [ha])
  have hcross : ∀ (P₁ P₂ : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
      (τ_p_0 τ_p : BC.Ty) (w w' : Value), P = P₁ ++ .deref :: P₂ →
      Read vs[k] P₁ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) → Write w P₂ (.bot (some c) τ_b) w' →
      (True ∨ ∃ b, α = some b ∧ True) →
      ∀ G : BC.LftCtx, HasType D Δ G ∅ w τ_p → HasType D Δ G ∅ w' τ_p :=
    fun P₁ P₂ ℓ α₀ α τ_p_0 τ_p w _ hPe h₁ _ _ => absurd h₁ (hz P₁ P₂ ℓ α₀ α τ_p_0 τ_p w hPe)
  have hcrossH : Call.Env.WrapCrossHAt D Δ Ω vs[k] P c τ_b :=
    fun P₁ P₂ ℓ α₀ τ_p_0 τ_p w _ hPe h₁ _ _ => absurd h₁ (hz P₁ P₂ ℓ α₀ none τ_p_0 τ_p w hPe)
  refine ⟨Call.Env.KillStepsCarry.outerWrapAt hk hr hw hrc hwP (hctx Γ₀).symm hcross
      (fun _ _ _ _ => trivial),
    Call.Env.RevealCarry.outerWrapAt_lsp hD hk hr hw hwfv hP hrc hwP (hctx Γ₀.thaw) ?_,
    .ofReal (Call.Env.KillStepsCarryV.outerWrapAt hk hr hw hrc hwP (hctx Γ₀.thaw) hcross
      (fun _ _ _ _ => trivial)),
    Call.Env.OuterFormsCarry.outerWrapAt_oft hk hr hw hrc hwP hh ha hcrossH⟩
  intro d _ P' S y hPS hS hy _ a ha'
  rw [hstrict P' S y hPS hS hy] at ha'
  simp at ha'

/-! ### The gated crossing WRAP (round m182B, round 7 of `reports/bc3-wC-m179.md`) -/

/-- A structural path that is also a box / borrow path passing conditionals is a box / borrow
    path (constructed ADT fields, loans and conditionals are each excluded by one of the two). -/
theorem Value.StructAlong.boxBorrowAlong_m182B :
    ∀ {P : PathElems} {v : Value}, v.StructAlong P → v.BoxBorrowIteAlong P → v.BoxBorrowAlong P
  | [], _, _, _ => trivial
  | e :: P, v, hs, hb => by
    cases v with
    | box w =>
        cases e with
        | deref => exact Value.StructAlong.boxBorrowAlong_m182B (P := P) (v := w) hs hb
        | var | loan | cycle | bot | field | ifThenElse => simp [Value.StructAlong] at hs
    | mutBorrow _ _ _ _ _ w =>
        cases e with
        | deref => exact Value.StructAlong.boxBorrowAlong_m182B (P := P) (v := w) hs hb
        | var | loan | cycle | bot | field | ifThenElse => simp [Value.StructAlong] at hs
    | tuple vs =>
        cases e with
        | field i =>
            obtain ⟨u, hu, hP⟩ := hs
            obtain ⟨u', hu', hP'⟩ := hb
            rw [hu] at hu'
            cases hu'
            exact ⟨u, hu, Value.StructAlong.boxBorrowAlong_m182B hP hP'⟩
        | var | deref | loan | cycle | bot | ifThenElse => simp [Value.StructAlong] at hs
    | _ => simp [Value.StructAlong, Value.BoxBorrowIteAlong] at hs hb

/-- **The carry of an outer crossing `⊥`-wrap whose crossed borrows are exposed** (round m182B,
    port of m179C's kernel-checked `Env.FoldPassCarryX.wrapGuarded_m179C`,
    `reports/bc3-wC-m179.md` cp. 2), under **P3-X at the state of the wrap** (`hX`). The kill steps
    and the outer-view kill steps by the kept twins
    (`Call.Env.KillStepsCarry(V).outerWrapAt_kept_m165C`), whose callback at a tracked crossed
    borrow is refuted by P3-X: the borrow is exposed (`hexp`) and wrap-crossable (`hPB`, `hbot`);
    the covers by `Call.Env.RevealCarry.outerWrapAt_lsp` (a mutable borrow has no hard initial
    lifetime); the outer forms by `Call.Env.OuterFormsCarry.outerWrapAt_oftCT` at
    `Θ = Γ₀^Ω` (`hcrossH`). -/
theorem Env.FoldPassCarryX.wrapGuarded_m179C {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx}
    {L Φ : Nat → Finset Lifetime} {Ω : Env} {i : Nat} {x : String} {root out : Value}
    {Q : PathElems} {T : String} {n : Nat} {αs : List (Option Lifetime)} {θ₀ : BC.Ty}
    {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool}
    {k : Nat} (hk : k < vs.length) {P : PathElems} {c f' : Value} {τ_b : BC.Ty}
    (hD : D.WellFormed)
    (hget : Ω.bindings[i]? = some (.named x, root))
    (hQ : root.FoldedSpineAlong Q)
    (hrK : Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ))
    (hwK : Write root Q (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ) out)
    (hwfv : vs[k].WeakWellFormed D Δ) (hP : vs[k].StructAlong P)
    (hPB : vs[k].BoxBorrowIteAlong P)
    (hrc : Read vs[k] P c) (hwP : Write vs[k] P (.bot (some c) τ_b) f')
    (hbot : ∀ T_d, D.HasTypeDecl T T_d →
      ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length), ∃ A : BC.Ty,
        BC.Ty.StructAtI (T_d.fieldTypesExists n αs τs (ηs.map some))[k] (PathElems.toBCI P)
          (.bot A))
    (hX : Env.TrackedUncrossableX D L Φ Ω)
    (hexp : ∀ (P₁ P₂ : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
      (τ_p_0 τ_p : BC.Ty) (w : Value), P = P₁ ++ .deref :: P₂ →
      Read vs[k] P₁ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) → root.ExposedMB D (Q ++ .field k :: P₁))
    (hcrossH : Call.Env.WrapCrossHAtCT D Δ (Env.hctx Γ₀ Ω) Ω vs[k] P c τ_b)
    (hh : (Ω.update i out).hidden = Ω.hidden) (ha : (Ω.update i out).anchors = Ω.anchors) :
    Env.FoldPassCarryX D Δ Γ₀ L Φ Ω (Ω.update i out) := by
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hr : EnvRead Ω ⟨i, Q⟩ (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ) := .base hl hrK
  have hw : EnvWrite Ω ⟨i, Q⟩ (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ)
      (Ω.update i out) := .base hl hwK rfl
  have hctx : ∀ Θ : BC.LftCtx, Env.hctx Θ (Ω.update i out) = Env.hctx Θ Ω := fun Θ =>
    Env.hctx_congr (fun a => by rw [hh]) (fun q => by rw [ha])
  have hkc : vs[k]? = some vs[k] := List.getElem?_eq_getElem hk
  /- (X): a crossed borrow is tracked at no depth whose frames contain the binding -/
  have huntr : ∀ d, Call.Env.outOffset (d + 1) Ω ≤ i → ∀ (P₁ P₂ : PathElems) (ℓ : LoanId)
      (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
      P = P₁ ++ .deref :: P₂ → Read vs[k] P₁ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
      ¬ ((α₀ ∈ L d ∧ α₀ ∉ Φ d) ∨ ∃ a, α = some a ∧ a ∈ L d ∧ a ∉ Φ d) := by
    intro d hoff P₁ P₂ ℓ α₀ α τ_p_0 τ_p w hPe h₁ htr
    have hsucc := Call.Env.outOffset_succ_iterate d Ω
    refine hX d ⟨i - Call.Env.outOffset d Ω, Q ++ .field k :: P₁⟩ x root ℓ α₀ α τ_p_0 τ_p w
      ?_ ?_ (hrK.append (.fieldAdt rfl hkc rfl h₁)) htr (hexp P₁ P₂ ℓ α₀ α τ_p_0 τ_p w hPe h₁) ?_
    · change (Env.outFrames^[d] Ω).curFrame.bindings.length ≤ i - Call.Env.outOffset d Ω
      omega
    · rw [Env.iterate_outFrames_getElem?]
      have : Call.Env.outOffset d Ω + (i - Call.Env.outOffset d Ω) = i := by omega
      rw [this]
      exact hget
    · subst hPe
      exact ⟨Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P₁, P₂, rfl, hQ, hrK, hPB,
        fun T_d hT hk' => hbot T_d hT hk'⟩
  refine ⟨Call.Env.KillStepsCarry.outerWrapAt_kept_m165C hk hr hw hrc hwP (hctx Γ₀).symm
      (fun d hoff P₁ P₂ ℓ α₀ α τ_p_0 τ_p w _ hPe h₁ _ hL hΦ =>
        absurd (.inl ⟨hL, hΦ⟩) (huntr d hoff P₁ P₂ ℓ α₀ α τ_p_0 τ_p w hPe h₁)),
    Call.Env.RevealCarry.outerWrapAt_lsp hD hk hr hw hwfv (Value.StructAlong.loanSpine P hP) hrc
      hwP (hctx Γ₀.thaw) ?_,
    .ofReal (Call.Env.KillStepsCarryV.outerWrapAt_kept_m165C hk hr hw hrc hwP (hctx Γ₀.thaw)
      (fun d hoff P₁ P₂ ℓ α₀ a τ_p_0 τ_p w _ hPe h₁ _ htr =>
        absurd (htr.imp id fun h => ⟨a, rfl, h.1, h.2⟩)
          (huntr d hoff P₁ P₂ ℓ α₀ (some a) τ_p_0 τ_p w hPe h₁))),
    Call.Env.OuterFormsCarry.outerWrapAt_oftCT hk hr hw hrc hwP hh ha hcrossH
      (Env.hctx_le_thaw Γ₀ Ω)⟩
  intro d _ P' S y hPS hS hy _ a ha'
  subst hPS
  rw [Value.StructAlong.hardInit_strict P' hP hS hy] at ha'
  simp at ha'

/-- **The outer-forms crossing fact from the guard** (round m182B, port of m179C's
    kernel-checked `Env.wrapCrossHAtCT_of_guard_m179C`): a crossed DEAD borrow with a HIDDEN
    initial lifetime is not frozen (`hidden_wf`), so the guard gives the m22 gate there, and the
    good header retypes its content in every context above `Γ^Ω`. -/
theorem Env.wrapCrossHAtCT_of_guard_m179C {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} {root : Value}
    {Q : PathElems} {T : String} {n : Nat} {αs : List (Option Lifetime)} {τs : List BC.Ty}
    {vs : List Value} {ηs : List Lifetime} {k : Nat} (hk : k < vs.length) {P : PathElems}
    {c f' : Value} {τ_b : BC.Ty} (hD : D.WellFormed) (hhw : Env.HiddenWf Γ Ω)
    (hwP : Write vs[k] P (.bot (some c) τ_b) f')
    (hwf' : f'.toBC.WellFormed D Δ.toBC)
    (hTd : ∃ T_d, D.HasTypeDecl T T_d ∧
      k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length)
    (hre : ∀ T_d, D.HasTypeDecl T T_d →
      ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
        BC.Subtype D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) f'.toBC
          (T_d.fieldTypesExists n αs τs (ηs.map some))[k])
    (hg : Env.CrossAllExposedGood_m176C D Δ Γ Ω root Q T n αs τs vs ηs k f' P) :
    Call.Env.WrapCrossHAtCT D Δ (Env.hctx Γ Ω) Ω vs[k] P c τ_b := by
  intro P₁ P₂ ℓ α₀ τ_p_0 τ_p w w' hPe h₁ h₂ hhid G hle hty
  have hkc : vs[k]? = some vs[k] := List.getElem?_eq_getElem hk
  /- the borrow of the new field at the same position -/
  have hr' : Read f' P₁ (.mutBorrow ℓ α₀ none τ_p_0 τ_p w') := by
    subst hPe
    obtain ⟨v₁, v₁', hrv, hwv, hwo⟩ := Write.split hwP
    cases Read.det hrv h₁
    cases hwv with
    | derefMutBorrow he hp ho hwc =>
        cases he
        cases hp
        subst ho
        cases Write.det hwc h₂
        exact hwo.readback
    | _ => simp_all
  obtain ⟨T_d, hT, hk'⟩ := hTd
  rcases (hg P₁ (.deref :: P₂) hPe (by simp)).2 with hgood | hfrz
  · exact (hgood vs[k] ℓ α₀ none τ_p_0 τ_p w w' hkc h₁ hr' G hle hty T_d hT hk').hasType hD hle
      hwf' (hre T_d hT hk') hr'
  · exact absurd (Γ.frozenLive (hfrz vs[k] ℓ α₀ none τ_p_0 τ_p w hkc h₁).1) (hhw.not_live α₀ hhid)

/-! ### The WRAP inside a fold of activated content (round m182B, round 8c) -/

/-- **The whole `Env.FoldPassCarryX` of an outer `⊥`-wrap inside a field of a folded value, from
    (K) at the owed class of the carry** (round m192B, port of m187I's kernel-checked lemma,
    `reports/bc3-wI-m187.md` cp. 2): the K-form twin m179C / m182B asked for the slice
    `actFoldFrozen` (a FROZEN, tracked crossed borrow: KFFC's pattern in activated content). No
    `L ⊆ frozen` premise, no "no crossed borrow frozen" premise, no P3 premise. m179C's
    `wrapUnfrozen_m179C` (deleted in round m192B, its only reader now uses this lemma) was the
    instance `Call.Env.CrossOwedKeptCarry_m187I.of_untracked`. -/
theorem Env.FoldPassCarryX.wrapOwed_m187I {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx}
    {L Φ : Nat → Finset Lifetime} {Ω : Env} {i : Nat} {b : BC.Binder} {root out : Value}
    {Q : PathElems} {T : String} {n : Nat} {h : Option AdtHeader}
    {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool}
    {k : Nat} (hk : k < vs.length) {P : PathElems} {c f' : Value} {τ_b : BC.Ty}
    (hD : D.WellFormed)
    (hget : Ω.bindings[i]? = some (b, root))
    (hrK : Read root Q (.adt T n false h τs vs ηs ζ φ))
    (hwK : Write root Q (.adt T n false h τs (vs.set k f') ηs ζ φ) out)
    (hwfv : vs[k].WeakWellFormed D Δ) (hP : vs[k].StructAlong P)
    (hrc : Read vs[k] P c) (hwP : Write vs[k] P (.bot (some c) τ_b) f')
    (hkept : Call.Env.CrossOwedKeptCarry_m187I D Δ L Φ Γ₀ Ω i Q vs[k] P c τ_b)
    (hcrossH : Call.Env.WrapCrossHAtCT D Δ (Env.hctx Γ₀ Ω) Ω vs[k] P c τ_b)
    (hh : (Ω.update i out).hidden = Ω.hidden) (ha : (Ω.update i out).anchors = Ω.anchors) :
    Env.FoldPassCarryX D Δ Γ₀ L Φ Ω (Ω.update i out) := by
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hr : EnvRead Ω ⟨i, Q⟩ (.adt T n false h τs vs ηs ζ φ) := .base hl hrK
  have hw : EnvWrite Ω ⟨i, Q⟩ (.adt T n false h τs (vs.set k f') ηs ζ φ)
      (Ω.update i out) := .base hl hwK rfl
  have hctx : ∀ Θ : BC.LftCtx, Env.hctx Θ (Ω.update i out) = Env.hctx Θ Ω := fun Θ =>
    Env.hctx_congr (fun a => by rw [hh]) (fun q => by rw [ha])
  refine ⟨Call.Env.KillStepsCarry.outerWrapAt_owed_m187I hk hr hw hrc hwP (hctx Γ₀).symm hkept,
    Call.Env.RevealCarry.outerWrapAt_lsp hD hk hr hw hwfv (Value.StructAlong.loanSpine P hP) hrc
      hwP (hctx Γ₀.thaw) ?_,
    .ofReal (Call.Env.KillStepsCarryV.outerWrapAt_owed_m187I hk hr hw hrc hwP (hctx Γ₀.thaw)
      hkept),
    Call.Env.OuterFormsCarry.outerWrapAt_oftCT hk hr hw hrc hwP hh ha hcrossH
      (Env.hctx_le_thaw Γ₀ Ω)⟩
  intro d _ P' S y hPS hS hy _ a ha'
  subst hPS
  rw [Value.StructAlong.hardInit_strict P' hP hS hy] at ha'
  simp at ha'

/-- A position below the fold at `Q` of the binding `i`, read in the frames at depth `d`, that is
    inside a folded value not hiding `α₀`, makes the fold's position visible up to folded values
    in `Ω` (round m192B; the depth transfer of `Env.InsideFoldedNotHiding.visibleUpToFolded_m182B`). -/
theorem Env.InsideFoldedNotHiding.iterate_visibleUpToFolded_m192B {Ω : Env} {i : Nat}
    {b : BC.Binder} {root K : Value} (hget : Ω.bindings[i]? = some (b, root)) {d : Nat}
    (hoff : Call.Env.outOffset d Ω ≤ i) {Q S : PathElems} {α₀ : Lifetime} (hrK : Read root Q K)
    (h : (Env.outFrames^[d] Ω).InsideFoldedNotHiding
      ((⟨i - Call.Env.outOffset d Ω, Q⟩ : Path) ++ S) α₀) :
    root.VisibleAlongUpToFolded Q := by
  obtain ⟨y, v, hbv, hv⟩ := h.visibleUpToFolded_m182B
  change (Env.outFrames^[d] Ω).bindings[i - Call.Env.outOffset d Ω]? = _ at hbv
  rw [Env.iterate_outFrames_getElem?, Nat.add_sub_cancel' hoff, hget] at hbv
  cases hbv
  exact ((Read.visibleAlongUpToFolded_append hrK S).mp hv).1

/-- The borrow of a `⊥`-wrap's new field at a crossed position: the write through the borrow's
    content keeps its header. -/
theorem Write.crossedMutBorrow_m182B {f f' nv w w' : Value} {P₁ P₂ : PathElems} {ℓ : LoanId}
    {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty}
    (hwP : Write f (P₁ ++ .deref :: P₂) nv f') (h₁ : Read f P₁ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    (h₂ : Write w P₂ nv w') : Read f' P₁ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w') := by
  obtain ⟨v₁, v₁', hrv, hwv, hwo⟩ := Write.split hwP
  cases Read.det hrv h₁
  cases hwv with
  | derefMutBorrow he hp ho hwc =>
      cases he
      cases hp
      subst ho
      cases Write.det hwc h₂
      exact hwo.readback
  | _ => simp_all

/-- **(K1) The gated crossing WRAP keeps every crossed hidden-`α₀` borrow in every context above
    `Γ^Ω`** (round m314A, port of m311I's kernel-checked scratch lemma, `reports/bc3-wI-m311.md`
    cp. 2): under the guard `Env.CrossAllExposedGood_m176C`, a crossed borrow (any view) with a
    HIDDEN initial lifetime is not frozen (`hidden_wf`), so the m22 gate holds there, and the good
    header retypes its new content (`Value.DrCrossGood_m19w3.hasType`). The twin of
    `Env.wrapCrossHAtCT_of_guard_m179C` without `α = none`. -/
theorem Env.wrapHidKept_of_guard_m311I {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} {root : Value} {Q : PathElems} {T : String} {n : Nat}
    {αs : List (Option Lifetime)} {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime}
    {k : Nat} (hk : k < vs.length) {P : PathElems} {c f' : Value} {τ_b : BC.Ty}
    (hD : D.WellFormed) (hhw : Env.HiddenWf Γ Ω)
    (hwP : Write vs[k] P (.bot (some c) τ_b) f')
    (hwf' : f'.toBC.WellFormed D Δ.toBC)
    (hTd : ∃ T_d, D.HasTypeDecl T T_d ∧
      k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length)
    (hre : ∀ T_d, D.HasTypeDecl T T_d →
      ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
        BC.Subtype D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) f'.toBC
          (T_d.fieldTypesExists n αs τs (ηs.map some))[k])
    (hg : Env.CrossAllExposedGood_m176C D Δ Γ Ω root Q T n αs τs vs ηs k f' P) :
    ∀ (P₁ P₂ : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty)
      (w w' : Value), P = P₁ ++ .deref :: P₂ → Read vs[k] P₁ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
      Write w P₂ (.bot (some c) τ_b) w' → (α₀ ∈ Ω.hidden ∨ ∃ a, α = some a ∧ a ∈ Ω.hidden) →
      Value.CrossTransfer D Δ (Env.hctx Γ Ω) w w' τ_p := by
  intro P₁ P₂ ℓ α₀ α τ_p_0 τ_p w w' hPe h₁ h₂ hhid G hle hty
  have hkc : vs[k]? = some vs[k] := List.getElem?_eq_getElem hk
  have hr' : Read f' P₁ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w') :=
    Write.crossedMutBorrow_m182B (hPe ▸ hwP) h₁ h₂
  obtain ⟨T_d, hT, hk'⟩ := hTd
  rcases (hg P₁ (.deref :: P₂) hPe (by simp)).2 with hgood | hfrz
  · exact (hgood vs[k] ℓ α₀ α τ_p_0 τ_p w w' hkc h₁ hr' G hle hty T_d hT hk').hasType hD hle
      hwf' (hre T_d hT hk') hr'
  · rcases hhid with hhid | ⟨a, rfl, hhid⟩
    · exact absurd (Γ.frozenLive (hfrz vs[k] ℓ α₀ α τ_p_0 τ_p w hkc h₁).1) (hhw.not_live α₀ hhid)
    · exact absurd (Γ.frozenLive ((hfrz vs[k] ℓ α₀ (some a) τ_p_0 τ_p w hkc h₁).2 a rfl))
        (hhw.not_live a hhid)

/-- **(K2) The WRAP in activated content crosses no borrow with a hidden initial lifetime**
    (round m314A, port of m311I's kernel-checked scratch lemma): the first conjunct of
    `Env.CrossKilledKept_m179C`. -/
theorem Env.wrapA_noHidCross_m311I {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    {f f' : Value} {P : PathElems} {c : Value} {τ_b : BC.Ty}
    (hwP : Write f P (.bot (some c) τ_b) f') (hK : Env.CrossKilledKept_m179C D Δ Γ Ω f f' P) :
    ∀ (P₁ P₂ : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty)
      (w w' : Value), P = P₁ ++ .deref :: P₂ → Read f P₁ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
      Write w P₂ (.bot (some c) τ_b) w' → α₀ ∉ Ω.hidden :=
  fun P₁ P₂ ℓ α₀ α τ_p_0 τ_p w w' hPe h₁ h₂ =>
    (hK P₁ P₂ ℓ α₀ α τ_p_0 τ_p w w' hPe h₁ (Write.crossedMutBorrow_m182B (hPe ▸ hwP) h₁ h₂)).1

/-- **WRAP at a `⊥` region** (`reports/bc3-hcs-design-v17.md` §3.0, §3.2, R6.2): the node of a
    `⊥` region at the `⊥` of the field type is wrapped below a `⊥`
    (`Env.SimInvariant.wrapAtDepthF_outerRt`), in any frame. The legality comes from the folded
    value's local well-formedness: the field typing, inverted at the `⊥`
    (`BC.SubtypeTF.at_bot_alpha_or_deadRight`, `BC.SubtypeTF.forgettable_of_forgetAt`), makes the node
    forgettable in BC,
    hence in LLBCα (`transportForgettableBackward`). The borrow goes below the `⊥`, so the measure
    decreases. The path to the `⊥` crosses no mutable borrow of the field type related only by
    Subtype-MutableBorrow-Dead-Right along the decomposition WRAP uses
    (`Value.BotRegionNoDeadRightAt`); dead crossed borrows related by the congruence
    Subtype-MutableBorrow are allowed.
    Round m169A (O1 of `reports/bc3-wC-m165.md`): the witness is the generalized one (the
    forget-rec part below the wrapped node may end at a folded value, BC.SubtypeTF's
    `forgettable_of_forgetAt_m169A`). Round m172A (O1′ of `reports/bc3-wC-m171.md` cp. 2.1): in an
    outer frame the WRAP crosses no mutable borrow of the field (`hnb`, `Value.ZeroCross_m171C`;
    round m169A's alternative "the folded value is not deep below `⊥`" is dropped), so every
    crossed position passes its gate vacuously and `Env.SimInvariant.wrapAtDepthF_outerRt` reads no
    row. At m165C's KFF / KFFC the WRAP at the outer fold's own `⊥` is zero-crossing. -/
theorem fold_pass_wrap {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx} {A : Lifetime → Prop}
    {Ω : Env} (hinv : Env.SimInvariant D Δ Γ₀ [] Ω) (hdvp : Env.DeadVisiblePinnedP A Ω)
    {π_b : Path} {x : String} {root : Value} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
    {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hget : Ω.bindings[π_b.pos]? = some (.named x, root))
    (hrr : Read root π_b.projs (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) (hpa : root.PinAlong π_b.projs)
    {Q₀ : PathElems} {S : Value → PathElems → Prop}
    (hreg : root.BotRegionNoDeadRightAt D Δ (Env.hctx Γ₀ Ω) π_b.projs Q₀ S)
    (hnb : Ω.curFrame.bindings.length ≤ π_b.pos → ∀ f Q, S f Q →
      f.ZeroCross_m171C Q ∨ Env.WrapGuardG_m182B D Δ Γ₀ Ω root Q₀ f Q ∨
        Env.WrapGuardA_m182B D Δ Γ₀ Ω root Q₀ f Q) :
    ∃ Ω', Env.FoldPassStep D Δ Γ₀ A Ω Ω' ∧ Ω'.openMbCount < Ω.openMbCount ∧ Env.RlKept Ω Ω' ∧
      (Env.FoldedFieldsAtEmpty D Δ Γ₀ [] Ω → Env.FoldedFieldsAtEmpty D Δ Γ₀ [] Ω' ∨
        Env.DRAtEmptyAt_m500A D Δ Γ₀ Ω π_b.pos) := by
  obtain ⟨Q, R₁, R₂, k, T, n, αs?, τs, vs, ηs, φ, T_d, f, u, v, τk, Ab, hP, hK, hT, hf, hτk, hbot,
    hQ, hsQ, hsR, hRv, hv, hnd, hS⟩ := hreg
  have hcons : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
  have hwf : Env.WellFormedAndLive D Δ Γ₀ Ω := hcons ▸ hinv.core.wellFormedAndLive
  have hD : D.WellFormed := hwf.declsWf
  have hhw : Env.HiddenWf Γ₀ Ω := hcons ▸ hinv.hiddenWf
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hl : Ω.lookup π_b.pos = some root := by simp [Env.lookup, hget]
  have hwfRoot := hwf.bindingsWf _ hmem
  rw [hP] at hrr hpa
  have hspine : root.FoldedSpineAlong Q₀ :=
    Value.PinAlong.foldedSpine Q₀ (Value.PinAlong.prefix_of_append Q₀ hpa)
  have hwfK := Value.WellFormed.read_at_spine hK hwfRoot hspine
  obtain ⟨αs, θ₀, rfl⟩ : ∃ αs θ₀, αs? = some (αs, θ₀) := by
    obtain ⟨-, -, hc, -⟩ := hwfK
    cases αs? with
    | none => simp at hc
    | some h => exact ⟨h.1, h.2, rfl⟩
  obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.mp hf
  have hwfK₀ := hwfK
  obtain ⟨T_d', hT', -, -, hτs, -, -, -, hlen, -, hty, hvs, hτwf⟩ := hwfK₀
  cases hT.unique hT'
  simp only [Bool.false_eq_true, if_false, Option.map_some, Option.getD_some] at hlen hty hτk
  have hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length := hlen ▸ hk
  have hτkeq : (T_d.fieldTypesExists n αs τs (ηs.map some))[k] = τk :=
    (List.getElem?_eq_some_iff.mp hτk).2
  have hsubBC : BC.Subtype D Δ.toBC (Env.hctx Γ₀ Ω) (Value.alphaAt (Env.hctx Γ₀ Ω) ∅ root Q₀)
      vs[k].toBC τk := by
    have h := hty trivial k hk hk'
    rw [hτkeq] at h
    exact h
  have hwfk := Values.WellFormed.get hvs k hk
  have hfwf : vs[k].toBC.WellFormed D Δ.toBC := (hwfk.weak hD).toBCWF
  have hKf : Read root (Q₀ ++ [.field k]) vs[k] :=
    hK.append (Read.cons_iff.mpr ⟨vs[k], by simp [Value.childAt, hk], .base rfl rfl⟩)
  have hKu : Read root (Q₀ ++ .field k :: Q) u := by
    have h := hKf.append hQ
    simpa using h
  have hr' : Read root ((Q₀ ++ .field k :: Q) ++ (R₁ ++ R₂)) (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) := by
    simpa using hrr
  have hpa' : root.PinAlong ((Q₀ ++ .field k :: Q) ++ (R₁ ++ R₂)) := by simpa using hpa
  obtain ⟨u', hu', hR⟩ := Read.split hr'
  cases Read.det hu' hKu
  /- round m169A: the end point `v` of the forget-rec part is the subject or a folded value -/
  have hvshape : (∃ ℓ' α₀' α' τ_p_0' τ_p' w', v = .mutBorrow ℓ' α₀' α' τ_p_0' τ_p' w') ∨
      ∃ T' n' h' τs' vs' ηs' ζ' φ', v = .adt T' n' false h' τs' vs' ηs' ζ' φ' := by
    rcases hv with rfl | hadt
    · rw [List.append_nil] at hR
      exact .inl ⟨_, _, _, _, _, _, Read.det hRv hR⟩
    · exact .inr hadt
  have hshape : (∃ β p c, v.toBC = .mutBorrow β p c) ∨ ∃ T' αs' τs', v.toBC = .adt T' αs' τs' := by
    rcases hvshape with ⟨_, _, _, _, _, _, rfl⟩ | ⟨_, _, h', _, _, _, _, _, rfl⟩
    · exact .inl (by simp [Value.toBC])
    · cases h' with
      | none => exact .inr (by simp [Value.toBC])
      | some hd =>
          obtain ⟨a₁, a₂⟩ := hd
          exact .inr (by simp [Value.toBC])
  have hσQ := Read.structAt_toBC hQ hsQ
  have htf : BC.SubtypeTF D Δ.toBC (Env.hctx Γ₀ Ω)
      (BC.Ty.alphaS (Env.hctx Γ₀ Ω) (Value.alphaAt (Env.hctx Γ₀ Ω) ∅ root Q₀) vs[k].toBC
        (PathElems.toBCS Q)) u.toBC (.bot Ab) := by
    rcases BC.SubtypeTF.at_bot_alpha_or_deadRight hσQ hfwf (hsubBC.toTransFree hD hfwf) hbot with
      h | hdr
    · exact h
    · exact absurd hdr hnd
  have hforgBC := BC.SubtypeTF.forgettable_of_forgetAt_m169A (Read.forgetAt_toBC hRv hsR)
    hshape htf
  have hret := Value.alphaS_retarget Q hwfk hsQ
    (BC.LftSet.Retarget.of_mem_or_dead (fun β hβ => .inl hβ))
  have hforgBC' := hforgBC.retargetOr (.inr hret)
  have hKspine : (Value.adt T n false (some (αs, θ₀)) τs vs ηs none φ).FoldedSpineAlong
      (.field k :: Q) :=
    ⟨vs[k], List.getElem?_eq_getElem hk, Value.StructAlong.foldedSpine Q hsQ⟩
  have hcwf := Value.WellFormed.read_at_spine
    (Read.cons_iff.mpr ⟨vs[k], by simp [Value.childAt, hk], hQ⟩) hwfK hKspine
  simp only [Value.alphaAt, List.getElem?_eq_getElem hk] at hcwf
  have hπu : EnvRead Ω ⟨π_b.pos, Q₀ ++ .field k :: Q⟩ u := .base hl hKu
  have hval := hwf.allLive_read_hctx hπu
  have hHL : u.HiddenLive (Env.hctx Γ₀ Ω) := fun η hη =>
    (Env.hctx_live_mem_iff Γ₀ Ω η).mpr (.inr (hπu.hidden_subset η hη))
  have hbotFree : PathElem.bot ∉ (Q₀ ++ .field k :: Q) ++ (R₁ ++ R₂) := hpa'.bot_not_mem
  have hbu : PathElem.bot ∉ Q₀ ++ .field k :: Q := fun h => hbotFree (List.mem_append_left _ h)
  have hbR : PathElem.bot ∉ R₁ ++ R₂ := fun h => hbotFree (List.mem_append_right _ h)
  have hanc : u.AnchorsDead (Env.hctx Γ₀ Ω) :=
    (hKu.anchorsHidden hbu (hhw.2.2.2 _ _ hmem)).anchorsDead
  have hforg := transportForgettableBackward hD hcwf hval rfl hforgBC' hHL hanc
  have huwf : u.toBC.WellFormed D Δ.toBC := hσQ.wellFormed hfwf
  have hcomp : CompatType D u Ab := BC.Compat.bot_right (htf.toSubtype.toCompat hD huwf)
  have hτkwf : τk.WellFormed D Δ.toBC := by
    have h := BC.TypeDecl.fieldTypesExists_wellFormed_of_args hD hT hτs.symm hτwf k hk'
    rwa [hτkeq] at h
  have hAb : Ab.WellFormed D Δ.toBC := BC.Ty.WellFormed.bot_iff.mp (hbot.wellFormed hτkwf)
  have hcA : BC.Compat D Ab (.bot Ab) := BC.Compat.symm (BC.Compat.bot rfl (BC.Compat.reflOld rfl))
  have hbotF : ∀ T_d', D.HasTypeDecl T T_d' →
      ∀ (hk'' : k < (T_d'.fieldTypesExists n αs τs (ηs.map some)).length),
        BC.Ty.StructAt (T_d'.fieldTypesExists n αs τs (ηs.map some))[k] (PathElems.toBCS Q)
          (.bot Ab) ∧
        (T_d'.fieldTypesExists n αs τs (ηs.map some))[k].WellFormed D Δ.toBC := by
    intro T_d' hT'' hk''
    cases hT.unique hT''
    rw [hτkeq]
    exact ⟨hbot, hτkwf⟩
  have hP37 : vs[k].ForgetFreeAlong Q →
      ∀ a ∈ u.hardInitLfts, a ∈ Γ₀.frozen ∨ a ∈ Ω.hidden := by
    intro _ a ha
    rw [hsR.hardInitLfts_eq_m169A hRv hvshape] at ha
    simp at ha
  obtain ⟨f', hwP⟩ := read_write_exists hQ (.bot (some u) Ab)
  obtain ⟨out, hwK⟩ :=
    read_write_exists hK (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs none φ)
  have hrt : ∀ T_d', D.HasTypeDecl T T_d' →
      ∀ (hk'' : k < (T_d'.fieldTypesExists n αs τs (ηs.map some)).length),
        BC.Subtype D Δ.toBC ((Env.hctx Γ₀ Ω).killOpt none)
          (Value.alphaAt (Env.hctx Γ₀ Ω) ∅ root Q₀) vs[k].toBC
          (T_d'.fieldTypesExists n αs τs (ηs.map some))[k] →
        BC.Subtype D Δ.toBC ((Env.hctx Γ₀ Ω).killOpt none)
          (Value.alphaAt (Env.hctx Γ₀ Ω) ∅ root Q₀) f'.toBC
          (T_d'.fieldTypesExists n αs τs (ηs.map some))[k] := by
    intro T_d' hT'' hk'' hsub'
    cases hT.unique hT''
    rw [hτkeq] at hsub' ⊢
    rcases BC.Subtype.replace_botAt_or_deadRight hD hsub' hfwf hτkwf
        (by simpa only [Value.toBC] using Write.toBC_replaceAt_struct Q hsQ hQ hwP) hbot hcA with
      h | hdr
    · exact h
    · exact absurd hdr hnd
  /- the new field's well-formedness and re-check (used by the gated WRAP's carry and by the
     kill-good-header route of the WRAP inside a fold of activated content) -/
  have hkill : (Env.hctx Γ₀ Ω).killOpt none = Env.hctx Γ₀ Ω :=
    BC.LftCtx.kill_eq_of_dead (.emptyDead rfl)
  have hrf : EnvRead Ω ⟨π_b.pos, Q₀ ++ [.field k]⟩ vs[k] := .base hl hKf
  have hHLf : vs[k].HiddenLive (Env.hctx Γ₀ Ω) := fun η hη =>
    (Env.hctx_live_mem_iff Γ₀ Ω η).mpr (.inr (hrf.hidden_subset η hη))
  obtain ⟨hwff, -⟩ := hwfK.foldedField hk
  have hwff' : f'.WellFormed D Δ (Env.hctx Γ₀ Ω) (Value.alphaAt (Env.hctx Γ₀ Ω) ∅ root Q₀) :=
    hwP.wellFormed_strict hwff (hwff.subtype (hHL := hHLf) hD
      (Subtype.write_struct Q hsQ hwff hQ hwP hrf.loanSet_subset fun Λ'' _ =>
        Subtype.bot_wrap hforg hcomp Λ''))
      (by unfold Value.WellFormed; exact ⟨hforg, hcomp, hcwf, hAb⟩)
  have hre : ∀ T_d', D.HasTypeDecl T T_d' →
      ∀ (hk'' : k < (T_d'.fieldTypesExists n αs τs (ηs.map some)).length),
        BC.Subtype D Δ.toBC (Env.hctx Γ₀ Ω) (Value.alphaAt (Env.hctx Γ₀ Ω) ∅ root Q₀)
          f'.toBC (T_d'.fieldTypesExists n αs τs (ηs.map some))[k] := by
    intro T_d' hT'' hk''
    have h := hrt T_d' hT'' hk'' (by
      cases hT.unique hT''
      rw [hkill, hτkeq]
      exact hsubBC)
    rwa [hkill] at h
  /- round m182B: in an outer frame the WRAP is zero-crossing or passes the gated crossing WRAP's
     guard (`Env.WrapGuardG_m182B`, round 7 of `reports/bc3-wC-m179.md`), or is the WRAP inside a
     fold of activated content with (K′) — tested, or (round m192B) derived from the
     kill-good-header route (`Env.crossKilledKept_of_actBot_m192B`) -/
  have hg : Ω.curFrame.bindings.length ≤ π_b.pos → vs[k].ZeroCross_m171C Q ∨
      (vs[k].BoxBorrowIteAlong Q ∧
        Env.CrossAllExposedGood_m176C D Δ Γ₀ Ω root Q₀ T n αs τs vs ηs k f' Q) ∨
      (¬ root.VisibleAlongUpToFolded Q₀ ∧
        Env.CrossKilledKept_m179C D Δ Γ₀ Ω vs[k] f' Q) := fun ho =>
    (hnb ho _ _ hS).imp id fun hGA => hGA.imp
      (fun hG => ⟨hG.1, hG.2 T n αs θ₀ τs vs ηs φ k u f' Ab hK (List.getElem?_eq_getElem hk) hQ hwP⟩)
      (fun hA => ⟨hA.1,
        (hA.2 T n αs θ₀ τs vs ηs φ k u f' Ab hK (List.getElem?_eq_getElem hk) hQ hwP).elim id
          fun hH => Env.crossKilledKept_of_actBot_m192B hD hwfRoot hspine hK hwfK hT hk hk'
            (by rw [hτkeq]; exact hτkwf) hsQ hwP (by rw [hτkeq]; exact hbot)
            (hwff'.weak hD).toBCWF (hre T_d hT hk') hH.1 (hH.2 T_d hT hk')⟩)
  obtain ⟨hreorg, hinv', hto, hhid, hanc'⟩ := hinv.wrapAtDepthF_outerRt hk hget hspine hK hwK
    hwfK hsQ hQ hwP hrt hcwf hforg hcomp hAb hP37
    (fun ho hf =>
      match hg ho with
      | .inl hz => Env.crossGateRows_of_crossAllGood_m172A
          (Env.CrossAllGood_m171C.of_zeroCross hk hz hQ)
      | .inr (.inl hG) => Env.crossGateRows_of_exposedGood_m176C hget hk hK hwK hQ hwP hG.2
          hf.hiddenWf
      | .inr (.inr hA) => Env.PassRowsAt.mono_m182B
          (fun q ⟨P₁, R, hPR, hR, hq, _⟩ => by
            subst hq hPR
            exact ⟨⟨R, by simp⟩, fun h => hR (by simpa using h)⟩)
          (Env.passRowsActFoldKept_m182B hinv hf hget hk hK hwK hQ hwP hA.1 hA.2))
    (fun ho P₁ e T' ℓ α₀ a τ_p_0 τ_p w w' hP₁ hng hr₁ hr₁' hne hah hnp hifhc => by
      rcases hg ho with hz | hG | hA
      · subst hP₁
        obtain ⟨m, hm, hmR⟩ := Read.split hQ
        cases Read.det hm hr₁
        obtain ⟨c, hc, -⟩ := Read.cons_iff.mp hmR
        cases e with
        | deref => exact (hz P₁ T' ℓ α₀ (some a) τ_p_0 τ_p w rfl hr₁).elim
        | var | loan | cycle | bot | field _ | ifThenElse => simp [Value.childAt] at hc
      · have hfrz := (hG.2 P₁ (e :: T') hP₁ (by simp)).2.resolve_left hng vs[k] ℓ α₀ (some a)
          τ_p_0 τ_p w (List.getElem?_eq_getElem hk) hr₁
        exact absurd (Γ₀.frozenLive (hfrz.2 a rfl))
          ((by simpa only [Env.consAnonList_nil] using hinv.hiddenWf :
            Env.HiddenWf Γ₀ Ω).not_live a hah)
      · subst hP₁
        obtain ⟨m, hm, hmR⟩ := Read.split hQ
        cases Read.det hm hr₁
        obtain ⟨c, hc, -⟩ := Read.cons_iff.mp hmR
        cases e with
        | deref =>
            exact (hA.2 P₁ T' ℓ α₀ (some a) τ_p_0 τ_p w w' rfl hr₁ hr₁').2.2.2 a rfl
              (hinv.fksViewHidUnprot_nil_m114D ⟨π_b.pos, Q₀ ++ .field k :: P₁⟩ ℓ α₀ a τ_p_0 τ_p w
                (.base hl (hK.append (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl hr₁)))
                (Env.not_visiblePath_below_folded hget hK (.field k) P₁) hne
                (.inr ⟨List.mem_toFinset.mpr hah, hnp, hifhc⟩))
        | var | loan | cycle | bot | field _ | ifThenElse => simp [Value.childAt] at hc)
  have hew : EnvWrite Ω ⟨π_b.pos, Q₀⟩
      (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs none φ) (Ω.update π_b.pos out) :=
    .base hl hwK rfl
  have hdvp' := hdvp.write_noVisibleBelow hew
    (fun e S h => by
      cases e with
      | var | deref | loan | cycle | bot | field | ifThenElse => exact h.elim)
    (fun _ _ _ _ _ h => by cases h)
  have hlt : out.openMbCount < root.openMbCount := by
    have hb0 : PathElem.bot ∉ Q₀ := fun h => hbu (List.mem_append_left _ h)
    have hbQ : PathElem.bot ∉ Q := fun h =>
      hbu (List.mem_append_right _ (List.mem_cons_of_mem _ h))
    have h1 := hwK.openMbCount_add hK hb0 (Value.FoldedSpineAlong.noVml hspine)
    have h2 := hwP.openMbCount_add hQ hbQ (Value.StructAlong.noVml hsQ)
    have h3 := Values.openMbCount_set (x := f') (List.getElem?_eq_getElem hk)
    have h4 := hR.openMbCount_le hbR (Value.PinAlong.append_left hpa' hKu).noVml
    simp only [Value.openMbCount] at h1 h2 h4
    omega
  have hwAll : Write root (Q₀ ++ .field k :: Q) (.bot (some u) Ab) out :=
    Write.append hK (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl rfl hwP) hwK
  have hfr : Call.Env.FoldPassFramed Ω (Ω.update π_b.pos out) :=
    Call.Env.FoldPassFramed.of_write hget hKu hwAll
      (fun _ h => Call.Env.not_visiblePath_field (p := π_b.pos) (Q := Q₀) (.base hl hK) k Q
        ⟨x, root, hget, h⟩)
      (fun hm => hpa'.var_not_mem (List.mem_append_left _ hm))
      (fun _ _ _ h => Read.bot_var h)
  /- The carry: in the current frame the outer frames are kept; in an outer frame the WRAP is
     zero-crossing (`hnb`) and its whole carry is proved (`Env.FoldPassCarryX.wrapZero_m175A`, round
     m175A: no field of `Env.FoldPassCrossOn`, no row). -/
  have hws : Env.WrapStepAtDepthF D Δ Γ₀ Ω (Ω.update π_b.pos out) :=
    ⟨π_b.pos, x, root, out, Q₀, T, n, αs, θ₀, τs, vs, ηs, none, φ, k, hk, Q, u, Ab, Ab, f',
      hget, hspine, hK, hwK, hwfK, hsQ, hQ, hwP, hbotF, hcA, hcwf, hforg, hcomp, hAb, rfl⟩
  /- round m314A (R4 of `reports/bc3-wI-m311.md`): the crossing record of the move, in an outer
     frame from the three branches of `hg`: zero crossing (vacuous), the gated WRAP ((K1)), the
     WRAP in activated content ((K2): no crossed hidden initial lifetime) -/
  have hwch : Env.WrapCrossHid_m311 D Δ Γ₀ Ω (Ω.update π_b.pos out) := by
    refine ⟨π_b.pos, x, root, out, Q₀, T, n, some (αs, θ₀), τs, vs, ηs, none, φ, k, hk, Q, u, Ab,
      f', hget, hK, hwK, hQ, hwP, fun ho P₁ P₂ ℓ' α₀' α' τ_p_0' τ_p' w₁ w₁' hPe h₁ h₂ => ?_,
      rfl⟩
    rcases hg ho with hz | ⟨-, hG⟩ | ⟨-, hA⟩
    · exact absurd h₁ (hz P₁ P₂ ℓ' α₀' α' τ_p_0' τ_p' w₁ hPe)
    · refine ⟨fun hh₁ => Env.wrapHidKept_of_guard_m311I hk hD hhw hwP (hwff'.weak hD).toBCWF
          ⟨T_d, hT, hk'⟩ hre hG P₁ P₂ ℓ' α₀' α' τ_p_0' τ_p' w₁ w₁' hPe h₁ h₂ (.inl hh₁),
        fun a ha haH ht => Env.wrapHidKept_of_guard_m311I hk hD hhw hwP (hwff'.weak hD).toBCWF
          ⟨T_d, hT, hk'⟩ hre hG P₁ P₂ ℓ' α₀' α' τ_p_0' τ_p' w₁ w₁' hPe h₁ h₂ (.inr ⟨a, ha, haH⟩)
          _ (BC.Ctx.Le.kill_self _ _) ht⟩
    · refine ⟨fun hh₁ => absurd hh₁
          (Env.wrapA_noHidCross_m311I hwP hA P₁ P₂ ℓ' α₀' α' τ_p_0' τ_p' w₁ w₁' hPe h₁ h₂),
        fun a ha _ ht =>
          (hA P₁ P₂ ℓ' α₀' α' τ_p_0' τ_p' w₁ w₁' hPe h₁
            (Write.crossedMutBorrow_m182B (hPe ▸ hwP) h₁ h₂)).2.2.2 a ha ht⟩
  have hcarry : Env.FoldPassCarryOn D Δ Γ₀ A Ω (Ω.update π_b.pos out) := by
    intro _ L Φ hL _ hReach hXrec
    by_cases hcur : π_b.pos < Ω.curFrame.bindings.length
    · exact (Env.FoldPassCarry.of_outFrames_eq (Env.outFrames_update_of_lt Ω _ _ hcur) hhid
        (fun q => by rw [hanc'])).toX hL
    rcases hg (Nat.le_of_not_lt hcur) with hz | ⟨hPB, hgd⟩ | hA
    · exact Env.FoldPassCarryX.wrapZero_m175A hk hD hget hK hwK (hwfk.weak hD)
        (Value.StructAlong.loanSpine Q hsQ)
        (fun P' S y hPS hS' hy => Value.StructAlong.hardInit_strict P' (hPS ▸ hsQ) hS' hy) hQ hwP
        hz hhid hanc'
    /- round m182B: the gated crossing WRAP — its carry reads P3-X at this state (`tuX`) -/
    · have hbotI : ∀ T_d', D.HasTypeDecl T T_d' →
          ∀ (hk'' : k < (T_d'.fieldTypesExists n αs τs (ηs.map some)).length), ∃ A' : BC.Ty,
            BC.Ty.StructAtI (T_d'.fieldTypesExists n αs τs (ηs.map some))[k]
              (PathElems.toBCI Q) (.bot A') := by
        intro T_d' hT'' hk''
        cases hT.unique hT''
        refine ⟨Ab, ?_⟩
        rw [hτkeq, (Value.StructAlong.boxBorrowAlong_m182B hsQ hPB).toBCI_eq,
          PathElems.toBCBB_eq_toBCS]
        exact hbot.toI
      exact Env.FoldPassCarryX.wrapGuarded_m179C hk hD hget hspine hK hwK (hwfk.weak hD) hsQ hPB hQ
        hwP hbotI (hXrec.tuX _ hReach)
        (fun P₁ P₂ ℓ' α₀' α' τ_p_0' τ_p' w' hPe h₁ =>
          (hgd P₁ (.deref :: P₂) hPe (List.cons_ne_nil _ _)).1 vs[k] ℓ' α₀' α' τ_p_0' τ_p' w'
            (List.getElem?_eq_getElem hk) h₁)
        (Env.wrapCrossHAtCT_of_guard_m179C hk hD hhw hwP (hwff'.weak hD).toBCWF ⟨T_d, hT, hk'⟩ hre
          hgd)
        hhid hanc'
    /- round m182B, round 8c: the WRAP inside a fold of activated content. Round m192B: the carry
       at the owed class (`Env.FoldPassCarryX.wrapOwed_m187I`), from (K′) — frozen (tracked)
       crossed borrows included. The killed contexts of `Γ₀.thaw^Ω` and `Γ₀^Ω` are below each
       other; the full form is owed at depth only at a dead borrow (refuted: (K′) makes every
       crossed borrow live) or inside a folded value not hiding `α₀`, which would make `K`'s
       position visible up to folded values (`iterate_visibleUpToFolded_m192B`), against (1).
       The crossed borrows are live, so the outer-forms crossing fact (dead ones) is void. -/
    · obtain ⟨hnvQ, hK'⟩ := hA
      have hle₁ := Env.hctx_le_thaw Γ₀ Ω
      have hle₂ := Env.hctx_thaw_le Γ₀ Ω
      refine Env.FoldPassCarryX.wrapOwed_m187I hk hD hget hK hwK (hwfk.weak hD) hsQ hQ hwP
        (fun d hoff P₁ P₂ ℓ' α₀' α' τ_p_0' τ_p' w₁ w₁' hPe h₁ h₂ b hb ht => ?_)
        (fun P₁ P₂ ℓ' α₀' τ_p_0' τ_p' w₁ w₁' hPe h₁ h₂ _ _ _ _ => ?_) hhid hanc'
      · obtain ⟨-, ⟨a, rfl⟩, h0, hva⟩ := hK' P₁ P₂ ℓ' α₀' α' τ_p_0' τ_p' w₁ w₁' hPe h₁
          (Write.crossedMutBorrow_m182B (hPe ▸ hwP) h₁ h₂)
        rcases hb with ⟨-, -, ⟨rfl, hc | ⟨S, hS⟩⟩ | ⟨rfl, -⟩⟩ | ⟨a', ha', rfl, -⟩
        · cases hc
        · exact absurd (Env.InsideFoldedNotHiding.iterate_visibleUpToFolded_m192B hget
            (by rw [Call.Env.outOffset_succ_iterate] at hoff; omega) hK hS) hnvQ
        · exact HasType.mono (hle₁.kill (some α₀')) (h0 (HasType.mono (hle₂.kill (some α₀')) ht))
        · exact HasType.mono (hle₁.kill (some a')) (hva a' ha' (HasType.mono (hle₂.kill (some a')) ht))
      · obtain ⟨-, ⟨a, ha⟩, -⟩ := hK' P₁ P₂ ℓ' α₀' none τ_p_0' τ_p' w₁ w₁' hPe h₁
          (Write.crossedMutBorrow_m182B (hPe ▸ hwP) h₁ h₂)
        cases ha
  /- round m500A (R10.3, the ∅-alternative): under R10.3 the field is typed at `∅`; the same
     replacement at the field type's `⊥` re-checks the new field at `∅` (R10.3 kept), unless a
     crossed mutable borrow is related at `∅` only by Dead-Right (`Env.DRAtEmptyAt_m500A`): then
     the pass takes DEAD-RIGHT-F of that crossing instead (`fold_pass_wrapSelFF_m500A`) -/
  have hffw : Env.FoldedFieldsAtEmpty D Δ Γ₀ [] Ω →
      Env.FoldedFieldsAtEmpty D Δ Γ₀ [] (Ω.update π_b.pos out) ∨
        Env.DRAtEmptyAt_m500A D Δ Γ₀ Ω π_b.pos := by
    intro hff
    have hsub0 : BC.Subtype D Δ.toBC (Env.hctx Γ₀ Ω) ∅ vs[k].toBC τk := by
      have hroot := (Value.FFAR_iff_children.mp (hff.read_m487A hget hK)).1
      have h := hroot αs θ₀ T_d rfl rfl hT k hk hk'
      rw [BC.LftCtx.kill_eq_of_dead (.emptyDead rfl), hτkeq] at h
      exact h
    rcases BC.Subtype.replace_botAt_or_deadRight hD hsub0 hfwf hτkwf
        (by simpa only [Value.toBC] using Write.toBC_replaceAt_struct Q hsQ hQ hwP) hbot hcA with
      h0 | hdr
    · refine .inl (Env.StepFF_m490B.ff (.inl ⟨π_b.pos, .named x, root, out, Q₀, T, n, αs, θ₀, τs,
        vs, ηs, none, φ, k, hk, Q, u, .bot (some u) Ab, f', hget, hK, hwK,
        Value.StructAlong.loanSpine Q hsQ, hQ, hwP, fun h => by simpa only [Value.FFAR] using h,
        fun T_d' hT'' hk'' => ?_, rfl⟩) hff
        (Env.hctx_congr (fun a => by rw [hhid]) (fun q => by rw [hanc'])))
      cases hT.unique hT''
      rw [BC.LftCtx.kill_eq_of_dead (.emptyDead rfl), hτkeq]
      exact h0
    · exact .inr ⟨x, root, Q₀, T, n, αs, θ₀, τs, vs, ηs, φ, k, hk, Q, T_d, hT, hk', hget, hspine,
        hK, hsQ, by rw [hτkeq]; exact hdr⟩
  exact ⟨Ω.update π_b.pos out, ⟨hreorg, hinv', hto, hdvp', hhid, fun q => by rw [hanc'], hfr,
    hcarry, .single_move ⟨hreorg, hinv', hto, hdvp', hhid, fun q => by rw [hanc'], hfr⟩
      (.wrap hws hwch), Env.ffOrBS_m533B hinv'⟩, Env.openMbCount_update_lt hget hlt,
    ⟨⟨π_b.pos, Q₀ ++ .field k :: Q⟩, u, _, .base hl hKu, .base hl hwAll rfl, .inl ⟨Ab, rfl⟩⟩, hffw⟩

/-- **The WRAP branch of the pass** (round m172A, port of m171C's kernel-checked
    `fold_pass_wrap_select_m171C`): the selection is all `fold_pass_wrap` needs. -/
theorem fold_pass_wrap_select_m171C {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx}
    {A : Lifetime → Prop} {Ω : Env} (hinv : Env.SimInvariant D Δ Γ₀ [] Ω)
    (hdvp : Env.DeadVisiblePinnedP A Ω)
    {π_b : Path} {x : String} {root : Value} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
    {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hget : Ω.bindings[π_b.pos]? = some (.named x, root))
    (hrr : Read root π_b.projs (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) (hpa : root.PinAlong π_b.projs)
    (hsel : Env.WrapSelect_m171C D Δ Γ₀ Ω root π_b) :
    ∃ Ω', Env.FoldPassStep D Δ Γ₀ A Ω Ω' ∧ Ω'.openMbCount < Ω.openMbCount ∧ Env.RlKept Ω Ω' ∧
      (Env.FoldedFieldsAtEmpty D Δ Γ₀ [] Ω → Env.FoldedFieldsAtEmpty D Δ Γ₀ [] Ω' ∨
        Env.DRAtEmptyAt_m500A D Δ Γ₀ Ω π_b.pos) := by
  rcases hsel with ⟨Q₀, hreg⟩ | ⟨hcur, Q₀, hreg⟩ | ⟨Q₀, hreg⟩
  · exact fold_pass_wrap hinv hdvp hget hrr hpa hreg fun _ _ _ hz => .inl hz
  · exact fold_pass_wrap hinv hdvp hget hrr hpa hreg fun ho =>
      absurd ho (Nat.not_le_of_lt hcur)
  · exact fold_pass_wrap hinv hdvp hget hrr hpa hreg fun _ _ _ hG => .inr (.inl hG)

/-- **The WRAP inside a fold of activated content** (round m182B, round 8c of
    `reports/bc3-wC-m179.md`, class A2): the selection `Env.WrapSelectA_m182B` is all
    `fold_pass_wrap` needs (stored rows by `Env.passRowsActFoldKept_m182B`, carry by
    `Env.FoldPassCarryX.wrapOwed_m187I` since round m192B). -/
theorem fold_pass_wrap_act_m182B {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx}
    {A : Lifetime → Prop} {Ω : Env} (hinv : Env.SimInvariant D Δ Γ₀ [] Ω)
    (hdvp : Env.DeadVisiblePinnedP A Ω)
    {π_b : Path} {x : String} {root : Value} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
    {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hget : Ω.bindings[π_b.pos]? = some (.named x, root))
    (hrr : Read root π_b.projs (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) (hpa : root.PinAlong π_b.projs)
    (hsel : Env.WrapSelectA_m182B D Δ Γ₀ Ω root π_b) :
    ∃ Ω', Env.FoldPassStep D Δ Γ₀ A Ω Ω' ∧ Ω'.openMbCount < Ω.openMbCount ∧ Env.RlKept Ω Ω' ∧
      (Env.FoldedFieldsAtEmpty D Δ Γ₀ [] Ω → Env.FoldedFieldsAtEmpty D Δ Γ₀ [] Ω' ∨
        Env.DRAtEmptyAt_m500A D Δ Γ₀ Ω π_b.pos) := by
  obtain ⟨Q₀, hreg⟩ := hsel
  exact fold_pass_wrap hinv hdvp hget hrr hpa hreg fun _ _ _ hA => .inr (.inr hA)

/-- Proof-only (round m521B): **the R10.3 premise of a tested leaf wrap** — under R10.3, every leaf
    wrap of the candidate's shape (`Env.WrapSelectL_m195B`) has its new field typed at `∅`. The
    dispatcher proves it (`Env.ffIdxFree_m521B`: carried, or an R10.3-keeping alternative). -/
def Env.WrapSelectLFF_m521B (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ₀ : BC.LftCtx) (Ω : Env)
    (root : Value) (π_b : Path) : Prop :=
  Env.FoldedFieldsAtEmpty D Δ Γ₀ [] Ω →
  ∀ (Q₀ W R₁ R₂ : PathElems) (k : Nat) (T : String) (n : Nat) (αs : List (Option Lifetime))
    (θ₀ : BC.Ty) (τs : List BC.Ty) (vs : List Value) (ηs : List Lifetime) (φ : Bool)
    (f c v : Value) (τ_b : BC.Ty) (f' : Value),
    π_b.projs = Q₀ ++ .field k :: (W ++ (R₁ ++ R₂)) →
    Read root Q₀ (.adt T n false (some (αs, θ₀)) τs vs ηs none φ) → vs[k]? = some f →
    f.StructAlong W → Read f W c → Write f W (.bot (some c) τ_b) f' →
    Env.WrapLeafTest_m195B D Δ Γ₀ Ω root Q₀ T n αs τs ηs k c τ_b f f' W →
    ∀ T_d, D.HasTypeDecl T T_d →
      ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
        BC.Subtype D Δ.toBC (Env.hctx Γ₀ Ω) ∅ f'.toBC (T_d.fieldTypesExists n αs τs (ηs.map some))[k]

/-- **FOLD-LEAF: the tested leaf WRAP inside a fold container** (round m195B, round 4′ of
    `reports/bc3-wI-m190.md`): at a candidate of the prefix search `Env.WrapSelectL_m195B` (a node
    `c` at a structural prefix `W` of the subject's path inside the field `k` of a folded value,
    the subject below it along a forget-recursion path, the write `c ↦ ⊥(c)` passing the leaf tests),
    the `⊥`-wrap is a step of the pass, in any frame, lowering `openMbCount`. Everything is proved
    from the branch condition, reusing the proved kits:
    - `Reorg` and full `sim_inv`: `Env.SimInvariant.wrapAtDepthF_outerRt` (path-generic) with the
      field retyping = the tested re-check (R), the wrapped node's well-formedness from the folded
      value's (`Value.WellFormed.read_at_spine`), its forgettability and compatibility tested, no
      hard initial lifetime at `c` (`Value.ForgetRecAlong.hardInitLfts_eq_m169A`);
    - stored rows at the crossed positions: `Env.passRowsOwedKept_m192B`, (K) at the stored owed
      class being an instance of the tested every-context (K);
    - caller carry: `Env.FoldPassCarryX.wrapOwed_m187I` with `Call.Env.CrossOwedKeptCarry_m187I.of_kept`
      (every family, no P3) and the dead-borrow crossing fact from the same (K);
    - the move `Env.FoldPassMove.wrapLeaf` (P3-X and the anchor carry as the other fold-class
      `⊥`-writes). No row beyond those `Env.SimInvariant.wrapAtDepthF_outerRt` already reads. -/
theorem fold_pass_wrapLeaf_m195B {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx}
    {A : Lifetime → Prop} {Ω : Env} (hinv : Env.SimInvariant D Δ Γ₀ [] Ω)
    (hdvp : Env.DeadVisiblePinnedP A Ω)
    {π_b : Path} {x : String} {root : Value} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
    {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hget : Ω.bindings[π_b.pos]? = some (.named x, root))
    (hrr : Read root π_b.projs (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) (hpa : root.PinAlong π_b.projs)
    (hsel : Env.WrapSelectL_m195B D Δ Γ₀ Ω root π_b) :
    ∃ Ω', Env.FoldPassStep D Δ Γ₀ A Ω Ω' ∧ Ω'.openMbCount < Ω.openMbCount ∧ Env.RlKept Ω Ω' ∧
      (Env.WrapSelectLFF_m521B D Δ Γ₀ Ω root π_b →
        Env.FoldedFieldsAtEmpty D Δ Γ₀ [] Ω → Env.FoldedFieldsAtEmpty D Δ Γ₀ [] Ω') := by
  obtain ⟨Q₀, W, R₁, R₂, k, T, n, αs, θ₀, τs, vs, ηs, φ, f, c, v, τ_b, f', hP, hK, hf, hsW, hW,
    hsR, hRv, hv, hwP, hcomp, hτb, hforg, hre, hkept⟩ := hsel
  have hLFF₀ : Env.WrapSelectLFF_m521B D Δ Γ₀ Ω root π_b →
      Env.FoldedFieldsAtEmpty D Δ Γ₀ [] Ω → ∀ T_d, D.HasTypeDecl T T_d →
        ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
          BC.Subtype D Δ.toBC (Env.hctx Γ₀ Ω) ∅ f'.toBC
            (T_d.fieldTypesExists n αs τs (ηs.map some))[k] := fun hL hff =>
    hL hff Q₀ W R₁ R₂ k T n αs θ₀ τs vs ηs φ f c v τ_b f' hP hK hf hsW hW hwP
      ⟨hcomp, hτb, hforg, hre, hkept⟩
  have hcons : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
  have hwf : Env.WellFormedAndLive D Δ Γ₀ Ω := hcons ▸ hinv.core.wellFormedAndLive
  have hD : D.WellFormed := hwf.declsWf
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hl : Ω.lookup π_b.pos = some root := by simp [Env.lookup, hget]
  have hwfRoot := hwf.bindingsWf _ hmem
  rw [hP] at hrr hpa
  have hspine : root.FoldedSpineAlong Q₀ :=
    Value.PinAlong.foldedSpine Q₀ (Value.PinAlong.prefix_of_append Q₀ hpa)
  have hwfK := Value.WellFormed.read_at_spine hK hwfRoot hspine
  obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.mp hf
  have hwfK₀ := hwfK
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hvs, -⟩ := hwfK₀
  have hwfk := Values.WellFormed.get hvs k hk
  have hKf : Read root (Q₀ ++ [.field k]) vs[k] :=
    hK.append (Read.cons_iff.mpr ⟨vs[k], by simp [Value.childAt, hk], .base rfl rfl⟩)
  have hKc : Read root (Q₀ ++ .field k :: W) c := by
    have h := hKf.append hW
    simpa using h
  have hr' : Read root ((Q₀ ++ .field k :: W) ++ (R₁ ++ R₂)) (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) := by
    simpa using hrr
  have hpa' : root.PinAlong ((Q₀ ++ .field k :: W) ++ (R₁ ++ R₂)) := by simpa using hpa
  obtain ⟨c', hc', hR⟩ := Read.split hr'
  cases Read.det hc' hKc
  /- the end point `v` of the forget-rec part is the subject or a folded value -/
  have hvshape : (∃ ℓ' α₀' α' τ_p_0' τ_p' w', v = .mutBorrow ℓ' α₀' α' τ_p_0' τ_p' w') ∨
      ∃ T' n' h' τs' vs' ηs' ζ' φ', v = .adt T' n' false h' τs' vs' ηs' ζ' φ' := by
    rcases hv with rfl | hadt
    · rw [List.append_nil] at hR
      exact .inl ⟨_, _, _, _, _, _, Read.det hRv hR⟩
    · exact .inr hadt
  have hKspine : (Value.adt T n false (some (αs, θ₀)) τs vs ηs none φ).FoldedSpineAlong
      (.field k :: W) :=
    ⟨vs[k], List.getElem?_eq_getElem hk, Value.StructAlong.foldedSpine W hsW⟩
  have hcwf := Value.WellFormed.read_at_spine
    (Read.cons_iff.mpr ⟨vs[k], by simp [Value.childAt, hk], hW⟩) hwfK hKspine
  simp only [Value.alphaAt, List.getElem?_eq_getElem hk] at hcwf
  have hbotFree : PathElem.bot ∉ (Q₀ ++ .field k :: W) ++ (R₁ ++ R₂) := hpa'.bot_not_mem
  have hbu : PathElem.bot ∉ Q₀ ++ .field k :: W := fun h => hbotFree (List.mem_append_left _ h)
  have hbR : PathElem.bot ∉ R₁ ++ R₂ := fun h => hbotFree (List.mem_append_right _ h)
  have hP37 : vs[k].ForgetFreeAlong W →
      ∀ a ∈ c.hardInitLfts, a ∈ Γ₀.frozen ∨ a ∈ Ω.hidden := by
    intro _ a ha
    rw [hsR.hardInitLfts_eq_m169A hRv hvshape] at ha
    simp at ha
  obtain ⟨out, hwK⟩ :=
    read_write_exists hK (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs none φ)
  have hkill : (Env.hctx Γ₀ Ω).killOpt none = Env.hctx Γ₀ Ω :=
    BC.LftCtx.kill_eq_of_dead (.emptyDead rfl)
  /- (R): the field retyping is the tested re-check -/
  have hrt : ∀ T_d', D.HasTypeDecl T T_d' →
      ∀ (hk'' : k < (T_d'.fieldTypesExists n αs τs (ηs.map some)).length),
        BC.Subtype D Δ.toBC ((Env.hctx Γ₀ Ω).killOpt none)
          (Value.alphaAt (Env.hctx Γ₀ Ω) ∅ root Q₀) vs[k].toBC
          (T_d'.fieldTypesExists n αs τs (ηs.map some))[k] →
        BC.Subtype D Δ.toBC ((Env.hctx Γ₀ Ω).killOpt none)
          (Value.alphaAt (Env.hctx Γ₀ Ω) ∅ root Q₀) f'.toBC
          (T_d'.fieldTypesExists n αs τs (ηs.map some))[k] := by
    intro T_d' hT'' hk'' _
    rw [hkill]
    exact hre T_d' hT'' hk''
  /- (K): every crossed borrow kept in every context, in the forms the kits take -/
  have hkW : ∀ (P₁ P₂ : PathElems) (ℓ' : LoanId) (α₀' : Lifetime) (α' : Option Lifetime)
      (τ_p_0' τ_p' : BC.Ty) (w₁ w₁' : Value), W = P₁ ++ .deref :: P₂ →
      Read vs[k] P₁ (.mutBorrow ℓ' α₀' α' τ_p_0' τ_p' w₁) →
      Write w₁ P₂ (.bot (some c) τ_b) w₁' →
      ∀ G : BC.LftCtx, HasType D Δ G ∅ w₁ τ_p' → HasType D Δ G ∅ w₁' τ_p' :=
    fun P₁ P₂ ℓ' α₀' α' τ_p_0' τ_p' w₁ w₁' hPe h₁ h₂ =>
      hkept P₁ P₂ ℓ' α₀' α' τ_p_0' τ_p' w₁ w₁' hPe h₁
        (Write.crossedMutBorrow_m182B (hPe ▸ hwP) h₁ h₂)
  obtain ⟨hreorg, hinv', hto, hhid, hanc'⟩ := hinv.wrapAtDepthF_outerRt hk hget hspine hK hwK
    hwfK hsW hW hwP hrt hcwf hforg hcomp hτb hP37
    (fun _ hf =>
      Env.PassRowsAt.mono_m182B
        (fun q ⟨P₁, R, hPR, hR, hq, _⟩ => by
          subst hq hPR
          exact ⟨⟨R, by simp⟩, fun h => hR (by simpa using h)⟩)
        (Env.passRowsOwedKept_m192B hinv hf hget hk hK hwK hW hwP
          fun P₁ P₂ ℓ' α₀' α' τ_p_0' τ_p' w₁ w₁' hPe h₁ h₂ _ _ =>
            hkept P₁ P₂ ℓ' α₀' α' τ_p_0' τ_p' w₁ w₁' hPe h₁ h₂ _))
    (fun _ P₁ e T' ℓ α₀ a τ_p_0 τ_p w w' hP₁ _ hr₁ hr₁' hne hah hnp hifhc => by
      subst hP₁
      obtain ⟨m, hm, hmR⟩ := Read.split hW
      cases Read.det hm hr₁
      obtain ⟨d, hd, -⟩ := Read.cons_iff.mp hmR
      cases e with
      | deref =>
          exact hkept P₁ T' ℓ α₀ (some a) τ_p_0 τ_p w w' rfl hr₁ hr₁'
            ((Env.hctx Γ₀ Ω).killOpt (some a))
            (hinv.fksViewHidUnprot_nil_m114D ⟨π_b.pos, Q₀ ++ .field k :: P₁⟩ ℓ α₀ a τ_p_0 τ_p w
              (.base hl (hK.append (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl hr₁)))
              (Env.not_visiblePath_below_folded hget hK (.field k) P₁) hne
              (.inr ⟨List.mem_toFinset.mpr hah, hnp, hifhc⟩))
      | var | loan | cycle | bot | field _ | ifThenElse => simp [Value.childAt] at hd)
  have hew : EnvWrite Ω ⟨π_b.pos, Q₀⟩
      (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs none φ) (Ω.update π_b.pos out) :=
    .base hl hwK rfl
  have hdvp' := hdvp.write_noVisibleBelow hew
    (fun e S h => by
      cases e with
      | var | deref | loan | cycle | bot | field | ifThenElse => exact h.elim)
    (fun _ _ _ _ _ h => by cases h)
  have hlt : out.openMbCount < root.openMbCount := by
    have hb0 : PathElem.bot ∉ Q₀ := fun h => hbu (List.mem_append_left _ h)
    have hbW : PathElem.bot ∉ W := fun h =>
      hbu (List.mem_append_right _ (List.mem_cons_of_mem _ h))
    have h1 := hwK.openMbCount_add hK hb0 (Value.FoldedSpineAlong.noVml hspine)
    have h2 := hwP.openMbCount_add hW hbW (Value.StructAlong.noVml hsW)
    have h3 := Values.openMbCount_set (x := f') (List.getElem?_eq_getElem hk)
    have h4 := hR.openMbCount_le hbR (Value.PinAlong.append_left hpa' hKc).noVml
    simp only [Value.openMbCount] at h1 h2 h4
    omega
  have hwAll : Write root (Q₀ ++ .field k :: W) (.bot (some c) τ_b) out :=
    Write.append hK (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl rfl hwP) hwK
  have hfr : Call.Env.FoldPassFramed Ω (Ω.update π_b.pos out) :=
    Call.Env.FoldPassFramed.of_write hget hKc hwAll
      (fun _ h => Call.Env.not_visiblePath_field (p := π_b.pos) (Q := Q₀) (.base hl hK) k W
        ⟨x, root, hget, h⟩)
      (fun hm => hpa'.var_not_mem (List.mem_append_left _ hm))
      (fun _ _ _ h => Read.bot_var h)
  have hws : Env.WrapStepLeaf_m195B D Δ Γ₀ Ω (Ω.update π_b.pos out) :=
    ⟨π_b.pos, x, root, out, Q₀, T, n, αs, θ₀, τs, vs, ηs, φ, k, hk, W, c, τ_b, f', hget, hspine,
      hK, hwK, hsW, hW, hwP, ⟨hcomp, hτb, hforg, hre, hkept⟩, rfl⟩
  /- The carry: in the current frame the outer frames are kept; in an outer frame the carry at the
     owed class of every family (`Env.FoldPassCarryX.wrapOwed_m187I`), from the every-context (K) -/
  have hcarry : Env.FoldPassCarryOn D Δ Γ₀ A Ω (Ω.update π_b.pos out) := by
    intro _ L Φ hL _ _ _
    by_cases hcur : π_b.pos < Ω.curFrame.bindings.length
    · exact (Env.FoldPassCarry.of_outFrames_eq (Env.outFrames_update_of_lt Ω _ _ hcur) hhid
        (fun q => by rw [hanc'])).toX hL
    exact Env.FoldPassCarryX.wrapOwed_m187I hk hD hget hK hwK (hwfk.weak hD) hsW hW hwP
      (Call.Env.CrossOwedKeptCarry_m187I.of_kept hkW)
      (fun P₁ P₂ ℓ' α₀' τ_p_0' τ_p' w₁ w₁' hPe h₁ h₂ _ G _ =>
        hkW P₁ P₂ ℓ' α₀' none τ_p_0' τ_p' w₁ w₁' hPe h₁ h₂ G)
      hhid hanc'
  have hst : Env.FoldPassStep D Δ Γ₀ A Ω (Ω.update π_b.pos out) :=
    ⟨hreorg, hinv', hto, hdvp', hhid, fun q => by rw [hanc'], hfr,
      hcarry, .single_move ⟨hreorg, hinv', hto, hdvp', hhid, fun q => by rw [hanc'], hfr⟩
        (.wrapLeaf hws), Env.ffOrBS_m533B hinv'⟩
  refine ⟨Ω.update π_b.pos out, hst, Env.openMbCount_update_lt hget hlt,
    ⟨⟨π_b.pos, Q₀ ++ .field k :: W⟩, c, _, .base hl hKc, .base hl hwAll rfl, .inl ⟨τ_b, rfl⟩⟩,
    fun hL hff => hst.ff_m500A (Env.stepFF_of_write_m493B hk hget hK
      (Value.StructAlong.loanSpine W hsW) hW hwAll rfl (fun h => by simpa only [Value.FFAR] using h)
      fun f'' hw'' T_d hT hk' => ?_) hff⟩
  cases Write.det hw'' hwP
  rw [hkill]
  exact hLFF₀ hL hff T_d hT hk'

/-- **The zero-crossing `⊥` leaf at depth along a LOAN SPINE keeps the full `sim_inv`, in any
    frame** (round m180B; m174C's round 3b, m176C's round 8a): `Env.SimInvariant.wrapAtDepthF_outerRt`
    with the structural path generalized to a loan spine (`Value.LoanSpineAlong false`: fake /
    shared / reserved loans and conditionals on the way), the nodes strictly above the wrapped
    node `c` without a hard initial lifetime (`hstrict`). The `Reorg` and `Env.RetargetFacts` come
    from lemma (j) (`Env.RetargetFacts.fieldRewrite_m174C`): the new field is an LLBCα subtype of
    the old one by `Subtype.write_spine` (loan-spine congruences, `Subtype.bot_wrap` at the leaf),
    `outer_revealed_covered` by `Env.OuterRevealedCovered.walk` along the spine's walk
    (`Value.walkTree_writeAt_spine`: the crossed nodes have no hard initial lifetime but `c`, P37
    for `c` is `hP37`). The rest is `Env.SimInvariant.wrapAtDepthF_outerRt`'s assembly, path-generic:
    the borrows off the write path and below the new `⊥` are kept, the crossed positions pass
    their gates vacuously (zero crossing, `Env.CrossAllGood_m171C.of_zeroCross`), the landing
    clauses by `Env.LoansLandedOuter.update_deadEnd_m98I`. No row beyond those of
    `Env.RetargetFacts.simInvariantKept`'s defaults (as `Env.SimInvariant.wrapAtDepthF_outerRt`). -/
theorem Env.SimInvariant.wrapAtDepthF_outerRtL_m180B {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω : Env} (hinv : Env.SimInvariant D Δ Γ [] Ω) {i : Nat} {x : String}
    {root out : Value} {Q : PathElems} {T : String} {n : Nat} {αs : List (Option Lifetime)}
    {θ₀ : BC.Ty} {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime}
    {φ : Bool} {k : Nat} (hk : k < vs.length) {P : PathElems} {c : Value} {τ_b : BC.Ty}
    {f' : Value} (hget : Ω.bindings[i]? = some (.named x, root))
    (hQ : root.FoldedSpineAlong Q)
    (hrK : Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ))
    (hwK : Write root Q (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ) out)
    (hwfK : (Value.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ).WellFormed D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q))
    (hP : vs[k].LoanSpineAlong false P)
    (hstrict : ∀ P' S y, P = P' ++ S → S ≠ [] → Read vs[k] P' y → y.hardInitLfts = ∅)
    (hrc : Read vs[k] P c) (hwP : Write vs[k] P (.bot (some c) τ_b) f')
    (hrt : ∀ T_d, D.HasTypeDecl T T_d →
      ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
        BC.Subtype D Δ.toBC ((Env.hctx Γ Ω).killOpt ζ) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q)
          vs[k].toBC (T_d.fieldTypesExists n αs τs (ηs.map some))[k] →
        BC.Subtype D Δ.toBC ((Env.hctx Γ Ω).killOpt ζ) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q)
          f'.toBC (T_d.fieldTypesExists n αs τs (ηs.map some))[k])
    (hcwf : c.WellFormed D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) vs[k] P))
    (hforg : Forgettable D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) vs[k] P) false c)
    (hcomp : CompatType D c τ_b) (hτb : BC.Ty.WellFormed D Δ.toBC τ_b)
    (hP37 : vs[k].ForgetFreeAlong P → ∀ a ∈ c.hardInitLfts, a ∈ Γ.frozen ∨ a ∈ Ω.hidden)
    (hz : vs[k].ZeroCross_m171C P) :
    Reorg D Δ Γ Ω Γ (Ω.update i out) ∧ Env.SimInvariant D Δ Γ [] (Ω.update i out) ∧
      (Ω.update i out).toBC = Ω.toBC ∧ (Ω.update i out).hidden = Ω.hidden ∧
      (Ω.update i out).anchors = Ω.anchors := by
  /- the folded value is unanchored (`hidden_wf`) -/
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hhw : Env.HiddenWf Γ Ω := by simpa [Env.consAnonList] using hinv.hiddenWf
  obtain ⟨rfl, -⟩ : ζ = none ∧ _ := hrK.anchorsHidden
    (Value.FoldedSpineAlong.bot_not_mem_tuD hQ) (hhw.2.2.2 _ _ hmem)
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    have h' : Env.WellFormedAndLive D Δ Γ (Env.consAnonList [] Ω) := hinv.core.wellFormedAndLive
    simpa [Env.consAnonList] using h'
  have hD : D.WellFormed := hwf.declsWf
  have hkill : (Env.hctx Γ Ω).killOpt none = Env.hctx Γ Ω :=
    BC.LftCtx.kill_eq_of_dead (.emptyDead rfl)
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hrf : EnvRead Ω ⟨i, Q ++ [.field k]⟩ vs[k] :=
    EnvRead.append (EnvRead.base (π := ⟨i, Q⟩) hl hrK)
      (Read.cons_iff.mpr ⟨vs[k], by simp [Value.childAt, hk], .base rfl rfl⟩)
  have hHLf : vs[k].HiddenLive (Env.hctx Γ Ω) := fun η hη =>
    (Env.hctx_live_mem_iff Γ Ω η).mpr (.inr (hrf.hidden_subset η hη))
  /- the new field: an LLBCα subtype of the old one along the loan spine, well formed, typed at
     the field type (as in `Env.wrapAtDepthF_reorg`, `Subtype.write_spine` for
     `Subtype.write_struct`) -/
  obtain ⟨hwff, hfield⟩ := hwfK.foldedField hk
  have hsubf : ∀ Λ', Ω.loanSet ⊆ Λ' → Subtype D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) Λ' vs[k] f' := fun Λ' hΛ' =>
    Subtype.write_spine hD P hP (fun h _ => by cases h) hwff hrc hwP
      (hrf.loanSet_subset.trans hΛ') fun Λ'' _ => Subtype.bot_wrap hforg hcomp Λ''
  have hwff' : f'.WellFormed D Δ (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) :=
    hwP.wellFormed_strict hwff (hwff.subtype (hHL := hHLf) hD (hsubf _ subset_rfl))
      (by unfold Value.WellFormed; exact ⟨hforg, hcomp, hcwf, hτb⟩)
  have hfty : ∀ T_d, D.HasTypeDecl T T_d →
      ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
        BC.Compat D f'.toBC (T_d.fieldTypesExists n αs τs (ηs.map some))[k] ∧
        BC.Subtype D Δ.toBC ((Env.hctx Γ Ω).killOpt none) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q)
          f'.toBC (T_d.fieldTypesExists n αs τs (ηs.map some))[k] := by
    intro T_d hT hk'
    obtain ⟨hcf, htf⟩ := hfield T_d hT hk'
    exact ⟨.trans (BC.Compat.symm
      (Subtype.weak_compat (hsubf _ subset_rfl) hD (hwff.weak hD)).2) hcf,
      hrt T_d hT hk' htf⟩
  obtain ⟨hwfK', -⟩ := Value.WellFormed.replaceFoldedField (Λ := Ω.loanSet) hwfK hk hfty hwff'
    hsubf
  /- `outer_revealed_covered` along the spine's walk -/
  have hctK : (Value.adt T n false (some (αs, θ₀)) τs vs ηs none φ).IsContentContainer := by
    simp [Value.IsContentContainer]
  have hKc : (Value.adt T n false (some (αs, θ₀)) τs vs ηs none φ).childAt (.field k) =
      some vs[k] := by simp [Value.childAt, hk]
  have hwe : Write root (Q ++ [.field k]) f' out :=
    Write.append hrK (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl rfl (.base rfl rfl)) hwK
  have hleaf : Nonempty {t : Value.WalkTree c (.bot (some c) τ_b) // t.SpineGood []} :=
    ⟨⟨.wrapBot τ_b (.same _), Value.WalkTree.WrapGood.spineGood fun P' y hcr hy => by
      cases hcr with
      | wrapBot hcr' => exact Value.WalkTree.wrapGood_same P' y hcr' hy
      | wrapBotSelf => exact .inr rfl⟩⟩
  obtain ⟨⟨t, ht⟩⟩ := Value.walkTree_writeAt_spine hleaf P hP hrc hwP
  have horcF : (Ω.update i out).outFrames ≠ Ω.outFrames → (Ω.update i out).hidden = Ω.hidden →
      Env.hctx Γ (Ω.update i out) = Env.hctx Γ Ω →
      Env.OuterRevealedCovered D Δ Γ (Ω.update i out) := fun _ hh hW => by
    refine Env.OuterRevealedCovered.walk hinv.toCore.outerRevealedCovered hwf hhw hl hrK hctK hKc
      hwe t (fun P' y hcr hy hff a ha' => ?_) (fun a => by rw [hh]) hW
    rcases ht P' y hcr hy with h0 | ⟨S, hS⟩
    · rw [h0] at ha'
      exact absurd ha' (Finset.notMem_empty a)
    · by_cases hSn : S = []
      · subst hSn
        rw [List.append_nil] at hS
        subst hS
        cases Read.det hy hrc
        exact hP37 hff a ha'
      · rw [hstrict P' S y hS hSn hy] at ha'
        exact absurd ha' (Finset.notMem_empty a)
  obtain ⟨hr, hf, hto, -, ha, -, -⟩ := Env.RetargetFacts.fieldRewrite_m174C hinv.toCore hk hget
    hQ hrK hwK hwfK hwfK' (hsubf _ subset_rfl)
    (fun h => h.write hwP (by simp only [Value.AllValidLifetimes]; exact h.read hrc))
    (fun {_} => hwP.anchors_of_anchors hrc ⟨fun _ => trivial, id⟩) (hwP.resKept_wrap hrc) horcF
  /- the write path `Q ++ .field k :: P`: the borrows off it and below the new `⊥` are kept;
     the crossed positions pass their gates vacuously (zero crossing) -/
  have hwAll : Write root (Q ++ .field k :: P) (.bot (some c) τ_b) out :=
    Write.append hrK (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl rfl hwP) hwK
  have hr₀ : EnvRead Ω ⟨i, Q ++ .field k :: P⟩ c :=
    .base hl (hrK.append (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl hrc))
  have hew : EnvWrite Ω ⟨i, Q ++ .field k :: P⟩ (.bot (some c) τ_b) (Ω.update i out) :=
    .base hl hwAll rfl
  have hTd : ∃ T_d, D.HasTypeDecl T T_d ∧
      k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length := by
    have hwfK'' := hwfK
    obtain ⟨T_d, hT, -, -, -, -, -, -, hlen, -⟩ := hwfK''
    simp only [Bool.false_eq_true, if_false, Option.map_some, Option.getD_some] at hlen
    exact ⟨T_d, hT, hlen ▸ hk⟩
  have hre : ∀ T_d, D.HasTypeDecl T T_d →
      ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
        BC.Subtype D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q)
          f'.toBC (T_d.fieldTypesExists n αs τs (ηs.map some))[k] := fun T_d hT hk' => by
    have h' := (hfty T_d hT hk').2
    rwa [hkill] at h'
  refine ⟨hr, hf.simInvariantKept hinv (Env.update_rest hget out)
    (fun q => Env.PassCrossedAt (Q ++ .field k :: P) q ∨
      (false = true ∧ ∃ e S, q = (Q ++ .field k :: P) ++ e :: S))
    (Env.update_keptFrom_pass hget hwAll
      (fun q => false = true ∧ ∃ e S, q = (Q ++ .field k :: P) ++ e :: S)
      fun e S _ _ _ _ _ _ _ hrd => ?_)
    (fun _ => Env.PassRowsAt.union Env.passCrossed_split_m144A
      (hf.passCrossed_m144A hinv hget hk hrK hwK hrc hwP (hwff'.weak hD).toBCWF hre hTd
        (Env.crossGateRows_of_crossAllGood_m172A (Env.CrossAllGood_m171C.of_zeroCross hk hz hrc))
        fun _ _ _ _ _ _ _ h => by cases h).1
      (Env.PassRowsAt.of_node hew.read_written fun _ _ _ _ _ _ h => by cases h))
    (hllf := fun _ => by
      simpa [Env.consAnonList] using Env.LoansLandedOuter.update_deadEnd_m98I
        (by simpa [Env.consAnonList] using hinv.loansLandedOuter) hget hwAll
        (fun e Y hs => by
          cases e with
          | var | deref | loan | cycle | bot | field | ifThenElse =>
              simp [Value.FoldedSpineAlong] at hs)
        (Value.not_loanAt_tuD (fun _ _ _ _ _ _ he => by cases he)
          (fun _ _ _ _ _ he => by cases he))
        (fun a => by rw [hf.hidden]) (fun p => by rw [hf.bindings.anchors_eq]))
    /- round m200B (plan K2): the promise clause across the `⊥`-wrap, no row
       `Env.SimKitOpen.subtypeRetarget` -/
    (hplf := fun _ => (hinv.outerLanding_botWrap_m193C hr₀ hew (fun a => by rw [hf.hidden])
      (fun p => by rw [hf.bindings.anchors_eq])).2)
    /- round m203A (plan K3): F‴ₕ across the `⊥`-wrap, no row `Env.SimKitOpen.fksVA` -/
    (hfvf := fun _ => hinv.fksField_m203A hk hget hQ hrK hwK
      (Value.LoanSpineAlong.foldedSpine P hP) hrc hwP hf.hidden ha
      (Value.MbFoldBack_m119D.botWrap_m119D.toK_m126D _)
      fun _ P₁ e T' ℓ α₀ a τ_p_0 τ_p w _ hP₁ hr₁ _ _ _ _ _ => by
        subst hP₁
        obtain ⟨m, hm, hmR⟩ := Read.split hrc
        cases Read.det hm hr₁
        obtain ⟨d, hd, -⟩ := Read.cons_iff.mp hmR
        cases e with
        | deref => exact (hz P₁ T' ℓ α₀ (some a) τ_p_0 τ_p w rfl hr₁).elim
        | var | loan | cycle | bot | field _ | ifThenElse => simp [Value.childAt] at hd)
    /- round m248B (R3 of `reports/bc3-wI-m238.md`): `outer_unexposed` across the `⊥`-wrap, a
       leaf write (`Env.MembersUnexposed_m210C.leaf_m248B`) -/
    (houf := fun _ => by
      simpa only [Env.consAnonList_nil] using
        (show Env.MembersUnexposed_m210C D Γ Ω by
          simpa only [Env.consAnonList_nil] using hinv.outerUnexposed).leaf_m248B hget
          (hrK.append (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl hrc)) hwAll
          (fun e Y hs => by cases e <;> simp [Value.FoldedSpineAlong] at hs)
          (fun _ _ _ _ _ _ he => by cases he) (by simp [Value.HoldsLiveRes])
          (fun p => by rw [ha]))
    /- round m354A: `outer_nf_syn` across the leaf write (`Env.OuterNFSyn_m349I.leaf_m354A`) -/
    (hnff := fun _ => by
      simpa only [Env.consAnonList_nil] using
        (show Env.OuterNFSyn_m349I Γ Ω by
          simpa only [Env.consAnonList_nil] using hinv.outerNFSyn).leaf_m354A hget
        (hrK.append (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl hrc)) hwAll
        (fun e Y hs => by
          cases e with
          | var | deref | loan | cycle | bot | field | ifThenElse =>
              simp [Value.FoldedSpineAlong] at hs)
        (Value.noSubjA_of_m402A rfl)
        (Env.frz_sub_of_iff_m367B subset_rfl (fun p => by rw [ha]))
        (Env.chain_sub_of_iff_m354A (fun a => by rw [hf.hidden]) (fun p => by rw [ha])))
    /- round m367B: `outer_mb_syn` across the same leaf write -/
    (hmbf := fun _ => by
      simpa only [Env.consAnonList_nil] using
        (show Env.OuterMbSyn_m353I Γ Ω by
          simpa only [Env.consAnonList_nil] using hinv.outerMbSyn).leaf_m367B hget
        (hrK.append (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl hrc)) hwAll
        (fun e Y hs => by
          cases e with
          | var | deref | loan | cycle | bot | field | ifThenElse =>
              simp [Value.FoldedSpineAlong] at hs)
        (fun _ _ _ _ _ _ he => by cases he)
        (Env.frz_sub_of_iff_m367B subset_rfl (fun p => by rw [ha]))
        (Env.chain_sub_of_iff_m354A (fun a => by rw [hf.hidden]) (fun p => by rw [ha])))
    (hpin2V := fun _ => (by simpa only [Env.consAnonList_nil] using hinv.curHiddenPinned2V :
      Env.CurHiddenPinned2V Γ Ω).writeOfSub_m216A hget
      (hrK.append (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl hrc)) hwAll hf.hidden
      (fun p => by rw [ha]) fun U _ _ _ _ _ _ hmU hal _ _ => by
        cases U with
        | nil => cases Read.det (.base rfl rfl) hmU
        | cons e U' =>
            exact (hal (Q ++ .field k :: P) e U' (.bot (some c) τ_b) rfl hwAll.readback
              trivial).elim),
    hto, hf.hidden, ha⟩
  obtain ⟨u, hu, hus⟩ := EnvRead.split hrd
  obtain rfl := EnvRead.det hu hew.read_written
  obtain ⟨d, hd, hdS⟩ := Read.cons_iff.mp hus
  cases e with
  | bot =>
      simp only [Value.childAt, Option.some.injEq] at hd
      subst hd
      refine EnvWrite.keptFrom_insertBot hr₀ hew (Env.update_sameBinder hget out)
        (EnvRead.append hr₀ hdS) ?_
      have hn := Env.not_visiblePath_below_folded hget hrK (.field k) (P ++ S)
      change ¬ Ω.VisiblePath ⟨i, (Q ++ .field k :: P) ++ S⟩
      simpa only [List.append_assoc, List.cons_append] using hn
  | var | deref | loan | cycle | field _ | ifThenElse => simp [Value.childAt] at hd

/-- **The retyped zero-crossing WRAP is a step keeping the full `sim_inv`** (m171C's
    `Env.WrapStepRt_m171C.simInvariant`, round m175A; round m180B: along a loan spine, by
    `Env.SimInvariant.wrapAtDepthF_outerRtL_m180B`). -/
theorem Env.WrapStepRtAt_m175A.simInvariant {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} {i : Nat} {W : PathElems} (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (h : Env.WrapStepRtAt_m175A D Δ Γ i W Ω Ω') :
    Reorg D Δ Γ Ω Γ Ω' ∧ Env.SimInvariant D Δ Γ [] Ω' ∧ Ω'.toBC = Ω.toBC ∧
      Ω'.hidden = Ω.hidden ∧ Ω'.anchors = Ω.anchors := by
  obtain ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, c, τ_b, f', -, hget, hQ, hrK,
    hwK, hwfK, hP, hstrict, hrc, hwP, hrt, hcwf, hforg, hcomp, hτb, hP37, hz, rfl⟩ := h
  exact hinv.wrapAtDepthF_outerRtL_m180B hk hget hQ hrK hwK hwfK hP hstrict hrc hwP hrt hcwf hforg
    hcomp hτb hP37 hz

/-- **The fold pass's retyped zero-crossing WRAP** (round m175A, W1-s of
    `reports/bc3-wC-m171.md` cp. 3.2, `Env.FoldPassMove.wrapRt`; template
    `fold_pass_actWrap_m152A`): a `⊥`-wrap at depth in the binding `i` at the position `W`
    (`Env.WrapStepRtAt_m175A`: loan-spine path (round m180B), zero crossing, the field retyping
    given) whose
    wrapped node holds a mutable borrow of the binding at `W ++ S` on a pin path (`hsub`) is a step
    of the pass removing one open mutable borrow, in any frame. `sim_inv` by
    `Env.WrapStepRtAt_m175A.simInvariant`; the visible dead pins and the caller-frame facts as
    `fold_pass_wrap` (the write is inside a folded value); the caller-frame carry, in an outer frame,
    by `Env.FoldPassCarryX.wrapZero_m175A` (no field of `Env.FoldPassCrossOn`, no row). -/
theorem fold_pass_wrapRt_m175A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx}
    {A : Lifetime → Prop} {Ω Ω' : Env} (hinv : Env.SimInvariant D Δ Γ₀ [] Ω)
    (hdvp : Env.DeadVisiblePinnedP A Ω) {i : Nat} {W : PathElems}
    (hst : Env.WrapStepRtAt_m175A D Δ Γ₀ i W Ω Ω')
    (hsub : ∃ (S : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
      (τ_p_0 τ_p : BC.Ty) (v : Value) (x' : String) (root' : Value),
      Ω.bindings[i]? = some (.named x', root') ∧
      Read root' (W ++ S) (.mutBorrow ℓ α₀ α τ_p_0 τ_p v) ∧ root'.PinAlong (W ++ S)) :
    Env.FoldPassStep D Δ Γ₀ A Ω Ω' ∧ Ω'.openMbCount < Ω.openMbCount ∧ Env.RlKept Ω Ω' := by
  obtain ⟨hr, hinv', hto, hh, ha⟩ := hst.simInvariant hinv
  have hst' := hst
  obtain ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, c, τ_b, f', rfl, hget, hQ,
    hrK, hwK, hwfK, hP, hstrict, hrc, hwP, -, -, -, -, -, -, hz, rfl⟩ := hst'
  obtain ⟨S, ℓ, α₀, α, τ_p_0, τ_p, v, x', root', hget', hrM, hpa⟩ := hsub
  obtain ⟨rfl, rfl⟩ : x = x' ∧ root = root' := by
    rw [hget] at hget'
    simp only [Option.some.injEq, Prod.mk.injEq, BC.Binder.named.injEq] at hget'
    exact hget'
  have hcons : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
  have hwf : Env.WellFormedAndLive D Δ Γ₀ Ω := hcons ▸ hinv.core.wellFormedAndLive
  have hD : D.WellFormed := hwf.declsWf
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hrAll : Read root (Q ++ .field k :: P) c :=
    hrK.append (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl hrc)
  have hwAll : Write root (Q ++ .field k :: P) (.bot (some c) τ_b) out :=
    Write.append hrK (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl rfl hwP) hwK
  /- the visible dead pins: nothing below a folded value is visible -/
  have hew : EnvWrite Ω ⟨i, Q⟩
      (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ) (Ω.update i out) :=
    .base hl hwK rfl
  have hdvp' := hdvp.write_noVisibleBelow hew
    (fun e S h => by
      cases e with
      | var | deref | loan | cycle | bot | field | ifThenElse => exact h.elim)
    (fun _ _ _ _ _ h => by cases h)
  /- the caller-frame facts: the write is inside a folded value -/
  have hfr : Call.Env.FoldPassFramed Ω (Ω.update i out) :=
    Call.Env.FoldPassFramed.of_write hget hrAll hwAll
      (fun _ h => Call.Env.not_visiblePath_field (p := i) (Q := Q) (.base hl hrK) k P
        ⟨x, root, hget, h⟩)
      (fun hm => hpa.var_not_mem (List.mem_append_left _ hm))
      (fun _ _ _ h => Read.bot_var h)
  /- the carry: in the current frame the outer frames are kept; in an outer frame, the
     zero-crossing carry (no field, no row) -/
  have hcarry : Env.FoldPassCarryOn D Δ Γ₀ A Ω (Ω.update i out) := by
    intro _ L Φ hL _ _ _
    by_cases hcur : i < Ω.curFrame.bindings.length
    · exact (Env.FoldPassCarry.of_outFrames_eq (Env.outFrames_update_of_lt Ω _ _ hcur) hh
        (fun q => by rw [ha])).toX hL
    exact Env.FoldPassCarryX.wrapZero_m175A hk hD hget hrK hwK
      (((hwfK.foldedField hk).1).weak hD) hP hstrict hrc hwP hz hh ha
  /- the measure: the wrapped node holds the open borrow at `S` -/
  have hbW : PathElem.bot ∉ Q ++ .field k :: P := fun hb =>
    hpa.bot_not_mem (List.mem_append_left _ hb)
  have hbS : PathElem.bot ∉ S := fun hb => hpa.bot_not_mem (List.mem_append_right _ hb)
  have hlt : out.openMbCount < root.openMbCount :=
    Write.openMbCount_wrap_lt hwAll hrAll hbW
      (Value.PinAlong.prefix_of_append _ hpa).noVml (Read.down_m18 hrAll hrM) hbS
      ((Value.PinAlong.noVml hpa).drop hrAll)
  exact ⟨⟨hr, hinv', hto, hdvp', hh, fun q => by rw [ha], hfr, hcarry,
    .single_move ⟨hr, hinv', hto, hdvp', hh, fun q => by rw [ha], hfr⟩
      (.wrapRt ⟨i, _, hst⟩), Env.ffOrBS_m533B hinv'⟩,
    Env.openMbCount_update_lt hget hlt,
    ⟨⟨i, Q ++ .field k :: P⟩, c, _, .base hl hrAll, .base hl hwAll rfl, .inl ⟨τ_b, rfl⟩⟩⟩

end BorrowCheck.LLBCA

end
