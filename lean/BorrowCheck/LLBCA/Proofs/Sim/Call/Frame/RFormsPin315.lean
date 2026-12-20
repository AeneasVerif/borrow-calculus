module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.RFormsDef315
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.EndKitCarry
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.MembersExitPass252

/-!
# The gated reach-tracked forms: the step kit and the pins (round m315B, R2-rest)

The part of `Call/Frame/RFormsExit315.lean` low enough for the exit pass (`ExitLive.lean`): a
visible position is exposed (`Value.exposedMB_of_visible_m315B`), so an unexposed subject is not
visible (`Env.TrackedUnexposed.notVisible_m315B`); the per-step lemma
`Env.RFormsGE_m315B.stepV_m315B`; the step shapes `sameFold_m315B` and `wrapBack_m315B`; the pins of
policy P (`pinStable_m315B`). Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

variable {D : BC.DeclCtx} {Δ : TyVarCtx}


/-! ### A visible position is exposed -/

/-- A visible path is a folded spine. -/
theorem Value.foldedSpineAlong_of_visible_m315B {v : Value} {P : PathElems}
    (h : v.VisibleAlong P) : v.FoldedSpineAlong P := by
  induction P generalizing v with
  | nil => simp [Value.FoldedSpineAlong]
  | cons e P ih =>
      obtain ⟨c, hc, hcP⟩ := Value.visibleAlong_cons.mp h
      exact Value.foldedSpineAlong_cons_iff.mpr ⟨Value.VisibleAlong.head_m170A h, c,
        Value.childAt_of_visibleChildAt hc, ih hcP⟩

/-- No visible step leaves a folded ADT value, an activated reserved borrow or loan. -/
theorem Value.not_visible_container_m315B {root u : Value} {Q₀ R : PathElems} {e : PathElem}
    (h : root.VisibleAlong (Q₀ ++ e :: R)) (hr : Read root Q₀ u)
    (hu : (∃ T n αs τs vs ηs ζ φ, u = .adt T n false αs τs vs ηs ζ φ) ∨
      (∃ α τ_p β τ_f c, u = .activatedResBorrow α τ_p β τ_f c) ∨
      (∃ α τ_p τ_c β τ_f c, u = .activatedResLoan α τ_p τ_c β τ_f c)) : False := by
  obtain ⟨c, hc, -⟩ := Value.visibleAlong_cons.mp ((Read.visibleAlong_append hr _).mp h).2
  rcases hu with ⟨T, n, αs, τs, vs, ηs, ζ, φ, rfl⟩ | ⟨α, τ_p, β, τ_f, c', rfl⟩ |
    ⟨α, τ_p, τ_c, β, τ_f, c', rfl⟩
  · cases e with
    | field i => simp [Value.visibleChildAt] at hc
    | deref | loan | cycle | bot | var | ifThenElse => simp [Value.visibleChildAt] at hc
  · cases e with
    | deref | loan | cycle | bot | var | field | ifThenElse => simp [Value.visibleChildAt] at hc
  · cases e with
    | deref | loan | cycle | bot | var | field | ifThenElse => simp [Value.visibleChildAt] at hc

/-- **A visible position is exposed**: on a folded spine, below no type anchor (a folded field,
    an activated node's content), hence not deep below `⊥` and not in activated content. -/
theorem Value.exposedMB_of_visible_m315B {root : Value} {P : PathElems}
    (h : root.VisibleAlong P) : root.ExposedMB D P := by
  refine ⟨Value.foldedSpineAlong_of_visible_m315B h, fun hb => ?_, fun ha => ?_⟩
  · obtain ⟨Q, v, τ, S₁, S₂, A, rfl, ⟨Q₀, -, -, hanc⟩, -⟩ := hb
    rcases hanc with ⟨k, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, T_d, rfl, hr, -⟩ |
      ⟨α, τ_p, β, τ_f, c, rfl, hr, -⟩ | ⟨α, τ_p, τ_c, β, τ_f, c, rfl, hr, -⟩
    · exact Value.not_visible_container_m315B (e := .field k) (R := S₁ ++ S₂)
        (by simpa [List.append_assoc] using h) hr (.inl ⟨_, _, _, _, _, _, _, _, rfl⟩)
    · exact Value.not_visible_container_m315B (e := .loan) (R := S₁ ++ S₂)
        (by simpa [List.append_assoc] using h) hr (.inr (.inl ⟨_, _, _, _, _, rfl⟩))
    · exact Value.not_visible_container_m315B (e := .loan) (R := .loan :: (S₁ ++ S₂))
        (by simpa [List.append_assoc] using h) hr (.inr (.inr ⟨_, _, _, _, _, _, rfl⟩))
  · obtain ⟨Q₀, R, u, rfl, hr, hu⟩ := ha
    rcases hu with ⟨α, τ_p, β, τ_f, c, rfl⟩ | ⟨α, τ_p, τ_c, β, τ_f, c, rfl⟩
    · exact Value.not_visible_container_m315B h hr (.inr (.inl ⟨_, _, _, _, _, rfl⟩))
    · exact Value.not_visible_container_m315B h hr (.inr (.inr ⟨_, _, _, _, _, _, rfl⟩))

/-- **An unexposed subject is not visible**: P3-N at the selection `S` tracked at depth `k`
    (round m342B; round m315B: depth `0`) makes every mutable borrow of the frames below depth `k`
    with its initial lifetime in `S` unexposed, and a visible position is exposed. -/
theorem Env.TrackedUnexposed.notVisible_m315B {S : Finset Lifetime} {Ω : Env} {k : Nat}
    (h : Env.TrackedUnexposed D (fun _ => S) (Env.exAt_m342 k S) Ω) {q : Path} {ℓ : LoanId}
    {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hr : EnvRead Ω q (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    (ho : Call.Env.outOffset (k + 1) Ω ≤ q.pos) (hS : α₀ ∈ S) : ¬ Ω.VisiblePath q := by
  rintro ⟨x, v, hb, hva⟩
  obtain ⟨b', v', hb', hrv⟩ := EnvRead.iff_bindings.mp hr
  rw [hb] at hb'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb')
  have hsucc := Env.outOffset_succ_m342 k Ω
  have hle : Call.Env.outOffset k Ω ≤ q.pos := by omega
  have hget : (Env.outFrames^[k] Ω).bindings[q.pos - Call.Env.outOffset k Ω]? =
      some (.named x, v) := by
    rw [Env.iterate_outFrames_getElem?, Nat.add_sub_cancel' hle]
    exact hb
  refine h k ⟨q.pos - Call.Env.outOffset k Ω, q.projs⟩ x v ℓ α₀ α τ_p_0 τ_p w ?_ hget hrv
    (.inl ⟨hS, by simp [Env.exAt_m342]⟩) (Value.exposedMB_of_visible_m315B hva)
  unfold Env.OutsideCurFrame
  simp only
  omega

/-- View twin of `Env.TrackedUnexposed.notVisible_m315B`: view in `S` also precludes visibility. -/
theorem Env.TrackedUnexposed.notVisible_view_m315B {S : Finset Lifetime} {Ω : Env} {k : Nat}
    (h : Env.TrackedUnexposed D (fun _ => S) (Env.exAt_m342 k S) Ω) {q : Path} {ℓ : LoanId}
    {α₀ a : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hr : EnvRead Ω q (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w))
    (ho : Call.Env.outOffset (k + 1) Ω ≤ q.pos) (hS : a ∈ S) : ¬ Ω.VisiblePath q := by
  rintro ⟨x, v, hb, hva⟩
  obtain ⟨b', v', hb', hrv⟩ := EnvRead.iff_bindings.mp hr
  rw [hb] at hb'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb')
  have hsucc := Env.outOffset_succ_m342 k Ω
  have hle : Call.Env.outOffset k Ω ≤ q.pos := by omega
  have hget : (Env.outFrames^[k] Ω).bindings[q.pos - Call.Env.outOffset k Ω]? =
      some (.named x, v) := by
    rw [Env.iterate_outFrames_getElem?, Nat.add_sub_cancel' hle]
    exact hb
  refine h k ⟨q.pos - Call.Env.outOffset k Ω, q.projs⟩ x v ℓ α₀ (some a) τ_p_0 τ_p w ?_ hget hrv
    (.inr ⟨a, rfl, hS, by simp [Env.exAt_m342]⟩) (Value.exposedMB_of_visible_m315B hva)
  unfold Env.OutsideCurFrame
  simp only
  omega

/-- A write keeps the frames below every depth (`Call.EnvWrite.outOffset_eq` at depth `k + 1`). -/
theorem Env.outOffset_write_m342 {Ω Ω₁ : Env} {π : Path} {new : Value} (hw : EnvWrite Ω π new Ω₁)
    (k : Nat) : Call.Env.outOffset (k + 1) Ω₁ = Call.Env.outOffset (k + 1) Ω :=
  Call.EnvWrite.outOffset_eq hw (k + 1)

/-! ### The per-step lemma and the step shapes -/

/-- **The gated forms across a step keeping the subjects** (`Env.RFormsG_m297A.stepV_m302A`,
    verbatim). -/
theorem Env.RFormsGE_m315B.stepV_m315B {k : Nat} {S H : Finset Lifetime} {Θ : LftCtx}
    {Ω Ω₁ : Env}
    (h : Env.RFormsGE_m315B D Δ k S H Θ Ω)
    (hstep1 : ∀ (q : Path) (ℓ : LoanId) (α₀ a : Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
      EnvRead Ω₁ q (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) →
      Call.Env.outOffset (k + 1) Ω₁ ≤ q.pos →
      ¬ Ω₁.VisiblePath q → α₀ ∈ S → ¬ Ω₁.InsideFoldedHidingChain q α₀ →
      (∃ (q₀ : Path) (w₀ : Value), EnvRead Ω q₀ (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w₀) ∧
        (∀ b : Option Lifetime, HasType D Δ (Θ.killOpt b) ∅ w₀ τ_p →
          HasType D Δ (Θ.killOpt b) ∅ w τ_p) ∧
        (Ω.InsideFoldedHidingChain q₀ α₀ → Ω₁.InsideFoldedHidingChain q α₀) ∧
        Call.Env.outOffset (k + 1) Ω ≤ q₀.pos ∧ ¬ Ω.VisiblePath q₀) ∨
      HasType D Δ (Θ.killOpt (some α₀)) ∅ w τ_p)
    (hstep2 : ∀ (q : Path) (ℓ : LoanId) (α₀ a : Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
      EnvRead Ω₁ q (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) →
      Call.Env.outOffset (k + 1) Ω₁ ≤ q.pos →
      ¬ Ω₁.VisiblePath q → a ∈ S →
      (∃ (q₀ : Path) (w₀ : Value), EnvRead Ω q₀ (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w₀) ∧
        (∀ b : Option Lifetime, HasType D Δ (Θ.killOpt b) ∅ w₀ τ_p →
          HasType D Δ (Θ.killOpt b) ∅ w τ_p) ∧
        Call.Env.outOffset (k + 1) Ω ≤ q₀.pos ∧ ¬ Ω.VisiblePath q₀) ∨
      HasType D Δ (Θ.killOpt (some a)) ∅ w τ_p) :
    Env.RFormsGE_m315B D Δ k S H Θ Ω₁ := by
  refine ⟨fun q ℓ α₀ a τ_p_0 τ_p w hr hnv hout hS hfc => ?_,
    fun q ℓ α₀ a τ_p_0 τ_p w hr hnv hout hS => ?_⟩
  · rcases hstep1 q ℓ α₀ a τ_p_0 τ_p w hr hout hnv hS hfc with
      ⟨q₀, w₀, hr₀, key, hifhc, hout₀, hnv₀⟩ | hk
    · exact key _ (h.1 q₀ ℓ α₀ a τ_p_0 τ_p w₀ hr₀ hnv₀ hout₀ hS fun hc => hfc (hifhc hc))
    · exact hk
  · rcases hstep2 q ℓ α₀ a τ_p_0 τ_p w hr hout hnv hS with
      ⟨q₀, w₀, hr₀, key, hout₀, hnv₀⟩ | hk
    · exact key _ (h.2 q₀ ℓ α₀ a τ_p_0 τ_p w₀ hr₀ hnv₀ hout₀ hS)
    · exact hk

/-- (round m468A: the `Value.SameFoldK_m468A` form of `sameFold_m315B`) **The gated forms across a write of a node with the same fold data** (the twin of
    `Env.endKS_K_m468A`'s KS half): a subject of the target is the source's borrow at the
    same position, kept or crossed with a transfer (`hcrossKS`, at the outer borrows with a hidden
    initial lifetime or view), not visible at the source since it is unexposed there (`hU`). -/
theorem Env.RFormsGE_m315B.sameFold_K_m468A {Γ : BC.LftCtx} {k : Nat} {S H : Finset Lifetime}
    {Ω Ω₁ : Env} {π : Path} {old new : Value}
    (h : Env.RFormsGE_m315B D Δ k S H (Env.hctx Γ Ω) Ω)
    (hU : Env.TrackedUnexposed D (fun _ => S) (Env.exAt_m342 k S) Ω)
    (_hSh : ∀ x ∈ S, x ∈ Ω.hidden)
    (hr : EnvRead Ω π old) (hw : EnvWrite Ω π new Ω₁) (hs : old.SameFoldK_m468A new)
    (hhid : Ω₁.hidden = Ω.hidden) (hanc : ∀ p, p ∈ Ω₁.anchors ↔ p ∈ Ω.anchors)
    (hnew : ∀ ℓ α₀ a τ_p_0 τ_p w, new ≠ .mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w)
    (hcrossKS : ∀ (q : Path) (ℓ : LoanId) (α₀ a : Lifetime) (τ_p_0 τ_p : BC.Ty) (w₀ w : Value)
      (S' : PathElems), EnvRead Ω₁ q (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) →
      EnvRead Ω q (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w₀) →
      π = q ++ (.deref :: S') → Write w₀ S' new w →
      Ω.OutsideCurFrame q ∧ True →
      ∀ b : Option Lifetime, HasType D Δ ((Env.hctx Γ Ω).killOpt b) ∅ w₀ τ_p →
        HasType D Δ ((Env.hctx Γ Ω).killOpt b) ∅ w τ_p) :
    Env.RFormsGE_m315B D Δ k S H (Env.hctx Γ Ω) Ω₁ := by
  have hout : ∀ q : Path, Call.Env.outOffset (k + 1) Ω₁ ≤ q.pos →
      Call.Env.outOffset (k + 1) Ω ≤ q.pos := fun q ho => by
    rwa [Env.outOffset_write_m342 hw k] at ho
  have hcur : ∀ q : Path, Call.Env.outOffset (k + 1) Ω ≤ q.pos → Ω.OutsideCurFrame q :=
    fun q ho => le_trans (Env.curFrame_le_outOffset_m342 k Ω) ho
  refine h.stepV_m315B (fun q ℓ α₀ a τ0 τp w hq ho _ hS _ => .inl ?_)
    (fun q ℓ α₀ a τ0 τp w hq ho _ hS => .inl ?_)
  · obtain ⟨w₀, h₀, key, hifhc⟩ := hw.step_K_m468A hr hs hhid hanc hnew
      (fun q _ _ => Ω.OutsideCurFrame q ∧ True) hcrossKS
      q ℓ α₀ a τ0 τp w hq ⟨hcur q (hout q ho), trivial⟩
    exact ⟨q, w₀, h₀, key, hifhc α₀, hout q ho, hU.notVisible_m315B h₀ (hout q ho) hS⟩
  · obtain ⟨w₀, h₀, key, -⟩ := hw.step_K_m468A hr hs hhid hanc hnew
      (fun q _ _ => Ω.OutsideCurFrame q ∧ True) hcrossKS
      q ℓ α₀ a τ0 τp w hq ⟨hcur q (hout q ho), trivial⟩
    exact ⟨q, w₀, h₀, key, hout q ho, hU.notVisible_view_m315B h₀ (hout q ho) hS⟩

/-- **The gated forms across a write of a node with the same fold data** (the twin of
    `Env.endKS_sameFold_m216A`'s KS half): a subject of the target is the source's borrow at the
    same position, kept or crossed with a transfer (`hcrossKS`), not visible at the source since
    it is unexposed there (`hU`). -/
theorem Env.RFormsGE_m315B.sameFold_m315B {Γ : BC.LftCtx} {k : Nat} {S H : Finset Lifetime}
    {Ω Ω₁ : Env} {π : Path} {old new : Value}
    (h : Env.RFormsGE_m315B D Δ k S H (Env.hctx Γ Ω) Ω)
    (hU : Env.TrackedUnexposed D (fun _ => S) (Env.exAt_m342 k S) Ω)
    (hSh : ∀ x ∈ S, x ∈ Ω.hidden)
    (hr : EnvRead Ω π old) (hw : EnvWrite Ω π new Ω₁) (hs : old.SameFold new)
    (hhid : Ω₁.hidden = Ω.hidden) (hanc : ∀ p, p ∈ Ω₁.anchors ↔ p ∈ Ω.anchors)
    (hnew : ∀ ℓ α₀ a τ_p_0 τ_p w, new ≠ .mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w)
    (hcrossKS : ∀ (q : Path) (ℓ : LoanId) (α₀ a : Lifetime) (τ_p_0 τ_p : BC.Ty) (w₀ w : Value)
      (S' : PathElems), EnvRead Ω₁ q (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) →
      EnvRead Ω q (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w₀) →
      π = q ++ (.deref :: S') → Write w₀ S' new w →
      Ω.OutsideCurFrame q ∧ True →
      ∀ b : Option Lifetime, HasType D Δ ((Env.hctx Γ Ω).killOpt b) ∅ w₀ τ_p →
        HasType D Δ ((Env.hctx Γ Ω).killOpt b) ∅ w τ_p) :
    Env.RFormsGE_m315B D Δ k S H (Env.hctx Γ Ω) Ω₁ :=
  Env.RFormsGE_m315B.sameFold_K_m468A h hU hSh hr hw hs.toK_m468A hhid hanc hnew hcrossKS

/-- **The gated forms across a wrap at `π`** (the twin of `Env.endKS_wrapBack_m216A`'s KS half, the
    same read-back `hback` and crossing transfer `hcrossKS`): a borrow moved below the new node is
    the source's one step up, unexposed hence not visible there. -/
theorem Env.RFormsGE_m315B.wrapBack_m315B {Γ : BC.LftCtx} {k : Nat} {S H : Finset Lifetime}
    {Ω Ω₁ : Env} {π : Path} {new : Value} {e₁ : PathElem}
    (h : Env.RFormsGE_m315B D Δ k S H (Env.hctx Γ Ω) Ω)
    (hU : Env.TrackedUnexposed D (fun _ => S) (Env.exAt_m342 k S) Ω)
    (_hSh : ∀ x ∈ S, x ∈ Ω.hidden)
    (hw : EnvWrite Ω π new Ω₁)
    (hhid : Ω₁.hidden = Ω.hidden) (hanc : ∀ p, p ∈ Ω₁.anchors ↔ p ∈ Ω.anchors)
    (hback : ∀ (q : Path) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty)
      (w' : Value), EnvRead Ω₁ q (.mutBorrow ℓ α₀ α τ_p_0 τ_p w') →
      (∃ T', q = π ++ (e₁ :: T') ∧
        EnvRead Ω (π ++ T') (.mutBorrow ℓ α₀ α τ_p_0 τ_p w') ∧
        (∀ a, Ω.InsideFoldedHiding (π ++ T') a → Ω₁.InsideFoldedHiding q a)) ∨
      ((∀ (e : PathElem) (S₂ : PathElems), q ≠ π ++ (e :: S₂)) ∧
        ∃ w, EnvRead Ω q (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) ∧
        (w' = w ∨ ∃ P₂, π = q ++ (PathElem.deref :: P₂) ∧ Write w P₂ new w')))
    (hcrossKS : ∀ (q : Path) (ℓ : LoanId) (α₀ a : Lifetime) (τ_p_0 τ_p : BC.Ty) (w₀ w : Value)
      (S₂ : PathElems), EnvRead Ω₁ q (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) →
      EnvRead Ω q (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w₀) →
      π = q ++ (.deref :: S₂) → Write w₀ S₂ new w →
      Ω.OutsideCurFrame q ∧ True →
      ∀ b : Option Lifetime, HasType D Δ ((Env.hctx Γ Ω).killOpt b) ∅ w₀ τ_p →
        HasType D Δ ((Env.hctx Γ Ω).killOpt b) ∅ w τ_p) :
    Env.RFormsGE_m315B D Δ k S H (Env.hctx Γ Ω) Ω₁ := by
  have hcur : ∀ q : Path, Call.Env.outOffset (k + 1) Ω ≤ q.pos → Ω.OutsideCurFrame q :=
    fun q ho => le_trans (Env.curFrame_le_outOffset_m342 k Ω) ho
  have hch : ∀ α₀, ∀ η ∈ Env.chain Ω α₀, η ∈ Env.chain Ω₁ α₀ := fun α₀ η hη => by
    rwa [Env.chain_congr_perm (fun x => by rw [hhid]) hanc α₀]
  have hout : ∀ q q₀ : Path, q₀.pos = q.pos → Call.Env.outOffset (k + 1) Ω₁ ≤ q.pos →
      Call.Env.outOffset (k + 1) Ω ≤ q₀.pos :=
    fun q q₀ hp ho => by
      rw [hp, ← Env.outOffset_write_m342 hw k]
      exact ho
  refine h.stepV_m315B (fun q ℓ α₀ a τ0 τp w hq ho _ hS _ => .inl ?_)
    (fun q ℓ α₀ a τ0 τp w hq ho _ hS => .inl ?_)
  · rcases hback q ℓ α₀ (some a) τ0 τp w hq with ⟨T', rfl, h₀, hIFH⟩ |
      ⟨hnb, w₀, h₀, rfl | ⟨P₂, hπ, hW⟩⟩
    · have ho₀ := hout _ (π ++ T') rfl ho
      exact ⟨π ++ T', w, h₀, fun _ h => h,
        Env.InsideFoldedHidingChain.transport (hch α₀) (fun β h => hIFH β h), ho₀,
        hU.notVisible_m315B h₀ ho₀ hS⟩
    · have ho₀ := hout q q rfl ho
      exact ⟨q, w, h₀, fun _ h => h,
        Env.InsideFoldedHidingChain.transport (hch α₀)
          (fun β h => (hw.insideFoldedHiding_iff q hnb).mpr h), ho₀,
        hU.notVisible_m315B h₀ ho₀ hS⟩
    · have ho₀ := hout q q rfl ho
      exact ⟨q, w₀, h₀, hcrossKS q ℓ α₀ a τ0 τp w₀ w P₂ hq h₀ hπ hW ⟨hcur q ho₀, trivial⟩,
        Env.InsideFoldedHidingChain.transport (hch α₀)
          (fun β h => (hw.insideFoldedHiding_iff q hnb).mpr h), ho₀,
        hU.notVisible_m315B h₀ ho₀ hS⟩
  · rcases hback q ℓ α₀ (some a) τ0 τp w hq with ⟨T', rfl, h₀, -⟩ |
      ⟨-, w₀, h₀, rfl | ⟨P₂, hπ, hW⟩⟩
    · have ho₀ := hout _ (π ++ T') rfl ho
      exact ⟨π ++ T', w, h₀, fun _ h => h, ho₀, hU.notVisible_view_m315B h₀ ho₀ hS⟩
    · have ho₀ := hout q q rfl ho
      exact ⟨q, w, h₀, fun _ h => h, ho₀, hU.notVisible_view_m315B h₀ ho₀ hS⟩
    · have ho₀ := hout q q rfl ho
      exact ⟨q, w₀, h₀, hcrossKS q ℓ α₀ a τ0 τp w₀ w P₂ hq h₀ hπ hW ⟨hcur q ho₀, trivial⟩,
        ho₀, hU.notVisible_view_m315B h₀ ho₀ hS⟩

/-- **The gated forms and their premises are kept by the pins of policy P** (the KS half of
    `Env.endKS_pinStable_m216A`: the pin keeps the BC view of every borrow crossing it and the
    pinned borrow is dead), the context `Θ` fixed. -/
theorem Env.RFormsGE_m315B.pinStable_m315B (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx)
    (k : Nat) (S H : Finset Lifetime) :
    Env.PinStable Γ (fun Ω => Env.TrackedUnexposed D (fun _ => S) (Env.exAt_m342 k S) Ω ∧
      (∀ x ∈ S, x ∈ Ω.hidden) ∧ Env.RFormsGE_m315B D Δ k S H (Env.hctx Γ Ω) Ω) := by
  intro Ω Ω' π x root ℓ α₀ τ_p_0 τ_p v_c hhw hget hrr hpa hw hk
  obtain ⟨hU, hSh, hR⟩ := hk
  have hl : Ω.lookup π.pos = some root := by simp [Env.lookup, hget]
  have hr : EnvRead Ω π (.mutBorrow ℓ α₀ none τ_p_0 τ_p v_c) := .base hl hrr
  have hhid : Ω'.hidden = Ω.hidden :=
    EnvWrite.hidden_eq hw hr (by simp only [Value.hidden])
  have hanc : ∀ p, p ∈ Ω'.anchors ↔ p ∈ Ω.anchors := fun p =>
    (EnvWrite.anchors_perm_of_anchorList_eq hw hr
      (by simp only [Value.anchorList, Value.folds])).mem_iff
  have hu : Ω'.upConstraints = Ω.upConstraints := by
    obtain ⟨-, -, rfl⟩ := hw
    rfl
  have hctx : Env.hctx Γ Ω' = Env.hctx Γ Ω := Env.hctx_congr (fun x => by rw [hhid]) hanc hu
  have hs := Value.SameFold.pin_m216A ℓ α₀ none τ_p_0 τ_p v_c.toBC v_c
  have hnew : ∀ ℓ' a₀ a τ0 τp w,
      Value.pinnedMutBorrow ℓ α₀ none τ_p_0 τ_p v_c.toBC v_c ≠ .mutBorrow ℓ' a₀ (some a) τ0 τp w :=
    fun _ _ _ _ _ _ he => by cases he
  have hto : ∀ (w₀ w : Value) (S₂ : PathElems),
      Write w₀ S₂ (.pinnedMutBorrow ℓ α₀ none τ_p_0 τ_p v_c.toBC v_c) w →
      Read w₀ S₂ (.mutBorrow ℓ α₀ none τ_p_0 τ_p v_c) → w.toBC = w₀.toBC := fun w₀ w S₂ hW hR =>
    Write.toBC_congr hW hR (by simp [Value.toBC])
  refine ⟨Env.TrackedUnexposed.pinStable_m243A Γ _ _ hhw hget hrr hpa hw hU,
    fun y hy => by rw [hhid]; exact hSh y hy, ?_⟩
  rw [hctx]
  refine hR.sameFold_m315B hU hSh hr hw hs hhid hanc hnew
    fun q ℓ' a₀ a τ0 τp w₀ w S₂ _ hq hπ hW _ b ht => ?_
  have hR' : Read w₀ S₂ (.mutBorrow ℓ α₀ none τ_p_0 τ_p v_c) := by
    obtain ⟨p, Q⟩ := q
    subst hπ
    obtain ⟨m, hm, hmS⟩ := EnvRead.split (π₀ := Q) (π₁ := .deref :: S₂) hr
    cases EnvRead.det hm hq
    obtain ⟨c, hc, hcS⟩ := Read.cons_iff.mp hmS
    simp only [Value.childAt] at hc
    cases hc
    exact hcS
  unfold HasType at ht ⊢
  rw [hto w₀ w S₂ hW hR']
  exact ht

end BorrowCheck.LLBCA

end
