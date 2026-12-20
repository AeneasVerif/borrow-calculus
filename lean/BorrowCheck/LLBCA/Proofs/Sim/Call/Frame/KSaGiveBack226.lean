module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Core.KillFormsPhase226
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.ContainerCover
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.EndKitCarry

/-!
# P3's residue at the give-backs (round m226B)

The KS-a carry of `ReorgEnd.outerProtKillForms_exit_m226B` asks the ten moving rules
(`Env.KillFormsAtMoving_m226B`). Here the four give-backs into a mutable / virtual loan
(MutableBorrow-Kill, PinnedMutableBorrow-Kill, VirtualMutableLoan, CyclicReservedBorrow-MutReturn)
are PROVED: above the written place the BC views lower (the killed borrow becomes a leaf, the loan
receives its subtyped content), and every landed member with a live view has its kill-form at its
view by the proved `Env.GiveBackFormsM44` (`Env.giveBackForms_m44`, through its slices
`Env.GBSliceM44.*_m44`), hence at its initial lifetime (`HasType.kill_le`, the view is below the
initial lifetime in a well-formed state). m229B: the six other moving rules are proved too
(the three give-back twins of m218 and the three in-place moves), so the carry has no residue.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx}

section KillFormsAtGB

variable {Δ : TyVarCtx} {Ξ : BC.LftCtx}
  {K : Lifetime → Option Lifetime → BC.LftCtx} {C : Path → Lifetime → Option Lifetime → Prop}

/-- **A mutable borrow of the target of a write, at a path not at or below it, is a borrow of the
    source** at the same path, whose content's BC view the write lowers. -/
theorem EnvWrite.readBackMB_m226B {Ω Ω' : Env} {π : Path} {old new : Value}
    (hr : EnvRead Ω π old) (hw : EnvWrite Ω π new Ω')
    (hsub : ∀ Α, BC.Subtype D Δ.toBC Ξ Α new.toBC old.toBC) (hvw : Env.VariantsWf D Δ Ω)
    {q : Path} {ℓ : LoanId} {a₀ : Lifetime} {a : Option Lifetime} {p₀ p : BC.Ty} {w : Value}
    (hx : EnvRead Ω' q (.mutBorrow ℓ a₀ a p₀ p w)) (hq : ¬ ∃ S : PathElems, q = π ++ S) :
    ∃ w₀, EnvRead Ω q (.mutBorrow ℓ a₀ a p₀ p w₀) ∧
      ∀ Α, BC.Subtype D Δ.toBC Ξ Α w.toBC w₀.toBC := by
  rcases EnvWrite.read_cases hw hx with ⟨-, hxo⟩ | ⟨S, hS, -⟩ | ⟨S, hS, hSne, y, hy, hwy⟩
  · exact ⟨w, hxo, fun _ => .reflOld rfl⟩
  · exact absurd ⟨S, hS⟩ hq
  · cases S with
    | nil => exact absurd rfl hSne
    | cons e S =>
        obtain ⟨w₀, rfl, hw₀, rfl⟩ := Write.cons_inv_mutBorrow hwy
        have hread₀ : Read w₀ S old := by
          obtain ⟨πp, πP⟩ := π
          obtain ⟨bp, bP⟩ := q
          have hpos : πp = bp := congrArg Path.pos hS
          have hprojs : πP = bP ++ PathElem.deref :: S := congrArg Path.projs hS
          subst hpos hprojs
          obtain ⟨m, hm, hmr⟩ := EnvRead.split hr
          obtain rfl := EnvRead.det hm hy
          obtain ⟨c, hce, hcs⟩ := Read.cons_iff.mp hmr
          simp only [Value.childAt, Option.some.injEq] at hce
          subst hce
          exact hcs
        exact ⟨w₀, hy, hw₀.subtype_back_le hread₀ hsub ((hvw _ _ hy).child (e := .deref) rfl)⟩

/-- **Kill-forms at `K` across a kill write followed by a give-back write** (the shape of
    MutableBorrow-Kill): the first write puts a childless leaf with no mutable borrow, the second
    gives a value back; both lower the BC views; the anchor chains are those of the source (the
    whole step keeps them); the landed members are given (`hin`). -/
theorem Env.KillFormsAtH_m226B.write2_giveBack {s Ω₁ t : Env}
    (hO : Env.KillFormsAtH_m226B D Δ K C s) (hK : ∀ α₀ α, BC.Ctx.Le Ξ (K α₀ α))
    (hch : ∀ α₀, Env.chain t α₀ = Env.chain s α₀) {π₁ π₂ : Path} {o₁ n₁ o₂ n₂ : Value}
    (hr₁ : EnvRead s π₁ o₁) (hw₁ : EnvWrite s π₁ n₁ Ω₁)
    (hsub₁ : ∀ Α, BC.Subtype D Δ.toBC Ξ Α n₁.toBC o₁.toBC)
    (hn₁ : ∀ e, n₁.childAt e = none)
    (hnmb₁ : ∀ ℓ α₀ α τ_p_0 τ_p w, n₁ ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w)
    (hr₂ : EnvRead Ω₁ π₂ o₂) (hw₂ : EnvWrite Ω₁ π₂ n₂ t)
    (hsub₂ : ∀ Α, BC.Subtype D Δ.toBC Ξ Α n₂.toBC o₂.toBC)
    (hvw : Env.VariantsWf D Δ s) (hvn₁ : n₁.VariantsWf D Δ.toBC)
    (hin : ∀ (S : PathElems) ℓ α₀ α τ_p_0 τ_p w, Read n₂ S (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
      ¬ t.VisiblePath (π₂ ++ S) → C (π₂ ++ S) α₀ α →
      ¬ t.InsideFoldedHidingChain (π₂ ++ S) α₀ → HasType D Δ (K α₀ α) ∅ w τ_p) :
    Env.KillFormsAtH_m226B D Δ K C t := by
  intro q ℓ a₀ a p₀ p w hx hnv hc hfc
  by_cases hb₂ : ∃ S : PathElems, q = π₂ ++ S
  · obtain ⟨S, rfl⟩ := hb₂
    obtain ⟨v₁, hv₁, hrx⟩ := EnvRead.split (π₀ := π₂.projs) (pos := π₂.pos) hx
    obtain rfl := EnvRead.det hv₁ hw₂.read_written
    exact hin S ℓ a₀ a p₀ p w hrx hnv hc hfc
  · obtain ⟨w₁, hx₁, hle₁⟩ := hw₂.readBackMB_m226B hr₂ hsub₂ (hw₁.variantsWf hvw hvn₁) hx hb₂
    have hb₁ : ¬ ∃ S : PathElems, q = π₁ ++ S := by
      rintro ⟨S, rfl⟩
      obtain ⟨v₁, hv₁, hrx⟩ := EnvRead.split (π₀ := π₁.projs) (pos := π₁.pos) hx₁
      obtain rfl := EnvRead.det hv₁ hw₁.read_written
      cases S with
      | nil => exact hnmb₁ _ _ _ _ _ _ (Read.det (.base rfl rfl) hrx)
      | cons e S =>
          obtain ⟨c, hce, -⟩ := Read.cons_iff.mp hrx
          rw [hn₁ e] at hce
          cases hce
    obtain ⟨w₀, hx₀, hle₀⟩ := hw₁.readBackMB_m226B hr₁ hsub₁ hvw hx₁ hb₁
    have hρ₁ : ∀ (e : PathElem) (S : PathElems), q ≠ π₁ ++ (e :: S) :=
      fun e S h => hb₁ ⟨e :: S, h⟩
    have hρ₂ : ∀ (e : PathElem) (S : PathElems), q ≠ π₂ ++ (e :: S) :=
      fun e S h => hb₂ ⟨e :: S, h⟩
    have hnv₀ : ¬ s.VisiblePath q := fun h =>
      hnv ((hw₂.visiblePath_iff q hρ₂).mpr ((hw₁.visiblePath_iff q hρ₁).mpr h))
    have hfc₀ : ¬ s.InsideFoldedHidingChain q a₀ := fun h =>
      hfc (Env.InsideFoldedHidingChain.transport (fun η hη => by rwa [hch a₀])
        (fun β hβ => (hw₂.insideFoldedHiding_iff q hρ₂).mpr
          ((hw₁.insideFoldedHiding_iff q hρ₁).mpr hβ)) h)
    have h₀ := hO q ℓ a₀ a p₀ p w₀ hx₀ hnv₀ hc hfc₀
    unfold HasType at h₀ ⊢
    exact ((hle₁ ∅).mono (hK _ _)).trans (((hle₀ ∅).mono (hK _ _)).trans h₀)

/-- **Kill-forms at `K` across a write of a value with no mutable borrow followed by a give-back
    write** (m229B; the generalization of `Env.KillFormsAtH_m226B.write2_giveBack` to a first
    written value that may have children, e.g. ReservedBorrow-Activate's loan side). -/
theorem Env.KillFormsAtH_m226B.write2_giveBackNoMB_m229B {s Ω₁ t : Env}
    (hO : Env.KillFormsAtH_m226B D Δ K C s) (hK : ∀ α₀ α, BC.Ctx.Le Ξ (K α₀ α))
    (hch : ∀ α₀, Env.chain t α₀ = Env.chain s α₀) {π₁ π₂ : Path} {o₁ n₁ o₂ n₂ : Value}
    (hr₁ : EnvRead s π₁ o₁) (hw₁ : EnvWrite s π₁ n₁ Ω₁)
    (hsub₁ : ∀ Α, BC.Subtype D Δ.toBC Ξ Α n₁.toBC o₁.toBC)
    (hno₁ : n₁.NoMB)
    (hr₂ : EnvRead Ω₁ π₂ o₂) (hw₂ : EnvWrite Ω₁ π₂ n₂ t)
    (hsub₂ : ∀ Α, BC.Subtype D Δ.toBC Ξ Α n₂.toBC o₂.toBC)
    (hvw : Env.VariantsWf D Δ s) (hvn₁ : n₁.VariantsWf D Δ.toBC)
    (hin : ∀ (S : PathElems) ℓ α₀ α τ_p_0 τ_p w, Read n₂ S (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
      ¬ t.VisiblePath (π₂ ++ S) → C (π₂ ++ S) α₀ α →
      ¬ t.InsideFoldedHidingChain (π₂ ++ S) α₀ → HasType D Δ (K α₀ α) ∅ w τ_p) :
    Env.KillFormsAtH_m226B D Δ K C t := by
  intro q ℓ a₀ a p₀ p w hx hnv hc hfc
  by_cases hb₂ : ∃ S : PathElems, q = π₂ ++ S
  · obtain ⟨S, rfl⟩ := hb₂
    obtain ⟨v₁, hv₁, hrx⟩ := EnvRead.split (π₀ := π₂.projs) (pos := π₂.pos) hx
    obtain rfl := EnvRead.det hv₁ hw₂.read_written
    exact hin S ℓ a₀ a p₀ p w hrx hnv hc hfc
  · obtain ⟨w₁, hx₁, hle₁⟩ := hw₂.readBackMB_m226B hr₂ hsub₂ (hw₁.variantsWf hvw hvn₁) hx hb₂
    have hb₁ : ¬ ∃ S : PathElems, q = π₁ ++ S := by
      rintro ⟨S, rfl⟩
      obtain ⟨v₁, hv₁, hrx⟩ := EnvRead.split (π₀ := π₁.projs) (pos := π₁.pos) hx₁
      obtain rfl := EnvRead.det hv₁ hw₁.read_written
      exact hno₁ S _ _ _ _ _ _ hrx
    obtain ⟨w₀, hx₀, hle₀⟩ := hw₁.readBackMB_m226B hr₁ hsub₁ hvw hx₁ hb₁
    have hρ₁ : ∀ (e : PathElem) (S : PathElems), q ≠ π₁ ++ (e :: S) :=
      fun e S h => hb₁ ⟨e :: S, h⟩
    have hρ₂ : ∀ (e : PathElem) (S : PathElems), q ≠ π₂ ++ (e :: S) :=
      fun e S h => hb₂ ⟨e :: S, h⟩
    have hnv₀ : ¬ s.VisiblePath q := fun h =>
      hnv ((hw₂.visiblePath_iff q hρ₂).mpr ((hw₁.visiblePath_iff q hρ₁).mpr h))
    have hfc₀ : ¬ s.InsideFoldedHidingChain q a₀ := fun h =>
      hfc (Env.InsideFoldedHidingChain.transport (fun η hη => by rwa [hch a₀])
        (fun β hβ => (hw₂.insideFoldedHiding_iff q hρ₂).mpr
          ((hw₁.insideFoldedHiding_iff q hρ₁).mpr hβ)) h)
    have h₀ := hO q ℓ a₀ a p₀ p w₀ hx₀ hnv₀ hc hfc₀
    unfold HasType at h₀ ⊢
    exact ((hle₁ ∅).mono (hK _ _)).trans (((hle₀ ∅).mono (hK _ _)).trans h₀)

/-- A mutable borrow read in the target of a value write whose written value holds no mutable
    borrow is a mutable borrow of the source, with a content the write lowers (m229B). -/
theorem Write.readBackMB_m229B {v v' old new : Value} {P : PathElems}
    (hr : Read v P old) (hw : Write v P new v') (hno : new.NoMB)
    (hsub : ∀ Α, BC.Subtype D Δ.toBC Ξ Α new.toBC old.toBC) (hvw : v.VariantsWf D Δ.toBC)
    {S : PathElems} {ℓ : LoanId} {a₀ : Lifetime} {a : Option Lifetime} {p₀ p : BC.Ty} {w' : Value}
    (hx : Read v' S (.mutBorrow ℓ a₀ a p₀ p w')) :
    ∃ w, Read v S (.mutBorrow ℓ a₀ a p₀ p w) ∧ ∀ Α, BC.Subtype D Δ.toBC Ξ Α w'.toBC w.toBC := by
  by_cases hS : ∀ T, S ≠ P ++ T
  · obtain ⟨r, hrd, hrel⟩ := hw.read_back_nonext hr hS hx
    rcases hrel with rfl | ⟨T, -, hwT, hrT⟩
    · exact ⟨w', hrd, fun _ => .reflOld rfl⟩
    · obtain ⟨w, rfl, hrel'⟩ := Value.WrapRel.mutBorrow_back (.inr ⟨T, hwT, hrT⟩)
        (fun ℓ₁ α₁ β₁ τ₁ τ₂ w₁ h => hno [] ℓ₁ α₁ β₁ τ₁ τ₂ w₁ (h ▸ .base rfl rfl)) rfl
      refine ⟨w, hrd, ?_⟩
      rcases hrel' with rfl | ⟨T', hw', hr'⟩
      · exact fun _ => .reflOld rfl
      · exact hw'.subtype_back_le hr' hsub ((hvw.read hrd).child (e := .deref) rfl)
  · push Not at hS
    obtain ⟨T, rfl⟩ := hS
    obtain ⟨m, hm, hmT⟩ := Read.split hx
    obtain rfl := Read.det hm hw.readback
    exact absurd hmT (hno T _ _ _ _ _ _)

/-- **Kill-forms across an in-place move** (m229B; MutableBorrow-Cyclic,
    PinnedMutableBorrow-Cyclic, ReservedBorrow-Cyclic): the node `old` at `π`, whose child along
    `e_s` is `c`, is rewritten to `nv`, every mutable borrow of which is read in `c'` below `Q`,
    `c'` being `c` with a leaf `oll` (no fold) rewritten to a value `lf` holding no mutable borrow.
    Every member of the target below `π` is a member of the source below `π ++ e_s` with a
    content the leaf write lowers, outside the same folds (`hvis`, `hC`: its visibility and class
    at the source). Above `π` the BC views lower (`hsub`). -/
theorem Env.KillFormsAtH_m226B.write_move_m229B {s t : Env}
    (hO : Env.KillFormsAtH_m226B D Δ K C s) (hK : ∀ α₀ α, BC.Ctx.Le Ξ (K α₀ α))
    (hch : ∀ α₀, Env.chain t α₀ = Env.chain s α₀) {π : Path} {old nv c c' lf oll : Value}
    {e_s : PathElem} {Q P : PathElems}
    (hr : EnvRead s π old) (he : old.childAt e_s = some c)
    (hnf : ∀ T n hdr τs vs ηs ζ φ, old ≠ .adt T n false hdr τs vs ηs ζ φ)
    (hw : EnvWrite s π nv t) (hsub : ∀ Α, BC.Subtype D Δ.toBC Ξ Α nv.toBC old.toBC)
    (hvw : Env.VariantsWf D Δ s)
    (hQ : Read nv Q c')
    (hmem : ∀ (S_t : PathElems) ℓ α₀ α τ_p_0 τ_p w,
      Read nv S_t (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
      ∃ S, S_t = Q ++ S ∧ Read c' S (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    (hrp : Read c P oll) (hwi : Write c P lf c') (hlf : lf.NoMB)
    (hleaf : ∀ e, oll.childAt e = none)
    (hollnf : ∀ T n hdr τs vs ηs ζ φ, oll ≠ .adt T n false hdr τs vs ηs ζ φ)
    (hsubl : ∀ Α, BC.Subtype D Δ.toBC Ξ Α lf.toBC oll.toBC)
    (hvis : ∀ (S : PathElems) ℓ α₀ α τ_p_0 τ_p w,
      EnvRead s (π ++ (e_s :: S)) (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) → C (π ++ (Q ++ S)) α₀ α →
      ¬ s.VisiblePath (π ++ (e_s :: S)))
    (hC : ∀ (S : PathElems) α₀ α, C (π ++ (Q ++ S)) α₀ α → C (π ++ (e_s :: S)) α₀ α) :
    Env.KillFormsAtH_m226B D Δ K C t := by
  intro q ℓ a₀ a p₀ p w hx hnv hc hfc
  have hty : ∀ {K' : BC.LftCtx} {u u₀ : Value}, (∀ Α, BC.Subtype D Δ.toBC K' Α u.toBC u₀.toBC) →
      HasType D Δ K' ∅ u₀ p → HasType D Δ K' ∅ u p := by
    intro K' u u₀ hle h
    unfold HasType at h ⊢
    exact (hle ∅).trans h
  have hρπ : ∀ (e : PathElem) (S : PathElems), π ≠ π ++ (e :: S) := by
    intro e S h
    have h' : π.projs = π.projs ++ e :: S := congrArg Path.projs h
    simp at h'
  by_cases hbelow : ∃ S : PathElems, q = π ++ S
  · obtain ⟨S_t, rfl⟩ := hbelow
    obtain ⟨v₁, hv₁, hrx⟩ := EnvRead.split (π₀ := π.projs) (pos := π.pos) hx
    obtain rfl := EnvRead.det hv₁ hw.read_written
    obtain ⟨S, rfl, hrS⟩ := hmem S_t ℓ a₀ a p₀ p w hrx
    obtain ⟨w₀, hrS₀, hle⟩ := Write.readBackMB_m229B hrp hwi hlf hsubl ((hvw _ _ hr).child he) hrS
    have hx₀ : EnvRead s (π ++ (e_s :: S)) (.mutBorrow ℓ a₀ a p₀ p w₀) :=
      EnvRead.append hr (Read.cons_iff.mpr ⟨c, he, hrS₀⟩)
    have hfold : ∀ β, s.InsideFoldedHiding (π ++ (e_s :: S)) β →
        t.InsideFoldedHiding (π ++ (Q ++ S)) β := by
      intro β hβ
      rcases hβ.append_cases hr with h | ⟨a', e, S', r, hT, hra, hf⟩
      · exact ((hw.insideFoldedHiding_iff π hρπ).mpr h).append (Q ++ S)
      · cases a' with
        | nil =>
            obtain ⟨Tau, n, αs, τs, υs, ηs, ζ, φ, rfl, -⟩ := hf
            exact absurd (Read.det hra (.base rfl rfl)) (fun h => hnf _ _ _ _ _ _ _ _ h.symm)
        | cons a₀' a'' =>
            simp only [List.cons_append, List.cons.injEq] at hT
            obtain ⟨rfl, rfl⟩ := hT
            obtain ⟨Tau, n, αs, τs, υs, ηs, ζ, φ, rfl, hη⟩ := hf
            obtain ⟨c₁, hc₁, hra'⟩ := Read.cons_iff.mp hra
            rw [he, Option.some.injEq] at hc₁
            subst hc₁
            obtain ⟨vs', hr'⟩ := Write.foldFwd_m229B hrp hwi hleaf hollnf hra'
            have h := Env.InsideFoldedHiding.of_read (e := e) (S := S') hw.read_written
              (hQ.append hr') ⟨Tau, n, αs, τs, vs', ηs, ζ, φ, rfl, hη⟩
            simpa only [List.append_assoc] using h
    have hfc₀ : ¬ s.InsideFoldedHidingChain (π ++ (e_s :: S)) a₀ := fun h =>
      hfc (Env.InsideFoldedHidingChain.transport (fun η hη => by rwa [hch a₀]) hfold h)
    exact hty (fun Α => (hle Α).mono (hK _ _))
      (hO _ ℓ a₀ a p₀ p w₀ hx₀ (hvis S ℓ a₀ a p₀ p w₀ hx₀ hc) (hC S a₀ a hc) hfc₀)
  · have hρ : ∀ (e : PathElem) (S : PathElems), q ≠ π ++ (e :: S) :=
      fun e S h => hbelow ⟨e :: S, h⟩
    obtain ⟨w₀, hx₀, hle₀⟩ := hw.readBackMB_m226B hr hsub hvw hx hbelow
    have hnv₀ : ¬ s.VisiblePath q := fun h => hnv ((hw.visiblePath_iff q hρ).mpr h)
    have hfc₀ : ¬ s.InsideFoldedHidingChain q a₀ :=
      fun h => hfc ((hw.ifhc_iff_m226B hch q hρ a₀).mpr h)
    exact hty (fun Α => (hle₀ Α).mono (hK _ _)) (hO q ℓ a₀ a p₀ p w₀ hx₀ hnv₀ hc hfc₀)

/-- The give-back leaf below a mutable loan (copy of the private `giveBack_le_moving` of
    `Core/FksMoving.lean`). -/
theorem Value.giveBackLe_mutLoan_m226B {vis : Bool} {α' : Option Lifetime} {α : Lifetime}
    {v_f : Value} {τ_f : BC.Ty} {τs : List BC.Ty} {ℓ : LoanId} {α₀ : Lifetime}
    (hto : v_f.toBC = latestFuture τ_f τs) (hα' : α' = some α ∨ α' = none) (Α : BC.LftSet) :
    BC.Subtype D Δ.toBC Ξ Α (if vis then .fakeMutLoan α' v_f else v_f).toBC
      (Value.mutLoan vis ℓ α₀ α τ_f τs).toBC := by
  cases vis with
  | true =>
      simp only [if_true, Value.toBC, hto]
      rcases hα' with rfl | rfl
      · exact .reflOld rfl
      · exact .mutLoan (α := none) (β := some α) rfl rfl (.deadLe (.emptyDead rfl)) (.reflOld rfl)
  | false =>
      simp only [Bool.false_eq_true, if_false, hto, Value.toBC]
      exact .reflOld rfl

end KillFormsAtGB

/- m229B: the six-field residue `Env.KillFormsAtMovingRest_m226B` of m226B is deleted: all ten
   moving rules are proved for KS-a's class (`ReorgEnd.ksaMoving_of_rest_m226B`). -/

section KSaGB

variable {Δ : TyVarCtx} {Γ : BC.LftCtx} {Alpha : Finset Lifetime} {Ω Ω_b Ω_f : Env}
  {Ω'_r : BC.Env}

/-- **No member of KS-a's class is visible** at a state whose outer frames are frozen in the entry
    context (m229B): its initial lifetime would be frozen there (`Env.OuterFramesFrozen` covers
    the initial lifetimes of the visible borrows), which the class excludes. -/
theorem ReorgEnd.KSClassAL_m226B.not_visible_m229B {Γ : BC.LftCtx} {Ω₀ s : Env}
    (hOF : Env.OuterFramesFrozen (Env.hctx Γ Ω₀) s)
    (hlen : s.curFrame.bindings.length = Ω₀.curFrame.bindings.length)
    {ρ : Path} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hr : EnvRead s ρ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    (hc : ReorgEnd.KSClassAL_m226B Γ Ω₀ ρ α₀ α) : ¬ s.VisiblePath ρ := by
  obtain ⟨hout, -, -, hfz, -⟩ := hc
  rintro ⟨x, root, hget, hva⟩
  obtain ⟨b, root', hb, hrd⟩ := EnvRead.iff_bindings.mp hr
  rw [hget] at hb
  cases hb
  have hout' : s.OutsideCurFrame ρ := by
    unfold Env.OutsideCurFrame at hout ⊢
    omega
  have hmem : (BC.Binder.named x, root) ∈ s.outFrames.bindings :=
    Env.mem_outFrames_bindings_iff.mpr ⟨ρ.pos, hout', hget⟩
  have ha : α₀ ∈ root.initLfts := Read.initLfts_subset hrd hva (by simp [Value.initLfts])
  exact hfz (hOF x root hmem (Finset.mem_union_right _ ha))

/-- **P3's moving rules, all ten, for KS-a's class at the run's steps** (m226B: the four
    give-backs into a mutable / virtual loan, from the proved `Env.GiveBackFormsM44`; m229B: the
    three give-back twins of m218 — CyclicMutableBorrow, ReservedBorrow-Activate,
    CyclicReservedBorrow — and the three in-place moves — MutableBorrow-Cyclic,
    PinnedMutableBorrow-Cyclic, ReservedBorrow-Cyclic, by `Env.KillFormsAtH_m226B.write_move_m229B`,
    a visible source member being excluded by `outer_frozen`). No hypothesis, no row. -/
theorem ReorgEnd.ksaMoving_of_rest_m226B
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hbatch : ShrEnvEnd (Env.hctx (Γ.kill Alpha) Ω) Ω Ω_b)
    (hinvf : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω_f) :
    Env.KillFormsAtMoving_m226B D Δ (Env.hctx (Γ.kill Alpha) Ω)
      (fun α₀ _ => (Env.hctx (Γ.kill Alpha) Ω).killOpt (some α₀)) (ReorgEnd.KSClassAL_m226B Γ Ω)
      (fun s t => ReorgEnd.Checked D Δ (Env.hctx (Γ.kill Alpha) Ω) Ω_b s ∧
        ReorgEnd.Checked D Δ (Env.hctx (Γ.kill Alpha) Ω) s t ∧
        ReorgEnd.Checked D Δ (Env.hctx (Γ.kill Alpha) Ω) t Ω_f) := by
  classical
  set Ξ := Env.hctx (Γ.kill Alpha) Ω with hΞdef
  have hgroup : BC.NoOutliveFrozen Γ Alpha := hinvf.group
  have hK : ∀ (α₀ : Lifetime) (α : Option Lifetime), BC.Ctx.Le Ξ (Ξ.killOpt (some α₀)) :=
    fun α₀ _ => BC.Ctx.Le.kill_self Ξ (some α₀)
  have hfrozen : Ξ.frozen = Γ.frozen ∪ Env.frz Γ Ω := by
    change (Γ.kill Alpha).frozen ∪ Ω.reach (Γ.kill Alpha).frozen = Γ.frozen ∪ Ω.reach Γ.frozen
    rw [hgroup.killSet_frozen]
  /- the facts at the two ends of a step of the run, the anchor chains it keeps, and the frame
     of a member of the class -/
  have hfacts : ∀ {s t : Env}, ReorgEnd.Checked D Δ Ξ Ω_b s → ReorgEnd.Checked D Δ Ξ s t →
      ReorgEnd.Checked D Δ Ξ t Ω_f →
      Env.StateFactsM21 D Δ Ξ s ∧ Env.StateFactsM21 D Δ Ξ t ∧
        (∀ α₀, Env.chain t α₀ = Env.chain s α₀) ∧
        t.curFrame.bindings.length = Ω.curFrame.bindings.length := by
    intro s t hpre hst hpost
    have htr : ReorgEnd D Δ Ξ s t := hst.toReorgEnd
    refine ⟨ReorgEnd.Checked.stateFactsM44 hinv hbatch hpre (hst.trans hpost) hinvf,
      ReorgEnd.Checked.stateFactsM44 hinv hbatch (hpre.trans hst) hpost hinvf,
      Env.chain_congr_perm (fun x => ReorgEnd.hidden_iff htr x)
        (fun p => ReorgEnd.anchors_iff htr p), ?_⟩
    rw [(hpre.trans hst).curFrameLen_m45, hbatch.curFrameLen_m45]
  /- a landed member of the class, with a kill-form at its view, has one at its initial
     lifetime -/
  have hland : ∀ {t : Env} {π_l : Path} {nv : Value} {S : PathElems} {ℓ' : LoanId}
      {β₀ : Lifetime} {β : Option Lifetime} {σ_0 σ : BC.Ty} {w : Value},
      Env.StateFactsM21 D Δ Ξ t → EnvRead t π_l nv →
      Read nv S (.mutBorrow ℓ' β₀ β σ_0 σ w) → β ≠ none →
      HasType D Δ (Ξ.killOpt β) ∅ w σ → HasType D Δ (Ξ.killOpt (some β₀)) ∅ w σ := by
    intro t π_l nv S ℓ' β₀ β σ_0 σ w ht hr hrS _ hk
    obtain ⟨Α, hv⟩ := ht.1.readValue_ext ht.2.2.1 (EnvRead.append hr hrS)
    exact HasType.kill_le hk hv.1
  have hslice : ∀ {s t : Env} {π_l : Path} {nv : Value} {S : PathElems} {ℓ' : LoanId}
      {β₀ : Lifetime} {β : Option Lifetime} {σ_0 σ : BC.Ty} {w : Value},
      Env.StateFactsM21 D Δ Ξ s → Env.StateFactsM21 D Δ Ξ t →
      t.curFrame.bindings.length = Ω.curFrame.bindings.length →
      Read nv S (.mutBorrow ℓ' β₀ β σ_0 σ w) →
      ReorgEnd.KSClassAL_m226B Γ Ω (π_l ++ S) β₀ β →
      Env.GBSliceM44 D Δ Ξ s t π_l nv S := by
    intro s t π_l nv S ℓ' β₀ β σ_0 σ w hs ht hlen hrS hc
    obtain ⟨hout, -, -, hfz, hβ⟩ := hc
    obtain ⟨a, rfl⟩ := Option.ne_none_iff_exists'.mp hβ
    refine ⟨hs, ht, ?_, ℓ', β₀, some a, σ_0, σ, w, hrS, .inl ?_⟩
    · unfold Env.OutsideCurFrame at hout ⊢
      rw [hlen]
      exact hout
    · rw [hfrozen]
      exact hfz
  /- the source of a step: outer frames frozen in the entry context, the entry's frame length -/
  have hvisS : ∀ {s : Env}, ReorgEnd.Checked D Δ Ξ Ω_b s → ReorgEnd.Checked D Δ Ξ s Ω_f →
      ∀ {ρ : Path} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty}
      {w : Value}, EnvRead s ρ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
      ReorgEnd.KSClassAL_m226B Γ Ω ρ α₀ α → ¬ s.VisiblePath ρ := by
    intro s hpre hpost ρ ℓ α₀ α τ_p_0 τ_p w hr hc
    have hup_live : ∀ c ∈ Ω.upConstraints, c.longer ∈ (Γ.kill Alpha).live := by
      have hbatchU : ∀ {u v : Env}, ShrEnvEnd Ξ u v → v.upConstraints = u.upConstraints := by
        intro u v h
        induction h with
        | refl => rfl
        | tail _ hlast ih =>
            cases hlast with
            | kill _ _ hw =>
                obtain ⟨-, -, rfl⟩ := hw
                exact ih
      intro c hc'
      exact hinvf.upWf.2 c (((hbatchU hbatch).symm.trans (ReorgEnd.upConstraints_eq (hpre.trans hpost).toReorgEnd).symm) ▸ hc')
    refine ReorgEnd.KSClassAL_m226B.not_visible_m229B
      (ReorgEnd.Checked.outerFramesFrozen_m223A hinv hgroup hup_live hbatch hpre) ?_ hr hc
    rw [hpre.curFrameLen_m45, hbatch.curFrameLen_m45]
  have hcyc : ∀ {v'_c : Value} {ℓ : LoanId} {Α_c : BC.LftSet} {β : Option Lifetime}
      {τ_p_0 τ_p τ_c_0 τ_c : BC.Ty} (S_t : PathElems) (ℓ' : LoanId) (β₀ : Lifetime)
      (β' : Option Lifetime) (σ_0 σ : BC.Ty) (w : Value),
      Read (.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v'_c) S_t
        (.mutBorrow ℓ' β₀ β' σ_0 σ w) →
      ∃ S, S_t = [PathElem.cycle] ++ S ∧ Read v'_c S (.mutBorrow ℓ' β₀ β' σ_0 σ w) := by
    intro v'_c ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c S_t ℓ' β₀ β' σ_0 σ w hrS
    cases S_t with
    | nil => cases Read.det hrS (.base rfl rfl)
    | cons e S =>
        obtain ⟨d, hd, hdS⟩ := Read.cons_iff.mp hrS
        cases e with
        | cycle =>
            simp only [Value.childAt, Option.some.injEq] at hd
            subst hd
            exact ⟨S, rfl, hdS⟩
        | var | deref | loan | bot | field | ifThenElse => simp [Value.childAt] at hd
  have hcml : ∀ {vis_l : Bool} {ℓ : LoanId} {Α_c : BC.LftSet} {α'_l : Option Lifetime}
      {τ_f : BC.Ty} {τs : List BC.Ty}, (Value.cyclicMutLoan vis_l ℓ Α_c α'_l τ_f τs).NoMB := by
    intro vis_l ℓ Α_c α'_l τ_f τs S ℓ' β₀ β σ_0 σ w h
    cases S with
    | nil => cases Read.det h (.base rfl rfl)
    | cons e S =>
        obtain ⟨d, hd, -⟩ := Read.cons_iff.mp h
        cases e with
        | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.childAt] at hd
  have hml : ∀ {vis_l : Bool} {ℓ : LoanId} {Α_c : BC.LftSet} {α₀ α_l : Lifetime}
      {α'_l : Option Lifetime} {τ_f : BC.Ty} {τs : List BC.Ty},
      (α'_l = some α_l ∨ α'_l = none) → ∀ Α', BC.Subtype D Δ.toBC Ξ Α'
        (Value.cyclicMutLoan vis_l ℓ Α_c α'_l τ_f τs).toBC
        (Value.mutLoan vis_l ℓ α₀ α_l τ_f τs).toBC := by
    intro vis_l ℓ Α_c α₀ α_l α'_l τ_f τs hsplit _
    cases vis_l with
    | false => exact .reflOld (by simp only [Value.toBC])
    | true =>
        simp only [Value.toBC]
        rcases hsplit with rfl | rfl
        · exact .mutLoan (α := some α_l) (β := some α_l) rfl rfl (.reflOld rfl) (.reflOld rfl)
        · exact .mutLoan (α := none) (β := some α_l) rfl rfl (.deadLe (.emptyDead rfl))
            (.reflOld rfl)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- MutableBorrow-Kill
    intro s Ω₁ t π_b π_l vis_l ℓ α₀ α_l α α'_l τ_p_0 τ_p τ_f τs v_c v_f Α_l hwf hΞ hR hO hrb hrl
      hdisj hα₀ hα' hw₁ hseq hw₂ hhid
    obtain ⟨hpre, hst, hpost⟩ := hR
    obtain ⟨hs, ht, hch, hlen⟩ := hfacts hpre hst hpost
    obtain ⟨Α, hv⟩ := hwf.readValue_ext hΞ hrb
    refine hO.write2_giveBack (hvw := hwf.variantsWf)
      (hvn₁ := (.of_leaf (fun _ _ _ _ _ => nofun) (fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl))) hK hch hrb hw₁ (fun _ => ?_)
      (fun e => by cases e with | _ => rfl) (fun _ _ _ _ _ _ h => by cases h)
      ((hw₁.read_disjoint hdisj).mpr hrl) hw₂
      (Value.giveBackLe_mutLoan_m226B hseq.toBC_latest (hα'.imp (·.2) (·.2))) ?_
    · simp only [Value.toBC]
      exact .mutBorrow rfl rfl (.deadLe (hα₀.leDead hv.1)) (.reflOld rfl) (.reflOld rfl)
    · intro S ℓ' β₀ β σ_0 σ w hrS _ hc _
      exact hland ht hw₂.read_written hrS hc.2.2.2.2
        (Env.GBSliceM44.mutBorrowKill_m44 Env.giveBackForms_m44 hwf hΞ hrb hrl hdisj hα₀ hα'
          hw₁ hseq hw₂ hhid (hslice hs ht hlen hrS hc) hrS)
  · -- VirtualMutableLoan
    intro s t π_l α₀ α α' v v_f τ_f τs Α_l hwf hΞ hR hO hr hα₀ hα' hseq hw hhid
    obtain ⟨hpre, hst, hpost⟩ := hR
    obtain ⟨hs, ht, hch, hlen⟩ := hfacts hpre hst hpost
    refine hO.write_giveBack (hvw := hwf.variantsWf) hK hch hr hw
      (Value.giveBackLe_virtualMutLoan_m44 hseq.toBC_latest (hα'.imp (·.2) (·.2))) ?_
    intro S ℓ' β₀ β σ_0 σ w hrS _ hc _
    exact hland ht hw.read_written hrS hc.2.2.2.2
      (Env.GBSliceM44.virtualMutLoan_m44 Env.giveBackForms_m44 hr hα₀ hα' hseq hw hhid
        (hslice hs ht hlen hrS hc) hrS)
  · -- MutableBorrow-Cyclic (m229B: the members move from `deref` to `cycle`)
    intro s t π_b π_l vis_l ℓ Α_c α₀ α_l α α'_l τ_p_0 τ_p τ_f τs v_c v'_c hwf hΞ hR hO hrb hrl
      hα₀ hα' hwc hw
    obtain ⟨hpre, hst, hpost⟩ := hR
    obtain ⟨-, -, hch, -⟩ := hfacts hpre hst hpost
    obtain ⟨Α, hv⟩ := hwf.readValue_ext hΞ hrb
    have hri : Read v_c π_l (.mutLoan vis_l ℓ α₀ α_l τ_f τs) := hrb.child_read rfl hrl
    have hsubl := hml (vis_l := vis_l) (ℓ := ℓ) (Α_c := Α_c) (α₀ := α₀) (τ_f := τ_f) (τs := τs)
      (hα'.imp (·.2) (·.2))
    have hle := hwc.subtype_back_le hri hsubl ((hwf.variantsWf _ _ hrb).child (e := .deref) rfl)
    refine hO.write_move_m229B (hvw := hwf.variantsWf) hK hch hrb (e_s := .deref) rfl (fun _ _ _ _ _ _ _ _ h => by cases h)
      hw (fun _ => ?_) (Q := [.cycle]) (Read.cons_iff.mpr ⟨v'_c, rfl, .base rfl rfl⟩) hcyc
      hri hwc hcml (fun e => by cases e with | _ => rfl) (fun _ _ _ _ _ _ _ _ h => by cases h)
      hsubl (fun _ _ _ _ _ _ _ hx hc => hvisS hpre (hst.trans hpost) hx hc) (fun _ _ _ h => h)
    simp only [Value.toBC]
    exact .mutBorrow rfl rfl (.deadLe (hα₀.leDead hv.1)) (.reflOld rfl) (hle _)
  · -- PinnedMutableBorrow-Kill
    intro s Ω₁ t π_b π_l vis_l ℓ α₀ α_l β α'_l τ_p_0 τ_p τ_c τ_f τs v_c v_f Α_l hwf hΞ hR hO hrb
      hrl hdisj hα₀ hα' hw₁ hseq hw₂ hhid
    obtain ⟨hpre, hst, hpost⟩ := hR
    obtain ⟨hs, ht, hch, hlen⟩ := hfacts hpre hst hpost
    obtain ⟨Α, hv⟩ := hwf.readValue_ext hΞ hrb
    refine hO.write2_giveBack (hvw := hwf.variantsWf)
      (hvn₁ := (.of_leaf (fun _ _ _ _ _ => nofun) (fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl))) hK hch hrb hw₁ (fun _ => ?_)
      (fun e => by cases e with | _ => rfl) (fun _ _ _ _ _ _ h => by cases h)
      ((hw₁.read_disjoint hdisj).mpr hrl) hw₂
      (Value.giveBackLe_mutLoan_m226B hseq.toBC_latest (hα'.imp (·.2) (·.2))) ?_
    · simp only [Value.toBC]
      exact .mutBorrow rfl rfl (.deadLe hv.2.2.2.2.2.2) (.reflOld rfl) (.reflOld rfl)
    · intro S ℓ' β₀ β' σ_0 σ w hrS _ hc _
      exact hland ht hw₂.read_written hrS hc.2.2.2.2
        (Env.GBSliceM44.pinnedMutBorrowKill_m44 Env.giveBackForms_m44 hwf hΞ hrb hrl hdisj hα₀
          hα' hw₁ hseq hw₂ hhid (hslice hs ht hlen hrS hc) hrS)
  · -- PinnedMutableBorrow-Cyclic (m229B: as MutableBorrow-Cyclic)
    intro s t π_b π_l vis_l ℓ Α_c α₀ α_l β α'_l τ_p_0 τ_p τ_c τ_f τs v_c v'_c hwf hΞ hR hO hrb
      hrl hα₀ hα' hwc hw
    obtain ⟨hpre, hst, hpost⟩ := hR
    obtain ⟨-, -, hch, -⟩ := hfacts hpre hst hpost
    obtain ⟨Α, hv⟩ := hwf.readValue_ext hΞ hrb
    have hri : Read v_c π_l (.mutLoan vis_l ℓ α₀ α_l τ_f τs) := hrb.child_read rfl hrl
    refine hO.write_move_m229B (hvw := hwf.variantsWf) hK hch hrb (e_s := .deref) rfl (fun _ _ _ _ _ _ _ _ h => by cases h)
      hw (fun _ => ?_) (Q := [.cycle]) (Read.cons_iff.mpr ⟨v'_c, rfl, .base rfl rfl⟩) hcyc
      hri hwc hcml (fun e => by cases e with | _ => rfl) (fun _ _ _ _ _ _ _ _ h => by cases h)
      (hml (Α_c := Α_c) (hα'.imp (·.2) (·.2))) (fun _ _ _ _ _ _ _ hx hc => hvisS hpre (hst.trans hpost) hx hc)
      (fun _ _ _ h => h)
    simp only [Value.toBC]
    exact .mutBorrow rfl rfl (.deadLe hv.2.2.2.2.2.2) (.reflOld rfl) (.reflOld rfl)
  · -- CyclicMutableBorrow (m229B: the give-back twin `Env.GBSliceM44.cyclicMutBorrow_m218I`)
    intro s Ω₁ t π_b π_l vis_l ℓ Α_c α_l β τ_p_0 τ_p τ_c_0 τ_c τ_f τs v_c v_f Α_l hwf hΞ hR hO
      hrb hrl hdisj hw₁ hseq hw₂
    obtain ⟨hpre, hst, hpost⟩ := hR
    obtain ⟨hs, ht, hch, hlen⟩ := hfacts hpre hst hpost
    obtain ⟨Α, hv⟩ := hwf.readValue_hctx hrb
    rw [hΞ] at hv
    have hhid : ∀ a, a ∈ s.hidden → a ∈ t.hidden :=
      Call.Env.hidden_two_writes_m218I hrb hw₁ ((hw₁.read_disjoint hdisj).mpr hrl) hw₂ (by
        cases vis_l with | false | true => simp [Value.hidden, hseq.hidden_eq])
    refine hO.write2_giveBack (hvw := hwf.variantsWf)
      (hvn₁ := (.of_leaf (fun _ _ _ _ _ => nofun) (fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl))) hK hch hrb hw₁ (fun _ => ?_)
      (fun e => by cases e with | _ => rfl) (fun _ _ _ _ _ _ h => by cases h)
      ((hw₁.read_disjoint hdisj).mpr hrl) hw₂
      (Value.giveBack_cyclicMutLoan_le hseq.toBC_latest) ?_
    · simp only [Value.toBC]
      exact .mutBorrow rfl rfl (.deadLe (And.left (And.right hv))) (.reflOld rfl) (.reflOld rfl)
    · intro S ℓ' β₀ β' σ_0 σ w hrS _ hc _
      exact hland ht hw₂.read_written hrS hc.2.2.2.2
        (Call.Env.GBSliceM44.cyclicMutBorrow_m218I Env.giveBackForms_m44 hwf hΞ hrb hrl hdisj
          hw₁ hseq hw₂ hhid (hslice hs ht hlen hrS hc) hrS)
  · -- ReservedBorrow-Activate (m229B: the twin `Env.GBSliceM44.resBorrowActivate_m218I`)
    intro s Ω₁ t π_l π_b res_l res_b vis ℓ α₀ α_b β₀ α_l β_b β_l τ_p_l τ_f_l τ_p_b τ_f_b_0 τ_f_b
      τ_s_l τ_s_b v_c v_p Α_b nl hwf hΞ hR hO hrl hrb hα₀ hdisj hseq hno hnlw heq hnlH hnlh hw₁ hw₂
    obtain ⟨hpre, hst, hpost⟩ := hR
    obtain ⟨hs, ht, hch, hlen⟩ := hfacts hpre hst hpost
    have hhid : ∀ a, a ∈ s.hidden → a ∈ t.hidden :=
      Call.Env.hidden_two_writes_m218I hrl hw₁ ((hw₁.read_disjoint hdisj).mpr hrb) hw₂ (by
        cases res_b with
        | false | true => simp [Value.hidden, hseq.hidden_eq, hnlh])
    refine hO.write2_giveBackNoMB_m229B (hvw := hwf.variantsWf)
      (hvn₁ := hnlw) hK hch hrl hw₁ (fun _ => .reflOld heq) hno
      ((hw₁.read_disjoint hdisj).mpr hrb) hw₂
      (fun _ => .reflOld (Value.resActivate_borrow hseq.toBC_latest)) ?_
    intro S ℓ' β₀' β' σ_0 σ w hrS _ hc _
    exact hland ht hw₂.read_written hrS hc.2.2.2.2
      (Call.Env.GBSliceM44.resBorrowActivate_m218I Env.giveBackForms_m44 hΞ hrl hrb hα₀ hdisj
        hseq heq hnlw hnlH hw₁ hw₂ hhid (hslice hs ht hlen hrS hc) hrS)
  · -- ReservedBorrow-Cyclic (m229B: the members move from `loan` to below the new wrappers)
    intro s t π_l nv hwf _ hR hO hex hw
    obtain ⟨res_l, vis, ℓ, α₀, β₀, α_l, β_l, τ_p_l, τ_f_l, τ_s_l, v_c, hrl, -, hbc,
      Q, Pi_b, old, nb, v'_c, hro, hleaf, hnf, hwc, hno, hnbc, hQ, hm⟩ := hex
    obtain ⟨hpre, hst, hpost⟩ := hR
    obtain ⟨-, -, hch, -⟩ := hfacts hpre hst hpost
    exact hO.write_move_m229B (hvw := hwf.variantsWf) hK hch hrl (e_s := .loan) rfl (fun _ _ _ _ _ _ _ _ h => by cases h)
      hw (fun _ => .reflOld hbc) hQ hm hro hwc hno hleaf hnf (fun _ => .reflOld hnbc)
      (fun _ _ _ _ _ _ _ hx hc => hvisS hpre (hst.trans hpost) hx hc) (fun _ _ _ h => h)
  · -- CyclicReservedBorrow (m229B: the twin `Env.GBSliceM44.cyclicResBorrow_m218I`)
    intro s Ω₁ t π_l π_b vis ℓ Α_c β₀ β β_b τ_f τ_b_0 τ_b τ_p τs τs' v_c v_p Α_b hwf hΞ hR hO
      hrl hrb hdisj hseq hw₁ hw₂
    obtain ⟨hpre, hst, hpost⟩ := hR
    obtain ⟨hs, ht, hch, hlen⟩ := hfacts hpre hst hpost
    have hhid : ∀ a, a ∈ s.hidden → a ∈ t.hidden :=
      Call.Env.hidden_two_writes_m218I hrl hw₁ ((hw₁.read_disjoint hdisj).mpr hrb) hw₂ (by
        simp [Value.hidden, hseq.hidden_eq])
    refine hO.write2_giveBack (hvw := hwf.variantsWf)
      (hvn₁ := Value.VariantsWf.mutLoan) hK hch hrl hw₁ (fun _ => ?_)
      (fun e => by cases e with | _ => rfl) (fun _ _ _ _ _ _ h => by cases h)
      ((hw₁.read_disjoint hdisj).mpr hrb) hw₂
      (fun _ => .reflOld (Value.cyclicResBorrow_mutBorrow hseq.toBC_latest)) ?_
    · cases vis with
      | false | true =>
          simp only [Value.toBC]
          exact .reflOld rfl
    · intro S ℓ' β₀' β' σ_0 σ w hrS _ hc _
      exact hland ht hw₂.read_written hrS hc.2.2.2.2
        (Call.Env.GBSliceM44.cyclicResBorrow_m218I Env.giveBackForms_m44 hrl hrb hdisj hseq hw₁
          hw₂ hhid (hslice hs ht hlen hrS hc) hrS)
  · -- CyclicReservedBorrow-MutReturn
    intro s t π_l vis ℓ Α_c β₀ β_l τ_f τs v_c v_p v_f Α_l hwf hΞ hR hO hrl hβ₀ hseq hw hhid
    obtain ⟨hpre, hst, hpost⟩ := hR
    obtain ⟨hs, ht, hch, hlen⟩ := hfacts hpre hst hpost
    refine hO.write_giveBack (hvw := hwf.variantsWf) hK hch hrl hw
      (Value.giveBackLe_mutReturn_m44 hseq.toBC_latest (BC.LftLe.endLft_left _)) ?_
    intro S ℓ' β₀' β σ_0 σ w hrS _ hc _
    exact hland ht hw.read_written hrS hc.2.2.2.2
      (Env.GBSliceM44.cyclicResBorrowMutReturn_m44 Env.giveBackForms_m44 hrl hβ₀ hseq hw hhid
        (hslice hs ht hlen hrS hc) hrS)

/-- **P3, row-free and residue-free** (m229B): KS-a at the end of the checked run, from `sim_inv`
    at the entry. -/
theorem ReorgEnd.outerProtKillForms_exit_rest_m226B
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hbatch : ShrEnvEnd (Env.hctx (Γ.kill Alpha) Ω) Ω Ω_b)
    (hsteps : ReorgEnd.Checked D Δ (Env.hctx (Γ.kill Alpha) Ω) Ω_b Ω_f)
    (hinvf : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω_f) :
    Env.OuterProtKillForms D Δ (Γ.kill Alpha) Ω_f :=
  have hbatchU : ∀ {u v : Env},
      ShrEnvEnd (Env.hctx (Γ.kill Alpha) Ω) u v → v.upConstraints = u.upConstraints := by
    intro u v h
    induction h with
    | refl => rfl
    | tail _ hlast ih =>
        cases hlast with
        | kill _ _ hw =>
            obtain ⟨-, -, rfl⟩ := hw
            exact ih
  have hup_live : ∀ c ∈ Ω.upConstraints, c.longer ∈ (Γ.kill Alpha).live := fun c hc =>
    hinvf.upWf.2 c (((hbatchU hbatch).symm.trans (ReorgEnd.upConstraints_eq hsteps.toReorgEnd).symm) ▸ hc)
  ReorgEnd.outerProtKillForms_exit_m226B hinv hinvf.group hup_live hbatch hsteps
    (ReorgEnd.ksaMoving_of_rest_m226B hinv hbatch hinvf)

/-! ### The kill-step half from the End's entry to the start of the post-phase walk -/

/-- **KS-a and KS-b across phases 2–3** (the first two components of `Env.KS3_m209C.endLifetimes`
    and `.dropDeadHidden`, without F‴ₕ): the closing End and the closing drop of the hidden dead
    shared loans. -/
theorem Env.ReorgInvariant.simKitKS_endExit_m226B {Ω_f Ω' : Env}
    (hinvf : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω_f)
    (hA : Env.OuterProtKillForms D Δ (Γ.kill Alpha) Ω_f)
    (hB : Env.FksViewKillProt D Δ (Γ.kill Alpha) Ω_f)
    (hH : Env.OuterProtKillFormsH_m281I D Δ (Γ.kill Alpha) Ω_f)
    (hend : Env.EndLifetimes D (Γ.kill Alpha) Ω_f Ω') :
    Env.SimKitKS D Δ (Γ.endLifetimes Alpha) [] Ω'.dropDeadHidden := by
  /- phase 2 -/
  have hhid : Ω'.hidden = Ω_f.hidden := Env.EndLifetimes.hidden_eq hend
  have hanc : ∀ p ∈ Ω'.anchors, p ∈ Ω_f.anchors :=
    fun ⟨_, _⟩ hp => (hend.mem_anchors.mp hp).left
  have hPle : ∀ G : BC.LftCtx, Env.prot G Ω' ⊆ Env.prot G Ω_f := fun G =>
    Env.prot_mono_of_anchors subset_rfl hanc
  have hFge : Env.frz (Γ.kill Alpha) Ω_f ⊆ Env.frz (Γ.kill Alpha) Ω' :=
    hend.reach_subset (Γ.kill Alpha).frozenLive
  have hnv : ∀ π, ¬ Ω'.VisiblePath π → ¬ Ω_f.VisiblePath π := fun π h h' =>
    h ((hend.visiblePath_iff π).mpr h')
  have hfold : ∀ π α₀, ¬ Ω'.InsideFoldedHidingChain π α₀ →
      ¬ Ω_f.InsideFoldedHidingChain π α₀ := by
    intro π α₀ h hc
    refine h ?_
    obtain ⟨η, hη, hi⟩ := hc.exists_hiding
    exact (hend.insideFoldedHiding hi).toChain (hη.imp id (hend.chain_subset_m209C α₀ η))
  have hA' : Env.OuterProtKillForms D Δ (Γ.endLifetimes Alpha) Ω' := by
    intro π ℓ α₀ a τ0 τp w' hr h1 h2 h3 h4 h5 h6
    obtain ⟨σ0, σp, w, hsrc, key⟩ := hinvf.killForm_endLifetimes_m209C hend hr
    refine key α₀ (hA π ℓ α₀ a σ0 σp w hsrc (hfold π α₀ h1) ((hend.outsideCurFrame_iff π).mp h2)
      (hnv π h3) (by rwa [hhid] at h4) (hPle _ h5) fun hc => h6 ?_)
    rcases Finset.mem_union.mp hc with hc | hc
    · exact Finset.mem_union_left _ hc
    · exact Finset.mem_union_right _ (hFge hc)
  have hB' : Env.FksViewKillProt D Δ (Γ.endLifetimes Alpha) Ω' := by
    intro π ℓ α₀ a τ0 τp w' hr h1 h2 h3 h4 h5
    obtain ⟨σ0, σp, w, hsrc, key⟩ := hinvf.killForm_endLifetimes_m209C hend hr
    exact key a (hB π ℓ α₀ a σ0 σp w hsrc (hnv π h1) ((hend.outsideCurFrame_iff π).mp h2)
      (by rwa [hhid] at h3) (by rwa [hhid] at h4) h5)
  /- round m287A: P2-K-H across phase 2, as KS-a (`reports/bc3-wC-m283.md` cp. 4: the twin of
     `Env.KS3_m209C.endLifetimes`) -/
  have hH' : Env.OuterProtKillFormsH_m281I D Δ (Γ.endLifetimes Alpha) Ω' := by
    intro π ℓ α₀ a τ0 τp w' hr h2 h3 h4 h5 h6 h8
    obtain ⟨σ0, σp, w, hsrc, key⟩ := hinvf.killForm_endLifetimes_m209C hend hr
    exact key a (hH π ℓ α₀ a σ0 σp w hsrc ((hend.outsideCurFrame_iff π).mp h2)
      (hnv π h3) (by rwa [hhid] at h4) (hPle _ h5) (fun hc => h6 (hFge hc)) h8)
  /- phase 3 -/
  have hancD : ∀ q, q ∈ Ω'.dropDeadHidden.anchors ↔ q ∈ Ω'.anchors := by
    intro q
    simp only [Env.anchors, Env.folds_dropDeadHidden]
  have hP : ∀ G : BC.LftCtx, Env.prot G Ω'.dropDeadHidden = Env.prot G Ω' := fun G =>
    Env.prot_congr_perm rfl hancD
  have hZ : Env.frz (Γ.endLifetimes Alpha) Ω'.dropDeadHidden =
      Env.frz (Γ.endLifetimes Alpha) Ω' := Env.frz_congr_perm_cE2 hancD
  have hty : ∀ {K : BC.LftCtx} {c c' : Value} {τ : BC.Ty}, c.toBC = c'.toBC →
      HasType D Δ K ∅ c' τ → HasType D Δ K ∅ c τ := by
    intro K c c' τ hcc hk
    unfold HasType at hk ⊢
    rwa [hcc]
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨p, Q⟩ ℓ α₀ a τ0 τp c hr h1 h2 h3 h4 h5 h6
    obtain ⟨Q', c', hr', hcc, hnv', hout, hfold'⟩ := Env.read_mutBorrow_dropDeadHidden_m209C hr
    simp only [Env.consAnonList_nil, Env.hidden_dropDeadHidden, hP, hZ] at h4 h5 h6 ⊢
    simp only [Env.hctx_dropDeadHidden]
    exact hty hcc (hA' ⟨p, Q'⟩ ℓ α₀ a τ0 τp c' hr' (hfold' α₀ h1) (hout h2) (hnv' h3) h4 h5 h6)
  · rintro ⟨p, Q⟩ ℓ α₀ a τ0 τp c hr h1 h2 h3 h4 h5
    obtain ⟨Q', c', hr', hcc, hnv', hout, -⟩ := Env.read_mutBorrow_dropDeadHidden_m209C hr
    simp only [Env.consAnonList_nil, Env.hidden_dropDeadHidden] at h3 h4 ⊢
    simp only [Env.hctx_dropDeadHidden]
    exact hty hcc (hB' ⟨p, Q'⟩ ℓ α₀ a τ0 τp c' hr' (hnv' h1) (hout h2) h3 h4 h5)
  · rintro ⟨p, Q⟩ ℓ α₀ a τ0 τp c hr h2 h3 h4 h5 h6 h8
    obtain ⟨Q', c', hr', hcc, hnv', hout, -⟩ := Env.read_mutBorrow_dropDeadHidden_m209C hr
    simp only [Env.consAnonList_nil, Env.hidden_dropDeadHidden, hP, hZ] at h4 h5 h6 ⊢
    simp only [Env.hctx_dropDeadHidden]
    exact hty hcc (hH' ⟨p, Q'⟩ ℓ α₀ a τ0 τp c' hr' (hout h2) (hnv' h3) h4 h5 h6 h8)

/-- **The kill-step half of the End kit at the start of the post-phase walk, from the End's
    entry** (rounds P1–P3 of `reports/bc3-wC-m209.md` composed): `Env.SimKitKS` at
    `Ω'.dropDeadHidden` in `Γ.endLifetimes Α`, from `sim_inv` at the entry, the checked run and the
    closing End. No hypothesis beyond the run (m229B: KS-a's moving rules all proved; KS-b by
    `Env.ClassKillFormsMovingRest.g2_m223A`, `Env.slotForms_m44`) except, since round m287A,
    P2-K-H at the end of the checked run (`hH`; its producer is Route K at
    `ReorgEnd.KSClassAF_m107B` with the entry `ReorgEnd.ksClassAF_entry_m281I`, round END-KS of
    `reports/bc3-wI-m281.md`; phases 2–3 carry it here). Round m294A: REACHED, through
    `ReorgEnd.simKitKS_walkStart_m294A` (`Call/Frame/EndKS294.lean`), which discharges `hH` by
    `ReorgEnd.outerProtKillFormsH_exit_m294A`; B8 carries the result along the post-phase walk.
    No row. -/
theorem ReorgEnd.simKitKS_walkStart_m226B {Ω' : Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hbatch : ShrEnvEnd (Env.hctx (Γ.kill Alpha) Ω) Ω Ω_b)
    (hsteps : ReorgEnd.Checked D Δ (Env.hctx (Γ.kill Alpha) Ω) Ω_b Ω_f)
    (hinvf : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω_f)
    (hH : Env.OuterProtKillFormsH_m281I D Δ (Γ.kill Alpha) Ω_f)
    (hend : Env.EndLifetimes D (Γ.kill Alpha) Ω_f Ω') :
    Env.SimKitKS D Δ (Γ.endLifetimes Alpha) [] Ω'.dropDeadHidden :=
  hinvf.simKitKS_endExit_m226B
    (ReorgEnd.outerProtKillForms_exit_rest_m226B hinv hbatch hsteps hinvf)
    (ReorgEnd.fksViewKillProt_exit_m226B hinv hbatch hsteps hinvf Env.slotForms_m44) hH hend

end KSaGB

end BorrowCheck.LLBCA

end
