module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Core.OuterAnchPeelExit
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.OuterAnchKit

@[expose] public section

/-!
# `outer_anchor` (stored form) across `Reorg-EndLifetimes` (round m151D)

The stored conjunct `Env.OuterAnchStoredP_m155I` (field `outerAnch` of `Env.CoreSimInvariant`) at
the exit of the runtime phase and the lifetime-ending sub-phase, from round m149A's per-rule
preservation read on the peeled roots (round m160A: `ReorgEnd.anchOKP_m160A`,
`Env.AnchOKAllP_m160A.endLifetimes`, `Core/OuterAnchPeelExit.lean`) at the pin predicate
`fun _ _ => False` (on a configuration path nothing blocks pinning for the empty set,
`Value.anchPinnableFalse_m151D`, so the stored form and m149A's per-root form agree there).

(C2) (`clean`) is not stored: it is derived at the phase's start, on the peeled root
(`Env.anchCleanP_root_m160A`): at a well-formed state with valid lifetimes the only bare-write
sites are cycle entries (`bareWriteSite_cycleEntry_m151D`, m148I's lemma), and a cycle entry is
never at a configuration path (read back on the root through the wrappers) under
`closed_cycles`.
-/

namespace BorrowCheck.LLBCA

/-! ### The empty pin predicate -/

/-- A node with a visible child does not block pinning for the empty set. -/
theorem Value.not_pinBlocks_false_m151D {v c : Value} {e : PathElem}
    (hc : v.visibleChildAt e = some c) : ¬ v.PinBlocks (fun _ => False) := by
  cases v with
  | resLoan res =>
      cases res with
      | false | true =>
          cases e with
          | deref | loan | bot | var | cycle | field | ifThenElse =>
            simp_all [Value.visibleChildAt]
  | lit | var | tuple | mutLoan | mutBorrow | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow
    | pinnedMutBorrow | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow
    | resBorrow | activatedResBorrow | cyclicResBorrow | activatedResLoan | cyclicResLoan
    | box | bot | fnPtr | ifThenElse | adt | variants =>
      cases e with
      | deref | loan | bot | var | cycle | field | ifThenElse =>
        simp_all [Value.visibleChildAt, Value.PinBlocks, Value.ownHidden, Value.foldInfo]

/-- A visible path is pinnable for the empty set, in any value. -/
theorem Value.VisibleAlong.pinnableFalse_m151D :
    ∀ {v : Value} {P : PathElems}, v.VisibleAlong P → v.PinnableAlong (fun _ => False) P
  | _, [], _ => fun P₁ e P₂ _ hP _ => by simp at hP
  | v, e :: P, hv => by
      obtain ⟨c, hc, hcv⟩ := Value.visibleAlong_cons.mp hv
      intro P₁ e' P₂ w hP hw
      cases P₁ with
      | nil =>
          rw [Read.det hw (.base rfl rfl)]
          exact Value.not_pinBlocks_false_m151D hc
      | cons e₁ P₁' =>
          simp only [List.cons_append, List.cons.injEq] at hP
          obtain ⟨rfl, hP⟩ := hP
          obtain ⟨d, hd, hwd⟩ := Read.cons_iff.mp hw
          have hcd : d = c := Option.some.inj (hd.symm.trans (Value.childAt_of_visibleChildAt hc))
          subst hcd
          exact Value.VisibleAlong.pinnableFalse_m151D hcv P₁' e' P₂ w hP hwd

/-- **A configuration path is pinnable for the empty set**, in any root. -/
theorem Value.anchPinnableFalse_m151D {root v : Value} {Q R : PathElems}
    {a : Option Lifetime} {τ_p₁ τ_c₁ : BC.Ty} {β : Option Lifetime} {τ_f : BC.Ty}
    {γ : Option Lifetime} (hvis : root.VisibleAlong Q)
    (hrK : Read root Q (.activatedResLoan a τ_p₁ τ_c₁ β τ_f (.fakeMutLoan γ v)))
    (hR : v.StructAlong R) : root.PinnableAlong (fun _ => False) (Q ++ .loan :: .loan :: R) := by
  have hfml : (Value.fakeMutLoan γ v).VisibleAlong (.loan :: R) :=
    Value.visibleAlong_cons.mpr ⟨v, rfl, hR.visibleAlong_m151D⟩
  have h2 : (Value.activatedResLoan a τ_p₁ τ_c₁ β τ_f (.fakeMutLoan γ v)).PinnableAlong
      (fun _ => False) (.loan :: .loan :: R) := by
    intro P₁ e P₂ u hP hu
    cases P₁ with
    | nil =>
        rw [Read.det hu (.base rfl rfl)]
        simp [Value.PinBlocks, Value.ownHidden, Value.foldInfo]
    | cons e₁ P₁' =>
        simp only [List.cons_append, List.cons.injEq] at hP
        obtain ⟨rfl, hP⟩ := hP
        obtain ⟨d, hd, hdu⟩ := Read.cons_iff.mp hu
        simp only [Value.childAt, Option.some.injEq] at hd
        subst hd
        exact hfml.pinnableFalse_m151D P₁' e P₂ u hP hdu
  exact hvis.pinnableFalse_m151D.append hrK h2

/-! ### The stored form and m149A's per-root form -/

/-- m149A's per-root form at the empty pin predicate gives the stored form. -/
theorem Value.AnchOK_m149A.toStored_m151D {G : Finset Lifetime} {root : Value}
    (h : root.AnchOK_m149A G (fun _ _ => False)) : root.AnchStored_m151D G :=
  ⟨fun Q a τ_p₁ τ_c₁ β τ_f c hvis hr => h.direct Q c ⟨hvis, a, τ_p₁, τ_c₁, β, τ_f, hr⟩,
    fun Q a τ_p₁ τ_c₁ β τ_f γ v R ℓ α₀ α τ_p_0 τ_p w hvis hrK hR hrM =>
      h.mb Q γ v R ℓ α₀ α τ_p_0 τ_p w ⟨hvis, a, τ_p₁, τ_c₁, β, τ_f, hrK⟩ hR hrM
        (Value.anchPinnableFalse_m151D hvis hrK hR)⟩

/-- The stored form with (C2) gives m149A's per-root form at any pin predicate. -/
theorem Value.AnchStored_m151D.toAnchOK_m151D {G : Finset Lifetime}
    {H : Lifetime → Lifetime → Prop} {root : Value} (h : root.AnchStored_m151D G)
    (hc : ∀ Q γ v R n, root.AnchorAt_m149A Q (.fakeMutLoan γ v) → v.StructAlong R →
      Read v R n → ¬ n.BareWriteSite_m147D) : root.AnchOK_m149A G H :=
  ⟨fun Q c ⟨hvis, a, τ_p₁, τ_c₁, β, τ_f, hr⟩ => h.child Q a τ_p₁ τ_c₁ β τ_f c hvis hr, hc,
    fun Q γ v R ℓ α₀ α τ_p_0 τ_p w ⟨hvis, a, τ_p₁, τ_c₁, β, τ_f, hrK⟩ hR hrM _ =>
      h.mb Q a τ_p₁ τ_c₁ β τ_f γ v R ℓ α₀ α τ_p_0 τ_p w hvis hrK hR hrM⟩

/-! ### (C2) at a state with valid lifetimes and closed cycles -/

theorem lftDead_of_le_m151D {Γ : BC.LftCtx} {x y : Option Lifetime} (h : BC.LftLe Γ x y) :
    BC.LftDead Γ y → BC.LftDead Γ x := by
  induction h with
  | refl heq =>
      subst heq
      exact id
  | assum hc =>
      intro hd
      cases hd with
      | dead he hn =>
          cases he
          exact absurd (Γ.liveValid _ hc).2 hn
      | emptyDead he => cases he
  | trans _ _ ih₁ ih₂ => exact fun hd => ih₁ (ih₂ hd)
  | deadLe hd => exact fun _ => hd

/-- At a well-formed value with valid lifetimes, the only bare-write sites of (C2) are the cycle
    entries (m148I's `bareWriteSite_cycleEntry_m148I`, `Tests/M148IAnchScratch.lean` in `int`). -/
theorem bareWriteSite_cycleEntry_m151D {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {allowDead : Bool} {n : Value}
    (hwf : n.WellFormed D Δ Γ Α allowDead) (hval : n.AllValidLifetimes Γ)
    (hb : n.BareWriteSite_m147D) :
    (∃ ℓ Α_c α τ_f τs, n = .cyclicMutLoan false ℓ Α_c α τ_f τs) ∨
      ∃ ℓ Α_c β₀ β τ_f_0 τ_f τ_p τs, n = .cyclicResBorrow ℓ Α_c β₀ β τ_f_0 τ_f τ_p τs := by
  have hnd : ∀ {a : Lifetime}, BC.LftDead Γ (some a) → BC.LftLive Γ a → False := by
    intro a hd hl
    cases hd with
    | dead he hn =>
        cases he
        exact hn hl
    | emptyDead he => cases he
  cases n with
  | mutLoan vis ℓ α₀ α τ_f τs =>
      cases vis with
      | true => exact hb.elim
      | false =>
          unfold Value.WellFormed at hwf
          unfold Value.AllValidLifetimes at hval
          exact (hnd (hwf.2.1 rfl) hval.2.1).elim
  | cyclicMutLoan vis ℓ Α_c α τ_f τs =>
      cases vis with
      | true => exact hb.elim
      | false => exact .inl ⟨ℓ, Α_c, α, τ_f, τs, rfl⟩
  | resLoan res ℓ α₀ α τ_p v_c vis β₀ β τ_f τs =>
      cases vis with
      | true => exact hb.elim
      | false =>
          unfold Value.WellFormed at hwf
          unfold Value.AllValidLifetimes at hval
          have hd : BC.LftDead Γ β := hwf.2.2.2.2.2.2.2.2.1 rfl
          exact (hnd (lftDead_of_le_m151D hwf.2.1 hd) hval.2.2.1).elim
  | cyclicResLoan vis ℓ Α_c β₀ β τ_f τs v_c =>
      cases vis with
      | true => exact hb.elim
      | false =>
          unfold Value.WellFormed at hwf
          unfold Value.AllValidLifetimes at hval
          exact (hnd (hwf.2.1 rfl) hval.2.1).elim
  | cyclicResBorrow ℓ Α_c β₀ β τ_f_0 τ_f τ_p τs =>
      exact .inr ⟨ℓ, Α_c, β₀, β, τ_f_0, τ_f, τ_p, τs, rfl⟩
  | resBorrow res ℓ α₀ α τ_p τs β₀ β τ_f_0 τ_f =>
      cases res with
      | true => exact hb.elim
      | false => exact absurd (res_true_of_live_m147D hwf hval) (by simp)
  | lit | var | tuple | mutBorrow | deadMutBorrow | cyclicMutBorrow | pinnedMutBorrow
  | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow | activatedResBorrow
  | activatedResLoan | box | adt | bot | fnPtr | ifThenElse | variants => exact hb.elim

/-- A visible path takes no `.cycle` edge. -/
theorem Value.VisibleAlong.cycle_not_mem_m151D :
    ∀ {v : Value} {P : PathElems}, v.VisibleAlong P → PathElem.cycle ∉ P
  | _, [], _ => List.not_mem_nil
  | v, e :: P, hv => by
      obtain ⟨c, hc, hcv⟩ := Value.visibleAlong_cons.mp hv
      intro hm
      rcases List.mem_cons.mp hm with rfl | hm
      · cases v with
        | lit | var | tuple | mutLoan | mutBorrow | deadMutBorrow | cyclicMutLoan
          | cyclicMutBorrow | pinnedMutBorrow | virtualMutLoan | fakeMutLoan | shrLoan
          | shrBorrow | deadShrBorrow | resBorrow | activatedResBorrow | cyclicResBorrow
          | activatedResLoan | cyclicResLoan | box | bot | fnPtr | ifThenElse | adt | resLoan
          | variants =>
            simp [Value.visibleChildAt] at hc
      · exact Value.VisibleAlong.cycle_not_mem_m151D hcv hm

/-- A configuration path `Q ++ .loan :: .loan :: R` takes no `.cycle` edge. -/
theorem anchPath_cycle_not_mem_m151D {root : Value} {Q R : PathElems} {v : Value}
    (hvis : root.VisibleAlong Q) (hR : v.StructAlong R) :
    PathElem.cycle ∉ Q ++ .loan :: .loan :: R := by
  intro hm
  rcases List.mem_append.mp hm with hm | hm
  · exact hvis.cycle_not_mem_m151D hm
  · rcases List.mem_cons.mp hm with he | hm
    · cases he
    · rcases List.mem_cons.mp hm with he | hm
      · cases he
      · rcases Value.StructAlong.edges_m151D hR _ hm with he | ⟨i, he⟩
        · cases he
        · cases he

/-- **(C2) at a state with valid lifetimes and closed cycles**, on one outer named root. -/
theorem Env.anchClean_root_m151D {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hcc : Ω.ClosedCycles) {i : Nat} {x : String}
    {root : Value} (hget : Ω.bindings[i]? = some (.named x, root)) :
    ∀ Q γ v R n, root.AnchorAt_m149A Q (.fakeMutLoan γ v) → v.StructAlong R → Read v R n →
      ¬ n.BareWriteSite_m147D := by
  intro Q γ v R n ⟨hvis, a, τ_p₁, τ_c₁, β, τ_f, hrK⟩ hR hn hb
  have hlook : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hrd : Read root (Q ++ .loan :: .loan :: R) n :=
    hrK.append (Read.cons_iff.mpr ⟨_, rfl, Read.cons_iff.mpr ⟨_, rfl, hn⟩⟩)
  have hrE : EnvRead Ω ⟨i, Q ++ .loan :: .loan :: R⟩ n := .base hlook hrd
  obtain ⟨Α, hwfn⟩ := hwf.toWellFormed.readValue_hctx hrE
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hvaln : n.AllValidLifetimes (Env.hctx Γ Ω) :=
    Value.AllValidLifetimes.read (hwf.allLive _ hmem) hrd
  rcases bareWriteSite_cycleEntry_m151D hwfn hvaln hb with
    ⟨ℓ, Α_c, α, τ_f', τs, rfl⟩ | ⟨ℓ, Α_c, β₀, β', τ_f_0, τ_f', τ_p, τs, rfl⟩
  · obtain ⟨π_b, β'', τ_p_0, τ_p, τ_c_0, τ_c, v_c, -, hpre⟩ := hcc.1 hrE
    obtain ⟨-, S, hS⟩ := hpre
    obtain ⟨posb, Pb⟩ := π_b
    simp only at hS
    have hc : PathElem.cycle ∈ Q ++ .loan :: .loan :: R := by
      rw [← hS]
      simp
    exact anchPath_cycle_not_mem_m151D hvis hR hc
  · obtain ⟨π_l, vis, β₁, τ_f₁, τs', v_c, hl, hpre⟩ := hcc.2 hrE
    obtain ⟨hpos, S, hS⟩ := hpre
    obtain ⟨posl, Pl⟩ := π_l
    simp only at hS hpos
    subst hpos
    have hS' : Pl ++ PathElem.loan :: S = Q ++ .loan :: .loan :: R := by simpa using hS
    cases hl with
    | base hl' hrl =>
        rw [Option.some.inj ((show Ω.lookup posl = _ from hl').symm.trans
          (show Ω.lookup posl = some root from hlook))] at hrl
        /- the `.loan` after `Pl` is in `Q`, or is one of the two after `Q`; `R` has none -/
        rcases List.append_eq_append_iff.mp hS' with ⟨c', hQ, hc'⟩ | ⟨c', hPl, hc'⟩
        · /- `Q = Pl ++ c'`, `.loan :: S = c' ++ .loan :: .loan :: R` -/
          cases c' with
          | nil =>
              simp only [List.append_nil] at hQ
              subst hQ
              have h₁ := Read.det hrl hrK
              cases h₁
          | cons e c'' =>
              simp only [List.cons_append, List.cons.injEq] at hc'
              obtain ⟨rfl, -⟩ := hc'
              subst hQ
              have hv := Value.visibleAlong_append_read_m151D hvis hrl
              obtain ⟨d, hd, -⟩ := Value.visibleAlong_cons.mp hv
              simp [Value.visibleChildAt] at hd
        · /- `Pl = Q ++ c'`, `c' ++ .loan :: S = .loan :: .loan :: R` -/
          subst hPl
          cases c' with
          | nil =>
              have h₁ := Read.det hrl (by simpa using hrK)
              cases h₁
          | cons e c'' =>
              simp only [List.cons_append, List.cons.injEq] at hc'
              obtain ⟨rfl, hc''⟩ := hc'
              cases c'' with
              | nil =>
                  have hrF := hrK.append ((Read.cons_iff (e := .loan)).mpr ⟨_, rfl, .base rfl rfl⟩)
                  have h₁ := Read.det hrl (by simpa using hrF)
                  cases h₁
              | cons e' c₃ =>
                  simp only [List.cons_append, List.cons.injEq] at hc''
                  obtain ⟨rfl, hc₃⟩ := hc''
                  have hmem' : PathElem.loan ∈ R := by
                    rw [hc₃]
                    simp
                  rcases Value.StructAlong.edges_m151D hR _ hmem' with he | ⟨_, he⟩
                  · cases he
                  · cases he

/-! ### (C2) on the peeled root -/

/-- On a configuration path read back on the root (`Q` visible, the anchor at `Q`, then a visible
    path of its content), every proper prefix ends at the anchor or at a node with a visible child
    at the next step. -/
theorem Value.anchPath_step_m160A {root c u : Value} {Q T Pl S : PathElems} {e : PathElem}
    {a : Option Lifetime} {τ_p₁ τ_c₁ : BC.Ty} {β : Option Lifetime} {τ_f : BC.Ty}
    (hvis : root.VisibleAlong Q) (hrK : Read root Q (.activatedResLoan a τ_p₁ τ_c₁ β τ_f c))
    (hT : c.VisibleAlong T) (hP : Q ++ .loan :: T = Pl ++ e :: S) (hu : Read root Pl u) :
    u = .activatedResLoan a τ_p₁ τ_c₁ β τ_f c ∨ ∃ d, u.visibleChildAt e = some d := by
  rcases List.append_eq_append_iff.mp hP with ⟨a', hPl, ha'⟩ | ⟨c', hQ, hc'⟩
  · cases a' with
    | nil =>
        simp only [List.append_nil] at hPl
        subst hPl
        exact .inl (Read.det hu hrK)
    | cons e' a'' =>
        simp only [List.cons_append, List.cons.injEq] at ha'
        obtain ⟨rfl, hT'⟩ := ha'
        subst hPl
        obtain ⟨y, hy, hyu⟩ := Read.split hu
        obtain rfl := Read.det hy hrK
        obtain ⟨d, hd, hdu⟩ := Read.cons_iff.mp hyu
        simp only [Value.childAt, Option.some.injEq] at hd
        subst hd
        rw [hT'] at hT
        have hv := Value.visibleAlong_append_read_m151D hT hdu
        obtain ⟨d', hd', -⟩ := Value.visibleAlong_cons.mp hv
        exact .inr ⟨d', hd'⟩
  · cases c' with
    | nil =>
        simp only [List.nil_append, List.cons.injEq] at hc'
        obtain ⟨rfl, -⟩ := hc'
        simp only [List.append_nil] at hQ
        subst hQ
        exact .inl (Read.det hu hrK)
    | cons e' c'' =>
        simp only [List.cons_append, List.cons.injEq] at hc'
        obtain ⟨rfl, -⟩ := hc'
        subst hQ
        have hv := Value.visibleAlong_append_read_m151D hvis hu
        obtain ⟨d', hd', -⟩ := Value.visibleAlong_cons.mp hv
        exact .inr ⟨d', hd'⟩

/-- **(C2) on the peeled root at a state with valid lifetimes and closed cycles** (twin of
    `Env.anchClean_root_m151D`): a configuration of the peeled root is read back on the root
    (`Read.peelW_back_vis_m160A`); a bare-write site there is a cycle entry
    (`bareWriteSite_cycleEntry_m151D`), whose cyclic borrow or loan would sit on the path at a
    node with a visible child or at the anchor (`Value.anchPath_step_m160A`). -/
theorem Env.anchCleanP_root_m160A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hcc : Ω.ClosedCycles) {i : Nat} {x : String}
    {root : Value} (hget : Ω.bindings[i]? = some (.named x, root)) :
    ∀ Q γ v R n, root.peelW_m155I.AnchorAt_m149A Q (.fakeMutLoan γ v) → v.StructAlong R →
      Read v R n → ¬ n.BareWriteSite_m147D := by
  intro Q' γ v' R' n' ⟨hvis', a, τ_p₁, τ_c₁, β, τ_f, hrK'⟩ hR' hn' hb'
  obtain ⟨Q, xa, hrQ, hvQ, hpx, h1, h2⟩ := Read.peelW_back_vis_m160A hrK' hvis'
  obtain ⟨c, rfl, hcp⟩ := (Value.peelW_inv_m160A h1 h2).left a τ_p₁ τ_c₁ β τ_f _ hpx
  obtain ⟨Z, c₀, hrZ, hvZ, -, hp0, h1c, h2c⟩ := Value.unwrap_m160A c
  rw [hcp] at hp0
  obtain ⟨v₀, rfl, rfl⟩ := (Value.peelW_inv_m160A h1c h2c).right.left γ v' hp0
  obtain ⟨R, m, hrR, hvR, hpm, h1m, h2m⟩ := Read.peelW_back_vis_m160A hn' hR'.visibleAlong_m151D
  subst hpm
  have hb : m.BareWriteSite_m147D := Value.bare_peelW_back_m160A ⟨h1m, h2m⟩ hb'
  have hT : c.VisibleAlong (Z ++ .loan :: R) :=
    (Read.visibleAlong_append hrZ _).mpr ⟨hvZ, Value.visibleAlong_cons.mpr ⟨_, rfl, hvR⟩⟩
  have hlook : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hrd : Read root (Q ++ .loan :: (Z ++ .loan :: R)) m :=
    hrQ.append (Read.cons_iff.mpr ⟨_, rfl, hrZ.append (Read.cons_iff.mpr ⟨_, rfl, hrR⟩)⟩)
  have hrE : EnvRead Ω ⟨i, Q ++ .loan :: (Z ++ .loan :: R)⟩ m := .base hlook hrd
  obtain ⟨Α, hwfn⟩ := hwf.toWellFormed.readValue_hctx hrE
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hvaln : m.AllValidLifetimes (Env.hctx Γ Ω) :=
    Value.AllValidLifetimes.read (hwf.allLive _ hmem) hrd
  rcases bareWriteSite_cycleEntry_m151D hwfn hvaln hb with
    ⟨ℓ, Α_c, α, τ_f', τs, rfl⟩ | ⟨ℓ, Α_c, β₀, β', τ_f_0, τ_f', τ_p, τs, rfl⟩
  · obtain ⟨π_b, β'', τ_p_0, τ_p, τ_c_0, τ_c, v_c, hcb, hpre⟩ := hcc.1 hrE
    obtain ⟨hpos, S, hS⟩ := hpre
    obtain ⟨posb, Pb⟩ := π_b
    simp only at hpos hS
    subst hpos
    have hS' : Q ++ .loan :: (Z ++ .loan :: R) = Pb ++ PathElem.cycle :: S := by
      simpa using hS.symm
    cases hcb with
    | base hl hrb =>
        obtain rfl : _ = root := Option.some.inj
          ((show Ω.lookup posb = _ from hl).symm.trans (show Ω.lookup posb = some root from hlook))
        rcases Value.anchPath_step_m160A hvQ hrQ hT hS' hrb with he | ⟨d, hd⟩
        · cases he
        · simp [Value.visibleChildAt] at hd
  · obtain ⟨π_l, vis, β₁, τ_f₁, τs', v_c, hcl, hpre⟩ := hcc.2 hrE
    obtain ⟨hpos, S, hS⟩ := hpre
    obtain ⟨posl, Pl⟩ := π_l
    simp only at hS hpos
    subst hpos
    have hS' : Q ++ .loan :: (Z ++ .loan :: R) = Pl ++ PathElem.loan :: S := by
      simpa using hS.symm
    cases hcl with
    | base hl' hrl =>
        obtain rfl : _ = root := Option.some.inj
          ((show Ω.lookup posl = _ from hl').symm.trans
            (show Ω.lookup posl = some root from hlook))
        rcases Value.anchPath_step_m160A hvQ hrQ hT hS' hrl with he | ⟨d, hd⟩
        · cases he
        · simp [Value.visibleChildAt] at hd

/-! ### The phase -/

/-- **`outer_anchor` (stored form) at the exit of `Reorg-EndLifetimes`** (twin of the
    `outer_frozen` half of `Env.SimInvariant.outerFrozenPinned_exit`): the per-root form at the
    phase's start (the stored conjunct with (C2) derived, on the peeled roots:
    `Env.anchCleanP_root_m160A`) is kept by every runtime step against the frozen set `G` of
    `Γ^Ω` (m149A's preservation on the peeled roots, `ReorgEnd.anchOKP_m160A`, at the pin
    predicate `fun _ _ => False`) and by the lifetime-ending sub-phase
    (`Env.AnchOKAllP_m160A.endLifetimes`); at the exit `G` lies in the frozen lifetimes of
    `kill(Γ, Α)^Ω'` (as for `outer_frozen`). -/
theorem Env.SimInvariant.outerAnch_exit_m151D {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime} {Ξ : BC.LftCtx} {Ω Ω_f Ω' : Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω) (hgroup : BC.NoOutliveFrozen Γ Alpha)
    (hsteps : ReorgEnd D Δ Ξ Ω Ω_f)
    (hend : Env.EndLifetimes D (Γ.kill Alpha) Ω_f Ω')
    (hΞ : ∀ a, a ∈ (Γ.kill Alpha).live ∨ a ∈ Ω.hidden → BC.LftLive Ξ a := by
      first
        | exact fun a h => (Env.hctx_live_mem_iff _ _ a).2 h) :
    Env.OuterAnchStoredP_m155I (Γ.endLifetimes Alpha) Ω' := by
  classical
  set K := Γ.kill Alpha
  have hOF : Env.OuterFrozen Γ Ω := by simpa only [Env.consAnonList_nil] using hinv.core.outerFrozen
  have hA0 : Env.OuterAnchStoredP_m155I Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.outerAnch
  have hcc : Ω.ClosedCycles := by simpa only [Env.consAnonList_nil] using hinv.closedCycles
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa [Env.consAnonList] using hinv.core.wellFormedAndLive
  set G := (Env.hctx Γ Ω).frozen
  have hG : ∀ a ∈ G, BC.LftLive Ξ a := by
    intro a ha
    rcases Finset.mem_union.mp (show a ∈ Γ.frozen ∪ Env.frz Γ Ω from ha) with hf | hf
    · exact hΞ a (.inl (hgroup.frozen_live hf))
    · exact hΞ a (.inr (List.mem_toFinset.mp (Env.frz_subset_hidden Γ Ω hf)))
  have hstart : Env.AnchOKAllP_m160A G (fun _ _ => False) Ω := by
    intro i x root hi hget
    have hm : (BC.Binder.named x, root) ∈ Ω.outFrames.bindings :=
      Env.mem_outFrames_bindings_iff_m151D.mpr ⟨i, hi, hget⟩
    exact Value.AnchStored_m151D.toAnchOK_m151D (hA0 x root hm)
      (Env.anchCleanP_root_m160A hwf hcc hget)
  have hA := ReorgEnd.anchOKP_m160A (Γf := Env.frozenCtx G) hsteps (fun x v hm => hOF x v hm)
    hcc.outerCycleFree hG hG hstart
  have hA' := hA.endLifetimes hend
  have hanc := ReorgEnd.anchors_iff hsteps
  have hKfr : K.frozen = Γ.frozen := hgroup.killSet_frozen
  have hfrz : Env.frz Γ Ω ⊆ Env.frz K Ω' := by
    intro y hy
    have hy' : y ∈ Ω_f.reach Γ.frozen :=
      Env.reach_mono_of_anchors subset_rfl (fun p hp => (hanc p).mpr hp) hy
    obtain ⟨ζ, hζ, ht⟩ := Env.mem_reach.mp hy'
    show y ∈ Ω'.reach K.frozen
    rw [hKfr]
    exact Env.mem_reach.mpr ⟨ζ, hζ, hend.transGen ht (Finset.mem_union_left _ (hgroup.frozen_live hζ))⟩
  intro x root hm
  obtain ⟨i, hi, hget⟩ := Env.mem_outFrames_bindings_iff_m151D.mp hm
  refine Value.AnchStored_m151D.mono (Value.AnchOK_m149A.toStored_m151D (hA' i x root hi hget)) ?_
  intro a ha
  show a ∈ K.frozen ∪ Env.frz K Ω'
  rcases Finset.mem_union.mp (show a ∈ Γ.frozen ∪ Env.frz Γ Ω from ha) with h | h
  · exact Finset.mem_union_left _ (hKfr ▸ h)
  · exact Finset.mem_union_right _ (hfrz h)

end BorrowCheck.LLBCA

end
