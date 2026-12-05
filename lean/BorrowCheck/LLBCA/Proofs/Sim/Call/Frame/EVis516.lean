module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.PinEntry447
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.GVisDG491
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.Unkill516

/-!
# FAIL-EVIS: a local endable root above a failing pinnable subject (round m516A)

`reports/bc3-wA-m516.md`; the fact of `reports/bc3-wI-m511.md` (m511I) with the subject class corrected by
`reports/bc3-wC-m513.md` (m513C: pinnable subjects with a view; crate DMB refutes m511I's class).

* `Env.EVis_m511I` (E_vis): a node at a VISIBLE prefix of a path whose BC view is ENDABLE (G_vis,
  `Env.TrigGVis_m471B`, with `Endable` in place of `DeadGood_m256A`);
* `Env.CrSubj_m513C`: the pinnable current-frame subjects with a view whose initial lifetime is hidden and
  unprotected, not visible (`Env.TrigSubj_m466B` plus non-visibility);
* `Env.FailEVis_m513C`: every subject failing (R) has E_vis.

Bridges: E_vis gives G_vis (`Env.EVis_m511I.gvis`); at an endable entry root every path has E_vis at
`Q₀ = []` (`Env.DeadGoodW_m403I.evis_m511I`, the regular-End corollary).

**The call-return End's entry (finding F1 of round m516A).** m511I's call-frame form (a 7th
`Call.CallerFacts` conjunct carried through the callee body) is not needed for the corrected class: the
sixth caller fact (`Call.CallerMbSyn_m443A`, stage (S)) gives every named caller-frame root at the return
state the syntactic clause `Value.MbSynV_m443A` at the gate `a ∉ Γ.live ∧ a ∉ reach(Γ.live)`, or makes it
the destination written at `P` with every extension of `P` entry-covered; the clause excludes every
pinnable subject of the gate (`Value.MbSynV_m443A.not_pinnable`), and every subject of
`Env.CrSubj_m513C` in `Γ = kill(Γ.freshBelow γ, {γ})` is one (`Env.CrSubj_m513C.entryCovered_m516A`).

Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx}

/-- Proof-only (m511I, round m516A): **E_vis** — a node at a VISIBLE prefix of `P` whose BC view is
    endable in `G`. -/
def Env.EVis_m511I (D : BC.DeclCtx) (Δ : TyVarCtx) (G : BC.LftCtx) (root : Value)
    (P : PathElems) : Prop :=
  ∃ (Q₀ R₀ : PathElems) (n : Value), P = Q₀ ++ R₀ ∧ root.VisibleAlong Q₀ ∧ Read root Q₀ n ∧
    BC.Ty.Endable D Δ.toBC G n.toBC

/-- Proof-only (m513C, round m516A): **the subjects of FAIL-EVIS** — a current-frame PINNABLE mutable
    borrow with a view, its initial lifetime hidden and unprotected in `Γ`, at a path that is not
    visible (`Env.TrigSubj_m466B` plus non-visibility). -/
def Env.CrSubj_m513C (Γ : BC.LftCtx) (Ω : Env) (π : Path) (x : String) (root : Value)
    (ℓ : LoanId) (α₀ α : Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value) : Prop :=
  ¬ Ω.OutsideCurFrame π ∧ Ω.bindings[π.pos]? = some (.named x, root) ∧
    Read root π.projs (.mutBorrow ℓ α₀ (some α) τ_p_0 τ_p w) ∧ root.PinAlong π.projs ∧
    root.PinnableAlong (fun η => η = α₀ ∨ η ∈ Ω.chain α₀) π.projs ∧
    α₀ ∈ Ω.hidden ∧ α₀ ∉ Env.prot Γ Ω ∧ ¬ root.VisibleAlong π.projs

/-- Proof-only (m513C, round m516A): **FAIL-EVIS** — every subject failing (R) in `Γ^Ω` has E_vis. -/
def Env.FailEVis_m513C (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env) : Prop :=
  ∀ (π : Path) (x : String) (root : Value) (ℓ : LoanId) (α₀ α : Lifetime) (τ_p_0 τ_p : BC.Ty)
    (w : Value), Env.CrSubj_m513C Γ Ω π x root ℓ α₀ α τ_p_0 τ_p w →
    ¬ HasType D Δ (Env.hctx Γ Ω) ∅ w τ_p → Env.EVis_m511I D Δ (Env.hctx Γ Ω) root π.projs

/-! ### Bridges -/

/-- **E_vis gives G_vis** (m511I, kernel-checked there), given well-formed BC views of the nodes. -/
theorem Env.EVis_m511I.gvis {Δ : TyVarCtx} {G : BC.LftCtx} {root : Value} {P : PathElems}
    (hD : D.WellFormed) (hwf : ∀ Q n, Read root Q n → n.toBC.WellFormed D Δ.toBC)
    (h : Env.EVis_m511I D Δ G root P) : Env.TrigGVis_m471B D Δ G root P := by
  obtain ⟨Q₀, R₀, n, hP, hv, hr, he⟩ := h
  exact ⟨Q₀, R₀, n, hP, hv, hr, BC.Ty.Endable.deadGood_m256A hD he (hwf Q₀ n hr)⟩

/-- **The regular-End corollary** (m511I, kernel-checked there): at a current-frame binding named by an
    endable entry root, the root's BC view is endable in `Γ^Ω`, so every path has E_vis at `Q₀ = []`. -/
theorem Env.DeadGoodW_m403I.evis_m511I {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Alpha : Finset Lifetime} {Ω₀ Ω : Env} (hdg : Env.DeadGoodW_m403I D Δ Γ Alpha Ω₀ Ω)
    (hwfL : Env.WellFormedAndLive D Δ (Γ.endLifetimes Alpha) Ω)
    (hhw : Env.HiddenWf (Γ.endLifetimes Alpha) Ω) {p : Nat} {x : String} {root : Value}
    (hget : Ω.bindings[p]? = some (.named x, root)) (hlt : p < Ω.curFrame.bindings.length)
    (hE : Env.EntryEndableRoot_m409B D Δ Γ Alpha Ω₀ x) (P : PathElems) :
    Env.EVis_m511I D Δ (Env.hctx (Γ.endLifetimes Alpha) Ω) root P := by
  have hD : D.WellFormed := hwfL.declsWf
  have hcurget : Ω.curFrame.bindings[p]? = some (.named x, root) := by
    have hget' := hget
    rw [Ω.bindings_eq_curFrame_append, List.getElem?_append_left hlt] at hget'
    exact hget'
  have hendr : root.toBC.Endable D Δ.toBC (Γ.endLifetimes Alpha) := by
    apply hdg x root.toBC _ hE
    simp only [Env.toBC, bindingsToBC]
    exact List.mem_filterMap.mpr ⟨_, List.mem_of_getElem? hcurget, rfl⟩
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hw := ((hwfL.bindingsWf _ hmem).weak hD).toBCWF
  have hdisj := hhw.2.2.1 x root hmem
  have hX : ∀ y ∈ Ω.hidden, y ∉ root.toBC.lifetimes := by
    intro y hy hyl
    have hm : y ∈ Ω.hidden.toFinset ∩ root.toBC.lifetimes :=
      Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hy, hyl⟩
    rw [hdisj] at hm
    simp at hm
  exact ⟨[], P, root, by simp, trivial, .base rfl rfl,
    BC.Ty.Endable.hctx_of_not_mem hD hendr hX hw.toL hw.closed⟩

/-- The corrected class contains the walk triggers at a non-visible path (m513C, kernel-checked there). -/
theorem Env.TrigSubj_m466B.crSubj_m513C {Γ : BC.LftCtx} {Ω : Env} {π : Path} {x : String}
    {root : Value} {ℓ : LoanId} {α₀ α : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (h : Env.TrigSubj_m466B Γ Ω π x root ℓ α₀ α τ_p_0 τ_p w) (hnv : ¬ root.VisibleAlong π.projs) :
    Env.CrSubj_m513C Γ Ω π x root ℓ α₀ α τ_p_0 τ_p w := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, hnv⟩

/-- A subject of the corrected class is a subject of the trigger cover. -/
theorem Env.CrSubj_m513C.trigSubj_m516A {Γ : BC.LftCtx} {Ω : Env} {π : Path} {x : String}
    {root : Value} {ℓ : LoanId} {α₀ α : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (h : Env.CrSubj_m513C Γ Ω π x root ℓ α₀ α τ_p_0 τ_p w) :
    Env.TrigSubj_m466B Γ Ω π x root ℓ α₀ α τ_p_0 τ_p w := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, -⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7⟩

/-! ### The call-return End's entry (F1) -/

/-- **No subject of the corrected class outside the entry covers at a state where every named
    current-frame root satisfies stage (S)'s clause** (round m516A, finding F1): at the gate
    `a ∉ Γ.live ∧ a ∉ reach(Γ.live)`, every named current-frame root satisfies `Value.MbSynV_m443A`, or
    is written at a path `P` of a root that does, every extension of `P` being covered by `EC`. A subject
    of `Env.CrSubj_m513C` (hidden, hence not live; unprotected, hence not reached from `Γ.live`) is
    pinnable for its chain, so it lies below such a `P` — the argument of `Env.PinInv_m447A.entry_m447A`,
    whose conclusion it sharpens (no forgettable-cover disjunct). -/
theorem Env.CrSubj_m513C.entryCovered_m516A {Γ : BC.LftCtx} {Ω : Env} {EC : Path → Prop}
    (hXnl : ∀ a ∈ Ω.hidden, a ∉ Γ.live)
    (hb : ∀ {pos : Nat} {x : String} {u' : Value},
      Ω.curFrame.bindings[pos]? = some (.named x, u') →
      u'.MbSynV_m443A (fun a => a ∉ Γ.live ∧ a ∉ Ω.reach Γ.live) Ω ∨
        ∃ (u_c : Value) (P : PathElems) (v : Value),
          u_c.MbSynV_m443A (fun a => a ∉ Γ.live ∧ a ∉ Ω.reach Γ.live) Ω ∧ Write u_c P v u' ∧
          ∀ T, EC ⟨pos, P ++ T⟩)
    {π : Path} {x : String} {root : Value} {ℓ : LoanId} {α₀ α : Lifetime} {τ_p_0 τ_p : BC.Ty}
    {w : Value} (hs : Env.CrSubj_m513C Γ Ω π x root ℓ α₀ α τ_p_0 τ_p w) : EC π := by
  obtain ⟨hcur, hget, hrr, hpaP, hpa, hα₀, hunp, -⟩ := hs
  have hlt : π.pos < Ω.curFrame.bindings.length := Nat.lt_of_not_le hcur
  have hcg : Ω.curFrame.bindings[π.pos]? = some (.named x, root) := by
    rw [Env.curFrame_bindings_getElem? hlt]
    exact hget
  have hg : α₀ ∉ Γ.live ∧ α₀ ∉ Ω.reach Γ.live := ⟨hXnl α₀ hα₀, hunp⟩
  have hvar : PathElem.var ∉ π.projs := hpaP.var_not_mem
  rcases hb hcg with h | ⟨u_c, P, v, h, hw, hEC⟩
  · exact absurd hpa (h.not_pinnable hrr hg hvar)
  · by_cases hP : P <+: π.projs
    · obtain ⟨T, hT⟩ := hP
      have h' := hEC T
      rw [hT] at h'
      exact h'
    · exfalso
      obtain ⟨x₀, hx₀, h0 | ⟨e, T, hwx⟩⟩ := hw.read_back_shell_m447A hrr hP
      · subst h0
        refine h.not_pinnable hx₀ hg hvar fun P₁ e P₂ y hP₁ hy hblk => ?_
        have hn : ¬ P <+: P₁ := fun ⟨Z, hZ⟩ =>
          hP ⟨Z ++ e :: P₂, by rw [hP₁, ← hZ, List.append_assoc]⟩
        obtain ⟨y', hy', h1 | ⟨e', T', hwy⟩⟩ := hw.read_fwd_shell_m447A hy hn
        · subst h1
          exact hpa P₁ e P₂ y' hP₁ hy' hblk
        · exact hpa P₁ e P₂ y' hP₁ hy' ((hwy.shell_m447A.1 _).mpr hblk)
      · obtain ⟨w', rfl⟩ := hwx.shell_m447A.2 rfl
        refine h.not_pinnable hx₀ hg hvar fun P₁ e P₂ y hP₁ hy hblk => ?_
        have hn : ¬ P <+: P₁ := fun ⟨Z, hZ⟩ =>
          hP ⟨Z ++ e :: P₂, by rw [hP₁, ← hZ, List.append_assoc]⟩
        obtain ⟨y', hy', h1 | ⟨e', T', hwy⟩⟩ := hw.read_fwd_shell_m447A hy hn
        · subst h1
          exact hpa P₁ e P₂ y' hP₁ hy' hblk
        · exact hpa P₁ e P₂ y' hP₁ hy' ((hwy.shell_m447A.1 _).mpr hblk)

/-- **FAIL-EVIS at a state where every named current-frame root satisfies stage (S)'s clause** (round
    m516A): it is the entry covers' business only — every subject lies below one
    (`Env.CrSubj_m513C.entryCovered_m516A`). At the CallPtr `End {γ}`'s entry `Ωr` the clause is
    `Call.callPtr_pinIfHard_m447A`'s `hent` (from the sixth caller fact and the destination write). -/
theorem Env.FailEVis_m513C.of_entry_m516A {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    {EC : Path → Prop} (hXnl : ∀ a ∈ Ω.hidden, a ∉ Γ.live)
    (hb : ∀ {pos : Nat} {x : String} {u' : Value},
      Ω.curFrame.bindings[pos]? = some (.named x, u') →
      u'.MbSynV_m443A (fun a => a ∉ Γ.live ∧ a ∉ Ω.reach Γ.live) Ω ∨
        ∃ (u_c : Value) (P : PathElems) (v : Value),
          u_c.MbSynV_m443A (fun a => a ∉ Γ.live ∧ a ∉ Ω.reach Γ.live) Ω ∧ Write u_c P v u' ∧
          ∀ T, EC ⟨pos, P ++ T⟩)
    (hEC : ∀ (π : Path) (x : String) (root : Value), EC π →
      Ω.bindings[π.pos]? = some (.named x, root) → Env.EVis_m511I D Δ (Env.hctx Γ Ω) root π.projs) :
    Env.FailEVis_m513C D Δ Γ Ω := fun π x root _ _ _ _ _ _ hs _ =>
  hEC π x root (hs.entryCovered_m516A hXnl hb) hs.2.1

end BorrowCheck.LLBCA

end
