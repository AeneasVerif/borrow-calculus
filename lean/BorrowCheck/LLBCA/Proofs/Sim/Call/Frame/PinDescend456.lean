module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.PinWalk451
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.OuterWalk

/-!
# The push-down (D′) of a forgettable ancestor to the subject itself (round m456A)

`reports/bc3-wA-m456.md`, item (c). The pinning invariant `Env.PinInv_m447A` gives a pinnable
subject `M` a forgettable ancestor-or-self in the phase context (`Env.ForgCov_m388A`). The walk's
cover wants `M` itself forgettable (F_M, the first disjunct of `Env.CovAt_m437A`). A pinnable path
crosses no forgettability source (every source blocks pinning, `Value.pinBlocks_of_source_m447A`),
no `⊥` (a `⊥` child hangs below a blocker) and, being `var`-free, no variable payload; so the
per-node descent `Value.forgettable_child_any` (every node kind, folds through their declared field
types, activated reserved nodes through their stored types; a fold on a `⊥`-free path is
unanchored, `Read.anchorsHidden`) carries the forgettability of the ancestor down to `M`, through
any number of folds and activated reserved nodes (the ARL of the cover's subject class included).

* `Value.forgDescend_m456A`: the descent along a forget-free, `var`-free path;
* `Value.forgetFree_of_pinnable_m456A`: a pinnable path is forget-free;
* `Env.ForgCov_m388A.self_m456A`: a forgettable ancestor-or-self of a pinnable, `var`-free position
  makes the node there forgettable.

Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx} {Δ : TyVarCtx}

/-- **The descent of forgettability along a path** (round m456A): a forgettable node `x` whose
    path `R` to `u` crosses no forgettability source and no variable has `u` forgettable (at some
    index and flag), by `Value.forgettable_child_any` at every step. -/
theorem Value.forgDescend_m456A {Ξ : BC.LftCtx} (hD : D.WellFormed) :
    ∀ {R : PathElems} {x u : Value} {Αw : BC.LftSet} {ad : Bool},
      x.WellFormed D Δ Ξ Αw ad → x.AnchorsHidden → x.ForgetFreeAlong R → PathElem.var ∉ R →
      Read x R u → (∃ (Α : BC.LftSet) (ins : Bool), BC.Forgettable D Δ.toBC Ξ Α ins x.toBC) →
      ∃ (Α : BC.LftSet) (ins : Bool), BC.Forgettable D Δ.toBC Ξ Α ins u.toBC
  | [], x, u, _, _, _, _, _, _, hr, hf => by
      obtain rfl : u = x := Read.det hr (.base rfl rfl)
      exact hf
  | e :: R, x, u, _, _, hwf, hah, hff, hvar, hr, ⟨_, _, hf⟩ => by
      obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
      have hfs : x.forgetSourceAt e = none := hff.1
      obtain ⟨_, hwf'⟩ := hwf.read (Read.cons_iff.mpr ⟨c, hc, .base rfl rfl⟩) hD
      rcases Value.forgettable_child_any hD hwf hah hfs hc hf with hfc | ⟨n, rfl⟩
      · exact Value.forgDescend_m456A hD hwf' (hah.child hfs hc) (hff.2 c hc)
          (fun h => hvar (List.mem_cons_of_mem _ h)) hrc hfc
      · cases e with
        | var => exact absurd (List.mem_cons_self ..) hvar
        | deref | loan | bot | cycle | field | ifThenElse => simp [Value.childAt] at hc

/-- **A pinnable path is forget-free** (round m456A): every forgettability source blocks pinning
    (`Value.pinBlocks_of_source_m447A`). -/
theorem Value.forgetFree_of_pinnable_m456A {K : Lifetime → Prop} :
    ∀ {P : PathElems} {v : Value},
      (∀ (P₁ : PathElems) (e : PathElem) (P₂ : PathElems) (y : Value), P = P₁ ++ e :: P₂ →
        Read v P₁ y → ¬ y.PinBlocks K) → v.ForgetFreeAlong P
  | [], _, _ => trivial
  | e :: P, v, h => by
      refine ⟨?_, fun c hc => Value.forgetFree_of_pinnable_m456A
        fun P₁ e' P₂ y hP hy => h (e :: P₁) e' P₂ y (by rw [hP]; rfl)
          (Read.cons_iff.mpr ⟨c, hc, hy⟩)⟩
      cases hs : v.forgetSourceAt e with
      | none => rfl
      | some c =>
          exact absurd (Value.pinBlocks_of_source_m447A hs K) (h [] e P v rfl (.base rfl rfl))

/-- **A forgettable ancestor-or-self of a pinnable, `var`-free position makes the node there
    forgettable** (round m456A, (D′)): the cover node descends to the position
    (`Value.forgDescend_m456A`), its anchors hidden (`hidden_wf`'s last part, carried down the
    forget-free path, `Value.AnchorsHidden.read_forgetFree`), well formed in the phase context. -/
theorem Env.ForgCov_m388A.self_m456A {Ξ : BC.LftCtx} {s : Env} (hD : D.WellFormed)
    (hah : ∀ b v, (b, v) ∈ s.bindings → v.AnchorsHidden)
    (hwf : ∀ p ∈ s.bindings, ∃ (Α : BC.LftSet) (ad : Bool), p.2.WellFormed D Δ Ξ Α ad)
    {π : Path} {u : Value} {K : Lifetime → Prop} (hu : EnvRead s π u)
    (hvar : PathElem.var ∉ π.projs)
    (hpin : ∀ (P₁ : PathElems) (e : PathElem) (P₂ : PathElems) (y : Value),
      π.projs = P₁ ++ e :: P₂ → EnvRead s ⟨π.pos, P₁⟩ y → ¬ y.PinBlocks K)
    (hc : Env.ForgCov_m388A D Δ Ξ s π) :
    ∃ (Α : BC.LftSet) (ins : Bool), BC.Forgettable D Δ.toBC Ξ Α ins u.toBC := by
  obtain ⟨Q, R, n, Α, ins, hQR, hn, hf⟩ := hc
  obtain ⟨root, hl, hru⟩ : ∃ root, s.lookup π.pos = some root ∧ Read root π.projs u := by
    cases hu with
    | base hl hrd => exact ⟨_, hl, hrd⟩
  have hrn : Read root Q n := (EnvRead.root_iff_m380A hl).mp hn
  obtain ⟨b, hmem⟩ := Env.mem_bindings_of_lookup hl
  have hpinR : ∀ (P₁ : PathElems) (e : PathElem) (P₂ : PathElems) (y : Value),
      π.projs = P₁ ++ e :: P₂ → Read root P₁ y → ¬ y.PinBlocks K :=
    fun P₁ e P₂ y hP hy => hpin P₁ e P₂ y hP ((EnvRead.root_iff_m380A hl).mpr hy)
  have hffQ : root.ForgetFreeAlong Q := by
    cases R with
    | nil =>
        rw [List.append_nil] at hQR
        exact Value.forgetFree_of_pinnable_m456A fun P₁ e P₂ y hP hy =>
          hpinR P₁ e P₂ y (hQR.trans hP) hy
    | cons e₀ R₀ =>
        exact Value.forgetFree_of_pinnable_m456A fun P₁ e P₂ y hP hy =>
          hpinR P₁ e (P₂ ++ e₀ :: R₀) y (by rw [hQR, hP]; simp) hy
  have hffR : n.ForgetFreeAlong R := Value.forgetFree_of_pinnable_m456A
    fun P₁ e P₂ y hP hy => hpinR (Q ++ P₁) e P₂ y (by rw [hQR, hP]; simp) (hrn.append hy)
  have hahn : n.AnchorsHidden := (hah b root hmem).read_forgetFree hffQ hrn
  obtain ⟨Α₀, ad₀, hwfR⟩ := hwf (b, root) hmem
  obtain ⟨_, hwfn⟩ := hwfR.read hrn hD
  have hrnu : Read n R u := by
    rw [hQR] at hru
    obtain ⟨m, hm, hmu⟩ := hru.split
    obtain rfl := Read.det hm hrn
    exact hmu
  exact Value.forgDescend_m456A hD hwfn hahn hffR
    (fun h => hvar (by rw [hQR]; exact List.mem_append_right _ h)) hrnu ⟨Α, ins, hf⟩

end BorrowCheck.LLBCA

end
