module

public import BorrowCheck.BL.Sem.NarrowHgPureLoc
public import BorrowCheck.BL.Spec.T14

@[expose] public section

/-! K4: the owner's narrowing on the paper's walk `STKg` (no K4), decided at `LeHf` on seven atoms.
    `hand_hyp_false`: the hand instance of `seat-g3.result.md` (3′), at its root, fails its hypothesis: the owner's head
    asks `w ⊩ C ≤ₕ C_U` with its dues, and the dead wrapper's due `(J, K1)` has no payer in `C_U` while `a₂` lives.
    Below a live bound lender `shw b` (`a₂ ≤ b`) the same codes are a counterexample (`cex1`, walk `[shr, own, key]`);
    `cex3` is the BC-shaped one (owner nodes only, walk `[shr, own, own]`). Both fail at the sixth conjunct
    (`sixth1`, `sixth3`). -/

set_option synthInstance.maxHeartbeats 0
set_option synthInstance.maxSize 2048

namespace BorrowCheck.BL.K4Inst

open LenderLawTests (S PO at_ key ln N K1 J L0)
open PayTests (PaysAt)
open PayTests.Prom (payCl_iff_paysAt)
open PayTests.Prom.T14 (t14_leHg_eq)

/-- `a₂ = 1 ≤ a = 0 ≤ m = 2`, `a₂ ≤ b = 6`. -/
def po : PO 7 := ⟨fun x y => decide (x = y ∨ (x = 1 ∧ y = 0) ∨ (x = 0 ∧ y = 2) ∨ (x = 1 ∧ y = 2) ∨ (x = 1 ∧ y = 6)),
  by decide, by decide⟩

abbrev X := po.At
abbrev a : X := at_ 0
abbrev a₂ : X := at_ 1
abbrev m : X := at_ 2
abbrev e : X := at_ 3
abbrev f : X := at_ 4
abbrev g : X := at_ 5
abbrev b : X := at_ 6

def w : Down X := ⟨{e, f, g}, by decide⟩

abbrev Nd : X → Prop := fun x => Worlds.dead w x = true

abbrev old : S X := N
abbrev new : S X := K1
abbrev z : S X := K1
abbrev shw (σ : S X) : S X := .life .show b σ

theorem w_dead : ∀ x : X, Worlds.dead w x = decide (x = e ∨ x = f ∨ x = g) := by decide

theorem z_con : z = .con () 1 [] := rfl

theorem base_facts : new.layout = old.layout ∧ new.pinOf = old.pinOf ∧ old.hollow (Worlds.dead w) = false := by decide

noncomputable local instance (priority := high) decMatchK
    (le : Rel (Down X) X Unit Unit) [∀ w σ τ, Decidable (le w σ τ)]
    (v : Down X) (h h' : Head X Unit Unit) : Decidable (h.Match le v h') :=
  match h, h' with
  | .absurd L, k => inferInstanceAs (Decidable (k.layout = L))
  | .none L, .absurd L' => inferInstanceAs (Decidable ((Head.none L : Head X Unit Unit).isAbsurd ∧ (Head.none L : Head X Unit Unit).layout = L'))
  | .show T L, .absurd L' => inferInstanceAs (Decidable ((Head.show T L : Head X Unit Unit).isAbsurd ∧ (Head.show T L : Head X Unit Unit).layout = L'))
  | .variant b alts, .absurd L' => inferInstanceAs (Decidable ((Head.variant b alts : Head X Unit Unit).isAbsurd ∧ (Head.variant b alts : Head X Unit Unit).layout = L'))
  | .edit C P a σ L, .absurd L' => inferInstanceAs (Decidable ((Head.edit C P a σ L : Head X Unit Unit).isAbsurd ∧ (Head.edit C P a σ L : Head X Unit Unit).layout = L'))
  | .none L, .none L' => inferInstanceAs (Decidable ((Head.none L : Head X Unit Unit).layout = L'))
  | .show T L, .none L' => inferInstanceAs (Decidable ((Head.show T L : Head X Unit Unit).layout = L'))
  | .variant b alts, .none L' => inferInstanceAs (Decidable ((Head.variant b alts : Head X Unit Unit).layout = L'))
  | .edit C P a σ L, .none L' => inferInstanceAs (Decidable ((Head.edit C P a σ L : Head X Unit Unit).layout = L'))
  | .none L, .show T' L' => inferInstanceAs (Decidable ((Head.none L : Head X Unit Unit).layout = L' ∧ ((Head.none L : Head X Unit Unit).silent (Worlds.dead v) → T'.hollow (Worlds.dead v))))
  | .show T L, .show T' L' => inferInstanceAs (Decidable ((Head.show T L : Head X Unit Unit).layout = L' ∧ ((Head.show T L : Head X Unit Unit).silent (Worlds.dead v) → T'.hollow (Worlds.dead v))))
  | .variant b alts, .show T' L' => inferInstanceAs (Decidable ((Head.variant b alts : Head X Unit Unit).layout = L' ∧ ((Head.variant b alts : Head X Unit Unit).silent (Worlds.dead v) → T'.hollow (Worlds.dead v))))
  | .edit C P a σ L, .show T' L' => inferInstanceAs (Decidable ((Head.edit C P a σ L : Head X Unit Unit).layout = L' ∧ ((Head.edit C P a σ L : Head X Unit Unit).silent (Worlds.dead v) → T'.hollow (Worlds.dead v))))
  | .variant b alts, .variant b' alts' =>
      inferInstanceAs (Decidable (b = b' ∧ ∀ a ∈ alts, ∃ a' ∈ alts', a.1 = a'.1 ∧ List.Forall₂ (le v) a.2 a'.2))
  | .edit C P a σ L, .edit C' P' a' σ' L' =>
      inferInstanceAs (Decidable (L = L' ∧ le v C C' ∧ le v P' P ∧ le v σ σ' ∧ ∀ u, v ≤ u → Worlds.dead u a → Worlds.dead u a'))
  | .none _, .variant _ _ => isFalse id
  | .none _, .edit _ _ _ _ _ => isFalse id
  | .show _ _, .variant _ _ => isFalse id
  | .show _ _, .edit _ _ _ _ _ => isFalse id
  | .variant _ _, .edit _ _ _ _ _ => isFalse id
  | .edit _ _ _ _ _, .variant _ _ => isFalse id
  | _, _ => Classical.dec _

noncomputable local instance (priority := high) decMatchSgK
    (Y₁ Y₂ : Rel (Down X) X Unit Unit) [∀ w σ τ, Decidable (Y₁ w σ τ)] [∀ w σ τ, Decidable (Y₂ w σ τ)]
    (v : Down X) (h h' : Head X Unit Unit) : Decidable (PayTests.Prom.T14.MatchSg Y₁ Y₂ v h h') :=
  match h, h' with
  | .absurd L, k => inferInstanceAs (Decidable (k.layout = L))
  | .none L, .absurd L' => inferInstanceAs (Decidable ((Head.none L : Head X Unit Unit).isAbsurd ∧ (Head.none L : Head X Unit Unit).layout = L'))
  | .variant b alts, .absurd L' => inferInstanceAs (Decidable ((Head.variant b alts : Head X Unit Unit).isAbsurd ∧ (Head.variant b alts : Head X Unit Unit).layout = L'))
  | .edit C P a σ L, .absurd L' => inferInstanceAs (Decidable ((Head.edit C P a σ L : Head X Unit Unit).isAbsurd ∧ (Head.edit C P a σ L : Head X Unit Unit).layout = L'))
  | .variant b alts, .variant b' alts' =>
      inferInstanceAs (Decidable (b = b' ∧ ∀ a ∈ alts, ∃ a' ∈ alts', a.1 = a'.1 ∧ List.Forall₂ (Y₂ v) a.2 a'.2))
  | .edit C P a σ L, .edit C' P' a' σ' L' =>
      inferInstanceAs (Decidable (L = L' ∧ Y₂ v C C' ∧ P.layout = P'.layout ∧ Y₁ v P' P ∧ Y₂ v σ σ' ∧
        (∀ u, v ≤ u → Worlds.dead u a → Worlds.dead u a') ∧ (∀ u, v ≤ u → Worlds.dead u a → Y₁ u C C') ∧
        PayCl Y₁ v σ σ'))
  | .none _, .none _ => isFalse id
  | .none _, .variant _ _ => isFalse id
  | .none _, .edit _ _ _ _ _ => isFalse id
  | .variant _ _, .none _ => isFalse id
  | .variant _ _, .edit _ _ _ _ _ => isFalse id
  | .edit _ _ _ _ _, .none _ => isFalse id
  | .edit _ _ _ _ _, .variant _ _ => isFalse id
  | _, _ => Classical.dec _

noncomputable local instance (priority := high) decMatchRgK
    (Y₁ Y₂ : Rel (Down X) X Unit Unit) [∀ w σ τ, Decidable (Y₁ w σ τ)] [∀ w σ τ, Decidable (Y₂ w σ τ)]
    (v : Down X) (h h' : Head X Unit Unit) : Decidable (PayTests.Prom.T14.MatchRg Y₁ Y₂ v h h') :=
  inferInstanceAs (Decidable ((h'.hollow (Worlds.dead v) ∧ h.layout = h'.layout) ∨ PayTests.Prom.T14.MatchSg Y₁ Y₂ v h h'))

noncomputable local instance (priority := high) decQNgK :
    ∀ n b w σ τ, Decidable (PayTests.Prom.T14.qNg (W := Down X) (A := X) (K := Unit) (B := Unit) n b w σ τ)
  | 0, _, _, _, _ => instDecidableFalse
  | n + 1, true, w, σ, τ =>
    have := decQNgK n
    if h : σ.NomFree ∧ τ.NomFree then
      decidable_of_iff ((∀ v, w ≤ v → (σ.hd (Worlds.dead v)).Match (PayTests.Prom.T14.qNg n true) v (τ.hd (Worlds.dead v)) ∧
          PayTests.Prom.T14.MatchRg (PayTests.Prom.T14.qNg n true) (PayTests.Prom.T14.qNg n false) v
            (σ.hdR (Worlds.dead v)) (τ.hdR (Worlds.dead v))) ∧
          ∀ v, w ≤ v → PaysAt (PayTests.Prom.T14.qNg n true) v σ τ)
        (and_congr Iff.rfl (payCl_iff_paysAt h.1 h.2).symm)
    else Classical.dec _
  | n + 1, false, w, σ, τ =>
    have := decQNgK n
    decidable_of_iff (∀ v, w ≤ v → PayTests.Prom.T14.MatchRg (PayTests.Prom.T14.qNg n true) (PayTests.Prom.T14.qNg n false) v
      (σ.hdR (Worlds.dead v)) (τ.hdR (Worlds.dead v))) Iff.rfl

noncomputable local instance (priority := high) decLeHgK (w : Down X) (σ τ : S X) :
    Decidable (PayTests.Prom.T14.LeHg w σ τ) :=
  if h : σ.NomFree ∧ τ.NomFree then decidable_of_iff _ (PayTests.Prom.T14.qNg_iff le_rfl h.1 h.2).1 else Classical.dec _

/-! The hand instance (`a' = a`, `a'' = a₂`). -/

abbrev σ : S X := key a₂ z new
abbrev C : S X := .life (.edit J new) e σ
abbrev ρ : S X := key a C N
abbrev C_U : S X := key a₂ old new
abbrev C_U' : S X := key a₂ new new
abbrev F (Q : S X) : S X := .life (.edit (key g old new) Q) f (.none L0)
abbrev U (Q : S X) : S X := .life (.edit C_U N) a (ln m (F Q))
abbrev U' (Q : S X) : S X := .life (.edit C_U' N) a (ln m (F Q))

theorem not_k4 (Q : S X) : (ln m (F Q)).SpineFree = false := rfl

theorem hand_hyp_false : ∀ Q ∈ [N, K1, J], ¬ w ⊩ ρ ≤ₕ U Q ∧ ¬ w ⊩ C ≤ₕ C_U := by
  rw [← t14_leHg_eq]; decide +kernel

theorem setAt1 (Q : S X) : SetAtG old new (shw (U Q)) [.shr, .own, .key] (shw (U' Q)) := .shr (.own (.key .nil))

theorem walk1 (Q : S X) : STKg w Nd ρ (shw (U Q)) [.shr, .own, .key] z :=
  .shr (.own (by decide) (by decide) rfl trivial (.cont (by decide) (.key (by decide) (by decide) .nil)))

theorem hyp1 : ∀ Q ∈ [N, K1, J], w ⊩ ρ ≤ₕ shw (U Q) := by
  rw [← t14_leHg_eq]; decide +kernel

theorem concl1_false : ∀ Q ∈ [N, K1, J], ¬ w ⊩ ρ ≤ₕ shw (U' Q) := by
  rw [← t14_leHg_eq]; decide +kernel

/-- The sixth conjunct at the root owner node, at `u = w ∪ ↓a`. -/
theorem sixth1 : Kill.kill w a ⊩ C ≤ₕ C_U ∧ ¬ Kill.kill w a ⊩ C ≤ₕ C_U' := by
  rw [← t14_leHg_eq]; decide +kernel

theorem cex1 : ∀ Q ∈ [N, K1, J], SetAtG old new (shw (U Q)) [.shr, .own, .key] (shw (U' Q)) ∧
    STKg w Nd ρ (shw (U Q)) [.shr, .own, .key] z ∧ (∀ x, Nd x → Worlds.dead w x = true) ∧
    w ⊩ ρ ≤ₕ shw (U Q) ∧ ¬ w ⊩ ρ ≤ₕ shw (U' Q) := fun Q hQ =>
  ⟨setAt1 Q, walk1 Q, fun _ h => h, hyp1 Q hQ, concl1_false Q hQ⟩

/-! The BC-shaped instance: `U Q = ⟦resLoan a Opt (resLoan a₂ Opt::#1 Opt m Opt) m τ_f⟧`,
    `τ_f = resLoan f Q (resLoan g Opt::#1 Opt m Opt) m Opt`; the witness's continuations `▷m N`. -/

namespace V3

abbrev κ : S X := ln m N
abbrev σ : S X := .life (.edit z new) a₂ κ
abbrev C : S X := .life (.edit J new) e σ
abbrev ρ : S X := .life (.edit C N) a κ
abbrev C_U : S X := .life (.edit old new) a₂ (ln m N)
abbrev C_U' : S X := .life (.edit new new) a₂ (ln m N)
abbrev F (Q : S X) : S X := .life (.edit (.life (.edit old new) g (ln m N)) Q) f (ln m N)
abbrev U (Q : S X) : S X := .life (.edit C_U N) a (ln m (F Q))
abbrev U' (Q : S X) : S X := .life (.edit C_U' N) a (ln m (F Q))

theorem not_k4 (Q : S X) : (ln m (F Q)).SpineFree = false := rfl

theorem face : κ.hollow (Worlds.dead w) = true := by decide

theorem setAt3 (Q : S X) : SetAtG old new (shw (U Q)) [.shr, .own, .own] (shw (U' Q)) := .shr (.own (.own .nil))

theorem walk3 (Q : S X) : STKg w Nd ρ (shw (U Q)) [.shr, .own, .own] z :=
  .shr (.own (by decide) (by decide) face trivial (.cont (by decide) (.own (by decide) (by decide) face trivial .nil)))

theorem hyp3 : ∀ Q ∈ [N, K1], w ⊩ ρ ≤ₕ shw (U Q) := by
  rw [← t14_leHg_eq]; decide +kernel

theorem concl3_false : ∀ Q ∈ [N, K1], ¬ w ⊩ ρ ≤ₕ shw (U' Q) := by
  rw [← t14_leHg_eq]; decide +kernel

theorem no_lender_hyp_false : ¬ w ⊩ ρ ≤ₕ U N := by
  rw [← t14_leHg_eq]; decide +kernel

theorem sixth3 : Kill.kill w a ⊩ C ≤ₕ C_U ∧ ¬ Kill.kill w a ⊩ C ≤ₕ C_U' := by
  rw [← t14_leHg_eq]; decide +kernel

theorem cex3 : ∀ Q ∈ [N, K1], SetAtG old new (shw (U Q)) [.shr, .own, .own] (shw (U' Q)) ∧
    STKg w Nd ρ (shw (U Q)) [.shr, .own, .own] z ∧ (∀ x, Nd x → Worlds.dead w x = true) ∧
    w ⊩ ρ ≤ₕ shw (U Q) ∧ ¬ w ⊩ ρ ≤ₕ shw (U' Q) := fun Q hQ =>
  ⟨setAt3 Q, walk3 Q, fun _ h => h, hyp3 Q hQ, concl3_false Q hQ⟩

/-! With BC's promises (`K4Reach`): `∅` one dead atom `f`, `Fi = ⟦I⟧`, the root promise `⟦τf⟧ = F Fi` on both sides. -/

abbrev Fi : S X := .life (.edit old new) f (ln m N)
abbrev Fb : S X := .life (.edit Fi Fi) f (ln m N)
abbrev ρb : S X := .life (.edit C Fb) a κ
abbrev Ub : S X := .life (.edit C_U Fb) a (ln m Fb)
abbrev Ub' : S X := .life (.edit C_U' Fb) a (ln m Fb)

theorem setAtb : SetAtG old new (shw Ub) [.shr, .own, .own] (shw Ub') := .shr (.own (.own .nil))

theorem walkb : STKg w Nd ρb (shw Ub) [.shr, .own, .own] z :=
  .shr (.own (by decide) (by decide) face trivial (.cont (by decide) (.own (by decide) (by decide) face trivial .nil)))

theorem cexb : w ⊩ ρb ≤ₕ shw Ub ∧ ¬ w ⊩ ρb ≤ₕ shw Ub' := by
  rw [← t14_leHg_eq]; decide +kernel

end V3

/--
info: 'BorrowCheck.BL.K4Inst.cex1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms cex1

/--
info: 'BorrowCheck.BL.K4Inst.V3.cex3' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms V3.cex3

end BorrowCheck.BL.K4Inst
