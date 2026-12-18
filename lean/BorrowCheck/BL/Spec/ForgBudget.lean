module

public import BorrowCheck.BL.Spec.SoundAdt
public import BorrowCheck.BL.Spec.StepNom

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false

/-! Dues with a budget: `σ.DueN d n o` is `σ.Due d o` along a path that enters a field through a nominal node
    (`.nom`) or a constructor (`.variant`) at most `n` times; every other step is free. `PayN` / `SimN`: the dues at
    budget `n` are related / chained through the right dues at the same budget. The fold and unfold of a declared
    type pay one crossing on both sides (`simN_variant_nom`, `simN_nom_variant`). -/

namespace BorrowCheck.BL

variable {A : Type} {K B : Type*} [Leaf K B]

inductive Share.DueN (d : A → Bool) : Nat → Share A K B → Share A K B × Share A K B → Prop
  | tuple {n : Nat} {σs : List (Share A K B)} {σ o} : σ ∈ σs → DueN d n σ o → DueN d n (.tuple σs) o
  | variant {n : Nat} {b : B} {alts : List (Nat × List (Share A K B))} {a σ o} :
      a ∈ alts → σ ∈ a.2 → DueN d n σ o → DueN d (n + 1) (.variant b alts) o
  | ptr {n : Nat} {b : B} {σ o} : DueN d n σ o → DueN d n (.ptr b σ) o
  | pin {n : Nat} {x : Nat} {σ o} : DueN d n σ o → DueN d n (.pin x σ) o
  | cont {n : Nat} {π : Access A K B} {a : A} {σ o} : DueN d n σ o → DueN d n (.life π a σ) o
  | here {n : Nat} {C P : Share A K B} {a : A} {σ} : d a → DueN d n (.life (.edit C P) a σ) (C, P)
  | hereTop {n : Nat} {C P : Share A K B} {a : A} {σ} : d a → σ.isNone = false →
      DueN d n (.life (.edit C P) a σ) (C, .none C.layout)
  | content {n : Nat} {C P : Share A K B} {a : A} {σ o} : DueN d n C o → DueN d n (.life (.edit C P) a σ) o
  | ex {n : Nat} {as : List A} {σ o} : DueN d n σ o → DueN d n (.ex as σ) o
  | nom {n : Nat} {b : B} {kc : K} {as : List A} {σs : List (Share A K B)} {alt : NomAlt A K B}
      {γs : Fin alt.exCount → A} {σ o} :
      alt ∈ Leaf.unfoldEx b kc as σs → σ ∈ alt.inst γs → DueN d n σ o → DueN d (n + 1) (.nom b kc as σs) o

/-- The dues of `σ` at budget `n`. -/
def Share.duesN (d : A → Bool) (n : Nat) (σ : Share A K B) : Set (Share A K B × Share A K B) := {o | σ.DueN d n o}

namespace Share.DueN
variable {d : A → Bool} {n m : Nat} {σ : Share A K B} {o : Share A K B × Share A K B}

theorem mono (h : σ.DueN d n o) (hnm : n ≤ m) : σ.DueN d m o := by
  induction h generalizing m with
  | tuple hm _ ih => exact .tuple hm (ih hnm)
  | variant ha hσ _ ih =>
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    exact .variant ha hσ (ih (by omega))
  | ptr _ ih => exact .ptr (ih hnm)
  | pin _ ih => exact .pin (ih hnm)
  | cont _ ih => exact .cont (ih hnm)
  | here hd => exact .here hd
  | hereTop hd hn => exact .hereTop hd hn
  | content _ ih => exact .content (ih hnm)
  | ex _ ih => exact .ex (ih hnm)
  | nom ha hσ _ ih =>
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    exact .nom ha hσ (ih (by omega))

theorem toDue (h : σ.DueN d n o) : σ.Due d o := by
  induction h with
  | tuple hm _ ih => exact .tuple hm ih
  | variant ha hσ _ ih => exact .variant ha hσ ih
  | ptr _ ih => exact .ptr ih
  | pin _ ih => exact .pin ih
  | cont _ ih => exact .cont ih
  | here hd => exact .here hd
  | hereTop hd hn => exact .hereTop hd hn
  | content _ ih => exact .content ih
  | ex _ ih => exact .ex ih
  | nom ha hσ _ ih => exact .nom ha hσ ih

end Share.DueN

theorem Share.Due.exists_dueN {d : A → Bool} {σ : Share A K B} {o : Share A K B × Share A K B}
    (h : σ.Due d o) : ∃ n, σ.DueN d n o := by
  induction h with
  | tuple hm _ ih => obtain ⟨n, h⟩ := ih; exact ⟨n, .tuple hm h⟩
  | variant ha hσ _ ih => obtain ⟨n, h⟩ := ih; exact ⟨n + 1, .variant ha hσ h⟩
  | ptr _ ih => obtain ⟨n, h⟩ := ih; exact ⟨n, .ptr h⟩
  | pin _ ih => obtain ⟨n, h⟩ := ih; exact ⟨n, .pin h⟩
  | cont _ ih => obtain ⟨n, h⟩ := ih; exact ⟨n, .cont h⟩
  | here hd => exact ⟨0, .here hd⟩
  | hereTop hd hn => exact ⟨0, .hereTop hd hn⟩
  | content _ ih => obtain ⟨n, h⟩ := ih; exact ⟨n, .content h⟩
  | ex _ ih => obtain ⟨n, h⟩ := ih; exact ⟨n, .ex h⟩
  | nom ha hσ _ ih => obtain ⟨n, h⟩ := ih; exact ⟨n + 1, .nom ha hσ h⟩

/-- `σ.DueGN d n (g, o)`: the due `o` with its guard `g` at budget `n`. -/
inductive Share.DueGN (d : A → Bool) : Nat → Share A K B → Guard × (Share A K B × Share A K B) → Prop
  | tuple {n : Nat} {σs : List (Share A K B)} {i : Nat} {σ g o} : σs[i]? = some σ → DueGN d n σ (g, o) →
      DueGN d n (.tuple σs) (g.push (.tup i), o)
  | variant {n : Nat} {b : B} {alts : List (Nat × List (Share A K B))} {m : Nat} {σs : List (Share A K B)} {j : Nat}
      {σ g o} : (m, σs) ∈ alts → σs[j]? = some σ → DueGN d n σ (g, o) →
      DueGN d (n + 1) (.variant b alts) (([], m) :: g.push (.alt m j), o)
  | ptr {n : Nat} {b : B} {σ x} : DueGN d n σ x → DueGN d n (.ptr b σ) x
  | pin {n : Nat} {y : Nat} {σ x} : DueGN d n σ x → DueGN d n (.pin y σ) x
  | cont {n : Nat} {π : Access A K B} {a : A} {σ x} : DueGN d n σ x → DueGN d n (.life π a σ) x
  | here {n : Nat} {C P : Share A K B} {a : A} {σ} : d a → DueGN d n (.life (.edit C P) a σ) ([], (C, P))
  | hereTop {n : Nat} {C P : Share A K B} {a : A} {σ} : d a → σ.isNone = false →
      DueGN d n (.life (.edit C P) a σ) ([], (C, .none C.layout))
  | content {n : Nat} {C P : Share A K B} {a : A} {σ g o} : DueGN d n C (g, o) →
      DueGN d n (.life (.edit C P) a σ) (g.push .content, o)
  | ex {n : Nat} {as : List A} {σ x} : DueGN d n σ x → DueGN d n (.ex as σ) x
  | nom {n : Nat} {b : B} {kc : K} {as : List A} {ts : List (Share A K B)} {alt : NomAlt A K B}
      {γs : Fin alt.exCount → A} {j : Nat} {σ g o} :
      alt ∈ Leaf.unfoldEx b kc as ts → (alt.inst γs)[j]? = some σ → DueGN d n σ (g, o) →
      DueGN d (n + 1) (.nom b kc as ts) (([], alt.tag) :: g.push (.alt alt.tag j), o)

/-- The dues of `τ` at budget `n` under a subset of the alternatives `g`. -/
def Share.duesUnderN (d : A → Bool) (n : Nat) (g : Guard) (τ : Share A K B) : Set (Share A K B × Share A K B) :=
  {o | ∃ g', g' ⊆ g ∧ τ.DueGN d n (g', o)}

namespace Share.DueGN
variable {d : A → Bool} {n m : Nat} {σ : Share A K B} {x : Guard × (Share A K B × Share A K B)}

theorem toDueG (h : σ.DueGN d n x) : σ.DueG d x := by
  induction h with
  | tuple hi _ ih => exact .tuple hi ih
  | variant ha hj _ ih => exact .variant ha hj ih
  | ptr _ ih => exact .ptr ih
  | pin _ ih => exact .pin ih
  | cont _ ih => exact .cont ih
  | here hd => exact .here hd
  | hereTop hd hn => exact .hereTop hd hn
  | content _ ih => exact .content ih
  | ex _ ih => exact .ex ih
  | nom ha hj _ ih => exact .nom ha hj ih

end Share.DueGN

theorem Share.DueG.exists_dueGN {d : A → Bool} {σ : Share A K B} {x : Guard × (Share A K B × Share A K B)}
    (h : σ.DueG d x) : ∃ n, σ.DueGN d n x := by
  induction h with
  | tuple hi _ ih => obtain ⟨n, h⟩ := ih; exact ⟨n, .tuple hi h⟩
  | variant ha hj _ ih => obtain ⟨n, h⟩ := ih; exact ⟨n + 1, .variant ha hj h⟩
  | ptr _ ih => obtain ⟨n, h⟩ := ih; exact ⟨n, .ptr h⟩
  | pin _ ih => obtain ⟨n, h⟩ := ih; exact ⟨n, .pin h⟩
  | cont _ ih => obtain ⟨n, h⟩ := ih; exact ⟨n, .cont h⟩
  | here hd => exact ⟨0, .here hd⟩
  | hereTop hd hn => exact ⟨0, .hereTop hd hn⟩
  | content _ ih => obtain ⟨n, h⟩ := ih; exact ⟨n, .content h⟩
  | ex _ ih => obtain ⟨n, h⟩ := ih; exact ⟨n, .ex h⟩
  | nom ha hj _ ih => obtain ⟨n, h⟩ := ih; exact ⟨n + 1, .nom ha hj h⟩

theorem Share.DueN.exists_dueGN {d : A → Bool} {n : Nat} {σ : Share A K B} {o : Share A K B × Share A K B}
    (h : σ.DueN d n o) : ∃ g, σ.DueGN d n (g, o) := by
  induction h with
  | tuple hm _ ih =>
    obtain ⟨g, h⟩ := ih; obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hm; exact ⟨_, .tuple hi h⟩
  | variant ha hm _ ih =>
    obtain ⟨g, h⟩ := ih; obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hm; exact ⟨_, .variant ha hj h⟩
  | ptr _ ih => obtain ⟨g, h⟩ := ih; exact ⟨g, .ptr h⟩
  | pin _ ih => obtain ⟨g, h⟩ := ih; exact ⟨g, .pin h⟩
  | cont _ ih => obtain ⟨g, h⟩ := ih; exact ⟨g, .cont h⟩
  | here hd => exact ⟨[], .here hd⟩
  | hereTop hd hn => exact ⟨[], .hereTop hd hn⟩
  | content _ ih => obtain ⟨g, h⟩ := ih; exact ⟨_, .content h⟩
  | ex _ ih => obtain ⟨g, h⟩ := ih; exact ⟨g, .ex h⟩
  | nom ha hm _ ih =>
    obtain ⟨g, h⟩ := ih; obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hm; exact ⟨_, .nom ha hj h⟩

section Sim
variable (R : Share A K B → Share A K B → Prop) (d : A → Bool)

/-- The dues of `x` at budget `n` are related by `R`. -/
def PayN (n : Nat) (x : Share A K B) : Prop := ∀ o ∈ x.duesN d n, R o.1 o.2

/-- Each due of `x` at budget `n` is chained in `R` through the dues of `y` at the same budget under the same
    alternatives. -/
def SimN (n : Nat) (x y : Share A K B) : Prop :=
  ∀ p, x.DueGN d n p → Chain R (y.duesUnderN d n p.1) p.2.1 p.2.2

variable {R d} {n : Nat} {x y z : Share A K B}

end Sim

end BorrowCheck.BL

namespace BorrowCheck.BL.Sound

open BorrowCheck.BC BorrowCheck.BL.FromBC Share

variable [Adts] {A : Type} {ι : Interp A} {D : DeclCtx} [AdtsDecls D] (hD : D.WellFormed)
  {R : Share A BCLeaf Shape → Share A BCLeaf Shape → Prop} {d : A → Bool}
include hD

theorem unfold_shareIn_adt_inst {T : String} {T_d : TypeDecl} (hd : D.HasTypeDecl T T_d) {αs : List (Option Lifetime)}
    {τs : List Ty} (hlen : τs.length = T_d.typeVars.length) (hz : ∀ C ∈ T_d.constructors, C.exists = []) :
    Leaf.unfold (Shape.adt T (τs.map ι.shapeOf)) (.args (ι.argSks τs)) (ι.lft none :: αs.map ι.lft ++ ι.argAtoms τs)
      (τs.map (shareIn ι)) = instAlts ι T_d αs τs := by
  rw [unfold_shareIn_adt hd αs τs hz, declAlts_eq hD hd hlen]

/-- A due of a declared type (with no existential constructors) at budget `n + 1` is a due of a field of one of its
    instantiated constructors at `n`. -/
theorem dueN_adt_succ {T : String} {T_d : TypeDecl} (hd : D.HasTypeDecl T T_d) {αs : List (Option Lifetime)}
    {τs : List Ty} (hlen : τs.length = T_d.typeVars.length) (hz : ∀ C ∈ T_d.constructors, C.exists = [])
    {n : Nat} {o : Share A BCLeaf Shape × Share A BCLeaf Shape} :
    (shareIn ι (.adt T (αs.map LftVar.ofOpt) τs)).DueN d (n + 1) o ↔
      ∃ a ∈ instAlts ι T_d αs τs, ∃ σ ∈ a.2, σ.DueN d n o := by
  have hallz : NomAlt.allZero (Leaf.unfoldEx (Shape.adt T (τs.map ι.shapeOf)) (.args (ι.argSks τs))
      (ι.lft none :: αs.map ι.lft ++ ι.argAtoms τs) (τs.map (shareIn ι))) = true := by
    rw [unfoldEx_shareIn_adt hd, declAltsEx_allZero_iff]; exact hz
  rw [shareIn_adt']
  constructor
  · intro h
    cases h with
    | @nom _ _ _ _ _ alt γs σ _ ha hσ h =>
      have h0 : alt.exCount = 0 := NomAlt.allZero_iff.1 hallz alt ha
      have hmem : (alt.tag, alt.inst0 h0) ∈ Leaf.unfold (Shape.adt T (τs.map ι.shapeOf)) (.args (ι.argSks τs))
          (ι.lft none :: αs.map ι.lft ++ ι.argAtoms τs) (τs.map (shareIn ι)) :=
        NomAlt.mem_toPlain_iff.2 ⟨alt, ha, h0, rfl⟩
      rw [unfold_shareIn_adt_inst hD hd hlen hz] at hmem
      rw [NomAlt.inst_zero h0] at hσ
      exact ⟨_, hmem, σ, hσ, h⟩
  · rintro ⟨a, ha, σ, hσ, h⟩
    rw [← unfold_shareIn_adt_inst hD hd hlen hz] at ha
    obtain ⟨alt, halt, h0, rfl⟩ := NomAlt.mem_toPlain_iff.1 ha
    have hσ' : σ ∈ alt.inst (fun i => (h0 ▸ i).elim0) := by rwa [NomAlt.inst_zero h0]
    exact .nom halt hσ' h

omit hD in
theorem not_dueN_zero_adt {T : String} {αs : List (Option Lifetime)} {τs : List Ty} {o : Share A BCLeaf Shape × Share A BCLeaf Shape} :
    ¬ (shareIn ι (.adt T (αs.map LftVar.ofOpt) τs)).DueN d 0 o := by
  rw [shareIn_adt']; intro h; cases h

end BorrowCheck.BL.Sound

namespace BorrowCheck.BL

variable {A : Type} {K B : Type*} [Leaf K B]
variable {R : Share A K B → Share A K B → Prop} {d : A → Bool} {n : Nat}
  {σ σ' τ C C' P P' : Share A K B} {σs τs : List (Share A K B)} {a a' : A} {t t' : B}

theorem payN_edit (hCP : d a = true → R C P) (hCT : d a = true → σ.isNone = false → R C (.none C.layout))
    (hC : PayN R d n C) (hσ : PayN R d n σ) : PayN R d n (.life (.edit C P) a σ) := by
  intro o ho
  cases ho with
  | here hd => exact hCP hd
  | hereTop hd hn => exact hCT hd hn
  | content hd => exact hC o hd
  | cont hd => exact hσ o hd

theorem payN_ptr (h : PayN R d n σ) : PayN R d n (.ptr t σ) := by
  intro o ho; cases ho with | ptr hd => exact h o hd

theorem payN_tuple (h : ∀ σ ∈ σs, PayN R d n σ) : PayN R d n (.tuple σs) := by
  intro o ho; cases ho with | tuple hm hd => exact h _ hm o hd

end BorrowCheck.BL
