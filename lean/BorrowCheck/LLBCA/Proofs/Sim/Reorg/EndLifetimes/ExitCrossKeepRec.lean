module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ExitCrossKeep
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ArlDeadRegion

/-!
# Keeping a typing across the replacement of a structural node, by derivation induction
(G-out′ crossing rows, round m15)

`reports/bc3-w4-m15.md`. The m12–m14 keeps (`wrapMB_keep` / `normMB_keep`, deleted) inverted a
trans-free typing `σ₀ ≤ σ` along the structural path `P` of the replaced mutable borrow `M`
through the target's structural nodes only, giving up at a non-structural node of the target (a
loan, a reserved type, a folded ADT) and at a mutable borrow crossed where the derivation leaves
the congruence (Dead-Right). Here the replacement is pushed through **the whole derivation**:

* the right rules (Subtype-MutableLoan-Right / -RightForget, Subtype-SharedLoan-Right, the
  reserved right rules) and Subtype-Cons-Adt keep the source and descend into the target;
* Subtype-Bot and the Dead-Right rules need the new source **forgettable**
  (`KeepCkr.KF`), which, at a crossed mutable borrow `&a mut (p | c)` of the source, is the keep
  of `kill(a) ⊢ c ≤ p` at a shorter path (`KeepCkr.KS`): the two are proved together by strong
  induction on the length of `P`;
* Subtype-Refl is unfolded into the structural congruence at the shorter path.

What is left is the replaced node's own relation (`KeepCkr.hleafS`): the generic outcome
`KeepCkr.TgtFail` (the leaf's failure at a covariant position of the target, `BC.Ty.GAtCkr`) or
`KeepCkr.SrcFail` (the same inside the promise of a mutable borrow of the source crossed on `P`).

Round m26 (`reports/bc3-w4-m26.md`): **the Dead-Right switch.** Where the old derivation crosses a
target mutable borrow dead in the current context by congruence (or Subtype-Refl) and the leaf
fails below it, the new source is related by Subtype-MutableBorrow-Dead-Right instead, given the
old crossed node's forgettability (kept by `KF`). So the target failures pass only target
borrows not dead in `Γ₀` (`Ty.GAtLiveCkr`), and the switch's own failure — the old crossed node
not forgettable — is the new failure kind `SrcNFOf` (crate O3S: BC-reachable, the typing then
genuinely fails).
-/

@[expose] public section

namespace BorrowCheck.BC

namespace LftCtx.KillDescCkr

theorem le {Γ₀ Γ : LftCtx} (h : LftCtx.KillDescCkr Γ₀ Γ) : Ctx.Le Γ₀ Γ := by
  induction h with
  | refl => exact Ctx.Le.refl _
  | kill c _ ih => exact ih.trans (Ctx.Le.kill_self _ c)

/-- A lifetime not dead in a kill descendant is live in `Γ₀`, with the same upper bounds. -/
theorem live_le {Γ₀ Γ : LftCtx} (h : LftCtx.KillDescCkr Γ₀ Γ) {b : Lifetime}
    {x : Option Lifetime} (hd : ¬ LftDead Γ (some b)) (hle : LftLe Γ (some b) x) :
    LftLiveOpt Γ₀ (some b) ∧ LftLe Γ₀ (some b) x := by
  induction h with
  | refl =>
      refine ⟨?_, hle⟩
      by_contra hn
      exact hd (.dead rfl hn)
  | @kill Γ c _ ih =>
      have hlv : LftLiveOpt (Γ.killOpt c) (some b) := by
        by_contra hn
        exact hd (.dead rfl hn)
      have hlv' : LftLiveOpt Γ (some b) := LftLiveOpt.of_kill hlv
      exact ih (fun hd' => by
        cases hd' with
        | dead he hn =>
            cases he
            exact hn hlv'
        | emptyDead he => cases he) (LftLe.kill_live_inv hle hlv)

end LftCtx.KillDescCkr

/-- A covariant position of a type (round m15; no side condition). -/
abbrev Ty.GAtCkr (D : DeclCtx) : Bool → Ty → Ty → Prop := Ty.GAtQCkr D fun _ => True

/-- Proof-only (round m26): a covariant position whose mutable-borrow steps have regions not dead
    in `Γ₀`. -/
abbrev Ty.GAtLiveCkr (D : DeclCtx) (Γ₀ : LftCtx) : Bool → Ty → Ty → Prop :=
  Ty.GAtQCkr D fun β => ¬ LftDead Γ₀ (LftVar.toFree? β)

/-- Forgetting the side condition. -/
theorem Ty.GAtQCkr.forget {D : DeclCtx} {Pm : Option LftVar → Prop} {f : Bool} {t n : Ty}
    (h : Ty.GAtQCkr D Pm f t n) : Ty.GAtCkr D f t n := by
  induction h with
  | nil => exact .nil
  | box _ ih => exact .box ih
  | tuple hget _ ih => exact .tuple hget ih
  | cons hget _ ih => exact .cons hget ih
  | mutBorrow _ _ ih => exact .mutBorrow trivial ih
  | mutLoan _ ih => exact .mutLoan ih
  | shrLoan _ ih => exact .shrLoan ih
  | resLoan _ ih => exact .resLoan ih
  | resBorrow _ ih => exact .resBorrow ih
  | adt hT hk _ ih => exact .adt hT hk ih
  | variants hl hk _ ih => exact .variants hl hk ih

/-- A structural covariant position is a structural path. -/
theorem Ty.GAtQCkr.structAt {D : DeclCtx} {Pm : Option LftVar → Prop} {f : Bool} {t n : Ty}
    (h : Ty.GAtQCkr D Pm f t n)
    (hf : f = true) : ∃ P, Ty.StructAt t P n := by
  induction h with
  | nil => exact ⟨[], .nil⟩
  | box _ ih =>
      obtain ⟨P, hP⟩ := ih hf
      exact ⟨.deref :: P, .box hP⟩
  | tuple hget _ ih =>
      obtain ⟨P, hP⟩ := ih hf
      exact ⟨.field _ :: P, .tuple hget hP⟩
  | cons hget _ ih =>
      obtain ⟨P, hP⟩ := ih hf
      exact ⟨.field _ :: P, .cons hget hP⟩
  | mutBorrow _ _ ih =>
      obtain ⟨P, hP⟩ := ih hf
      exact ⟨.deref :: P, .mutBorrow hP⟩
  | mutLoan | shrLoan | resLoan | resBorrow | adt | variants => cases hf

/-- `TgtFailQOf` without a side condition (round m15). -/
abbrev TgtFailOf (D : DeclCtx) (Γ₀ : LftCtx) (Lb : LftCtx → LftSet → Ty → Prop) (t : Ty) :
    Prop :=
  TgtFailQOf D (fun _ => True) Γ₀ Lb t

/-- `SrcFailQOf` without a side condition (round m15). -/
abbrev SrcFailOf (D : DeclCtx) (Γ₀ : LftCtx) (Lb : LftCtx → LftSet → Ty → Prop) (s : Ty)
    (P : PathElems) : Prop :=
  SrcFailQOf D (fun _ => True) Γ₀ Lb s P

theorem SrcNFOf.mono {D : DeclCtx} {Δ : TyVarCtx} {Γ₀ : LftCtx}
    {Lb Lb' : LftCtx → LftSet → Ty → Prop} {s : Ty} {P : PathElems} (h : SrcNFOf D Δ Γ₀ Lb s P)
    (hL : ∀ Γ Α n, LftCtx.KillDescCkr Γ₀ Γ → Lb Γ Α n → Lb' Γ Α n) : SrcNFOf D Δ Γ₀ Lb' s P := by
  obtain ⟨Q₁, Q₂, a₁, p₁, c₁, Γ, Α, hP, hst, hk, hnf, Γ', Α', n, hk', hl⟩ := h
  exact ⟨Q₁, Q₂, a₁, p₁, c₁, Γ, Α, hP, hst, hk, hnf, Γ', Α', n, hk', hL Γ' Α' n hk' hl⟩

theorem TgtFailQOf.mono {D : DeclCtx} {Pm : Option LftVar → Prop} {Γ₀ : LftCtx}
    {Lb Lb' : LftCtx → LftSet → Ty → Prop}
    {t : Ty} (h : TgtFailQOf D Pm Γ₀ Lb t)
    (hL : ∀ Γ Α n, LftCtx.KillDescCkr Γ₀ Γ → Lb Γ Α n → Lb' Γ Α n) :
    TgtFailQOf D Pm Γ₀ Lb' t := by
  obtain ⟨f, Γ, Α, n, hk, hg, hl⟩ := h
  exact ⟨f, Γ, Α, n, hk, hg, hL Γ Α n hk hl⟩

theorem SrcFailQOf.mono {D : DeclCtx} {Pm : Option LftVar → Prop} {Γ₀ : LftCtx}
    {Lb Lb' : LftCtx → LftSet → Ty → Prop}
    {s : Ty} {P : PathElems} (h : SrcFailQOf D Pm Γ₀ Lb s P)
    (hL : ∀ Γ Α n, LftCtx.KillDescCkr Γ₀ Γ → Lb Γ Α n → Lb' Γ Α n) :
    SrcFailQOf D Pm Γ₀ Lb' s P := by
  obtain ⟨Q₁, Q₂, a₁, p₁, c₁, hP, hst, hf⟩ := h
  exact ⟨Q₁, Q₂, a₁, p₁, c₁, hP, hst, hf.mono hL⟩

/-- Proof-only (round m15): **the data of a derivation-induction keep**: the replaced node
    `Mn = &a mut (pM | cM)`, its replacement `X`, the kill-descendant base `Γ₀`, and the leaf's
    failure predicate `Lb`, with the leaf facts. -/
structure KeepCkr (D : DeclCtx) (Δ : TyVarCtx) where
  Γ₀ : LftCtx
  a : Option Lifetime
  pM : Ty
  cM : Ty
  X : Ty
  Lb : LftCtx → LftSet → Ty → Prop
  hD : D.WellFormed
  hwM : (Ty.mutBorrow a pM cM).WellFormed D Δ
  hcX : Compat D (.mutBorrow a pM cM) X
  hleafF : ∀ Γ, LftCtx.KillDescCkr Γ₀ Γ → ∀ (Α : LftSet) (ins : Bool),
    Forgettable D Δ Γ Α ins (.mutBorrow a pM cM) → Forgettable D Δ Γ Α ins X
  hleafS : ∀ Γ, LftCtx.KillDescCkr Γ₀ Γ → ∀ (Α : LftSet) (β : Option Lifetime) (p' c' : Ty),
    LftGe Γ a β → SubtypeTF D Δ Γ ∅ p' pM → SubtypeTF D Δ Γ (LftSet.filterLe Γ a Α) cM c' →
    p'.WellFormed D Δ →
    SubtypeTF D Δ Γ Α X (.mutBorrow β p' c') ∨ Lb Γ Α (.mutBorrow β p' c')

namespace KeepCkr

variable {D : DeclCtx} {Δ : TyVarCtx} (K : KeepCkr D Δ)

/-- The replaced node. -/
def Mn : Ty := .mutBorrow K.a K.pM K.cM

/-- The leaf's failure at a covariant position of the target, in a kill descendant; round m26: the
    target mutable borrows on the way are not dead in `Γ₀` (a dead one is passed by the
    Dead-Right switch, `KeepCkr.ks_step`). -/
abbrev TgtFail (t : Ty) : Prop :=
  TgtFailQOf D (fun β => ¬ LftDead K.Γ₀ (LftVar.toFree? β)) K.Γ₀ K.Lb t

/-- The leaf's failure inside the promise of a mutable borrow of the source crossed on `P`; round
    m26: or a crossed mutable borrow of the source not forgettable where the switch needs it
    (`SrcNFOf`). -/
abbrev SrcFail (s : Ty) (P : PathElems) : Prop :=
  SrcFailQOf D (fun β => ¬ LftDead K.Γ₀ (LftVar.toFree? β)) K.Γ₀ K.Lb s P ∨
    SrcNFOf D Δ K.Γ₀ K.Lb s P

/-- The subtyping keep at paths of length at most `n`. -/
def KS (n : Nat) : Prop :=
  ∀ (Γ : LftCtx) (Α : LftSet) (s t : Ty), SubtypeTF D Δ Γ Α s t →
    ∀ (P : PathElems) (u s' : Ty), LftCtx.KillDescCkr K.Γ₀ Γ → P.length ≤ n →
      s.WellFormed D Δ → Ty.ReplaceAt s P u K.X s' → u = K.Mn →
      SubtypeTF D Δ Γ Α s' t ∨ K.TgtFail t ∨ K.SrcFail s P

/-- The forgettability keep at paths of length at most `n`. -/
def KF (n : Nat) : Prop :=
  ∀ (Γ : LftCtx) (Α : LftSet) (ins : Bool) (s : Ty) (P : PathElems) (u s' : Ty),
    LftCtx.KillDescCkr K.Γ₀ Γ → P.length ≤ n → s.WellFormed D Δ →
    Forgettable D Δ Γ Α ins s → Ty.ReplaceAt s P u K.X s' → u = K.Mn →
    Forgettable D Δ Γ Α ins s' ∨ K.SrcFail s P

variable {K}

theorem TgtFail.lift {τ t : Ty} (h : K.TgtFail τ)
    (hg : ∀ {f : Bool} {n : Ty}, Ty.GAtLiveCkr D K.Γ₀ f τ n → ∃ f', Ty.GAtLiveCkr D K.Γ₀ f' t n) :
    K.TgtFail t := by
  obtain ⟨f, Γ, Α, n, hk, hga, hl⟩ := h
  obtain ⟨f', hg'⟩ := hg hga
  exact ⟨f', Γ, Α, n, hk, hg', hl⟩

theorem SrcFail.lift {τ s : Ty} {e : PathElem} {P : PathElems} (h : K.SrcFail τ P)
    (hs : ∀ {Q : PathElems} {u : Ty}, Ty.StructAt τ Q u → Ty.StructAt s (e :: Q) u) :
    K.SrcFail s (e :: P) := by
  rcases h with ⟨Q₁, Q₂, a₁, p₁, c₁, hP, hst, hf⟩ |
      ⟨Q₁, Q₂, a₁, p₁, c₁, Γ, Α, hP, hst, hk, hnf, hlf⟩
  · exact .inl ⟨e :: Q₁, Q₂, a₁, p₁, c₁, by rw [hP]; rfl, hs hst, hf⟩
  · exact .inr ⟨e :: Q₁, Q₂, a₁, p₁, c₁, Γ, Α, by rw [hP]; rfl, hs hst, hk, hnf, hlf⟩

/-- The promise of the crossed source node itself. -/
theorem SrcFail.here {a₁ : Option LftVar} {p₁ c₁ : Ty} {P : PathElems} (h : K.TgtFail p₁) :
    K.SrcFail (.mutBorrow a₁ p₁ c₁) (.deref :: P) :=
  .inl ⟨[], P, a₁, p₁, c₁, rfl, .nil, h⟩

/-- A region not dead in a kill descendant is not dead in the base. -/
theorem notDead_base {Γ : LftCtx} (hk : LftCtx.KillDescCkr K.Γ₀ Γ) {x : Option Lifetime}
    (hx : ¬ LftDead Γ x) : ¬ LftDead K.Γ₀ x := by
  intro hd
  induction hk with
  | refl => exact hx hd
  | kill c _ ih => exact ih fun h => hx (h.kill_mono c)

theorem mn_ne {s : Ty} (hs : ¬ s.StructHead) : s ≠ K.Mn := by
  intro h
  rw [h] at hs
  exact hs trivial

/-- **The forgettability keep at length `n`**, from the keeps at shorter paths: the head inversion
    `Forgettable.forgetHead` at each structural node; at a crossed mutable borrow
    `&a mut (p | c)`, `kill(a) ⊢ c ≤ p` is kept by `KS` (its target failures are failures in the
    crossed promise `p`) and `c`'s forgettability by `KF`. -/
theorem kf_step {n : Nat} (hS : ∀ m < n, K.KS m) (hF : ∀ m < n, K.KF m) : K.KF n := by
  intro Γ Α ins s P u s' hk hn hw hf hrep hu
  cases hrep with
  | nil =>
      subst hu
      exact .inl (K.hleafF Γ hk Α ins hf)
  | @box τ τ' _ _ P' hr =>
      have hh := hf.forgetHead K.hD hw
      simp only [ForgetHead] at hh
      have hlt : P'.length < n := by simp only [List.length_cons] at hn; omega
      rcases hF P'.length hlt Γ Α true τ P' u τ' hk le_rfl (Ty.WellFormed.box_iff.mp hw) hh hr
          hu with h | h
      · exact .inl (.box rfl h)
      · exact .inr (h.lift fun hs => .box hs)
  | @tuple τs i τ τ' _ _ P' hget hr =>
      have hh := hf.forgetHead K.hD hw
      simp only [ForgetHead] at hh
      have hτ := List.mem_of_getElem? hget
      have hlt : P'.length < n := by simp only [List.length_cons] at hn; omega
      rcases hF P'.length hlt Γ Α ins τ P' u τ' hk le_rfl
          (Ty.WellFormed.tuple_iff.mp hw _ hτ) (hh _ hτ) hr hu with h | h
      · refine .inl (.tuple rfl fun j hj => ?_)
        by_cases hji : j = i
        · subst hji
          simp only [List.getElem_set_self]
          exact h
        · simp only [List.getElem_set_ne (Ne.symm hji)]
          exact hh _ (List.getElem_mem (by simpa using hj))
      · exact .inr (h.lift fun hs => .tuple hget hs)
  | @cons T m τs υs k υ υ' _ _ P' hget hr =>
      have hh := hf.forgetHead K.hD hw
      simp only [ForgetHead] at hh
      obtain ⟨-, ⟨T_d, hT, hτ, hm, hlenυ, -⟩, hwfυs⟩ := Ty.WellFormed.cons_iff.mp hw
      have hlenυ' : υs.length = (T_d.ctor m).fields.length := by
        simpa [TypeDecl.fieldTypes_eq_substDecl, TypeDecl.fieldTypesExists_eq_substDecl,
          Constructor.types] using hlenυ.symm
      have hυ := List.mem_of_getElem? hget
      have hlt : P'.length < n := by simp only [List.length_cons] at hn; omega
      rcases hF P'.length hlt Γ Α ins υ P' u υ' hk le_rfl (hwfυs υ hυ) (hh υ hυ) hr hu with
          h | h
      · refine .inl (.cons rfl hT hτ hm (by simpa using hlenυ') fun j hj => ?_)
        have hj' : j < υs.length := by simpa using hj
        by_cases hjk : j = k
        · subst hjk
          simp only [List.getElem_set_self]
          exact h
        · simp only [List.getElem_set_ne (Ne.symm hjk)]
          exact hh _ (List.getElem_mem hj')
      · exact .inr (h.lift fun hs => .cons hget hs)
  | @mutBorrow α τ_p τ_c τ'_c _ _ P' hr =>
      have hh := hf.forgetHead K.hD hw
      simp only [ForgetHead] at hh
      obtain ⟨hsub, hfc⟩ := hh
      obtain ⟨-, hwp, hwc, hcl⟩ := Ty.WellFormed.mutBorrow_iff.mp hw
      have hlt : P'.length < n := by simp only [List.length_cons] at hn; omega
      have hα : LftVar.ofOpt (LftVar.toFree? α) = α := LftVar.Closed.ofOpt_toFree? hcl
      have htf := Subtype.toTransFree K.hD hwc hsub
      rcases hS P'.length hlt _ _ _ _ htf P' u τ'_c (hk.kill _) le_rfl hwc hr hu with
          h₁ | h₁ | h₁
      · rcases hF P'.length hlt Γ _ true τ_c P' u τ'_c hk le_rfl hwc hfc hr hu with h₂ | h₂
        · refine .inl (.mutBorrow (β := LftVar.toFree? α) ?_ h₁.toSubtype h₂)
          rw [LftVar.monadLift_eq_ofOpt, hα]
        · exact .inr (h₂.lift fun hs => .mutBorrow hs)
      · exact .inr (SrcFail.here h₁)
      · exact .inr (h₁.lift fun hs => .mutBorrow hs)

/-- **Subtype-Refl unfolded**: the replaced source below the original, through the structural
    congruence at the head and `KS` at the shorter path (the leaf at the empty path). -/
theorem ks_refl {n : Nat} (hS : ∀ m < n, K.KS m) (hFn : K.KF n) :
    ∀ (Γ : LftCtx) (Α : LftSet) (s : Ty) (P : PathElems) (u s' : Ty),
      LftCtx.KillDescCkr K.Γ₀ Γ → P.length ≤ n → s.WellFormed D Δ →
      Ty.ReplaceAt s P u K.X s' → u = K.Mn →
      SubtypeTF D Δ Γ Α s' s ∨ K.TgtFail s ∨ K.SrcFail s P := by
  intro Γ Α s P u s' hk hn hw hrep hu
  cases hrep with
  | nil =>
      subst hu
      have hwp := (Ty.WellFormed.mutBorrow_iff.mp K.hwM).2.1
      rcases K.hleafS Γ hk Α K.a K.pM K.cM .refl (.refl rfl) (.refl rfl) hwp with h | h
      · exact .inl h
      · exact .inr (.inl ⟨true, Γ, Α, _, hk, .nil, h⟩)
  | @box τ τ' _ _ P' hr =>
      have hlt : P'.length < n := by simp only [List.length_cons] at hn; omega
      rcases hS P'.length hlt Γ Α τ τ (.refl rfl) P' u τ' hk le_rfl
          (Ty.WellFormed.box_iff.mp hw) hr hu with h | h | h
      · exact .inl (.box rfl rfl h)
      · exact .inr (.inl (h.lift fun hg => ⟨_, .box hg⟩))
      · exact .inr (.inr (h.lift fun hs => .box hs))
  | @tuple τs i τ τ' _ _ P' hget hr =>
      have hlt : P'.length < n := by simp only [List.length_cons] at hn; omega
      have hτ := List.mem_of_getElem? hget
      obtain ⟨hi, hτi⟩ := List.getElem?_eq_some_iff.mp hget
      rcases hS P'.length hlt Γ Α τ τ (.refl rfl) P' u τ' hk le_rfl
          (Ty.WellFormed.tuple_iff.mp hw _ hτ) hr hu with h | h | h
      · refine .inl (.tuple rfl rfl (by simp) fun j hj => ?_)
        by_cases hji : j = i
        · subst hji
          simp only [List.getElem_set_self, hτi]
          exact h
        · simp only [List.getElem_set_ne (Ne.symm hji)]
          exact .refl rfl
      · exact .inr (.inl (h.lift fun hg => ⟨_, .tuple hget hg⟩))
      · exact .inr (.inr (h.lift fun hs => .tuple hget hs))
  | @cons T m τs υs k υ υ' _ _ P' hget hr =>
      have hlt : P'.length < n := by simp only [List.length_cons] at hn; omega
      obtain ⟨hwτs, -, hwfυs⟩ := Ty.WellFormed.cons_iff.mp hw
      have hυ := List.mem_of_getElem? hget
      obtain ⟨hk', hυk⟩ := List.getElem?_eq_some_iff.mp hget
      rcases hS P'.length hlt Γ Α υ υ (.refl rfl) P' u υ' hk le_rfl (hwfυs υ hυ) hr hu with
          h | h | h
      · refine .inl (.cons rfl rfl rfl (fun j hj => .refl) (by simp) (fun j hj => ?_)
          (fun j hj => hwτs _ (List.getElem_mem hj)))
        by_cases hjk : j = k
        · subst hjk
          simp only [List.getElem_set_self, hυk]
          exact h
        · simp only [List.getElem_set_ne (Ne.symm hjk)]
          exact .refl rfl
      · exact .inr (.inl (h.lift fun hg => ⟨_, .cons hget hg⟩))
      · exact .inr (.inr (h.lift fun hs => .cons hget hs))
  | @mutBorrow α τ_p τ_c τ'_c _ _ P' hr =>
      have hlt : P'.length < n := by simp only [List.length_cons] at hn; omega
      obtain ⟨-, hwp, hwc, hcl⟩ := Ty.WellFormed.mutBorrow_iff.mp hw
      have hα : LftVar.ofOpt (LftVar.toFree? α) = α := LftVar.Closed.ofOpt_toFree? hcl
      rcases hS P'.length hlt Γ (LftSet.filterLe Γ (LftVar.toFree? α) Α) τ_c τ_c (.refl rfl) P'
          u τ'_c hk le_rfl hwc hr hu with h | h | h
      · refine .inl (.mutBorrow (α := LftVar.toFree? α) (β := LftVar.toFree? α) ?_ ?_ .refl
          (.refl rfl) h hwp)
        · rw [LftVar.monadLift_eq_ofOpt, hα]
        · rw [LftVar.monadLift_eq_ofOpt, hα]
      · by_cases hd : LftDead Γ (LftVar.toFree? α)
        · -- the Dead-Right switch (round m26): the old node passes the dead target node
          by_cases hfs : Forgettable D Δ Γ Α false (.mutBorrow α τ_p τ_c)
          · rcases hFn Γ Α false _ _ u _ hk hn hw hfs (.mutBorrow hr) hu with hf' | h'
            · have hcs : Compat D (.mutBorrow α τ_p τ_c) (.mutBorrow α τ_p τ'_c) :=
                Ty.ReplaceAt.compat (.mutBorrow hr) hw (by rw [hu]; exact K.hcX)
              refine .inl (.mutBorrowDeadRight (α := LftVar.toFree? α) ?_ hd hf'
                (Ty.WellFormed.mutBorrow_iff.mp hw).1 ?_)
              · rw [LftVar.monadLift_eq_ofOpt, hα]
              · rw [LftVar.monadLift_eq_ofOpt, hα]
                exact hcs.symm
            · exact .inr (.inr h')
          · obtain ⟨-, Γ', Α', n', hk', -, hl⟩ := h
            exact .inr (.inr (.inr ⟨[], P', α, τ_p, τ_c, Γ, Α, rfl, .nil, hk, hfs, Γ', Α', n', hk',
              hl⟩))
        · exact .inr (.inl (h.lift fun hg => ⟨_, .mutBorrow (K.notDead_base hk hd) hg⟩))
      · exact .inr (.inr (h.lift fun hs => .mutBorrow hs))

/-- The source of a replacement of the replaced node has a structural head. -/
theorem src_structHead {s u s' : Ty} {Q : PathElems} (hrep : Ty.ReplaceAt s Q u K.X s')
    (hu : u = K.Mn) : s.StructHead := by
  have hst : Ty.StructAt s Q u := by
    clear hu
    generalize K.X = w at hrep
    induction hrep with
    | nil => exact .nil
    | box _ ih => exact .box ih
    | tuple hget _ ih => exact .tuple hget ih
    | cons hget _ ih => exact .cons hget ih
    | mutBorrow _ ih => exact .mutBorrow ih
  subst hu
  exact hst.structHead trivial

/-- **The subtyping keep at length `n`** (induction on the trans-free derivation): the
    congruences descend, the right rules and Subtype-Cons-Adt keep the source, Subtype-Bot and the
    Dead-Right rules use `KF` at the same length, Subtype-Refl is `KeepCkr.ks_refl`, and the
    replaced node's own congruence is the leaf `KeepCkr.hleafS`. -/
theorem ks_step {n : Nat} (hS : ∀ m < n, K.KS m) (hFn : K.KF n) : K.KS n := by
  intro Γ Α s t h
  induction h using SubtypeTF.rec (motive_2 := fun _ _ _ _ _ => True) with
  | refl he =>
      intro P u s' hk hn hw hrep hu
      subst he
      exact ks_refl hS hFn _ _ _ P u s' hk hn hw hrep hu
  | literalValue | symbolicElim | symbolicSubtype | ifThenElse | symbolicLeft | shrBorrow
    | mutLoan | shrLoan | resLoan | resBorrow | resLoanLeft | resBorrowLeft | shrLoanSubsumed
    | mutLoanDeadLeft | shrLoanDeadLeft | adt | adtStruct | adtStructAdt | fnPtr | variants
    | variantsAdt | adtVariants | variantsStruct | variantsCons =>
      intro P u s' hk hn hw hrep hu
      have hsh := src_structHead (K := K) hrep hu
      subst_vars
      exact (hsh : False).elim
  | @mutBorrow Γ Α v₀ v₁ α β τ_p τ'_p τ_c τ'_c hs ho hl hp hc hwf _ ihc =>
      intro P u s' hk hn hw hrep hu
      subst hs ho
      cases hrep with
      | nil =>
          simp only [KeepCkr.Mn, Ty.mutBorrow.injEq, LftVar.monadLift_eq_ofOpt,
            LftVar.ofOpt_inj] at hu
          obtain ⟨rfl, rfl, rfl⟩ := hu
          rcases K.hleafS Γ hk Α β τ'_p τ'_c hl hp hc hwf with h | h
          · exact .inl h
          · exact .inr (.inl ⟨true, Γ, Α, _, hk, .nil, h⟩)
      | @mutBorrow _ _ _ τ''_c _ _ P' hr =>
          have hwc := (Ty.WellFormed.mutBorrow_iff.mp hw).2.2.1
          rcases ihc P' u τ''_c hk (by simp only [List.length_cons] at hn; omega) hwc hr hu with
              h | h | h
          · exact .inl (.mutBorrow rfl rfl hl hp h hwf)
          · by_cases hd : LftDead Γ β
            · -- the Dead-Right switch (round m26): the old node passes the dead target node
              by_cases hfs : Forgettable D Δ Γ Α false (.mutBorrow α τ_p τ_c)
              · rcases hFn Γ Α false _ _ u _ hk hn hw hfs (.mutBorrow hr) hu with hf' | h'
                · have hcs : Compat D (.mutBorrow α τ_p τ_c) (.mutBorrow α τ_p τ''_c) :=
                    Ty.ReplaceAt.compat (.mutBorrow hr) hw (by rw [hu]; exact K.hcX)
                  obtain ⟨hcpc, -, hwc', -⟩ := Ty.WellFormed.mutBorrow_iff.mp hw
                  have hst : Compat D (.mutBorrow α τ_p τ_c) (.mutBorrow β τ'_p τ'_c) :=
                    Subtype.toCompat K.hD (SubtypeTF.mutBorrow rfl rfl hl hp hc hwf).toSubtype hw
                  have hpc : Compat D τ'_p τ'_c :=
                    (Subtype.toCompat K.hD hp.toSubtype hwf).trans
                      (hcpc.trans (Subtype.toCompat K.hD hc.toSubtype hwc'))
                  exact .inl (.mutBorrowDeadRight rfl hd hf' hpc (hcs.symm.trans hst))
                · exact .inr (.inr h')
              · obtain ⟨-, Γ', Α', n', hk', -, hl⟩ := h
                exact .inr (.inr (.inr ⟨[], P', _, τ_p, τ_c, Γ, Α, rfl, .nil, hk, hfs, Γ', Α', n',
                  hk', hl⟩))
            · exact .inr (.inl (h.lift fun hg => ⟨_, .mutBorrow (by
                simp only [LftVar.monadLift_eq_ofOpt, LftVar.toFree?_ofOpt]
                exact K.notDead_base hk hd) hg⟩))
          · exact .inr (.inr (h.lift fun hs => .mutBorrow hs))
  | @box Γ Α v₀ v₁ τ τ' hs ho _ ih =>
      intro P u s' hk hn hw hrep hu
      subst hs ho
      cases hrep with
      | nil => simp [KeepCkr.Mn] at hu
      | @box _ τ'' _ _ P' hr =>
          rcases ih P' u τ'' hk (by simp only [List.length_cons] at hn; omega)
              (Ty.WellFormed.box_iff.mp hw) hr hu with h | h | h
          · exact .inl (.box rfl rfl h)
          · exact .inr (.inl (h.lift fun hg => ⟨_, .box hg⟩))
          · exact .inr (.inr (h.lift fun hs => .box hs))
  | @tuple Γ Α v₀ v₁ τs τs' hs ho hlen hall ih =>
      intro P u s' hk hn hw hrep hu
      subst hs ho
      cases hrep with
      | nil => simp [KeepCkr.Mn] at hu
      | @tuple _ i τ τ'' _ _ P' hget hr =>
          obtain ⟨hi, hτi⟩ := List.getElem?_eq_some_iff.mp hget
          have hi' : i < τs'.length := hlen ▸ hi
          have hτ := List.mem_of_getElem? hget
          have ih' := ih i hi
          rw [hτi] at ih'
          rcases ih' P' u τ'' hk (by simp only [List.length_cons] at hn; omega)
              (Ty.WellFormed.tuple_iff.mp hw _ hτ) hr hu with h | h | h
          · refine .inl (.tuple rfl rfl (by simpa using hlen) fun j hj => ?_)
            have hj' : j < τs.length := by simpa using hj
            by_cases hji : j = i
            · subst hji
              simp only [List.getElem_set_self]
              exact h
            · simp only [List.getElem_set_ne (Ne.symm hji)]
              exact hall j hj'
          · exact .inr (.inl (h.lift fun hg => ⟨_, .tuple (List.getElem?_eq_getElem hi') hg⟩))
          · exact .inr (.inr (h.lift fun hs => .tuple hget hs))
  | @cons Γ Α v₀ v₁ T m τs τs' υs υs' hs ho hlenτ hcomp hlenυ hall hwf ih =>
      intro P u s' hk hn hw hrep hu
      subst hs ho
      cases hrep with
      | nil => simp [KeepCkr.Mn] at hu
      | @cons _ _ _ _ k υ υ'' _ _ P' hget hr =>
          obtain ⟨hk', hυk⟩ := List.getElem?_eq_some_iff.mp hget
          have hk'' : k < υs'.length := hlenυ ▸ hk'
          have hυ := List.mem_of_getElem? hget
          have ih' := ih k hk'
          rw [hυk] at ih'
          rcases ih' P' u υ'' hk (by simp only [List.length_cons] at hn; omega)
              ((Ty.WellFormed.cons_iff.mp hw).2.2 _ hυ) hr hu with h | h | h
          · refine .inl (.cons rfl rfl hlenτ hcomp (by simpa using hlenυ) (fun j hj => ?_) hwf)
            have hj' : j < υs.length := by simpa using hj
            by_cases hjk : j = k
            · subst hjk
              simp only [List.getElem_set_self]
              exact h
            · simp only [List.getElem_set_ne (Ne.symm hjk)]
              exact hall j hj'
          · exact .inr (.inl (h.lift fun hg => ⟨_, .cons (List.getElem?_eq_getElem hk'') hg⟩))
          · exact .inr (.inr (h.lift fun hs => .cons hget hs))
  | @consVariants Γ Α v₀ v₁ T m τs τs' υs υs' V' hs ho hcore hlk hlenυ hall ih =>
      intro P u s' hk hn hw hrep hu
      subst hs ho
      cases hrep with
      | nil => simp [KeepCkr.Mn] at hu
      | @cons _ _ _ _ k υ υ'' _ _ P' hget hr =>
          obtain ⟨hk', hυk⟩ := List.getElem?_eq_some_iff.mp hget
          have hυ := List.mem_of_getElem? hget
          have ih' := ih k hk'
          rw [hυk] at ih'
          rcases ih' P' u υ'' hk (by simp only [List.length_cons] at hn; omega)
              ((Ty.WellFormed.cons_iff.mp hw).2.2 _ hυ) hr hu with h | h | h
          · have hf : ∀ j (hj : j < (υs.set k υ'').length),
                SubtypeTF D Δ Γ Α (υs.set k υ'')[j] (υs'[j]'(by simpa [← hlenυ] using hj)) := by
              intro j hj
              have hj' : j < υs.length := by simpa using hj
              by_cases hjk : j = k
              · subst hjk
                simp only [List.getElem_set_self]
                exact h
              · simp only [List.getElem_set_ne (Ne.symm hjk)]
                exact hall j hj'
            refine .inl (.consVariants rfl rfl ?_ hlk (by simpa using hlenυ) hf)
            exact Subtype.cons_variants_fields K.hD hcore hw hlk (by simpa using hlenυ)
              fun j hj _ => (hf j hj).toSubtype
          · have hk'' : k < υs'.length := hlenυ ▸ hk'
            exact .inr (.inl (h.lift fun hg =>
              ⟨_, .variants hlk (List.getElem?_eq_getElem hk'') hg⟩))
          · exact .inr (.inr (h.lift fun hs => .cons hget hs))
  | @consAdt Γ Α v₀ v₁ T T_d m αs' τs τs' υs τf hlen' hs ho hdecl hαlen hlenτ hcomp hwf hm hex
      hτf hlenυ hall ih =>
      intro P u s' hk hn hw hrep hu
      subst hs ho
      cases hrep with
      | nil => simp [KeepCkr.Mn] at hu
      | @cons _ _ _ _ k υ υ'' _ _ P' hget hr =>
          obtain ⟨hk', hυk⟩ := List.getElem?_eq_some_iff.mp hget
          have hk'' : k < τf.length := hlenυ ▸ hk'
          have hυ := List.mem_of_getElem? hget
          have ih' := ih k hk'
          rw [hυk] at ih'
          rcases ih' P' u υ'' hk (by simp only [List.length_cons] at hn; omega)
              ((Ty.WellFormed.cons_iff.mp hw).2.2 _ hυ) hr hu with h | h | h
          · refine .inl (.consAdt hlen' rfl rfl hdecl hαlen hlenτ hcomp hwf hm hex hτf
              (by simpa using hlenυ) fun j hj => ?_)
            have hj' : j < υs.length := by simpa using hj
            by_cases hjk : j = k
            · subst hjk
              simp only [List.getElem_set_self]
              exact h
            · simp only [List.getElem_set_ne (Ne.symm hjk)]
              exact hall j hj'
          · refine .inr (.inl (h.lift fun hg => ⟨_, .adt (m := m) (k := k) hdecl ?_ hg⟩))
            simp only [List.map_map, Function.comp_def, LftVar.toFree?_ofOpt, List.map_id']
            rw [hτf]
            exact List.getElem?_eq_getElem hk''
          · exact .inr (.inr (h.lift fun hs => .cons hget hs))
  | @bot Γ Α v₀ v₁ τ τ_b hv₀ hv₁ hf hc hwb =>
      intro P u s' hk hn hw hrep hu
      subst hv₀ hv₁
      have hcs : Compat D v₀ s' := Ty.ReplaceAt.compat hrep hw (by rw [hu]; exact K.hcX)
      rcases hFn Γ Α false v₀ P u s' hk hn hw hf hrep hu with hf' | h
      · exact .inl (.bot rfl rfl hf' (.trans hc hcs) hwb)
      · exact .inr (.inr h)
  | @mutBorrowDeadRight Γ Α v₀ v₁ α τ_p τ_c ho hd hf hpc hcomp =>
      intro P u s' hk hn hw hrep hu
      have hcs : Compat D v₀ s' := Ty.ReplaceAt.compat hrep hw (by rw [hu]; exact K.hcX)
      rcases hFn Γ Α false v₀ P u s' hk hn hw hf hrep hu with hf' | h
      · exact .inl (.mutBorrowDeadRight ho hd hf' hpc (.trans (.symm hcs) hcomp))
      · exact .inr (.inr h)
  | @shrBorrowDeadRight Γ Α v₀ v₁ α τ ho hd hf hcomp =>
      intro P u s' hk hn hw hrep hu
      have hcs : Compat D v₀ s' := Ty.ReplaceAt.compat hrep hw (by rw [hu]; exact K.hcX)
      rcases hFn Γ Α false v₀ P u s' hk hn hw hf hrep hu with hf' | h
      · exact .inl (.shrBorrowDeadRight ho hd hf' (.trans (.symm hcs) hcomp))
      · exact .inr (.inr h)
  | @mutLoanRightForget Γ Α v₀ v₁ α τ τ' hv₀ hv₁ _ hf ih =>
      intro P u s' hk hn hw hrep hu
      subst hv₀ hv₁
      rcases ih P u s' (hk.kill α) hn hw hrep hu with h | h | h
      · rcases hFn Γ Α true v₀ P u s' hk hn hw hf hrep hu with hf' | h'
        · exact .inl (.mutLoanRightForget rfl rfl h hf')
        · exact .inr (.inr h')
      · exact .inr (.inl (h.lift fun hg => ⟨_, .mutLoan hg⟩))
      · exact .inr (.inr h)
  | @mutLoanRight Γ Α v₀ v₁ α τ τ' hv₀ hv₁ _ ih =>
      intro P u s' hk hn hw hrep hu
      subst hv₀ hv₁
      rcases ih P u s' hk hn hw hrep hu with h | h | h
      · exact .inl (.mutLoanRight rfl rfl h)
      · exact .inr (.inl (h.lift fun hg => ⟨_, .mutLoan hg⟩))
      · exact .inr (.inr h)
  | @shrLoanRight Γ Α v₀ v₁ α τ τ' hv₀ hv₁ _ ih =>
      intro P u s' hk hn hw hrep hu
      subst hv₀ hv₁
      rcases ih P u s' hk hn hw hrep hu with h | h | h
      · exact .inl (.shrLoanRight rfl rfl h)
      · exact .inr (.inl (h.lift fun hg => ⟨_, .shrLoan hg⟩))
      · exact .inr (.inr h)
  | @resLoanRight Γ Α v₀ v₁ α β τ_p τ_c τ_f ho hd hpc hcf _ hwp hwc ih =>
      intro P u s' hk hn hw hrep hu
      subst ho
      rcases ih P u s' hk hn hw hrep hu with h | h | h
      · exact .inl (.resLoanRight rfl hd hpc hcf h hwp hwc)
      · exact .inr (.inl (h.lift fun hg => ⟨_, .resLoan hg⟩))
      · exact .inr (.inr h)
  | @resBorrowRight Γ Α v₀ v₁ α β τ_p τ_f ho _ hwf ih =>
      intro P u s' hk hn hw hrep hu
      subst ho
      rcases ih P u s' hk hn hw hrep hu with h | h | h
      · exact .inl (.resBorrowRight rfl h hwf)
      · exact .inr (.inl (h.lift fun hg => ⟨_, .resBorrow hg⟩))
      · exact .inr (.inr h)
  | covariant | contravariant | invariant => trivial

/-- **The keeps at every length** (strong induction: `KF n` from the shorter keeps, then
    `KS n`). -/
theorem keep_all (n : Nat) : K.KF n ∧ K.KS n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
      have hS : ∀ m < n, K.KS m := fun m hm => (ih m hm).2
      have hF : K.KF n := kf_step hS fun m hm => (ih m hm).1
      exact ⟨hF, ks_step hS hF⟩

/-- **The derivation-induction keep** (round m15). -/
theorem keep {Γ : LftCtx} {Α : LftSet} {s t s' : Ty} {P : PathElems}
    (hk : LftCtx.KillDescCkr K.Γ₀ Γ) (hw : s.WellFormed D Δ) (h : SubtypeTF D Δ Γ Α s t)
    (hrep : Ty.ReplaceAt s P K.Mn K.X s') :
    SubtypeTF D Δ Γ Α s' t ∨ K.TgtFail t ∨ K.SrcFail s P :=
  (keep_all (K := K) P.length).2 Γ Α s t h P K.Mn s' hk le_rfl hw hrep rfl

end KeepCkr

/-- **The WRAP instance** (round m15): `Mn` replaced by `⊥(Mn)`; the leaf fails only at a mutable
    borrow type of the target whose region is not dead and below `Mn`'s
    (Subtype-MutableBorrow-Dead-Right otherwise). -/
def KeepCkr.wrap {D : DeclCtx} {Δ : TyVarCtx} (hD : D.WellFormed) (Γ₀ : LftCtx)
    (a : Option Lifetime) (pM cM : Ty) (hwM : (Ty.mutBorrow a pM cM).WellFormed D Δ) :
    KeepCkr D Δ where
  Γ₀ := Γ₀
  a := a
  pM := pM
  cM := cM
  X := .bot (.mutBorrow a pM cM)
  Lb := fun Γ _ n => ∃ (b : Option Lifetime) (p' c' : Ty), n = .mutBorrow b p' c' ∧
    ¬ LftDead Γ b ∧ LftLe Γ b a
  hD := hD
  hwM := hwM
  hcX := .symm (.bot rfl .refl)
  hleafF := fun _ _ _ _ _ => .bot rfl
  hleafS := by
    intro Γ _ Α β p' c' hl hp hc hwp
    by_cases hd : LftDead Γ β
    · left
      obtain ⟨hpc, -, hwc, -⟩ := Ty.WellFormed.mutBorrow_iff.mp hwM
      have hcp : Compat D p' pM := SubtypeM.toCompat hD hp.toSubtype hwp
      have hcc : Compat D cM c' := SubtypeM.toCompat hD hc.toSubtype hwc
      exact .mutBorrowDeadRight rfl hd (.bot rfl) (.trans hcp (.trans hpc hcc))
        (.bot rfl (.mutBorrow rfl rfl (.symm hcp) hcc))
    · exact .inr ⟨β, p', c', rfl, hd, hl⟩

/-- **The ActNORM instance** (round m15): `Mn = &α mut (pM | cM)` replaced by `&∅ mut (pM | cM)`,
    given `Mn`'s full form `Γ₀ ⊢ cM ≤ pM` (`hcp`). The leaf fails at a mutable borrow type of the
    target whose region is not dead and below `α`, or, at a dead one, when the index has a member
    below `α` that is not dead (the content clause moves from `filter(α)` to `filter(∅) = ∅`). -/
def KeepCkr.norm {D : DeclCtx} {Δ : TyVarCtx} (hD : D.WellFormed) (Γ₀ : LftCtx) (α : Lifetime)
    (pM cM : Ty) (hwM : (Ty.mutBorrow (some α) pM cM).WellFormed D Δ)
    (hcp : Subtype D Δ Γ₀ ∅ cM pM) : KeepCkr D Δ where
  Γ₀ := Γ₀
  a := some α
  pM := pM
  cM := cM
  X := .mutBorrow (none : Option Lifetime) pM cM
  Lb := fun Γ Α n =>
    (∃ (b : Option Lifetime) (p' c' : Ty), n = .mutBorrow b p' c' ∧ ¬ LftDead Γ b ∧
      LftLe Γ b (some α)) ∨
    (∃ (β : Option Lifetime) (p' c' : Ty), n = .mutBorrow β p' c' ∧
      ∃ γ ∈ LftSet.filterLe Γ (some α) Α, ¬ LftDead Γ γ)
  hD := hD
  hwM := hwM
  hcX := .mutBorrow rfl rfl .refl .refl
  hleafF := fun _ hk _ _ hf =>
    BorrowCheck.LLBCA.BC.Forgettable.mutBorrow_none_arlShapes hD hwM (Subtype.mono hk.le hcp) hf
  hleafS := by
    intro Γ _ Α β p' c' hl hp hc hwp
    by_cases hd : LftDead Γ β
    · by_cases hf : ∀ γ ∈ LftSet.filterLe Γ (some α) Α, LftDead Γ γ
      · exact .inl (.mutBorrow rfl rfl (.deadLe hd) hp
          (hc.retarget_alpha fun γ hγ => .inl (hf γ hγ)) hwp)
      · push Not at hf
        exact .inr (.inr ⟨β, p', c', rfl, hf⟩)
    · exact .inr (.inl ⟨β, p', c', rfl, hd, hl⟩)

/-! ### The promise tie through covariant positions (round m16) -/

theorem LftCtx.KillDescCkr.trans {Γ₁ Γ₂ Γ₃ : LftCtx} (h₁ : LftCtx.KillDescCkr Γ₁ Γ₂)
    (h₂ : LftCtx.KillDescCkr Γ₂ Γ₃) : LftCtx.KillDescCkr Γ₁ Γ₃ := by
  induction h₂ with
  | refl => exact h₁
  | kill c _ ih => exact .kill c ih

/-- The heads through which a covariant position passes. -/
def Ty.GHeadCkr : Ty → Prop
  | .box _ | .tuple _ | .cons .. | .mutBorrow .. | .mutLoan .. | .shrLoan .. | .resLoan ..
  | .resBorrow .. | .adt .. | .variants .. => True
  | _ => False

theorem Ty.GAtQCkr.gHead {D : DeclCtx} {Pm : Option LftVar → Prop} {f : Bool} {t n : Ty}
    (h : Ty.GAtQCkr D Pm f t n)
    (hn : n.GHeadCkr) : t.GHeadCkr := by
  cases h with
  | nil => exact hn
  | box | tuple | cons | mutBorrow | mutLoan | shrLoan | resLoan | resBorrow | adt | variants =>
      trivial

/-- The lifetimes at a covariant position are the type's. -/
theorem Ty.GAtQCkr.lifetimes_subset {D : DeclCtx} {Pm : Option LftVar → Prop} {f : Bool}
    {t n : Ty} (h : Ty.GAtQCkr D Pm f t n) : n.lifetimes ⊆ t.lifetimes := by
  have hfold : ∀ {l : List Ty} {x : Ty}, x ∈ l →
      x.lifetimes ⊆ l.foldl (fun acc τ => acc ∪ τ.lifetimes) ∅ := fun hx _ ha =>
    (Tactics.mem_foldl_union _ _ _ _).mpr (.inr ⟨_, hx, ha⟩)
  induction h with
  | nil => exact fun _ h => h
  | box _ ih => exact fun a ha => by simp only [Ty.lifetimes]; exact ih ha
  | tuple hget _ ih =>
      exact fun a ha => by
        simp only [Ty.lifetimes]
        exact hfold (List.mem_of_getElem? hget) (ih ha)
  | cons hget _ ih =>
      exact fun a ha => by
        simp only [Ty.lifetimes]
        exact hfold (List.mem_of_getElem? hget) (ih ha)
  | mutBorrow _ _ ih =>
      exact fun a ha => by
        simp only [Ty.lifetimes, Finset.mem_union]
        exact .inr (ih ha)
  | mutLoan _ ih | shrLoan _ ih =>
      exact fun a ha => by
        simp only [Ty.lifetimes, Finset.mem_union]
        exact .inr (ih ha)
  | resLoan _ ih =>
      intro a ha
      have := ih ha
      simp only [Ty.lifetimes, Finset.mem_union] at this ⊢
      tauto
  | resBorrow _ ih =>
      intro a ha
      have := ih ha
      simp only [Ty.lifetimes, Finset.mem_union] at this ⊢
      tauto
  | @adt _ T T_d m αs τs k φ n _ hk _ ih =>
      intro a ha
      have ha' := ih ha
      obtain ⟨g, -, hg⟩ := List.mem_map.mp (List.mem_of_getElem? hk)
      rw [← hg, Ty.subst_substParams] at ha'
      simp only [Ty.lifetimes, Finset.mem_union, List.mem_toFinset, List.mem_flatMap]
      rcases Ty.mem_substDecl_lifetimes g ha' with h | ⟨v, hv, hav⟩
      · left
        obtain ⟨o, ho, he⟩ := List.mem_map.mp h
        obtain ⟨x, hx, hxo⟩ := List.mem_map.mp ho
        refine ⟨x, hx, ?_⟩
        subst hxo
        cases hxf : LftVar.toFree? x with
        | none => simp [hxf, LftVar.ofOpt] at he
        | some z =>
            simp only [hxf, LftVar.ofOpt] at he
            simp only [Option.toList_some, List.mem_singleton]
            simp at he
            exact he.symm
      · exact .inr (hfold hv hav)
  | @variants _ T τs V m υs k υ n hl hk _ ih =>
      intro a ha
      exact Ty.mem_lifetimes_variants.mpr
        ⟨υs, Variants.lookup_mem hl, υ, List.mem_of_getElem? hk, ih ha⟩

/-- Proof-only (round m16): **the outcome of `SubtypeTF.mbTarget_gsrc`**: a mutable-borrow type
    `n = &b mut` at a covariant position of the target is bounded, in a kill descendant, by the
    empty region or a lifetime of the source; or `b` is dead in a kill descendant; or a mutable
    borrow of the target above `n` is dead in a kill descendant (Dead-Right there); or the
    position passes a folded ADT's field (the source relates to it otherwise than structurally);
    or (round m638B) it passes a field of a present variant of a set of variants of the target
    (Subtype-Variants may add variants the source lacks); or (round m639A) it passes a field of a
    constructor application of the target related to a set of variants of the source with no
    entry for that constructor (Subtype-Variants-Cons / -Variants-Struct relate it vacuously). -/
def SubtypeTF.MbGOut (D : DeclCtx) (Pm : Option LftVar → Prop) (Γ : LftCtx) (s t n : Ty)
    (b : Lifetime) : Prop :=
  (∃ (Γ' : LftCtx) (α : Option Lifetime), LftCtx.KillDescCkr Γ Γ' ∧
      (α = none ∨ ∃ a, α = some a ∧ a ∈ s.lifetimes) ∧ LftLe Γ' (some b) α) ∨
    (∃ Γ' : LftCtx, LftCtx.KillDescCkr Γ Γ' ∧ LftDead Γ' (some b)) ∨
    (∃ (Γ' : LftCtx) (f₁ f₂ : Bool) (β : Option Lifetime) (p c : Ty),
      LftCtx.KillDescCkr Γ Γ' ∧ Ty.GAtQCkr D Pm f₁ t (.mutBorrow β p c) ∧ Pm β ∧
      Ty.GAtQCkr D Pm f₂ c n ∧ LftDead Γ' β) ∨
    (∃ (f₁ f₂ : Bool) (T : String) (T_d : TypeDecl) (m : Nat) (αs : List (Option LftVar))
      (τs : List Ty) (k : Nat) (φ : Ty),
      Ty.GAtQCkr D Pm f₁ t (.adt T αs τs) ∧ D.HasTypeDecl T T_d ∧
      (T_d.fieldTypes m (αs.map LftVar.toFree?) τs)[k]? = some φ ∧ Ty.GAtQCkr D Pm f₂ φ n) ∨
    (∃ (f₁ f₂ : Bool) (T : String) (τs : List Ty) (V : List (Option (List Ty))) (m : Nat)
      (υs : List Ty) (k : Nat) (φ : Ty),
      Ty.GAtQCkr D Pm f₁ t (.variants T τs V) ∧ Variants.lookup V m = some υs ∧
      υs[k]? = some φ ∧ Ty.GAtQCkr D Pm f₂ φ n) ∨
    (∃ (f₁ f₂ : Bool) (T : String) (m : Nat) (τs υs : List Ty) (k : Nat) (φ : Ty),
      Ty.GAtQCkr D Pm f₁ t (.cons T m τs υs) ∧ υs[k]? = some φ ∧ Ty.GAtQCkr D Pm f₂ φ n)

/-- Proof-only (round m16): `SubtypeTF.MbGOut` without its first case (the bound by the
    source). -/
def SubtypeTF.MbGRest (D : DeclCtx) (Pm : Option LftVar → Prop) (Γ : LftCtx) (t n : Ty)
    (b : Lifetime) : Prop :=
  (∃ Γ' : LftCtx, LftCtx.KillDescCkr Γ Γ' ∧ LftDead Γ' (some b)) ∨
    (∃ (Γ' : LftCtx) (f₁ f₂ : Bool) (β : Option Lifetime) (p c : Ty),
      LftCtx.KillDescCkr Γ Γ' ∧ Ty.GAtQCkr D Pm f₁ t (.mutBorrow β p c) ∧ Pm β ∧
      Ty.GAtQCkr D Pm f₂ c n ∧ LftDead Γ' β) ∨
    (∃ (f₁ f₂ : Bool) (T : String) (T_d : TypeDecl) (m : Nat) (αs : List (Option LftVar))
      (τs : List Ty) (k : Nat) (φ : Ty),
      Ty.GAtQCkr D Pm f₁ t (.adt T αs τs) ∧ D.HasTypeDecl T T_d ∧
      (T_d.fieldTypes m (αs.map LftVar.toFree?) τs)[k]? = some φ ∧ Ty.GAtQCkr D Pm f₂ φ n) ∨
    (∃ (f₁ f₂ : Bool) (T : String) (τs : List Ty) (V : List (Option (List Ty))) (m : Nat)
      (υs : List Ty) (k : Nat) (φ : Ty),
      Ty.GAtQCkr D Pm f₁ t (.variants T τs V) ∧ Variants.lookup V m = some υs ∧
      υs[k]? = some φ ∧ Ty.GAtQCkr D Pm f₂ φ n) ∨
    (∃ (f₁ f₂ : Bool) (T : String) (m : Nat) (τs υs : List Ty) (k : Nat) (φ : Ty),
      Ty.GAtQCkr D Pm f₁ t (.cons T m τs υs) ∧ υs[k]? = some φ ∧ Ty.GAtQCkr D Pm f₂ φ n)

namespace SubtypeTF.MbGOut

variable {D : DeclCtx} {Pm : Option LftVar → Prop} {b : Lifetime}

theorem mono {Γ : LftCtx} {s s' t n : Ty} (h : SubtypeTF.MbGOut D Pm Γ s' t n b)
    (hs : s'.lifetimes ⊆ s.lifetimes) : SubtypeTF.MbGOut D Pm Γ s t n b := by
  rcases h with ⟨Γ', α, hk, hα, hle⟩ | hd | hdr | hadt | hvar | hcons
  · refine .inl ⟨Γ', α, hk, ?_, hle⟩
    rcases hα with rfl | ⟨a, rfl, ha⟩
    · exact .inl rfl
    · exact .inr ⟨a, rfl, hs ha⟩
  · exact .inr (.inl hd)
  · exact .inr (.inr (.inl hdr))
  · exact .inr (.inr (.inr (.inl hadt)))
  · exact .inr (.inr (.inr (.inr (.inl hvar))))
  · exact .inr (.inr (.inr (.inr (.inr hcons))))

/-- Through a covariant step of the target (the source's lifetimes included). -/
theorem lift {Γ : LftCtx} {s s' t t' n : Ty} (h : SubtypeTF.MbGOut D Pm Γ s t n b)
    (hs : s.lifetimes ⊆ s'.lifetimes)
    (hg : ∀ {f : Bool} {x : Ty}, Ty.GAtQCkr D Pm f t x → ∃ f', Ty.GAtQCkr D Pm f' t' x) :
    SubtypeTF.MbGOut D Pm Γ s' t' n b := by
  rcases h.mono hs with hl | hd | ⟨Γ', f₁, f₂, β, p, c, hk, hg₁, hpm, hg₂, hd⟩ |
      ⟨f₁, f₂, T, T_d, m, αs, τs, k, φ, hg₁, hT, hφ, hg₂⟩ |
      ⟨f₁, f₂, T, τs, V, m, υs, k, φ, hg₁, hl, hφ, hg₂⟩ |
      ⟨f₁, f₂, T, m, τs, υs, k, φ, hg₁, hφ, hg₂⟩
  · exact .inl hl
  · exact .inr (.inl hd)
  · obtain ⟨f', hg'⟩ := hg hg₁
    exact .inr (.inr (.inl ⟨Γ', f', f₂, β, p, c, hk, hg', hpm, hg₂, hd⟩))
  · obtain ⟨f', hg'⟩ := hg hg₁
    exact .inr (.inr (.inr (.inl ⟨f', f₂, T, T_d, m, αs, τs, k, φ, hg', hT, hφ, hg₂⟩)))
  · obtain ⟨f', hg'⟩ := hg hg₁
    exact .inr (.inr (.inr (.inr (.inl ⟨f', f₂, T, τs, V, m, υs, k, φ, hg', hl, hφ, hg₂⟩))))
  · obtain ⟨f', hg'⟩ := hg hg₁
    exact .inr (.inr (.inr (.inr (.inr ⟨f', f₂, T, m, τs, υs, k, φ, hg', hφ, hg₂⟩))))

/-- From a killed context. -/
theorem of_kill {Γ : LftCtx} {c : Option Lifetime} {s t n : Ty}
    (h : SubtypeTF.MbGOut D Pm (Γ.killOpt c) s t n b) : SubtypeTF.MbGOut D Pm Γ s t n b := by
  have hk₀ : LftCtx.KillDescCkr Γ (Γ.killOpt c) := .kill c .refl
  rcases h with ⟨Γ', α, hk, hα, hle⟩ | ⟨Γ', hk, hd⟩ |
      ⟨Γ', f₁, f₂, β, p, c', hk, hg₁, hpm, hg₂, hd⟩ | hrest
  · exact .inl ⟨Γ', α, hk₀.trans hk, hα, hle⟩
  · exact .inr (.inl ⟨Γ', hk₀.trans hk, hd⟩)
  · exact .inr (.inr (.inl ⟨Γ', f₁, f₂, β, p, c', hk₀.trans hk, hg₁, hpm, hg₂, hd⟩))
  · exact .inr (.inr (.inr hrest))

end SubtypeTF.MbGOut

/-- **`SubtypeTF.mbTarget_src` through covariant positions** (round m16): a mutable-borrow type
    `&b mut` at a covariant position (`Ty.GAtCkr`) of the target of a trans-free subtyping is
    bounded by the source (`SubtypeTF.MbGOut`): the congruences of loans and reserved types
    descend like the structural ones, the right rules keep the source (Subtype-MutableLoan-
    RightForget in a killed context), the left rules continue with a part of the source;
    Dead-Right at a target mutable borrow and an ADT field step are outcomes. Round m638B: a step into a field of a set of variants of the target is an outcome;
    round m639A: so is a step into a field of a constructor application of the target related
    to a source set of variants with no entry for it (Subtype-Variants-Cons / -Struct; no
    inhabitation premise). -/
theorem SubtypeTF.mbTarget_gsrc {D : DeclCtx} {Δ : TyVarCtx} {Pm : Option LftVar → Prop}
    {b : Lifetime} {Γ : LftCtx}
    {Α : LftSet} {s t : Ty} (h : SubtypeTF D Δ Γ Α s t) :
    ∀ {f : Bool} {n p c : Ty}, Ty.GAtQCkr D Pm f t n →
      n = .mutBorrow (some (LftVar.free b)) p c → SubtypeTF.MbGOut D Pm Γ s t n b := by
  have hfold : ∀ {l : List Ty} {x : Ty}, x ∈ l →
      x.lifetimes ⊆ l.foldl (fun acc τ => acc ∪ τ.lifetimes) ∅ := fun hx _ ha =>
    (Tactics.mem_foldl_union _ _ _ _).mpr (.inr ⟨_, hx, ha⟩)
  have hMB : ∀ {p c : Ty}, (Ty.mutBorrow (some (LftVar.free b)) p c).GHeadCkr := trivial
  induction h using SubtypeTF.rec (motive_2 := fun _ _ _ _ _ => True) with
  | @refl Γ Α v₀ τ he =>
      intro f n p c hg hn
      subst he
      refine .inl ⟨Γ, some b, .refl, .inr ⟨b, rfl, hg.lifetimes_subset ?_⟩, .refl⟩
      subst hn
      simp [Ty.lifetimes, LftVar.freeLifetimes, LftVar.toFree?]
  | literalValue | symbolicElim | symbolicSubtype | ifThenElse | shrBorrow | bot
    | shrBorrowDeadRight | fnPtr =>
      intro f n p c hg hn
      subst hn
      have hh := hg.gHead hMB
      subst_vars
      simp [Ty.GHeadCkr, Literal.Val.toType] at hh
  | variants hs ho | consVariants hs ho | adtVariants hs ho =>
      intro f n p c hg hn
      subst hs ho
      cases hg with
      | nil => exact absurd hn (by simp)
      | variants hl hk hg' =>
          exact .inr (.inr (.inr (.inr (.inl ⟨true, _, _, _, _, _, _, _, _, .nil, hl, hk, hg'⟩))))
  | symbolicLeft hs _ ih =>
      intro f n p c hg hn
      subst hs
      exact (ih hg hn).mono (by simp [Ty.lifetimes])
  | mutLoanDeadLeft hs ho _ _ ih =>
      intro f n p c hg hn
      subst hs ho
      refine (ih hg hn).mono fun a ha => ?_
      simp only [Ty.lifetimes, Finset.mem_union]
      exact .inr ha
  | shrLoanDeadLeft hs ho _ _ ih =>
      intro f n p c hg hn
      subst hs ho
      refine (ih hg hn).mono fun a ha => ?_
      simp only [Ty.lifetimes, Finset.mem_union]
      exact .inr ha
  | shrLoanSubsumed hs ho _ _ _ ih =>
      intro f n p c hg hn
      subst hs ho
      refine (ih hg hn).mono fun a ha => ?_
      simp only [Ty.lifetimes, Finset.mem_union]
      exact .inr ha
  | resLoanLeft hs _ _ _ _ _ _ _ ih =>
      intro f n p c hg hn
      subst hs
      refine (ih hg hn).mono fun a ha => ?_
      simp only [Ty.lifetimes, Finset.mem_union, LftVar.monadLift_eq_ofOpt] at ha ⊢
      tauto
  | resBorrowLeft hs _ _ ih =>
      intro f n p c hg hn
      subst hs
      refine (ih hg hn).mono fun a ha => ?_
      simp only [Ty.lifetimes, Finset.mem_union, LftVar.monadLift_eq_ofOpt] at ha ⊢
      tauto
  | @mutBorrow Γ Α v₀ v₁ α β τ_p τ'_p τ_c τ'_c hs ho hge _ _ _ _ ihc =>
      intro f n p c hg hn
      subst hs ho
      cases hg with
      | nil =>
          have e := Ty.mutBorrow.inj hn
          have eb : β = some b := by
            have e1 := congrArg LftVar.toFree? e.1
            simp only [LftVar.monadLift_eq_ofOpt, LftVar.toFree?_ofOpt] at e1
            simpa [LftVar.toFree?] using e1
          subst eb
          refine .inl ⟨Γ, α, .refl, ?_, hge⟩
          rcases α with _ | a
          · exact .inl rfl
          · refine .inr ⟨a, rfl, ?_⟩
            simp [Ty.lifetimes, LftVar.freeLifetimes, LftVar.toFree?]
      | mutBorrow hpm hg' =>
          refine (ihc hg' hn).lift (fun a ha => ?_)
            fun hx => ⟨_, .mutBorrow hpm hx⟩
          simp only [Ty.lifetimes, Finset.mem_union]
          exact .inr ha
  | @mutLoan Γ Α v₀ v₁ α β τ τ' hs ho _ _ ih =>
      intro f n p c hg hn
      subst hs ho
      cases hg with
      | nil => exact absurd hn (by simp)
      | mutLoan hg' =>
          refine (ih hg' hn).lift (fun a ha => ?_) fun hx => ⟨_, .mutLoan hx⟩
          simp only [Ty.lifetimes, Finset.mem_union]
          exact .inr ha
  | @shrLoan Γ Α v₀ v₁ α β τ τ' hs ho _ _ ih =>
      intro f n p c hg hn
      subst hs ho
      cases hg with
      | nil => exact absurd hn (by simp)
      | shrLoan hg' =>
          refine (ih hg' hn).lift (fun a ha => ?_) fun hx => ⟨_, .shrLoan hx⟩
          simp only [Ty.lifetimes, Finset.mem_union]
          exact .inr ha
  | @resLoan Γ Α v₀ v₁ α α' β β' τ_p τ'_p τ_c τ'_c τ_f τ'_f hs ho _ _ _ _ _ _ _ _ ihf =>
      intro f n p c hg hn
      subst hs ho
      cases hg with
      | nil => exact absurd hn (by simp)
      | resLoan hg' =>
          cases hg' with
          | nil => exact absurd hn (by simp)
          | mutLoan hg'' =>
              refine (ihf hg'' hn).lift (fun a ha => ?_)
                fun hx => ⟨_, .resLoan (.mutLoan hx)⟩
              simp only [Ty.lifetimes, Finset.mem_union]
              exact .inr ha
  | @resBorrow Γ Α v₀ v₁ α α' β β' τ_p τ'_p τ_f τ'_f hs ho _ hge _ _ _ ihp _ =>
      intro f n p c hg hn
      subst hs ho
      cases hg with
      | nil => exact absurd hn (by simp)
      | resBorrow hg' =>
          cases hg' with
          | nil =>
              have e := Ty.mutBorrow.inj hn
              have eb : β' = some b := by
                have e1 := congrArg LftVar.toFree? e.1
                simp only [LftVar.monadLift_eq_ofOpt, LftVar.toFree?_ofOpt] at e1
                simpa [LftVar.toFree?] using e1
              subst eb
              refine .inl ⟨Γ, β, .refl, ?_, hge⟩
              rcases β with _ | a
              · exact .inl rfl
              · refine .inr ⟨a, rfl, ?_⟩
                simp [Ty.lifetimes, LftVar.freeLifetimes, LftVar.toFree?]
          | mutBorrow hpm hg'' =>
              refine (ihp hg'' hn).lift (fun a ha => ?_) fun hx =>
                ⟨_, .resBorrow (.mutBorrow hpm hx)⟩
              simp only [Ty.lifetimes, Finset.mem_union]
              exact .inl (.inl (.inr ha))
  | @box Γ Α v₀ v₁ τ τ' hs ho _ ih =>
      intro f n p c hg hn
      subst hs ho
      cases hg with
      | nil => exact absurd hn (by simp)
      | box hg' =>
          exact (ih hg' hn).lift (by simp [Ty.lifetimes]) fun hx => ⟨_, .box hx⟩
  | @tuple Γ Α v₀ v₁ τs τs' hs ho hlen _ ih =>
      intro f n p c hg hn
      subst hs ho
      cases hg with
      | nil => exact absurd hn (by simp)
      | @tuple _ _ i τ' _ hget hg' =>
          obtain ⟨hi', e⟩ := List.getElem?_eq_some_iff.mp hget
          have hi : i < τs.length := hlen ▸ hi'
          rw [← e] at hg'
          exact (ih i hi hg' hn).lift
            (fun a ha => by simp only [Ty.lifetimes]; exact hfold (List.getElem_mem hi) ha)
            fun hx => ⟨_, .tuple (List.getElem?_eq_getElem hi') hx⟩
  | @cons Γ Α v₀ v₁ T m τs τs' υs υs' hs ho _ _ hlen _ _ ih =>
      intro f n p c hg hn
      subst hs ho
      cases hg with
      | nil => exact absurd hn (by simp)
      | @cons _ _ _ _ _ k υ' _ hget hg' =>
          obtain ⟨hk', e⟩ := List.getElem?_eq_some_iff.mp hget
          have hk : k < υs.length := hlen ▸ hk'
          rw [← e] at hg'
          exact (ih k hk hg' hn).lift
            (fun a ha => by simp only [Ty.lifetimes]; exact hfold (List.getElem_mem hk) ha)
            fun hx => ⟨_, .cons (List.getElem?_eq_getElem hk') hx⟩
  | @adtStruct Γ Α v₀ v₁ T T_d αs τs τs' υs τf _ hs ho hd _ _ _ _ _ hτf hlen _ _ _ ih =>
      intro f n p c hg hn
      subst hs ho
      cases hg with
      | nil => exact absurd hn (by simp)
      | @cons _ _ _ _ _ k υ' _ hget hg' =>
          obtain ⟨hk', e⟩ := List.getElem?_eq_some_iff.mp hget
          have hk : k < τf.length := hlen ▸ hk'
          rw [← e] at hg'
          refine (ih k hk hg' hn).lift (fun a ha => ?_) fun hx =>
            ⟨_, .cons (List.getElem?_eq_getElem hk') hx⟩
          subst hτf
          obtain ⟨g, -, hg⟩ := List.mem_map.mp (List.getElem_mem hk)
          rw [← hg, Ty.subst_substParams] at ha
          simp only [Ty.lifetimes, Finset.mem_union, List.mem_toFinset, List.mem_flatMap]
          rcases Ty.mem_substDecl_lifetimes g ha with h | ⟨v, hv, hav⟩
          · left
            obtain ⟨o, ho, he⟩ := List.mem_map.mp h
            obtain rfl : o = some a := by
              cases o with
              | none => simp [LftVar.ofOpt] at he
              | some x => simp [LftVar.ofOpt] at he; rw [he]
            refine ⟨LftVar.ofOpt (some a), List.mem_map_of_mem ho, ?_⟩
            simp [LftVar.ofOpt, LftVar.toFree?]
          · exact .inr (hfold hv hav)
  | adt hs ho | consAdt _ hs ho | adtStructAdt _ hs ho | variantsAdt hs ho =>
      intro f n p c hg hn
      subst hs ho
      cases hg with
      | nil => exact absurd hn (by simp)
      | adt hT hφ hg' =>
          exact .inr (.inr (.inr (.inl ⟨true, _, _, _, _, _, _, _, _, .nil, hT, hφ, hg'⟩)))
  | @variantsStruct Γ Α v₀ v₁ T T_d τs τs' υs' V hs ho _ hd hone _ hlen _ ih =>
      intro f n p c hg hn
      subst hs ho
      cases hg with
      | nil => exact absurd hn (by simp)
      | @cons _ _ _ _ _ k υ' _ hget hg' =>
          by_cases hex : ∃ ws, Variants.lookup V 0 = some ws
          · obtain ⟨ws, hws⟩ := hex
            obtain ⟨hk', e⟩ := List.getElem?_eq_some_iff.mp hget
            have hk : k < ws.length := (hlen ws hws) ▸ hk'
            rw [← e] at hg'
            exact (ih ws hws k hk hk' hg' hn).lift
              (fun a ha => Ty.mem_lifetimes_variants.mpr
                ⟨ws, Variants.lookup_mem hws, ws[k], List.getElem_mem hk, ha⟩)
              fun hx => ⟨_, .cons (List.getElem?_eq_getElem hk') hx⟩
          · /- round m639A: no entry for the constructor, the target's field is unrelated -/
            exact .inr (.inr (.inr (.inr (.inr ⟨true, f, _, _, _, _, k, υ', .nil, hget, hg'⟩))))
  | @variantsCons Γ Α v₀ v₁ T m τs τs' υs' V hs ho _ hnone hlen _ ih =>
      intro f n p c hg hn
      subst hs ho
      cases hg with
      | nil => exact absurd hn (by simp)
      | @cons _ _ _ _ _ k υ' _ hget hg' =>
          by_cases hex : ∃ ws, Variants.lookup V m = some ws
          · obtain ⟨ws, hws⟩ := hex
            obtain ⟨hk', e⟩ := List.getElem?_eq_some_iff.mp hget
            have hk : k < ws.length := (hlen ws hws) ▸ hk'
            rw [← e] at hg'
            exact (ih ws hws k hk hk' hg' hn).lift
              (fun a ha => Ty.mem_lifetimes_variants.mpr
                ⟨ws, Variants.lookup_mem hws, ws[k], List.getElem_mem hk, ha⟩)
              fun hx => ⟨_, .cons (List.getElem?_eq_getElem hk') hx⟩
          · /- round m639A: no entry for the constructor, the target's field is unrelated -/
            exact .inr (.inr (.inr (.inr (.inr ⟨true, f, _, _, _, _, k, υ', .nil, hget, hg'⟩))))
  | @mutBorrowDeadRight Γ Α v₀ v₁ α τ_p τ_c ho hd _ _ _ =>
      intro f n p c hg hn
      subst ho
      cases hg with
      | nil =>
          have e := Ty.mutBorrow.inj hn
          have eb : α = some b := by
            have e1 := congrArg LftVar.toFree? e.1
            simp only [LftVar.monadLift_eq_ofOpt, LftVar.toFree?_ofOpt] at e1
            simpa [LftVar.toFree?] using e1
          subst eb
          exact .inr (.inl ⟨Γ, .refl, hd⟩)
      | mutBorrow hpm hg' =>
          exact .inr (.inr (.inl ⟨Γ, true, _, α, τ_p, τ_c, .refl, .nil, hpm, hg', hd⟩))
  | @mutLoanRightForget Γ Α v₀ v₁ α τ τ' hv₀ hv₁ _ _ ih =>
      intro f n p c hg hn
      subst hv₀ hv₁
      cases hg with
      | nil => exact absurd hn (by simp)
      | mutLoan hg' =>
          exact (ih hg' hn).of_kill.lift (fun _ h => h) fun hx => ⟨_, .mutLoan hx⟩
  | @mutLoanRight Γ Α v₀ v₁ α τ τ' hv₀ hv₁ _ ih =>
      intro f n p c hg hn
      subst hv₀ hv₁
      cases hg with
      | nil => exact absurd hn (by simp)
      | mutLoan hg' => exact (ih hg' hn).lift (fun _ h => h) fun hx => ⟨_, .mutLoan hx⟩
  | @shrLoanRight Γ Α v₀ v₁ α τ τ' hv₀ hv₁ _ ih =>
      intro f n p c hg hn
      subst hv₀ hv₁
      cases hg with
      | nil => exact absurd hn (by simp)
      | shrLoan hg' => exact (ih hg' hn).lift (fun _ h => h) fun hx => ⟨_, .shrLoan hx⟩
  | @resLoanRight Γ Α v₀ v₁ α β τ_p τ_c τ_f ho _ _ _ _ _ _ ih =>
      intro f n p c hg hn
      subst ho
      cases hg with
      | nil => exact absurd hn (by simp)
      | resLoan hg' => exact (ih hg' hn).lift (fun _ h => h) fun hx => ⟨_, .resLoan hx⟩
  | @resBorrowRight Γ Α v₀ v₁ α β τ_p τ_f ho _ _ ih =>
      intro f n p c hg hn
      subst ho
      cases hg with
      | nil => exact absurd hn (by simp)
      | resBorrow hg' => exact (ih hg' hn).lift (fun _ h => h) fun hx => ⟨_, .resBorrow hx⟩
  | covariant | contravariant | invariant => trivial

end BorrowCheck.BC

namespace BorrowCheck.LLBCA

/-- **A not-dead lifetime below a hidden, unprotected `α` in a kill descendant of `Γ^Ω` is hidden
    and unprotected, below `α` in `Γ^Ω`** (live in `Γ`: `α` protected, `Env.prot_of_liveLe`;
    hidden and protected: `Env.prot_of_protLe`). -/
theorem Env.hiddenUnprot_of_killDesc_ckr {Γ : BC.LftCtx} {Ω : Env} (hhw : Env.HiddenWf Γ Ω)
    {α : Lifetime} (hα : α ∈ Ω.hidden) (hαp : α ∉ Env.prot Γ Ω) {Γ' : BC.LftCtx}
    (hk : BC.LftCtx.KillDescCkr (Env.hctx Γ Ω) Γ') {b : Option Lifetime}
    (hd : ¬ BC.LftDead Γ' b) (hle : BC.LftLe Γ' b (some α)) :
    ∃ b₀, b = some b₀ ∧ b₀ ∈ Ω.hidden ∧ b₀ ∉ Env.prot Γ Ω ∧
      BC.LftLe (Env.hctx Γ Ω) (some b₀) (some α) := by
  cases b with
  | none => exact absurd (.emptyDead rfl) hd
  | some b₀ =>
      obtain ⟨hlv, hle'⟩ := hk.live_le hd hle
      rcases (Env.hctx_live_mem_iff Γ Ω b₀).mp hlv with hbl | hbh
      · exact absurd (Env.prot_of_liveLe hhw hbl hα hle') hαp
      · by_cases hbp : b₀ ∈ Env.prot Γ Ω
        · exact absurd (Env.prot_of_protLe hhw hbp hα hle') hαp
        · exact ⟨b₀, rfl, hbh, hbp, hle'⟩

theorem _root_.BorrowCheck.BC.Ty.ReplaceAt.structAt_ckr {σ u w σ' : BC.Ty} {P : BC.PathElems}
    (h : BC.Ty.ReplaceAt σ P u w σ') : BC.Ty.StructAt σ P u := by
  induction h with
  | nil => exact .nil
  | box _ ih => exact .box ih
  | tuple hget _ ih => exact .tuple hget ih
  | cons hget _ ih => exact .cons hget ih
  | mutBorrow _ ih => exact .mutBorrow ih

/-- **A `⊥` replacing the walk's violator below a crossed borrow keeps the crossed borrow's
    typings in every killed context of `Γ^Ω`, or meets `Env.CrossRecGap` with `Env.CrossLbW`**
    (round m15, `BC.KeepCkr.keep` with `BC.KeepCkr.wrap`; replaces the structural inversion of
    `Env.wrapCross_retype_or_gap`). -/
theorem Env.wrapCross_retype_or_rec {D : BC.DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω : Env} (hhw : Env.HiddenWf Γ Ω) {u₀ u : Value} {σ : BC.Ty}
    {P : BC.PathElems} {α : Lifetime} {pM cM : BC.Ty}
    (hwu₀ : u₀.toBC.WellFormed D Δ.toBC)
    (hrep : BC.Ty.ReplaceAt u₀.toBC P (.mutBorrow (some α) pM cM)
      (.bot (.mutBorrow (some α) pM cM)) u.toBC)
    (hα : α ∈ Ω.hidden) (hαp : α ∉ Env.prot Γ Ω) :
    (∀ c : Option Lifetime, HasType D Δ ((Env.hctx Γ Ω).killOpt c) ∅ u₀ σ →
      HasType D Δ ((Env.hctx Γ Ω).killOpt c) ∅ u σ) ∨
      Env.CrossRecGap D Δ.toBC Γ Ω (Env.CrossLbW Γ Ω α) u₀.toBC P σ := by
  by_cases hgap : Env.CrossRecGap D Δ.toBC Γ Ω (Env.CrossLbW Γ Ω α) u₀.toBC P σ
  · exact .inr hgap
  refine .inl fun c ht => ?_
  have htf := BC.Subtype.toTransFree hD hwu₀ ht
  have hwM : (BC.Ty.mutBorrow (some α) pM cM).WellFormed D Δ.toBC :=
    hrep.structAt_ckr.wellFormed hwu₀
  have hL : ∀ Γ' Α' n, BC.LftCtx.KillDescCkr (Env.hctx Γ Ω) Γ' →
      (BC.KeepCkr.wrap hD (Env.hctx Γ Ω) (some α) pM cM hwM).Lb Γ' Α' n →
      Env.CrossLbW Γ Ω α Γ' Α' n := by
    intro Γ' Α' n hk hl
    obtain ⟨b, p', c', rfl, hd, hle⟩ := hl
    obtain ⟨b₀, rfl, hbh, hbp, hle'⟩ := Env.hiddenUnprot_of_killDesc_ckr hhw hα hαp hk hd hle
    exact ⟨_, b₀, p', c', rfl, rfl, hbh, hbp, hle'⟩
  rcases (BC.KeepCkr.wrap hD (Env.hctx Γ Ω) (some α) pM cM hwM).keep (.kill c .refl) hwu₀ htf
      hrep with h | h | h
  · exact h.toSubtype
  · exact absurd (.inl (h.mono hL)) hgap
  · rcases h with h | h
    · exact absurd (.inr (.inl (h.mono hL))) hgap
    · exact absurd (.inr (.inr (h.mono hL))) hgap

/-- `Env.wrapCross_retype_or_rec` for a `⊥` replacing any mutable borrow (round m21; the gap with
    `Env.CrossLbWE`). -/
theorem Env.wrapCross_retype_or_recE {D : BC.DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω : Env} {u₀ u : Value} {σ : BC.Ty}
    {P : BC.PathElems} {a : Option Lifetime} {pM cM : BC.Ty}
    (hwu₀ : u₀.toBC.WellFormed D Δ.toBC)
    (hrep : BC.Ty.ReplaceAt u₀.toBC P (.mutBorrow a pM cM) (.bot (.mutBorrow a pM cM)) u.toBC) :
    (∀ c : Option Lifetime, HasType D Δ ((Env.hctx Γ Ω).killOpt c) ∅ u₀ σ →
      HasType D Δ ((Env.hctx Γ Ω).killOpt c) ∅ u σ) ∨
      Env.CrossRecGap D Δ.toBC Γ Ω (Env.CrossLbWE a) u₀.toBC P σ := by
  by_cases hgap : Env.CrossRecGap D Δ.toBC Γ Ω (Env.CrossLbWE a) u₀.toBC P σ
  · exact .inr hgap
  refine .inl fun c ht => ?_
  have htf := BC.Subtype.toTransFree hD hwu₀ ht
  have hwM : (BC.Ty.mutBorrow a pM cM).WellFormed D Δ.toBC :=
    hrep.structAt_ckr.wellFormed hwu₀
  rcases (BC.KeepCkr.wrap hD (Env.hctx Γ Ω) a pM cM hwM).keep (.kill c .refl) hwu₀ htf
      hrep with h | h | h
  · exact h.toSubtype
  · exact absurd (.inl h) hgap
  · rcases h with h | h
    · exact absurd (.inr (.inl h)) hgap
    · exact absurd (.inr (.inr h)) hgap

/-- **Normalizing the walk's violator below a crossed borrow keeps the crossed borrow's typings
    in every killed context of `Γ^Ω`, or meets `Env.CrossRecGap` with `Env.CrossLbN`** (round m15,
    `BC.KeepCkr.keep` with `BC.KeepCkr.norm`; `hfull`: `M`'s full form). -/
theorem Env.normCross_retype_or_rec {D : BC.DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω : Env} (hhw : Env.HiddenWf Γ Ω) {u₀ u : Value} {σ : BC.Ty}
    {P : BC.PathElems} {α : Lifetime} {pM : BC.Ty} {w : Value}
    (hwu₀ : u₀.toBC.WellFormed D Δ.toBC)
    (hrep : BC.Ty.ReplaceAt u₀.toBC P (.mutBorrow (some α) pM w.toBC)
      (.mutBorrow none pM w.toBC) u.toBC)
    (hfull : HasType D Δ (Env.hctx Γ Ω) ∅ w pM)
    (hα : α ∈ Ω.hidden) (hαp : α ∉ Env.prot Γ Ω) :
    (∀ c : Option Lifetime, HasType D Δ ((Env.hctx Γ Ω).killOpt c) ∅ u₀ σ →
      HasType D Δ ((Env.hctx Γ Ω).killOpt c) ∅ u σ) ∨
      Env.CrossRecGap D Δ.toBC Γ Ω (Env.CrossLbN Γ Ω α) u₀.toBC P σ := by
  by_cases hgap : Env.CrossRecGap D Δ.toBC Γ Ω (Env.CrossLbN Γ Ω α) u₀.toBC P σ
  · exact .inr hgap
  refine .inl fun c ht => ?_
  have htf := BC.Subtype.toTransFree hD hwu₀ ht
  have hwM : (BC.Ty.mutBorrow (some α) pM w.toBC).WellFormed D Δ.toBC :=
    hrep.structAt_ckr.wellFormed hwu₀
  have hL : ∀ Γ' Α' n, BC.LftCtx.KillDescCkr (Env.hctx Γ Ω) Γ' →
      (BC.KeepCkr.norm hD (Env.hctx Γ Ω) α pM w.toBC hwM hfull).Lb Γ' Α' n →
      Env.CrossLbN Γ Ω α Γ' Α' n := by
    intro Γ' Α' n hk hl
    rcases hl with ⟨b, p', c', rfl, hd, hle⟩ | ⟨β, p', c', rfl, γ, hγ, hd⟩
    · obtain ⟨b₀, rfl, hbh, hbp, hle'⟩ := Env.hiddenUnprot_of_killDesc_ckr hhw hα hαp hk hd hle
      exact .inl ⟨_, b₀, p', c', rfl, rfl, hbh, hbp, hle'⟩
    · obtain ⟨g, rfl, hgh, hgp, hle'⟩ := Env.hiddenUnprot_of_killDesc_ckr hhw hα hαp hk hd
        (BC.LftSet.le_of_mem_filterLe hγ)
      exact .inr ⟨β, p', c', g, rfl, hgh, hgp, hle', hγ⟩
  rcases (BC.KeepCkr.norm hD (Env.hctx Γ Ω) α pM w.toBC hwM hfull).keep (.kill c .refl) hwu₀
      htf hrep with h | h | h
  · exact h.toSubtype
  · exact absurd (.inl (h.mono hL)) hgap
  · rcases h with h | h
    · exact absurd (.inr (.inl (h.mono hL))) hgap
    · exact absurd (.inr (.inr (h.mono hL))) hgap

/-- Proof-only (G-out′, round m16): **the target failure left after the promise tie** `A_f ≤ σ`
    (`A_f` hidden-free): a WRAP leaf failure `&b₀ mut` (`b₀` hidden, unprotected, below the
    violator's view) at a covariant position of `σ` that the tie does not bound
    (`BC.SubtypeTF.MbGRest`: `b₀` dead in a kill descendant of `Γ^Ω` reached through
    Subtype-MutableLoan-RightForget, a mutable borrow of `σ` above it dead in such a context, or
    a folded ADT's field step). -/
def Env.CrossTgtRest (D : BC.DeclCtx) (Γ : BC.LftCtx) (Ω : Env) (α : Lifetime)
    (σ : BC.Ty) : Prop :=
  ∃ (f : Bool) (Γ' : BC.LftCtx) (Α' : BC.LftSet) (n : BC.Ty) (b₀ : Lifetime) (p c : BC.Ty),
    BC.LftCtx.KillDescCkr (Env.hctx Γ Ω) Γ' ∧ BC.Ty.GAtQCkr D (Env.LivePm Γ Ω) f σ n ∧
    Env.CrossLbW Γ Ω α Γ' Α' n ∧ n = .mutBorrow (some (BC.LftVar.free b₀)) p c ∧
    BC.SubtypeTF.MbGRest D (Env.LivePm Γ Ω) (Env.hctx Γ Ω) σ n b₀

/-- **The promise tie against a target failure** (round m16, `BC.SubtypeTF.mbTarget_gsrc`): a
    WRAP leaf failure at a covariant position of `σ` with `A_f ≤ σ` (`A_f` hidden-free) is
    bounded by a lifetime of `A_f` or the empty region — impossible for a hidden, live `b₀`
    (`Env.hidden_le_hidden_ck`, `BC.LftLe.not_le_none`) — unless it is `Env.CrossTgtRest`; the
    other leaf failures (`Q`) are kept. -/
theorem Env.tgtFail_tie_rest {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hhw : Env.HiddenWf Γ Ω) (hup : Env.UpWf Γ Ω) {α : Lifetime} {A_f σ : BC.Ty}
    (hA : BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) ∅ A_f σ)
    (hAf : ∀ a ∈ A_f.lifetimes, Env.HiddenUpFree Γ Ω a)
    {Lb Q : BC.LftCtx → BC.LftSet → BC.Ty → Prop}
    (hsplit : ∀ Γ' Α' n, Lb Γ' Α' n → Env.CrossLbW Γ Ω α Γ' Α' n ∨ Q Γ' Α' n)
    (h : BC.TgtFailQOf D (Env.LivePm Γ Ω) (Env.hctx Γ Ω) Lb σ) :
    Env.CrossTgtRest D Γ Ω α σ ∨ BC.TgtFailQOf D (Env.LivePm Γ Ω) (Env.hctx Γ Ω) Q σ := by
  obtain ⟨f, Γ', Α', n, hk, hg, hl⟩ := h
  rcases hsplit Γ' Α' n hl with hw | hq
  · have hw' := hw
    obtain ⟨b, b₀, p, c, rfl, rfl, hbh, -, -⟩ := hw
    rcases BC.SubtypeTF.mbTarget_gsrc hA hg rfl with ⟨Γ'', α', hk', hα', hle'⟩ | hrest
    · by_cases hd : BC.LftDead Γ'' (some b₀)
      · exact .inl ⟨f, Γ', Α', _, b₀, p, c, hk, hg, hw', rfl, .inl ⟨Γ'', hk', hd⟩⟩
      · exfalso
        obtain ⟨-, hle₀⟩ := hk'.live_le hd hle'
        have hl₀ : b₀ ∈ (Env.hctx Γ Ω).live := (Env.hctx_live_mem_iff Γ Ω b₀).mpr (.inr hbh)
        rcases hα' with rfl | ⟨a, rfl, ha⟩
        · exact BC.LftLe.not_le_none hl₀ hle₀
        · exact Env.not_hidden_le_of_hiddenUpFree hhw hup hbh (hAf a ha) hle₀
    · exact .inl ⟨f, Γ', Α', _, b₀, p, c, hk, hg, hw', rfl, hrest⟩
  · exact .inr ⟨f, Γ', Α', n, hk, hg, hq⟩

/-- Composition of structural reads. -/
theorem _root_.BorrowCheck.BC.Ty.StructAt.append_ckr {N u : BC.Ty} {P₂ : BC.PathElems} :
    ∀ {σ : BC.Ty} {P₁ : BC.PathElems}, BC.Ty.StructAt σ P₁ N → BC.Ty.StructAt N P₂ u →
      BC.Ty.StructAt σ (P₁ ++ P₂) u := by
  intro σ P₁ h₁ h₂
  induction h₁ with
  | nil => exact h₂
  | box _ ih => exact .box (ih h₂)
  | tuple hget _ ih => exact .tuple hget (ih h₂)
  | cons hget _ ih => exact .cons hget (ih h₂)
  | mutBorrow _ ih => exact .mutBorrow (ih h₂)

/-- Proof-only (G-out′, round m16): **the source failure left after the promise tie of every
    crossed borrow**: inside the promise `p₁` of a mutable borrow of `σ₀` crossed by `P`, a WRAP
    leaf failure the crossed borrow's own tie does not bound (`Env.CrossTgtRest`), or another leaf
    failure `Q`. -/
def Env.CrossSrcRest (D : BC.DeclCtx) (Γ : BC.LftCtx) (Ω : Env) (α : Lifetime)
    (Q : BC.LftCtx → BC.LftSet → BC.Ty → Prop) (σ₀ : BC.Ty) (P : BC.PathElems) : Prop :=
  ∃ (Q₁ Q₂ : BC.PathElems) (a₁ : Option BC.LftVar) (p₁ c₁ : BC.Ty), P = Q₁ ++ .deref :: Q₂ ∧
    BC.Ty.StructAt σ₀ Q₁ (.mutBorrow a₁ p₁ c₁) ∧
    (Env.CrossTgtRest D Γ Ω α p₁ ∨ BC.TgtFailQOf D (Env.LivePm Γ Ω) (Env.hctx Γ Ω) Q p₁)

/-- **The promise tie of each crossed borrow against a source failure** (round m16): given the
    tie `A ≤ p₁` (`A` hidden-free) at every mutable borrow of `σ₀` crossed by `P`
    (`htie`, from the activated reserved loan's congruence re-check), `Env.tgtFail_tie_rest` in
    its promise. -/
theorem Env.srcFail_tie_rest {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hhw : Env.HiddenWf Γ Ω) (hup : Env.UpWf Γ Ω) {α : Lifetime} {σ₀ : BC.Ty} {P : BC.PathElems}
    {Lb Q : BC.LftCtx → BC.LftSet → BC.Ty → Prop}
    (hsplit : ∀ Γ' Α' n, Lb Γ' Α' n → Env.CrossLbW Γ Ω α Γ' Α' n ∨ Q Γ' Α' n)
    (htie : ∀ (Q₁ Q₂ : BC.PathElems) (a₁ : Option BC.LftVar) (p₁ c₁ : BC.Ty),
      P = Q₁ ++ .deref :: Q₂ → BC.Ty.StructAt σ₀ Q₁ (.mutBorrow a₁ p₁ c₁) →
      ∃ A : BC.Ty, BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) ∅ A p₁ ∧
        ∀ a ∈ A.lifetimes, Env.HiddenUpFree Γ Ω a)
    (h : BC.SrcFailQOf D (Env.LivePm Γ Ω) (Env.hctx Γ Ω) Lb σ₀ P) :
    Env.CrossSrcRest D Γ Ω α Q σ₀ P := by
  obtain ⟨Q₁, Q₂, a₁, p₁, c₁, hP, hst, hf⟩ := h
  obtain ⟨A, hA, hAf⟩ := htie Q₁ Q₂ a₁ p₁ c₁ hP hst
  exact ⟨Q₁, Q₂, a₁, p₁, c₁, hP, hst, Env.tgtFail_tie_rest hhw hup hA hAf hsplit hf⟩

/-! ### The crossing clause of the activated rewrites (round m133A, design KEEP) -/

/-- **A borrow crossed by a write below a visible activated reserved loan's fake loan**
    (round m133A): `M`'s structural path `R` of the given-back value `v` passes the mutable borrow
    `E` at `R₁` (`loan :: R = (loan :: R₁) ++ deref :: P₂`, read in the fake loan before and after
    the write `x` at `R`); `E`'s old content `u₀` is well-formed and its new content `u` is `u₀`
    with `M` replaced by `x` at the structural path `P₂` (`Write.toBC_replaceAt_struct`). -/
theorem Env.actCrossReplace_m133A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) {i : Nat} {x : String} {root : Value}
    {Q : PathElems} {a : Option Lifetime} {τ_p₁ τ_c₁ : BC.Ty} {β : Option Lifetime}
    {τ_f : BC.Ty} {γ : Option Lifetime} {v v' n X : Value} {R : PathElems}
    (hget : Ω.bindings[i]? = some (.named x, root))
    (hrK : Read root Q (.activatedResLoan a τ_p₁ τ_c₁ β τ_f (.fakeMutLoan γ v)))
    (hR : v.StructAlong R) (hrM : Read v R n) (hwv : Write v R X v')
    {P₁ P₂ : PathElems} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty}
    {u₀ u : Value} (hP : PathElem.loan :: R = P₁ ++ .deref :: P₂)
    (hr : Read (.fakeMutLoan γ v) P₁ (.mutBorrow ℓ α₀ α τ_p_0 τ_p u₀))
    (hr' : Read (.fakeMutLoan γ v') P₁ (.mutBorrow ℓ α₀ α τ_p_0 τ_p u)) :
    u₀.toBC.WellFormed D Δ.toBC ∧
      BC.Ty.ReplaceAt u₀.toBC (PathElems.toBCS P₂) n.toBC X.toBC u.toBC := by
  have hD : D.WellFormed := hwf.declsWf
  cases P₁ with
  | nil => cases Read.det hr (.base rfl rfl)
  | cons e R₁ =>
  simp only [List.cons_append, List.cons.injEq] at hP
  obtain ⟨rfl, rfl⟩ := hP
  obtain ⟨c₁, hc₁, hr₁⟩ := Read.cons_iff.mp hr
  simp only [Value.childAt, Option.some.injEq] at hc₁
  subst hc₁
  obtain ⟨c₂, hc₂, hr₂⟩ := Read.cons_iff.mp hr'
  simp only [Value.childAt, Option.some.injEq] at hc₂
  subst hc₂
  -- the write below `E`
  obtain ⟨y, y', hy, hwy, hwroot⟩ := Write.split hwv
  obtain rfl := Read.det hy hr₁
  obtain rfl := Read.det (Write.readback hwroot) hr₂
  obtain ⟨u₁, hu₁, hwu, -⟩ := Write.cons_inv_mutBorrow hwy
  simp only [Value.mutBorrow.injEq] at hu₁
  obtain ⟨-, -, -, -, -, rfl⟩ := hu₁
  obtain ⟨y₁, hy₁, hyM⟩ := hrM.split
  obtain rfl := Read.det hy₁ hr₁
  obtain ⟨c₃, hc₃, hcM⟩ := Read.cons_iff.mp hyM
  simp only [Value.childAt, Option.some.injEq] at hc₃
  subst hc₃
  have hstr : u₀.StructAlong P₂ := by
    have h := (Value.StructAlong.split_fw hR hr₁).2
    simpa only [Value.StructAlong] using h
  -- the well-formedness of `E`'s content
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hold : EnvRead Ω ⟨i, Q ++ .loan :: .loan :: R₁⟩ (.mutBorrow ℓ α₀ α τ_p_0 τ_p u₀) :=
    .base hl (hrK.append (Read.cons_iff.mpr ⟨_, rfl, Read.cons_iff.mpr ⟨v, rfl, hr₁⟩⟩))
  obtain ⟨Α₀, hwE⟩ := hwf.wellFormed_of_envRead_hctx hold
  have hwEb := (hwE.weak hD).toBCWF
  simp only [Value.toBC] at hwEb
  obtain ⟨-, -, hwu₀, -⟩ := BC.Ty.WellFormed.mutBorrow_iff.mp hwEb
  exact ⟨hwu₀, Write.toBC_replaceAt_struct P₂ hstr hcM hwu⟩

/- Round m213A (round G0 of `reports/bc3-wC-m209.md`): the two crossing-clause producers
   `Env.actCrossKeepG_wrap_m133A` / `Env.actCrossKeepG_norm_m133A` (kept ∨ gap, from
   `Env.wrapCross_retype_or_recE` / `Env.normCross_retype_or_rec`) are deleted with the gap clause:
   their producers in an outer frame supply the kept form
   (`Env.WalkViolator.actCrossKept_outer_m209C`). -/

end BorrowCheck.LLBCA
