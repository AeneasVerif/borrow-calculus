module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ExitCrossKeepRec

/-!
# The derivation-induction keep for any structural-head node (round m22)

`reports/bc3-w4-m22.md`. `BC.KeepCkr` (round m15) keeps a typing across the replacement of a
**mutable-borrow** node `Mn` by `X`, the leaf being the mutable-borrow congruence. `BC.KeepGen`
replaces any node with a structural head (a box, a tuple, a constructor, a mutable-borrow type)
and takes the leaf abstractly: the replaced node's typing against any target node in a kill
descendant is kept or fails by `Lb` (`KeepGen.hleafS`), its forgettability is kept or fails by
`LbF` (`KeepGen.hleafF`). The induction (`KeepGen.KS` / `KeepGen.KF`) is the m15 one; the leaf
outcomes are `KeepGen.TgtFail`, `KeepGen.SrcFail` and the forgettability failure
`KeepGen.FFail`. The instance used by WRAP-V (`Env.vmlCross_keep`): `X = ⌊ρ mut Mn⌋`.
-/

@[expose] public section

namespace BorrowCheck.BC

/-- Proof-only (round m22): **the data of a derivation-induction keep for a structural-head node**:
    the replaced node `Mn`, its replacement `X`, the kill-descendant base `Γ₀`, the leaf failures
    `Lb` (typing) and `LbF` (forgettability), with the leaf facts. -/
structure KeepGen (D : DeclCtx) (Δ : TyVarCtx) where
  Γ₀ : LftCtx
  Mn : Ty
  X : Ty
  Lb : LftCtx → LftSet → Ty → Prop
  LbF : LftCtx → LftSet → Bool → Prop
  hD : D.WellFormed
  hMn : Mn.StructHead
  hcX : Compat D Mn X
  hleafF : ∀ Γ, LftCtx.KillDescCkr Γ₀ Γ → ∀ (Α : LftSet) (ins : Bool),
    Forgettable D Δ Γ Α ins Mn → Forgettable D Δ Γ Α ins X ∨ LbF Γ Α ins
  hleafS : ∀ Γ, LftCtx.KillDescCkr Γ₀ Γ → ∀ (Α : LftSet) (t : Ty),
    SubtypeTF D Δ Γ Α Mn t → SubtypeTF D Δ Γ Α X t ∨ Lb Γ Α t

namespace KeepGen

variable {D : DeclCtx} {Δ : TyVarCtx} (K : KeepGen D Δ)

/-- The leaf's failure at a covariant position of the target, in a kill descendant. -/
abbrev TgtFail (t : Ty) : Prop := TgtFailOf D K.Γ₀ K.Lb t

/-- The leaf's forgettability failure, in a kill descendant. -/
abbrev FFail : Prop := ∃ (Γ : LftCtx) (Α : LftSet) (ins : Bool), LftCtx.KillDescCkr K.Γ₀ Γ ∧
  K.LbF Γ Α ins

/-- The leaf's failure inside the promise of a mutable borrow of the source crossed on `P`, or
    the leaf's forgettability failure. -/
abbrev SrcFail (s : Ty) (P : PathElems) : Prop := SrcFailOf D K.Γ₀ K.Lb s P ∨ K.FFail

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
    (hg : ∀ {f : Bool} {n : Ty}, Ty.GAtCkr D f τ n → ∃ f', Ty.GAtCkr D f' t n) :
    K.TgtFail t := by
  obtain ⟨f, Γ, Α, n, hk, hga, hl⟩ := h
  obtain ⟨f', hg'⟩ := hg hga
  exact ⟨f', Γ, Α, n, hk, hg', hl⟩

theorem SrcFail.lift {τ s : Ty} {e : PathElem} {P : PathElems} (h : K.SrcFail τ P)
    (hs : ∀ {Q : PathElems} {u : Ty}, Ty.StructAt τ Q u → Ty.StructAt s (e :: Q) u) :
    K.SrcFail s (e :: P) := by
  rcases h with ⟨Q₁, Q₂, a₁, p₁, c₁, hP, hst, hf⟩ | hF
  · exact .inl ⟨e :: Q₁, Q₂, a₁, p₁, c₁, by rw [hP]; rfl, hs hst, hf⟩
  · exact .inr hF

/-- The promise of the crossed source node itself. -/
theorem SrcFail.here {a₁ : Option LftVar} {p₁ c₁ : Ty} {P : PathElems} (h : K.TgtFail p₁) :
    K.SrcFail (.mutBorrow a₁ p₁ c₁) (.deref :: P) :=
  .inl ⟨[], P, a₁, p₁, c₁, rfl, .nil, h⟩

theorem mn_ne {s : Ty} (hs : ¬ s.StructHead) : s ≠ K.Mn := by
  intro h
  rw [h] at hs
  exact hs K.hMn

/-- **The forgettability keep at length `n`**, from the keeps at shorter paths: the head inversion
    `Forgettable.forgetHead` at each structural node; at a crossed mutable borrow
    `&a mut (p | c)`, `kill(a) ⊢ c ≤ p` is kept by `KS` (its target failures are failures in the
    crossed promise `p`) and `c`'s forgettability by `KF`. -/
theorem kf_step {n : Nat} (hS : ∀ m < n, K.KS m) (hF : ∀ m < n, K.KF m) : K.KF n := by
  intro Γ Α ins s P u s' hk hn hw hf hrep hu
  cases hrep with
  | nil =>
      subst hu
      rcases K.hleafF Γ hk Α ins hf with h | h
      · exact .inl h
      · exact .inr (.inr ⟨Γ, Α, ins, hk, h⟩)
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
theorem ks_refl {n : Nat} (hS : ∀ m < n, K.KS m) :
    ∀ (Γ : LftCtx) (Α : LftSet) (s : Ty) (P : PathElems) (u s' : Ty),
      LftCtx.KillDescCkr K.Γ₀ Γ → P.length ≤ n → s.WellFormed D Δ →
      Ty.ReplaceAt s P u K.X s' → u = K.Mn →
      SubtypeTF D Δ Γ Α s' s ∨ K.TgtFail s ∨ K.SrcFail s P := by
  intro Γ Α s P u s' hk hn hw hrep hu
  cases hrep with
  | nil =>
      subst hu
      rcases K.hleafS Γ hk Α K.Mn (.refl rfl) with h | h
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
      · exact .inr (.inl (h.lift fun hg => ⟨_, .mutBorrow trivial hg⟩))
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
  exact hst.structHead K.hMn

/-- **The subtyping keep at length `n`** (induction on the trans-free derivation): the
    congruences descend, the right rules and Subtype-Cons-Adt keep the source, Subtype-Bot and the
    Dead-Right rules use `KF` at the same length, Subtype-Refl is `KeepGen.ks_refl`, and the
    replaced node's own congruence is the leaf `KeepGen.hleafS`. -/
theorem ks_step {n : Nat} (hS : ∀ m < n, K.KS m) (hFn : K.KF n) : K.KS n := by
  intro Γ Α s t h
  induction h using SubtypeTF.rec (motive_2 := fun _ _ _ _ _ => True) with
  | refl he =>
      intro P u s' hk hn hw hrep hu
      subst he
      exact ks_refl hS _ _ _ P u s' hk hn hw hrep hu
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
          rcases K.hleafS Γ hk Α _ (hu ▸ SubtypeTF.mutBorrow rfl rfl hl hp hc hwf) with h | h
          · exact .inl h
          · exact .inr (.inl ⟨true, Γ, Α, _, hk, .nil, h⟩)
      | @mutBorrow _ _ _ τ''_c _ _ P' hr =>
          have hwc := (Ty.WellFormed.mutBorrow_iff.mp hw).2.2.1
          rcases ihc P' u τ''_c hk (by simp only [List.length_cons] at hn; omega) hwc hr hu with
              h | h | h
          · exact .inl (.mutBorrow rfl rfl hl hp h hwf)
          · exact .inr (.inl (h.lift fun hg => ⟨_, .mutBorrow trivial hg⟩))
          · exact .inr (.inr (h.lift fun hs => .mutBorrow hs))
  | @box Γ Α v₀ v₁ τ τ' hs ho hsub ih =>
      intro P u s' hk hn hw hrep hu
      subst hs ho
      cases hrep with
      | nil =>
          rcases K.hleafS Γ hk Α _ (hu ▸ SubtypeTF.box rfl rfl hsub) with h | h
          · exact .inl h
          · exact .inr (.inl ⟨true, Γ, Α, _, hk, .nil, h⟩)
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
      | nil =>
          rcases K.hleafS Γ hk Α _ (hu ▸ SubtypeTF.tuple rfl rfl hlen hall) with h | h
          · exact .inl h
          · exact .inr (.inl ⟨true, Γ, Α, _, hk, .nil, h⟩)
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
      | nil =>
          rcases K.hleafS Γ hk Α _ (hu ▸ SubtypeTF.cons rfl rfl hlenτ hcomp hlenυ hall hwf) with h | h
          · exact .inl h
          · exact .inr (.inl ⟨true, Γ, Α, _, hk, .nil, h⟩)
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
      | nil =>
          rcases K.hleafS Γ hk Α _ (hu ▸ SubtypeTF.consVariants rfl rfl hcore hlk hlenυ hall)
            with h | h
          · exact .inl h
          · exact .inr (.inl ⟨true, Γ, Α, _, hk, .nil, h⟩)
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
      | nil =>
          rcases K.hleafS Γ hk Α _ (hu ▸ SubtypeTF.consAdt hlen' rfl rfl hdecl hαlen hlenτ hcomp hwf hm hex hτf hlenυ hall) with h | h
          · exact .inl h
          · exact .inr (.inl ⟨true, Γ, Α, _, hk, .nil, h⟩)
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

end KeepGen

/-- Proof-only (round m22): **the leaf failure of the VML instance**: `ρ` alive, and the target
    node not a mutable-loan type passed by Subtype-MutableLoan-RightForget at a region whose kill
    kills `ρ`. -/
def KeepGen.vmlLb (D : DeclCtx) (Δ : TyVarCtx) (ρ : Lifetime) (Mn : Ty) :
    LftCtx → LftSet → Ty → Prop :=
  fun Γ Α t => ¬ LftDead Γ (some ρ) ∧
    ¬ ∃ (β : Option Lifetime) (τ'' : Ty), t = .mutLoan (LftVar.ofOpt β) τ'' ∧
      LftDead (Γ.killOpt β) (some ρ) ∧ SubtypeTF D Δ (Γ.killOpt β) Α Mn τ'' ∧
      Forgettable D Δ Γ Α true Mn

/-- Proof-only (round m22): **the forgettability failure of the VML instance**: outside a
    mutable borrow or box (`inside = false`) with `ρ` alive. -/
def KeepGen.vmlLbF (ρ : Lifetime) : LftCtx → LftSet → Bool → Prop :=
  fun Γ _ ins => ins = false ∧ ¬ LftDead Γ (some ρ)

/-- **The VML instance** (round m22, WRAP-V across a crossed borrow): `Mn` replaced by
    `⌊ρ mut Mn⌋`. The leaf is kept when `ρ` is dead (Subtype-MutableLoan-Dead-Left), or when the
    target node is a mutable-loan type `⌊β mut τ''⌋` passed by Subtype-MutableLoan-RightForget at a
    `β` whose kill kills `ρ` (the congruent chain: RightForget at `β` ∘ Dead-Left at `ρ`); the
    forgettability is kept at `inside = true` or when `ρ` is dead. -/
def KeepGen.vml {D : DeclCtx} {Δ : TyVarCtx} (hD : D.WellFormed) (Γ₀ : LftCtx) (ρ : Lifetime)
    (Mn : Ty) (hMn : Mn.StructHead) : KeepGen D Δ where
  Γ₀ := Γ₀
  Mn := Mn
  X := .mutLoan (LftVar.ofOpt (some ρ)) Mn
  Lb := KeepGen.vmlLb D Δ ρ Mn
  LbF := KeepGen.vmlLbF ρ
  hD := hD
  hMn := hMn
  hcX := .symm (.mutLoan (α := some ρ) (by simp only [LftVar.monadLift_eq_ofOpt]) .refl)
  hleafF := by
    intro Γ _ Α ins hf
    by_cases hi : ins = true
    · exact .inl (.mutLoan (β := some ρ) (by simp only [LftVar.monadLift_eq_ofOpt]) hf (.inl hi))
    by_cases hd : LftDead Γ (some ρ)
    · exact .inl (.mutLoan (β := some ρ) (by simp only [LftVar.monadLift_eq_ofOpt]) hf (.inr hd))
    · exact .inr ⟨by simpa using hi, hd⟩
  hleafS := by
    intro Γ _ Α t h
    by_cases hd : LftDead Γ (some ρ)
    · exact .inl (.mutLoanDeadLeft (α := some ρ) (by simp only [LftVar.monadLift_eq_ofOpt]) rfl hd h)
    by_cases hrf : ∃ (β : Option Lifetime) (τ'' : Ty), t = .mutLoan (LftVar.ofOpt β) τ'' ∧
        LftDead (Γ.killOpt β) (some ρ) ∧ SubtypeTF D Δ (Γ.killOpt β) Α Mn τ'' ∧
        Forgettable D Δ Γ Α true Mn
    · obtain ⟨β, τ'', rfl, hdk, hk, hf⟩ := hrf
      exact .inl (.mutLoanRightForget (α := β) rfl (by simp only [LftVar.monadLift_eq_ofOpt])
        (.mutLoanDeadLeft (α := some ρ) (by simp only [LftVar.monadLift_eq_ofOpt]) rfl hdk hk)
        (.mutLoan (β := some ρ) (by simp only [LftVar.monadLift_eq_ofOpt]) hf (.inl rfl)))
    · exact .inr ⟨hd, hrf⟩

end BorrowCheck.BC

namespace BorrowCheck.LLBCA

/-- Proof-only (round m22): **the gap of the VML keep** below a crossed borrow's content `σ₀`
    (the node at `P`) against its promise `σ`, in a kill descendant of `G`: the leaf failure at a
    covariant position of `σ`, inside the promise of a mutable borrow crossed between, or the
    forgettability failure. -/
def Env.VmlCrossGap (D : BC.DeclCtx) (Δ : BC.TyVarCtx) (G : BC.LftCtx) (ρ : Lifetime)
    (Mn σ₀ : BC.Ty) (P : BC.PathElems) (σ : BC.Ty) : Prop :=
  BC.TgtFailOf D G (BC.KeepGen.vmlLb D Δ ρ Mn) σ ∨
    BC.SrcFailOf D G (BC.KeepGen.vmlLb D Δ ρ Mn) σ₀ P ∨
    ∃ (Γ : BC.LftCtx) (Α : BC.LftSet) (ins : Bool), BC.LftCtx.KillDescCkr G Γ ∧
      BC.KeepGen.vmlLbF ρ Γ Α ins

/-- **The typing of a crossed borrow's content across a self-typed VML insertion below it**
    (round m22, `BC.KeepGen.keep` with `BC.KeepGen.vml`): kept, or the keep's gap
    `Env.VmlCrossGap`. -/
theorem Env.vmlCross_keep {D : BC.DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx} {G : BC.LftCtx}
    {u₀ N w' : Value} {S₀ : PathElems} {ρ : Lifetime} {σ : BC.Ty}
    (hs : u₀.StructAlong S₀) (hrN : Read u₀ S₀ N) (hN : N.toBC.StructHead)
    (hw : Write u₀ S₀ (.virtualMutLoan ρ ρ N N.toBC []) w')
    (hwu₀ : u₀.toBC.WellFormed D Δ.toBC) (ht : HasType D Δ G ∅ u₀ σ) :
    HasType D Δ G ∅ w' σ ∨
      Env.VmlCrossGap D Δ.toBC G ρ N.toBC u₀.toBC (PathElems.toBCS S₀) σ := by
  have htf := BC.Subtype.toTransFree hD hwu₀ ht
  have hrep := Write.toBC_replaceAt_struct S₀ hs hrN hw
  have hv : (Value.virtualMutLoan ρ ρ N N.toBC []).toBC =
      .mutLoan (BC.LftVar.ofOpt (some ρ)) N.toBC := by
    simp [Value.toBC, latestFuture]
  rw [hv] at hrep
  rcases (BC.KeepGen.vml (Δ := Δ.toBC) hD G ρ N.toBC hN).keep .refl hwu₀ htf hrep with
    h | h | h | h
  · exact .inl h.toSubtype
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr h))

end BorrowCheck.LLBCA

end
