module

public import BorrowCheck.BC.Proofs.StructPathInv
public import BorrowCheck.BC.Proofs.ReplaceBotPre
public import BorrowCheck.BC.Proofs.ForgetDescend

@[expose] public section

namespace BorrowCheck.BC

/-! # Replacing a node below a Dead-Right crossing (proof lemma)

`reports/bc3-inv-deadright.md` §1.1 (U3) and §3 Phase A WP2. A trans-free subtyping `σ ≤ τ` may
relate a mutable borrow crossed by a structural path `Q` of `σ` only by
Subtype-MutableBorrow-Dead-Right (`SubtypeTF.DeadRightAlong`): the target's borrow is dead and the
source's is forgettable and compatible with it, the contents are not compared. Replacing the
node at `Q` keeps `σ ≤ τ` as soon as every such *crossing* stays forgettable and compatible after
the replacement (`SubtypeTF.replace_deadRight_drr`): the congruences above the first crossing are
rebuilt by `SubtypeTF.structPath_inv`, the crossing by Dead-Right again. The forgettability of
the crossings themselves is a hypothesis here (`SubtypeTF.DeadRightCrossingsR`), not derived from
the derivation. Instances:

* (a) the node replaced by a subtype of it (`SubtypeTF.replace_keep_deadRight`);
* (b) the node replaced by `⊥` (`SubtypeTF.replaceBot_deadRight_drr`), given the crossing fact
  `Ty.BotPromisesAlong` at each crossing (as `SubtypeTF.replaceBot_pre`);
* (c) a NORM of a mutable borrow at a dead view (`SubtypeTF.replace_normDead_drr`).

Also: the index-tracking descent of forgettability along a structural path
(`Forgettable.descend_alpha`) and the Subtype-Bot judgement of a mutable-borrow node below a
forgettable crossing (`SubtypeTF.at_bot_mutBorrow_drr`). Proof-only; no rule is changed. -/

/-- Proof-only: the property `C` holds at every Dead-Right crossing of the structural path `Q`
    (`SubtypeTF.DeadRightAlong`'s data), given the crossing's index, the source borrow
    `&α mut (τ_p | τ_c)`, the rest `Q₂` of the path below it, and the target borrow
    `&β mut (τ'_p | τ'_c)`. -/
def SubtypeTF.DeadRightCrossingsR (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (Α : LftSet)
    (σ τ : Ty) (Q : PathElems)
    (C : LftSet → Option Lifetime → Ty → Ty → PathElems → Option Lifetime → Ty → Ty → Prop) :
    Prop :=
  ∀ (Q₁ Q₂ : PathElems) (α β : Option Lifetime) (τ_p τ_c τ'_p τ'_c : Ty),
    Q = Q₁ ++ .deref :: Q₂ → Ty.StructAt σ Q₁ (.mutBorrow α τ_p τ_c) →
    Ty.StructAt τ Q₁ (.mutBorrow β τ'_p τ'_c) →
    SubtypeTF.OnlyDeadRight D Δ Γ (Ty.alphaS Γ Α σ Q₁) α β τ_p τ_c τ'_p τ'_c →
    C (Ty.alphaS Γ Α σ Q₁) α τ_p τ_c Q₂ β τ'_p τ'_c

/-- A replacement along `Q₁ ++ R` is a replacement along `R` below the node at `Q₁`, put back
    along `Q₁`. -/
theorem Ty.ReplaceAt.split_drr {old w : Ty} :
    ∀ {σ Q₁ m}, Ty.StructAt σ Q₁ m → ∀ {R σ'}, Ty.ReplaceAt σ (Q₁ ++ R) old w σ' →
      ∃ m', Ty.ReplaceAt m R old w m' ∧ Ty.ReplaceAt σ Q₁ m m' σ' := by
  intro σ Q₁ m h
  induction h with
  | nil => exact fun hr => ⟨_, hr, .nil⟩
  | box _ ih =>
      intro R σ' hr
      cases hr with
      | box hr' =>
          obtain ⟨m', h₁, h₂⟩ := ih hr'
          exact ⟨m', h₁, .box h₂⟩
  | tuple hget _ ih =>
      intro R σ' hr
      cases hr with
      | tuple hget' hr' =>
          rw [hget] at hget'
          cases hget'
          obtain ⟨m', h₁, h₂⟩ := ih hr'
          exact ⟨m', h₁, .tuple hget h₂⟩
  | cons hget _ ih =>
      intro R σ' hr
      cases hr with
      | cons hget' hr' =>
          rw [hget] at hget'
          cases hget'
          obtain ⟨m', h₁, h₂⟩ := ih hr'
          exact ⟨m', h₁, .cons hget h₂⟩
  | mutBorrow _ ih =>
      intro R σ' hr
      cases hr with
      | mutBorrow hr' =>
          obtain ⟨m', h₁, h₂⟩ := ih hr'
          exact ⟨m', h₁, .mutBorrow h₂⟩

/-- The index tracked along `Q₁ ++ R` is the one tracked along `R` from the node at `Q₁`. -/
theorem Ty.alphaS_append_drr {Γ : LftCtx} :
    ∀ {σ Q₁ m}, Ty.StructAt σ Q₁ m → ∀ (Α : LftSet) (R : PathElems),
      Ty.alphaS Γ Α σ (Q₁ ++ R) = Ty.alphaS Γ (Ty.alphaS Γ Α σ Q₁) m R := by
  intro σ Q₁ m h
  induction h with
  | nil => exact fun _ _ => by simp only [List.nil_append, Ty.alphaS]
  | box _ ih => exact fun Α R => by simp only [List.cons_append, Ty.alphaS, ih]
  | tuple hget _ ih => exact fun Α R => by simp only [List.cons_append, Ty.alphaS, hget, ih]
  | cons hget _ ih => exact fun Α R => by simp only [List.cons_append, Ty.alphaS, hget, ih]
  | mutBorrow _ ih => exact fun Α R => by simp only [List.cons_append, Ty.alphaS, ih]

/-- Proof-only: the crossing condition of `SubtypeTF.replace_deadRight_drr`: after replacing the
    node `old` by `w` at the rest `Q₂` of the path, the crossing source borrow is still
    forgettable (`Forgettable … false`, Subtype-MutableBorrow-Dead-Right's premise) and compatible
    with the target borrow. -/
def SubtypeTF.ReplaceCrossOK (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (old w : Ty)
    (Α' : LftSet) (α : Option Lifetime) (τ_p τ_c : Ty) (Q₂ : PathElems) (β : Option Lifetime)
    (τ'_p τ'_c : Ty) : Prop :=
  ∀ c₂, Ty.ReplaceAt τ_c Q₂ old w c₂ →
    Forgettable D Δ Γ Α' false (.mutBorrow α τ_p c₂) ∧
      Compat D (.mutBorrow α τ_p c₂) (.mutBorrow β τ'_p τ'_c)

/-- **U3: a replacement below Dead-Right crossings** (`reports/bc3-inv-deadright.md` §1.1).
    Replacing the node `old` at the structural path `Q` of `σ` by `w` keeps `σ ≤ τ` when a crossed
    mutable borrow is related only by Dead-Right (`hdr`) and every such crossing stays forgettable
    and compatible after the replacement (`hF`): strong induction on the first crossing, the
    congruences above it rebuilt by `SubtypeTF.structPath_inv`, the crossing by Dead-Right. -/
theorem SubtypeTF.replace_deadRight_drr {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : LftSet} {σ τ σ' old w : Ty} {Q : PathElems} (hwf : σ.WellFormed D Δ)
    (hwfτ : τ.WellFormed D Δ) (h : SubtypeTF D Δ Γ Α σ τ)
    (hrep : Ty.ReplaceAt σ Q old w σ') (hdr : SubtypeTF.DeadRightAlong D Δ Γ Α σ τ Q)
    (hF : SubtypeTF.DeadRightCrossingsR D Δ Γ Α σ τ Q (SubtypeTF.ReplaceCrossOK D Δ Γ old w)) :
    SubtypeTF D Δ Γ Α σ' τ := by
  obtain ⟨Q₁, Q₂, α, β, τ_p, τ_c, τ'_p, τ'_c, hQ, hσ₁, hτ₁, hodr⟩ := hdr
  induction Q₁ using
      (measure List.length).wf.induction generalizing Q₂ α β τ_p τ_c τ'_p τ'_c with
  | _ Q₁ ih =>
  rcases SubtypeTF.structPath_inv hσ₁ hwf h with ⟨τu, hstu, -, hreb⟩ |
      ⟨Q₀, e, Q₃, τ₀, hQ₀, hst₀, hn⟩ |
      ⟨Q₀, Q₃, α₀, β₀, τ_p₀, τ_c₀, τ'_p₀, τ'_c₀, hQ₀, hσ₀, hτ₀, hodr₀⟩
  · cases hstu.det hτ₁
    subst hQ
    obtain ⟨m', hm, hrep₁⟩ := Ty.ReplaceAt.split_drr hσ₁ hrep
    cases hm with
    | @mutBorrow _ _ _ c₂ _ _ _ hc₂ =>
    obtain ⟨hf, hc⟩ := hF Q₁ Q₂ α β τ_p τ_c τ'_p τ'_c rfl hσ₁ hτ₁ hodr c₂ hc₂
    have hwfτ₁ := hτ₁.wellFormed hwfτ
    have hcp := (Ty.WellFormed.mutBorrow_iff.mp hwfτ₁).1
    exact hreb _ _ hrep₁ (.mutBorrowDeadRight rfl hodr.1 hf hcp hc)
  · subst hQ₀
    exact absurd (hτ₁.prefix_structHead hst₀) hn
  · subst hQ₀ hQ
    have hlt : Q₀.length < (Q₀ ++ PathElem.deref :: Q₃).length := by
      simp only [List.length_append, List.length_cons]
      omega
    exact ih Q₀ hlt (Q₃ ++ .deref :: Q₂) α₀ β₀ τ_p₀ τ_c₀ τ'_p₀ τ'_c₀ (by simp) hσ₀ hτ₀ hodr₀

/-- Proof-only: every Dead-Right crossing source borrow is forgettable at its index and
    compatible with the target borrow (the premises of the Dead-Right step there; to be supplied
    by `SubtypeTF.DeadRightAlong`'s forgettability lemma, L1 of `reports/bc3-inv-deadright.md`). -/
def SubtypeTF.CrossForgetR (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (Α' : LftSet)
    (α : Option Lifetime) (τ_p τ_c : Ty) (_Q₂ : PathElems) (β : Option Lifetime)
    (τ'_p τ'_c : Ty) : Prop :=
  Forgettable D Δ Γ Α' false (.mutBorrow α τ_p τ_c) ∧
    Compat D (.mutBorrow α τ_p τ_c) (.mutBorrow β τ'_p τ'_c)

/-- **U3 (a): replacing a node by a subtype of it below Dead-Right crossings** keeps `σ ≤ τ`: each
    replaced crossing is below the original one (`SubtypeTF.replaceAt_le`), hence forgettable
    (Forgettable-Subtype), and compatible with it. -/
theorem SubtypeTF.replace_keep_deadRight {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : LftSet} {σ τ σ' old w : Ty} {Q : PathElems} (hwf : σ.WellFormed D Δ)
    (hwfτ : τ.WellFormed D Δ) (h : SubtypeTF D Δ Γ Α σ τ)
    (hrep : Ty.ReplaceAt σ Q old w σ') (hdr : SubtypeTF.DeadRightAlong D Δ Γ Α σ τ Q)
    (hcross : SubtypeTF.DeadRightCrossingsR D Δ Γ Α σ τ Q (SubtypeTF.CrossForgetR D Δ Γ))
    (hle : ∀ Α', SubtypeTF D Δ Γ Α' w old) (hcw : Compat D old w) :
    SubtypeTF D Δ Γ Α σ' τ := by
  refine SubtypeTF.replace_deadRight_drr hwf hwfτ h hrep hdr ?_
  intro Q₁ Q₂ α β τ_p τ_c τ'_p τ'_c hQ hσ₁ hτ₁ hodr c₂ hc₂
  obtain ⟨hf, hc⟩ := hcross Q₁ Q₂ α β τ_p τ_c τ'_p τ'_c hQ hσ₁ hτ₁ hodr
  have hwfm := hσ₁.wellFormed hwf
  have hrepm : Ty.ReplaceAt (.mutBorrow α τ_p τ_c) (.deref :: Q₂) old w
      (.mutBorrow α τ_p c₂) := .mutBorrow hc₂
  exact ⟨.subtype (SubtypeTF.replaceAt_le hrepm hwfm hle).toSubtype hf,
    .trans (.symm (hrepm.compat hwfm hcw)) hc⟩

/-- **U3 (b): replacing a node by `⊥` below Dead-Right crossings** keeps `σ ≤ τ`, given at each
    crossing the crossing fact `Ty.BotPromisesAlong` (the crossing's promise has a `⊥` at a prefix
    of the rest of the path, and so on below): the replaced crossing stays forgettable
    (`Forgettable.replaceBot_aux` with `SubtypeTF.replaceBot_pre`) and compatible. -/
theorem SubtypeTF.replaceBot_deadRight_drr {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    (hD : D.WellFormed) {Α : LftSet} {σ τ σ' old τ_b : Ty} {Q : PathElems}
    (hwf : σ.WellFormed D Δ) (hwfτ : τ.WellFormed D Δ) (h : SubtypeTF D Δ Γ Α σ τ)
    (hc : Compat D old τ_b) (hrep : Ty.ReplaceAt σ Q old (.bot τ_b) σ')
    (hdr : SubtypeTF.DeadRightAlong D Δ Γ Α σ τ Q)
    (hcross : SubtypeTF.DeadRightCrossingsR D Δ Γ Α σ τ Q (SubtypeTF.CrossForgetR D Δ Γ))
    (hbp : SubtypeTF.DeadRightCrossingsR D Δ Γ Α σ τ Q
      (fun _ α τ_p τ_c Q₂ _ _ _ =>
        Ty.BotPromisesAlong D τ_b (.mutBorrow α τ_p τ_c) (.deref :: Q₂))) :
    SubtypeTF D Δ Γ Α σ' τ := by
  refine SubtypeTF.replace_deadRight_drr hwf hwfτ h hrep hdr ?_
  intro Q₁ Q₂ α β τ_p τ_c τ'_p τ'_c hQ hσ₁ hτ₁ hodr c₂ hc₂
  obtain ⟨hf, hcc⟩ := hcross Q₁ Q₂ α β τ_p τ_c τ'_p τ'_c hQ hσ₁ hτ₁ hodr
  have hbpm := hbp Q₁ Q₂ α β τ_p τ_c τ'_p τ'_c hQ hσ₁ hτ₁ hodr
  have hwfm := hσ₁.wellFormed hwf
  have hrepm : Ty.ReplaceAt (.mutBorrow α τ_p τ_c) (.deref :: Q₂) old (.bot τ_b)
      (.mutBorrow α τ_p c₂) := .mutBorrow hc₂
  have hS : ReplaceBotPreBelow D Δ old τ_b ((PathElem.deref :: Q₂).length) := by
    intro σ₀ P₀ σ₀' _ hrep' hwf' hbp' Γ₀ Α₀ τ₀ h' hwfτ' hpre'
    exact SubtypeTF.replaceBot_pre hD hc hrep' hwf' hbp' h' hwfτ' hpre'
  have hcu : Compat D old (.bot τ_b) := .symm (.bot rfl (.symm hc))
  exact ⟨Forgettable.replaceBot_aux hD hS hrepm rfl rfl (Nat.le_refl _) hwfm hbpm hf,
    .trans (.symm (hrepm.compat hwfm hcu)) hcc⟩

/-- **U3 (c): NORM at a dead view below Dead-Right crossings**: replacing `&a mut (p | c)` by
    `&∅ mut (p | c)`, `a` dead in `Γ`, is a replacement by a subtype
    (`SubtypeTF.mutBorrow_none_le_dead`), so U3 (a) applies. -/
theorem SubtypeTF.replace_normDead_drr {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : LftSet} {σ τ σ' p c : Ty} {a : Option Lifetime} {Q : PathElems}
    (hwf : σ.WellFormed D Δ) (hwfτ : τ.WellFormed D Δ) (h : SubtypeTF D Δ Γ Α σ τ)
    (hrep : Ty.ReplaceAt σ Q (.mutBorrow a p c) (.mutBorrow (none : Option Lifetime) p c) σ')
    (hdr : SubtypeTF.DeadRightAlong D Δ Γ Α σ τ Q)
    (hcross : SubtypeTF.DeadRightCrossingsR D Δ Γ Α σ τ Q (SubtypeTF.CrossForgetR D Δ Γ))
    (hd : LftDead Γ a) (hwfp : p.WellFormed D Δ) :
    SubtypeTF D Δ Γ Α σ' τ :=
  SubtypeTF.replace_keep_deadRight hwf hwfτ h hrep hdr hcross
    (fun _ => SubtypeTF.mutBorrow_none_le_dead hd hwfp)
    (.mutBorrow rfl rfl (.reflOld rfl) (.reflOld rfl))

/-- A structural path `Q₁ ++ R` goes through the node at `Q₁`. -/
theorem Ty.StructAt.split_drr :
    ∀ {σ Q₁ R u}, Ty.StructAt σ (Q₁ ++ R) u → ∃ m, Ty.StructAt σ Q₁ m ∧ Ty.StructAt m R u := by
  intro σ Q₁ R u h
  induction Q₁ generalizing σ with
  | nil => exact ⟨σ, .nil, h⟩
  | cons e Q₁ ih =>
      cases h with
      | box h' =>
          obtain ⟨m, h₁, h₂⟩ := ih h'
          exact ⟨m, .box h₁, h₂⟩
      | tuple hget h' =>
          obtain ⟨m, h₁, h₂⟩ := ih h'
          exact ⟨m, .tuple hget h₁, h₂⟩
      | cons hget h' =>
          obtain ⟨m, h₁, h₂⟩ := ih h'
          exact ⟨m, .cons hget h₁, h₂⟩
      | mutBorrow h' =>
          obtain ⟨m, h₁, h₂⟩ := ih h'
          exact ⟨m, .mutBorrow h₁, h₂⟩

/-- **Forgettability descends along a structural path at the tracked index** (`Ty.alphaS`; the
    index-tracking `Forgettable.descend`): the node reached is forgettable at the index reached,
    for some `inside` flag. -/
theorem Forgettable.descend_alpha {D : DeclCtx} {Δ : TyVarCtx} (hD : D.WellFormed) :
    ∀ {σ R m}, Ty.StructAt σ R m → ∀ {Γ : LftCtx} {Α : LftSet} {inside : Bool},
      σ.WellFormed D Δ → Forgettable D Δ Γ Α inside σ →
      ∃ inside', Forgettable D Δ Γ (Ty.alphaS Γ Α σ R) inside' m := by
  intro σ R m h
  induction h with
  | nil => exact fun _ hf => ⟨_, by simpa only [Ty.alphaS] using hf⟩
  | box _ ih =>
      intro Γ Α inside hw hf
      have hh := hf.forgetHead hD hw
      simp only [ForgetHead] at hh
      simpa only [Ty.alphaS] using ih (Ty.WellFormed.box_iff.mp hw) hh
  | tuple hget _ ih =>
      intro Γ Α inside hw hf
      have hh := hf.forgetHead hD hw
      simp only [ForgetHead] at hh
      have hmem := List.mem_of_getElem? hget
      simpa only [Ty.alphaS, hget] using ih (Ty.WellFormed.tuple_iff.mp hw _ hmem) (hh _ hmem)
  | cons hget _ ih =>
      intro Γ Α inside hw hf
      have hh := hf.forgetHead hD hw
      simp only [ForgetHead] at hh
      have hmem := List.mem_of_getElem? hget
      simpa only [Ty.alphaS, hget] using
        ih ((Ty.WellFormed.cons_iff.mp hw).2.2 _ hmem) (hh _ hmem)
  | mutBorrow _ ih =>
      intro Γ Α inside hw hf
      have hh := hf.forgetHead hD hw
      simp only [ForgetHead] at hh
      simpa only [Ty.alphaS] using ih (Ty.WellFormed.mutBorrow_iff.mp hw).2.2.1 hh.2

/-- **Subtype-Bot at a mutable-borrow node below a forgettable crossing** (the core of #17 of
    `reports/bc3-inv-deadright.md`): a mutable borrow `u` structurally below a forgettable node
    `m` (the source borrow of a Dead-Right crossing, at its index) is forgettable at the tracked
    index with `inside = false` (Forgettable-MutableBorrow's premises do not read `inside`), so
    it is below a compatible `⊥ A` there. The compatibility `Compat A u` is a hypothesis: it is
    not implied by the crossing's (a constructor value of the target below the crossing may be
    another constructor than the source's). -/
theorem SubtypeTF.at_bot_mutBorrow_drr {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    (hD : D.WellFormed) {Α : LftSet} {σ m p c A : Ty} {β : Option Lifetime} {Q₁ R : PathElems}
    {inside : Bool} (hwf : σ.WellFormed D Δ) (hσm : Ty.StructAt σ Q₁ m)
    (hf : Forgettable D Δ Γ (Ty.alphaS Γ Α σ Q₁) inside m)
    (hσu : Ty.StructAt σ (Q₁ ++ R) (.mutBorrow β p c)) (hc : Compat D A (.mutBorrow β p c))
    (hwfA : A.WellFormed D Δ) :
    SubtypeTF D Δ Γ (Ty.alphaS Γ Α σ (Q₁ ++ R)) (.mutBorrow β p c) (.bot A) := by
  obtain ⟨m', hm', hmu⟩ := Ty.StructAt.split_drr hσu
  cases hm'.det hσm
  have hwfm := hσm.wellFormed hwf
  obtain ⟨ins, hfu⟩ := Forgettable.descend_alpha hD hmu hwfm hf
  rw [← Ty.alphaS_append_drr hσm] at hfu
  obtain ⟨hsub, hfc⟩ := Forgettable.mutBorrow_inv hD (hmu.wellFormed hwfm) hfu
  exact .bot rfl rfl (.mutBorrow rfl hsub hfc) hc hwfA

end BorrowCheck.BC

end
