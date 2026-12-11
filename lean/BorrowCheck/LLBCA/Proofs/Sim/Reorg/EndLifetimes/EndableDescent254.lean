module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ExitLive

/-!
# The endable descent: header-down (HD) and the descent below an activated node (round m254A)

`reports/bc3-wI-m249.md` cp. 2, rounds E1–E2; `reports/bc3-wA-m254.md`. LLBCα-side file (no BC file
is edited). Contents:
* **(HD)** `BC.SubtypeTF.hdrGood_down_m249I` (m249I's kernel-checked scratch, ported): the good dead
  clause of a mutable-borrow type goes DOWN any transitivity-free subtyping between mutable-borrow
  types (congruence and Dead-Right alike); its contrapositive and the refutation of an endable
  borrow type above `rnfBad`'s image (`Env.rnfBad_not_imgEndableAbove_m249I`).
* **The weaker, hereditary target fact** (round m254A): what the row `rnfBad`'s data refute is a
  mutable-borrow type above the image whose DEAD CLAUSE holds (`Env.ImgGoodAbove_m254A`), not an
  endable one. `Endable` is not hereditary into the field instances of an ADT (see
  `BC.Ty.Endable.adt_fieldHeaderF_m254A`'s docstring: a forget-marked parameter of a nested
  declaration fed by a non-forget parameter through Forgettable-Struct), while the dead clauses
  along the transparent paths are (`BC.Ty.DeadGoodAlong_m254A`).
* **E1, corrected**: `BC.Ty.Endable.adt_fieldHeaderF_m254A` — in an endable ADT type (pending or
  not), every mutable-borrow type with a dead region read along a `Ty.ForgetAt` path of an
  instantiated field type (existentials not dead) has its dead clause.
* **ED-2 on a structural image path**: `Env.endableDescentImg_struct_m254A` — from
  `τ_f ≤ τ''` with `τ''` dead-good along its transparent paths, an image read along a STRUCTURAL
  path of `τ_f` has a good mutable-borrow type above it, or the descent ends at a prefix by a node
  judgement (Subtype-Bot, RightForget at a live region, a Dead-Right rule: ED's escapes).
-/

@[expose] public section

namespace BorrowCheck.LLBCA
open BorrowCheck BorrowCheck.BC

/-! ### (HD), ported from m249I's scratch -/

/-- (HD) `&b mut (p | c) ≤ &b' mut (P | C)` (transitivity-free), `b` dead, `C ≤ P` at `∅`
    ⟹ `c ≤ p` at `∅`. Congruence: `c ≤ C ≤ P ≤ p` (the index below a dead `b` is dead).
    Dead-Right: the source is forgettable, and `kill(b) = Γ`. -/
theorem BC.SubtypeTF.hdrGood_down_m249I {D : BC.DeclCtx} {Δ : BC.TyVarCtx} (hD : D.WellFormed)
    {Γ : BC.LftCtx} {Α : BC.LftSet} {b b' : Option Lifetime} {p c P C : BC.Ty}
    (hwf : (BC.Ty.mutBorrow b p c).WellFormed D Δ)
    (h : BC.SubtypeTF D Δ Γ Α (.mutBorrow b p c) (.mutBorrow b' P C))
    (hb : BC.LftDead Γ b) (hgood : BC.Subtype D Δ Γ ∅ C P) :
    BC.Subtype D Δ Γ ∅ c p := by
  rcases SubtypeTF.mutBorrow_inv' h with ⟨-, hc, hp⟩ | ⟨-, hf, -⟩
  · have hc' : BC.Subtype D Δ Γ ∅ c C :=
      hc.to_empty_alpha (fun β hβ => hb.leDead (BC.LftSet.le_of_mem_filterLe hβ))
    exact BC.Subtype.trans (BC.Subtype.trans hc' hgood) hp
  · obtain ⟨hk, -⟩ := BC.Forgettable.mutBorrow_inv hD hwf hf
    exact BC.Subtype.mono (BC.Ctx.Le.kill_dead hb) hk

/-- Contrapositive of (HD): a BAD dead-headed image has no good mutable-borrow type above it. -/
theorem BC.SubtypeTF.noGoodAbove_of_bad_m249I {D : BC.DeclCtx} {Δ : BC.TyVarCtx}
    (hD : D.WellFormed) {Γ : BC.LftCtx} {b : Option Lifetime} {p c : BC.Ty}
    (hwf : (BC.Ty.mutBorrow b p c).WellFormed D Δ) (hb : BC.LftDead Γ b)
    (hbad : ¬ BC.Subtype D Δ Γ ∅ c p) (Α : BC.LftSet) (b' : Option Lifetime) (P C : BC.Ty)
    (h : BC.SubtypeTF D Δ Γ Α (.mutBorrow b p c) (.mutBorrow b' P C)) :
    ¬ BC.Subtype D Δ Γ ∅ C P :=
  fun hgood => hbad (BC.SubtypeTF.hdrGood_down_m249I hD hwf h hb hgood)

/-- **(HD) with the target's dead clause only** (round m254A): the target's clause is needed only
    when its region is dead, which the congruence gives from `b` dead (`b ≥ b'`). -/
theorem BC.SubtypeTF.hdrGoodIf_down_m254A {D : BC.DeclCtx} {Δ : BC.TyVarCtx}
    (hD : D.WellFormed) {Γ : BC.LftCtx} {Α : BC.LftSet} {b b' : Option Lifetime}
    {p c P C : BC.Ty} (hwf : (BC.Ty.mutBorrow b p c).WellFormed D Δ)
    (h : BC.SubtypeTF D Δ Γ Α (.mutBorrow b p c) (.mutBorrow b' P C))
    (hb : BC.LftDead Γ b) (hgood : BC.LftDead Γ b' → BC.Subtype D Δ Γ ∅ C P) :
    BC.Subtype D Δ Γ ∅ c p := by
  rcases SubtypeTF.mutBorrow_inv' h with ⟨hge, hc, hp⟩ | ⟨-, hf, -⟩
  · have hc' : BC.Subtype D Δ Γ ∅ c C :=
      hc.to_empty_alpha (fun β hβ => hb.leDead (BC.LftSet.le_of_mem_filterLe hβ))
    exact BC.Subtype.trans (BC.Subtype.trans hc' (hgood (hb.leDead hge))) hp
  · obtain ⟨hk, -⟩ := BC.Forgettable.mutBorrow_inv hD hwf hf
    exact BC.Subtype.mono (BC.Ctx.Le.kill_dead hb) hk

/-- **A bad dead-headed mutable-borrow type has no ENDABLE mutable-borrow type above it**
    (m249I's scratch, ported: any transitivity-free derivation, congruence or Dead-Right). -/
theorem BC.SubtypeTF.bad_no_endableAbove_m249I {D : BC.DeclCtx} {Δ : BC.TyVarCtx}
    (hD : D.WellFormed) {Θ : BC.LftCtx} {Α : BC.LftSet} {b b' : Option Lifetime}
    {p c P C : BC.Ty} (hwf : (BC.Ty.mutBorrow b p c).WellFormed D Δ)
    (hb : BC.LftDead Θ b) (hbad : ¬ BC.Subtype D Δ Θ ∅ c p)
    (h : BC.SubtypeTF D Δ Θ Α (.mutBorrow b p c) (.mutBorrow b' P C))
    (hend : (BC.Ty.mutBorrow b' P C).Endable D Δ Θ) : False :=
  hbad (BC.SubtypeTF.hdrGoodIf_down_m254A hD hwf h hb
    (fun hb' => endable_mutBorrow_dead hend hb'))

/-- ED, outcome (a) at the image of `rnfBad` (m249I): some ENDABLE mutable-borrow type lies above
    the image `&b mut (τ'_p | τ'_c)` in `Γ^Ω`. -/
def Env.ImgEndableAbove_m249I (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env)
    (b : Option Lifetime) (τ'_p τ'_c : BC.Ty) : Prop :=
  ∃ (Α : BC.LftSet) (b' : Option Lifetime) (P C : BC.Ty),
    BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Α (.mutBorrow b τ'_p τ'_c) (.mutBorrow b' P C) ∧
    (BC.Ty.mutBorrow b' P C).Endable D Δ.toBC (Env.hctx Γ Ω)

/-- **`rnfBad`'s data refute outcome (a)** (m249I, ported). -/
theorem Env.rnfBad_not_imgEndableAbove_m249I {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} (hD : D.WellFormed) {b : Option Lifetime} {τ'_p τ'_c : BC.Ty}
    (hwf : (BC.Ty.mutBorrow b τ'_p τ'_c).WellFormed D Δ.toBC)
    (hb : BC.LftDead (Env.hctx Γ Ω) b)
    (hbad : ¬ BC.Subtype D Δ.toBC (Env.hctx Γ Ω) ∅ τ'_c τ'_p) :
    ¬ Env.ImgEndableAbove_m249I D Δ Γ Ω b τ'_p τ'_c := by
  rintro ⟨Α, b', P, C, h, hend⟩
  exact BC.SubtypeTF.bad_no_endableAbove_m249I hD hwf hb hbad h hend

/-! ### The hereditary target fact: dead clauses along the transparent paths -/

/-- Proof-only (round m254A): **a mutable-borrow type with a good dead clause lies above the
    image** `&b mut (τ'_p | τ'_c)` in `Γ^Ω`. Weaker than `Env.ImgEndableAbove_m249I`
    (`Env.ImgEndableAbove_m249I.toGood_m254A`), and still refuted by `rnfBad`'s data. -/
def Env.ImgGoodAbove_m254A (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env)
    (b : Option Lifetime) (τ'_p τ'_c : BC.Ty) : Prop :=
  ∃ (Α : BC.LftSet) (b' : Option Lifetime) (P C : BC.Ty),
    BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Α (.mutBorrow b τ'_p τ'_c) (.mutBorrow b' P C) ∧
    (BC.LftDead (Env.hctx Γ Ω) b' → BC.Subtype D Δ.toBC (Env.hctx Γ Ω) ∅ C P)

/-- An endable type above the image is a good one. -/
theorem Env.ImgEndableAbove_m249I.toGood_m254A {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω : Env} {b : Option Lifetime} {τ'_p τ'_c : BC.Ty}
    (h : Env.ImgEndableAbove_m249I D Δ Γ Ω b τ'_p τ'_c) :
    Env.ImgGoodAbove_m254A D Δ Γ Ω b τ'_p τ'_c := by
  obtain ⟨Α, b', P, C, hs, hend⟩ := h
  exact ⟨Α, b', P, C, hs, fun hb' => endable_mutBorrow_dead hend hb'⟩

/-- **`rnfBad`'s data refute a good type above the image** (round m254A; (HD)). -/
theorem Env.rnfBad_not_imgGoodAbove_m254A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} (hD : D.WellFormed) {b : Option Lifetime} {τ'_p τ'_c : BC.Ty}
    (hwf : (BC.Ty.mutBorrow b τ'_p τ'_c).WellFormed D Δ.toBC)
    (hb : BC.LftDead (Env.hctx Γ Ω) b)
    (hbad : ¬ BC.Subtype D Δ.toBC (Env.hctx Γ Ω) ∅ τ'_c τ'_p) :
    ¬ Env.ImgGoodAbove_m254A D Δ Γ Ω b τ'_p τ'_c := by
  rintro ⟨Α, b', P, C, h, hgood⟩
  exact hbad (BC.SubtypeTF.hdrGoodIf_down_m254A hD hwf h hb hgood)

/-- Proof-only (round m254A): **every mutable-borrow type with a dead region read along a
    transparent path (`Ty.ArlPathAt`) of `τ` has its dead clause.** The hereditary fact ED needs at
    the anchors: `Endable` gives it along the paths that enter no ADT type, `Forgettable` (outside)
    along `Ty.ForgetAt` paths, and an endable ADT along the `Ty.ForgetAt` paths of its field
    instances (`BC.Ty.Endable.adt_fieldHeaderF_m254A`). -/
def BC.Ty.DeadGoodAlong_m254A (D : BC.DeclCtx) (Δ : BC.TyVarCtx) (Γ : BC.LftCtx) (τ : BC.Ty) :
    Prop :=
  ∀ (P : BC.PathElems) (b : Option Lifetime) (p c : BC.Ty),
    BC.Ty.ArlPathAt D τ P (.mutBorrow b p c) → BC.LftDead Γ b → BC.Subtype D Δ Γ ∅ c p

/-! ### E1, corrected -/

/-- **E1, corrected (round m254A): the dead clauses of the field instances of an endable ADT
    type**, along `Ty.ForgetAt` paths (structural steps and loan contents), pending or not: in the
    pending case the whole type is forgettable, so is the field instance (`ForgetHead`), and
    Forgettable-MutableBorrow's kill-step is read at the borrow (`Forgettable.forgetAt_kill`); in
    the other case the borrow lies in a forget-selected type argument
    (`BC.Ty.Endable.adt_fieldHeader_np`; the existentials not dead).

    **E1 as m249I stated it ("`Endable (T<αs, τs>)`, not pending ⟹ `Endable` of every field type
    instance") is FALSE** [A, from the rules]: `struct U<'x, b> { g: &'x b }` with `forget = {b}`
    and `struct S<'x, a> { f: U<'x, a> }` with `forget = ∅` are well formed (WfForgettable of `S`'s
    field holds by Forgettable-Struct: `U`'s field is a shared borrow, forgettable whatever `a`
    is); `S<'l, τ>` with `'l` live and `τ = &∅ mut (u32 | ⊥(u32))` is endable (Endable-Adt: no
    forget-selected argument), but its field instance `U<'l, τ>` is not (Endable-Adt of `U` asks
    `τ` endable; Endable-MutableBorrow at `∅` asks `⊥(u32) ≤ u32`). The non-endable part is off
    every transparent path, which is why the dead clauses along the paths are the right fact. -/
theorem BC.Ty.Endable.adt_fieldHeaderF_m254A {D : BC.DeclCtx} {Δ : BC.TyVarCtx}
    {Γ : BC.LftCtx} (hD : D.WellFormed) {T : String} {T_d : BC.TypeDecl}
    {αs : List (Option Lifetime)} {τs : List BC.Ty} {n : Nat} {γs : List (Option Lifetime)}
    {k : Nat} {τf : BC.Ty} {β : Option Lifetime} {P C : BC.Ty}
    (hwf : (BC.Ty.adt T (αs.map BC.LftVar.ofOpt) τs).WellFormed D Δ)
    (hend : (BC.Ty.adt T (αs.map BC.LftVar.ofOpt) τs).Endable D Δ Γ)
    (hγ : ∀ g ∈ γs, ¬ BC.LftDead Γ g)
    (hd : D.HasTypeDecl T T_d) (hγl : γs.length = (T_d.ctorExists n).length)
    (hτf : (T_d.fieldTypesExists n αs τs γs)[k]? = some τf)
    (hS : BC.Ty.ForgetAt τf (.mutBorrow (BC.LftVar.ofOpt β) P C)) (hβ : BC.LftDead Γ β) :
    BC.Subtype D Δ Γ ∅ C P := by
  by_cases hp : BC.AdtLftPending Γ αs
  · obtain ⟨T_d', hd', hcase⟩ := BC.Ty.Endable_adt.mp hend
    obtain rfl := hd.unique hd'
    rw [if_pos hp] at hcase
    have hh := hcase.forgetHead hD hwf
    simp only [BC.ForgetHead, List.map_map, Function.comp_def, BC.LftVar.toFree?_ofOpt,
      List.map_id'] at hh
    have hfg : BC.Forgettable D Δ Γ ∅ false τf := hh T_d hd n γs τf (List.mem_of_getElem? hτf)
    have hk : k < (T_d.fieldTypesExists n αs τs γs).length := (List.getElem?_eq_some_iff.mp hτf).1
    have hwτ : τf.WellFormed D Δ := by
      rw [← (List.getElem?_eq_some_iff.mp hτf).2]
      exact BC.TypeDecl.fieldTypesExists_wellFormed hD hd hwf k hk
    have hkill := BC.Forgettable.forgetAt_kill hD hS rfl hwτ hfg
    rw [BC.LftVar.toFree?_ofOpt, BC.LftCtx.kill_eq_of_dead hβ] at hkill
    exact hkill
  · exact (BC.Ty.Endable.adt_fieldHeader_np hD hwf hend hp hγ hd hγl hτf hS hβ).1

/-! ### ED-2 on a structural image path -/

/-- A mutable-borrow source below a structural head (trans-free): the head is a mutable-borrow
    type (Subtype-Refl, Subtype-MutableBorrow, Subtype-MutableBorrow-Dead-Right). -/
theorem BC.SubtypeTF.mutBorrow_head_inv_m254A {D : BC.DeclCtx} {Δ : BC.TyVarCtx}
    {Γ : BC.LftCtx} {Α : BC.LftSet} {b : Option Lifetime} {p c t : BC.Ty}
    (h : BC.SubtypeTF D Δ Γ Α (.mutBorrow b p c) t) (ht : t.StructHead) :
    ∃ (b' : Option Lifetime) (P C : BC.Ty), t = .mutBorrow b' P C := by
  generalize hs : (BC.Ty.mutBorrow b p c) = s at h
  cases h with
  | refl he =>
      subst he
      exact ⟨b, p, c, hs.symm⟩
  | mutBorrow _ h1 => exact ⟨_, _, _, h1⟩
  | mutBorrowDeadRight h1 => exact ⟨_, _, _, h1⟩
  | _ => simp_all [BC.Ty.StructHead]

/-- **ED-2 on a structural image path** (round m254A; the type-type descent of m249I's ED-2,
    `Env.EndableDescentImg_m249I`, with the hereditary target fact `BC.Ty.DeadGoodAlong_m254A` in
    place of `Endable` and the image read along a STRUCTURAL path of `τ_f`): from `τ_f ≤ τ''`, the
    transparent descent (`BC.SubtypeTF.arlPath_inv`) reaches the image below a head of `τ''`,
    which is a mutable-borrow type (`BC.SubtypeTF.mutBorrow_head_inv_m254A`) read along a
    transparent path, hence good; or it ends at a prefix by a node judgement
    (`BC.SubtypeTF.ArlPre`: Subtype-Bot, RightForget at a region not dead, a Dead-Right rule —
    ED's `forget` / `rfLive` escapes). -/
theorem Env.endableDescentImg_struct_m254A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    (hD : D.WellFormed) {Ω : Env} {Α : BC.LftSet} {τ_f τ'' : BC.Ty} {R : BC.PathElems} {b : Option Lifetime}
    {τ'_p τ'_c : BC.Ty} (hwf : τ_f.WellFormed D Δ.toBC)
    (hsub : BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Α τ_f τ'')
    (hgood : BC.Ty.DeadGoodAlong_m254A D Δ.toBC (Env.hctx Γ Ω) τ'')
    (hst : BC.Ty.StructAt τ_f R (.mutBorrow b τ'_p τ'_c)) :
    Env.ImgGoodAbove_m254A D Δ Γ Ω b τ'_p τ'_c ∨
      BC.SubtypeTF.ArlPre D Δ.toBC (Env.hctx Γ Ω) Α τ_f τ'' R := by
  rcases BC.SubtypeTF.arlPath_inv hD hst trivial (fun T n τs υs h => by cases h) hwf hsub with
    ⟨t, Α', hpt, hht, hut, -, -⟩ | hpre
  · obtain ⟨b', P, C, rfl⟩ := BC.SubtypeTF.mutBorrow_head_inv_m254A hut hht
    exact .inl ⟨Α', b', P, C, hut, fun hb' => hgood R b' P C hpt hb'⟩
  · exact .inr hpre

/-! ### `Endable` along a transparent path, up to the first ADT type -/

/-- **`Endable` is hereditary along a transparent path (`Ty.ArlPathAt`) until it enters an ADT
    type** (round m254A): box, tuple, constructor fields, the current of a mutable borrow, the
    contents of loan types, the future of a reserved loan (Endable-ReservedLoan) and the borrow a
    reserved borrow stands for (Endable-ReservedBorrow: its dead clause is the reserved borrow's).
    At a Subtype-Cons-Adt step (`Ty.ArlPathAt.consAdt`) the field instance need not be endable
    (`BC.Ty.Endable.adt_fieldHeaderF_m254A`'s docstring): the outcome is the endable ADT type
    reached. -/
theorem BC.Ty.Endable.arlPath_m254A {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx} :
    ∀ {τ : BC.Ty} {P : BC.PathElems} {t : BC.Ty}, BC.Ty.ArlPathAt D τ P t →
      τ.Endable D Δ Γ →
      t.Endable D Δ Γ ∨ ∃ (P₁ P₂ : BC.PathElems) (k : Nat) (T : String)
        (αs : List (Option BC.LftVar)) (τs : List BC.Ty),
        P = P₁ ++ .field k :: P₂ ∧ BC.Ty.ArlPathAt D τ P₁ (.adt T αs τs) ∧
        (BC.Ty.adt T αs τs).Endable D Δ Γ := by
  intro τ P t h
  induction h with
  | nil => exact fun hend => .inl hend
  | box _ ih =>
      intro hend
      rcases ih (BC.Ty.Endable_box.mp hend) with he | ⟨P₁, P₂, k, T, αs, τs, rfl, hp, ha⟩
      · exact .inl he
      · exact .inr ⟨.deref :: P₁, P₂, k, T, αs, τs, rfl, .box hp, ha⟩
  | tuple hget _ ih =>
      intro hend
      rcases ih (BC.Ty.Endable_tuple.mp hend _ (List.mem_of_getElem? hget)) with
        he | ⟨P₁, P₂, k, T, αs, τs, rfl, hp, ha⟩
      · exact .inl he
      · exact .inr ⟨.field _ :: P₁, P₂, k, T, αs, τs, rfl, .tuple hget hp, ha⟩
  | cons hget _ ih =>
      intro hend
      rcases ih (BC.Ty.Endable_cons.mp hend _ (List.mem_of_getElem? hget)) with
        he | ⟨P₁, P₂, k, T, αs, τs, rfl, hp, ha⟩
      · exact .inl he
      · exact .inr ⟨.field _ :: P₁, P₂, k, T, αs, τs, rfl, .cons hget hp, ha⟩
  | @variants T τs V m k υs υ u P hl hk _ ih =>
      intro hend
      obtain ⟨hk', rfl⟩ := List.getElem?_eq_some_iff.mp hk
      rcases ih (hend.variants_field_m638B hl _ hk') with
        he | ⟨P₁, P₂, k', T', αs, τs', rfl, hp, ha⟩
      · exact .inl he
      · exact .inr ⟨.field _ :: P₁, P₂, k', T', αs, τs', rfl,
          .variants hl (List.getElem?_eq_getElem hk') hp, ha⟩
  | @mutBorrow α τ_p τ_c u P _ ih =>
      intro hend
      have hc : τ_c.Endable D Δ Γ := by
        cases hend with
        | mutBorrow heq _ hc =>
            injection heq with _ _ h3
            subst h3
            exact hc
        | _ => cases ‹_ = _›
      rcases ih hc with he | ⟨P₁, P₂, k, T, αs, τs, rfl, hp, ha⟩
      · exact .inl he
      · exact .inr ⟨.deref :: P₁, P₂, k, T, αs, τs, rfl, .mutBorrow hp, ha⟩
  | mutLoan _ ih =>
      intro hend
      rcases ih (BC.SubtypeInvNodes.endable_mutLoan_inner hend) with
        he | ⟨P₁, P₂, k, T, αs, τs, rfl, hp, ha⟩
      · exact .inl he
      · exact .inr ⟨P₁, P₂, k, T, αs, τs, rfl, .mutLoan hp, ha⟩
  | shrLoan _ ih =>
      intro hend
      rcases ih (BC.SubtypeInvNodes.endable_shrLoan_inner hend) with
        he | ⟨P₁, P₂, k, T, αs, τs, rfl, hp, ha⟩
      · exact .inl he
      · exact .inr ⟨P₁, P₂, k, T, αs, τs, rfl, .shrLoan hp, ha⟩
  | resLoan _ ih =>
      intro hend
      rcases ih (BC.SubtypeInvNodes.endable_resLoan_inner hend).2 with
        he | ⟨P₁, P₂, k, T, αs, τs, rfl, hp, ha⟩
      · exact .inl he
      · exact .inr ⟨P₁, P₂, k, T, αs, τs, rfl, .resLoan hp, ha⟩
  | resBorrow _ ih =>
      intro hend
      rcases ih (BC.SubtypeInvNodes.endable_resBorrow_inner hend) with
        he | ⟨P₁, P₂, k, T, αs, τs, rfl, hp, ha⟩
      · exact .inl he
      · exact .inr ⟨P₁, P₂, k, T, αs, τs, rfl, .resBorrow hp, ha⟩
  | @consAdt T T_d n k αs τs F u P hd hex hF _ _ =>
      intro hend
      exact .inr ⟨[], P, k, T, αs.map BC.LftVar.ofOpt, τs, rfl, .nil, hend⟩

/-- The dead clause along a transparent path of an endable type, up to the first ADT type. -/
theorem BC.Ty.Endable.deadGood_or_adt_m254A {D : BC.DeclCtx} {Δ : BC.TyVarCtx}
    {Γ : BC.LftCtx} {τ : BC.Ty} {P : BC.PathElems} {b : Option Lifetime} {p c : BC.Ty}
    (hend : τ.Endable D Δ Γ) (hp : BC.Ty.ArlPathAt D τ P (.mutBorrow (BC.LftVar.ofOpt b) p c))
    (hb : BC.LftDead Γ b) :
    BC.Subtype D Δ Γ ∅ c p ∨ ∃ (P₁ P₂ : BC.PathElems) (k : Nat) (T : String)
      (αs : List (Option BC.LftVar)) (τs : List BC.Ty),
      P = P₁ ++ .field k :: P₂ ∧ BC.Ty.ArlPathAt D τ P₁ (.adt T αs τs) ∧
      (BC.Ty.adt T αs τs).Endable D Δ Γ := by
  rcases BC.Ty.Endable.arlPath_m254A hp hend with he | h
  · exact .inl ((BC.Ty.Endable_mutBorrow.mp he).1 hb)
  · exact .inr h

/-! ### The corrected statements of ED-1 / ED-2 (round m254A), proved in round m256A -/

/-- ED's escapes at a pin path `Q` of a root (m249I's statement, ported): a node at a prefix of
    `Q` whose BC view is forgettable outside an indirection, a node typed in a killed context
    (Subtype-MutableLoan-RightForget at a region live in `Γ^Ω`), or the declaration residue
    (`BC.TypeDecl.TwoStateAt`). -/
inductive Env.EDEscape_m249I (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env)
    (root : Value) (Q : PathElems) : Prop
  | forget {Q₁ S : PathElems} {u₁ : Value} {Α : BC.LftSet} (hQ : Q = Q₁ ++ S)
      (hr : Read root Q₁ u₁)
      (hf : BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Α false u₁.toBC) :
      Env.EDEscape_m249I D Δ Γ Ω root Q
  | rfLive {Q₁ S : PathElems} {u₁ : Value} {Α : BC.LftSet} {α : Lifetime} {τ' : BC.Ty}
      (hQ : Q = Q₁ ++ S) (hr : Read root Q₁ u₁) (hα : α ∈ (Env.hctx Γ Ω).live)
      (hsub : BC.Subtype D Δ.toBC ((Env.hctx Γ Ω).killOpt (some α)) Α u₁.toBC τ')
      (hf : BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Α true u₁.toBC) :
      Env.EDEscape_m249I D Δ Γ Ω root Q
  | twoState {Q_K : PathElems} {R : BC.PathElems} {k : Nat} {T : String} {n : Nat}
      {αs : List (Option Lifetime)} {θ₀ : BC.Ty} {τs : List BC.Ty} {vs : List Value}
      {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool} {T_d : BC.TypeDecl}
      {S : PathElems} (hQ : Q = Q_K ++ .field k :: (R.toLLBCA ++ S))
      (hr : Read root Q_K (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ))
      (hd : D.HasTypeDecl T T_d) (hts : T_d.TwoStateAt n k R) :
      Env.EDEscape_m249I D Δ Γ Ω root Q

/-- **ED-1, corrected statement (round m254A; PROVED in round m256A, `Env.endableDescentArlG_m256A`,
    with the first disjunct always: `τ'' = τ_f`, `Env.deadGood_arlFuture_m256A`)**: m249I's `Env.EndableDescentArl_m249I`
    with the hereditary target fact `BC.Ty.DeadGoodAlong_m254A` in place of `Endable` (an
    endable type above the stored future type is not available in general: the descent passes
    field instances of ADT types, which need not be endable, `BC.Ty.Endable.adt_fieldHeaderF_m254A`).
    At an activated reserved loan on a pin path of a current-frame root named in `E`: the stored
    future type is below a type that is dead-good along its transparent paths, or the descent
    escapes at a prefix. -/
def Env.EndableDescentArlG_m254A (D : BC.DeclCtx) : Prop :=
  ∀ (Δ : TyVarCtx) (Γ : BC.LftCtx) (E : String → Prop) (Ω : Env) (p : Nat) (x : String)
    (root : Value) (Q : PathElems) (a : Option Lifetime) (τ_p₁ τ_c₁ : BC.Ty)
    (β : Option Lifetime) (τ_f : BC.Ty) (c : Value),
    Env.WellFormedAndLive D Δ Γ Ω → Env.HiddenWf Γ Ω → Env.ExitEndable D Δ Γ E Ω →
    Ω.bindings[p]? = some (.named x, root) → p < Ω.curFrame.bindings.length → E x →
    root.PinAlong Q → Read root Q (.activatedResLoan a τ_p₁ τ_c₁ β τ_f c) →
    (∃ (Α : BC.LftSet) (τ'' : BC.Ty),
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Α τ_f τ'' ∧
      BC.Ty.DeadGoodAlong_m254A D Δ.toBC (Env.hctx Γ Ω) τ'') ∨
    Env.EDEscape_m249I D Δ Γ Ω root Q

/-- **ED-2, corrected statement (round m254A; NOT proved in general — the structural case is
    `Env.endableDescentImg_struct_m254A`)**: from `τ_f ≤ τ''` with `τ''` dead-good, along the
    transparent path of the activated node's type to the image: a good mutable-borrow type above
    the image, or a node judgement at a prefix (`BC.SubtypeTF.ArlPre`'s node judgements). -/
def Env.EndableDescentImgG_m254A (D : BC.DeclCtx) : Prop :=
  ∀ (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env) (Α : BC.LftSet) (β : Option Lifetime)
    (τ_f τ'' : BC.Ty) (R : BC.PathElems) (b : Option Lifetime) (τ'_p τ'_c : BC.Ty),
    τ_f.WellFormed D Δ.toBC →
    BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Α τ_f τ'' →
    BC.Ty.DeadGood_m256A D Δ.toBC (Env.hctx Γ Ω) τ'' →
    BC.Ty.ArlPathAt D (.mutLoan (BC.LftVar.ofOpt β) τ_f) R (.mutBorrow b τ'_p τ'_c) →
    Env.ImgGoodAbove_m254A D Δ Γ Ω b τ'_p τ'_c ∨
    ∃ (R₁ R₂ : BC.PathElems) (σ t : BC.Ty) (Α' : BC.LftSet), R = R₁ ++ R₂ ∧
      BC.Ty.ArlPathAt D (.mutLoan (BC.LftVar.ofOpt β) τ_f) R₁ σ ∧
      BC.SubtypeTF.ArlPreJ D Δ.toBC (Env.hctx Γ Ω) Α' σ t

/-- **ED-1 holds** (round m256A): the stored future type itself is above `τ_f` and is dead-good,
    a fortiori along the paths of `Ty.ArlPathAt` (`Env.deadGood_arlFuture_m256A`). No escape. -/
theorem Env.endableDescentArlG_m256A (D : BC.DeclCtx) : Env.EndableDescentArlG_m254A D := by
  intro Δ Γ E Ω p x root Q a τ_p₁ τ_c₁ β τ_f c hwfL hhw hend hget hlt hE hpa hr
  have hcurget : Ω.curFrame.bindings[p]? = some (.named x, root) := by
    have hget' := hget
    rw [Ω.bindings_eq_curFrame_append, List.getElem?_append_left hlt] at hget'
    exact hget'
  have hendr : root.toBC.Endable D Δ.toBC Γ := by
    apply hend x root.toBC _ hE
    simp only [Env.toBC, bindingsToBC]
    exact List.mem_filterMap.mpr ⟨_, List.mem_of_getElem? hcurget, rfl⟩
  have hg := Env.deadGood_arlFuture_m256A hwfL hhw hget hendr hpa hr
  refine .inl ⟨∅, τ_f, .refl rfl, fun P b p c hp hb => ?_⟩
  rw [BC.LftVar.monadLift_eq_ofOpt] at hp
  exact hg.apply (BC.Ty.GPath_m256A.of_arlPathAt hp) hb

/-- **ED-2 holds** (round m256A): (GD) carries the dead-good fact from `τ''` down to `τ_f`, so the
    image's own clause holds and the image itself is the good type above it. -/
theorem Env.endableDescentImgG_m256A (D : BC.DeclCtx) (hD : D.WellFormed) :
    Env.EndableDescentImgG_m254A D := by
  intro Δ Γ Ω Α β τ_f τ'' R b τ'_p τ'_c hw hsub hgood hst
  rw [BC.LftVar.monadLift_eq_ofOpt] at hst
  have hg := BC.Ty.DeadGood_m256A.down hD hsub.toSubtype hw hgood
  refine .inl ⟨∅, b, τ'_p, τ'_c, .refl rfl, fun hb => ?_⟩
  have hp : BC.Ty.GPath_m256A D (fun g => ¬ BC.LftDead (Env.hctx Γ Ω) g)
      (.mutLoan (BC.LftVar.ofOpt β) τ_f) R (.mutBorrow (BC.LftVar.ofOpt b) τ'_p τ'_c) :=
    BC.Ty.GPath_m256A.of_arlPathAt hst
  cases hp with
  | mutLoan hp' => exact hg.apply hp' hb

end BorrowCheck.LLBCA

end
