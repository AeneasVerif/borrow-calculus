module

public import BorrowCheck.BL.Spec.FnServeStep
public import BorrowCheck.BL.Spec.FnShapeVars
public import BorrowCheck.BL.Spec.FnResolveSub
public import BorrowCheck.BL.Spec.FnCodesSubst
public import BorrowCheck.BC.Proofs.WeakenExcept
public import BorrowCheck.BC.Proofs.Equivariance

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false

/-! The node of an open pointer type (§71): the promise `ReadsOn` on the interpretation of the type variables, and
    the servers of a node whose shape is not closed. -/

namespace BorrowCheck.BC

section ResolveAny
variable (s s' : SymbolicId → Literal.Ty → Literal.Val)

theorem Ty.resolveIte_resolveIte_any : ∀ τ : Ty, (τ.resolveIte s).resolveIte s' = τ.resolveIte s := by
  apply Ty.induct
  case ifThenElse => intro _ _ _ ih₁ ih₂; simp only [Ty.resolveIte]; split <;> assumption
  case tuple => intro τs ih; simp only [Ty.resolveIte, List.map_map]; congr 1; exact List.map_congr_left ih
  case adt => intro _ _ τs ih; simp only [Ty.resolveIte, List.map_map]; congr 1; exact List.map_congr_left ih
  case cons => intro _ _ τs υs _ ih₂; simp only [Ty.resolveIte, List.map_map]; congr 1; exact List.map_congr_left ih₂
  case fnPtr =>
    intro _ _ τs τ ihs ih; simp only [Ty.resolveIte, List.map_map, ih]; congr 1; exact List.map_congr_left ihs
  case variants =>
    intro _ _ V _ ihV
    rw [Ty.resolveIte_variants, Ty.resolveIte_variants, Variants.map_optMap_map]
    congr 1
    exact Variants.map_optMap_congr fun υs hυs => List.map_congr_left (ihV υs hυs)
  all_goals intros; simp_all [Ty.resolveIte]

theorem Ty.resolve_resolveIte_any : ∀ τ : Ty, (τ.resolveIte s).resolve s' = τ.resolve s := by
  apply Ty.induct
  case ifThenElse => intro _ _ _ ih₁ ih₂; simp only [Ty.resolveIte, Ty.resolve]; split <;> simp [ih₁, ih₂]
  case tuple => intro τs ih; simp only [Ty.resolveIte, Ty.resolve, List.map_map]; congr 1; exact List.map_congr_left ih
  case adt => intro _ _ τs ih; simp only [Ty.resolveIte, Ty.resolve, List.map_map]; congr 1; exact List.map_congr_left ih
  case cons =>
    intro _ _ τs υs _ ih₂; simp only [Ty.resolveIte, Ty.resolve, List.map_map]; congr 1; exact List.map_congr_left ih₂
  case fnPtr =>
    intro _ _ τs τ ihs ih; simp only [Ty.resolveIte, Ty.resolve, List.map_map, ih]; congr 1
    exact List.map_congr_left ihs
  case variants =>
    intro _ _ V _ ihV
    rw [Ty.resolveIte_variants, Ty.resolve_variants, Ty.resolve_variants, Variants.map_optMap_map]
    congr 1
    exact Variants.map_optMap_congr fun υs hυs => List.map_congr_left (ihV υs hυs)
  all_goals intros; simp_all [Ty.resolveIte, Ty.resolve]

theorem Ty.slots_resolveIte_eq_resolve (τ : Ty) : (τ.resolveIte s).slots = (τ.resolve s).slots := by
  rw [← Ty.slots_resolve_resolveIte (d := s) s τ, Ty.resolve_resolveIte_any]

/-- A type without conditional outside its annotations reads the same through every symbol interpretation. -/
theorem Ty.resolve_of_iteFree {R : Ty} (h : R.resolveIte s = R) : R.resolve s' = R.resolve s := by
  conv_lhs => rw [← h]
  rw [Ty.resolve_resolveIte_any]

end ResolveAny

theorem LftCtx.addLives_constraints (Γ : LftCtx) (βs : List Lifetime) :
    (Γ.addLives βs).constraints = Γ.constraints := by
  simp [LftCtx.addLives, LftCtx.extend, LftCtx.kill]

end BorrowCheck.BC

namespace BorrowCheck.BL.FromBC

open BorrowCheck.BC

variable {A : Type}

section Apart
variable [Adts] {T : TyArgs A} {a : String}

/-- A reading renamed apart from any finite set, without the slot `∅`. -/
theorem _root_.BorrowCheck.BL.TyArgs.Reads.apart (hD : Adts.decls.WellFormed) {R : Ty} {ρ : Option Lifetime → A} (h : T.Reads a R ρ) (X : Finset Lifetime) :
    ∃ (R' : Ty) (ρ' : Option Lifetime → A), (∀ x ∈ R'.fullLifetimes, x ∉ X) ∧ none ∉ R'.slots ∧ T.Reads a R' ρ' := by
  obtain ⟨hw, hk, hs⟩ := h
  set βs := R.fullLifetimes.toList
  obtain ⟨βs', hlen, hnd', hfr⟩ := Lifetime.exists_fresh_list (X ∪ R.fullLifetimes) βs.length
  obtain ⟨p, hp, -, -⟩ := Fresh.exists_perm_supp (X := ∅) (n := βs.length) (βs := βs) (βs' := βs')
    ⟨rfl, R.fullLifetimes.nodup_toList, by simp⟩ ⟨hlen, hnd', by simp⟩
  set R₁ := R.substLifetimes p with hR₁
  have hR₁f : ∀ x ∈ R₁.fullLifetimes, x ∉ X := fun x hx hX => by
    rw [hR₁, Ty.fullLifetimes_substLifetimes] at hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
    have hm : p y ∈ βs' := hp ▸ List.mem_map_of_mem (Finset.mem_toList.2 hy)
    exact hfr _ hm (Finset.mem_union_left _ hX)
  obtain ⟨y₀, hy₀⟩ := Lifetime.exists_fresh (X ∪ R₁.fullLifetimes)
  simp only [Finset.mem_union, not_or] at hy₀
  let g : Option Lifetime → Option Lifetime := fun o => o.elim (some y₀) some
  let ρ₁ : Option Lifetime → A := fun x => ρ (x.map p.symm)
  let ρ' : Option Lifetime → A := fun o => if o = some y₀ then ρ₁ none else ρ₁ o
  have hs₁ : R₁.slots.map ρ₁ = T.codeAtoms a := by
    rw [hR₁, Ty.substLifetimes_eq_mapOpt, Ty.slots_mapOptLifetimes, List.map_map, ← hs]
    exact List.map_congr_left fun x _ => by simp [ρ₁, Option.map_map]
  refine ⟨R₁.mapOptLifetimes g, ρ', fun x hx hX => ?_, fun hn => ?_, ?_, ?_, ?_⟩
  · by_cases hxy : x = y₀
    · exact hy₀.1 (hxy ▸ hX)
    · refine Ty.not_mem_fullLifetimes_mapOpt (g := g) (x := x) (fun o ho => ?_) R₁ (fun h => hR₁f x h hX) hx
      rcases o with _ | o
      · simp [g] at ho; exact absurd ho.symm hxy
      · simpa [g] using ho
  · rw [Ty.slots_mapOptLifetimes] at hn
    obtain ⟨o, -, ho⟩ := List.mem_map.1 hn
    rcases o with _ | o <;> simp [g] at ho
  · exact Ty.wellFormed_mapOptLifetimes hD g (Ty.WellFormed.substLifetimes p hw)
  · rw [hR₁, Ty.substLifetimes_eq_mapOpt]; exact (hk.mapOpt _).mapOpt _
  · rw [Ty.slots_mapOptLifetimes, List.map_map, ← hs₁]
    refine List.map_congr_left fun o ho => ?_
    rcases o with _ | x
    · simp [ρ', g]
    · have hx : x ≠ y₀ := fun e => hy₀.2 (e ▸ Ty.mem_fullLifetimes_of_slot _ ho)
      simp [ρ', g, hx]

/-- Readings for finitely many variables, without the slot `∅`, pairwise apart and apart from `X`. -/
theorem ReadsOn.choose (hD : Adts.decls.WellFormed) (ρ₀ : Option Lifetime → A) :
    ∀ (vs : List String), vs.Nodup → (∀ a ∈ vs, ∃ (R : Ty) (ρ : Option Lifetime → A), T.Reads a R ρ) →
    ∀ X : Finset Lifetime, ∃ R : String → Ty × (Option Lifetime → A),
      (∀ a ∈ vs, (∀ x ∈ (R a).1.fullLifetimes, x ∉ X) ∧ none ∉ (R a).1.slots ∧ T.Reads a (R a).1 (R a).2) ∧
      (∀ a ∈ vs, ∀ b ∈ vs, a ≠ b → ∀ x ∈ (R a).1.fullLifetimes, x ∉ (R b).1.fullLifetimes)
  | [], _, _, _ => ⟨fun _ => (.lit .bool, ρ₀), by simp, by simp⟩
  | a :: vs, hnd, hcl, X => by
    obtain ⟨R, hR, hdis⟩ := ReadsOn.choose hD ρ₀ vs (List.nodup_cons.1 hnd).2 (fun b hb => hcl b (.tail _ hb)) X
    obtain ⟨τ₀, ρ₁, hrd₀⟩ := hcl a (.head _)
    obtain ⟨τ, ρ, hav, hn, hrd⟩ := hrd₀.apart hD (X ∪ vs.toFinset.biUnion fun b => (R b).1.fullLifetimes)
    have ha : a ∉ vs := (List.nodup_cons.1 hnd).1
    have hupd : ∀ b ∈ vs, Function.update R a (τ, ρ) b = R b := fun b hb =>
      Function.update_of_ne (fun (e : b = a) => ha (e ▸ hb)) _ _
    refine ⟨Function.update R a (τ, ρ), fun b hb => ?_, fun b hb c hc' hbc x hx => ?_⟩
    · rcases List.mem_cons.1 hb with rfl | hb
      · simp only [Function.update_self]
        exact ⟨fun x hx hX => hav x hx (Finset.mem_union_left _ hX), hn, hrd⟩
      · rw [hupd b hb]; exact hR b hb
    · have hapart : ∀ d ∈ vs, ∀ y ∈ τ.fullLifetimes, y ∉ (R d).1.fullLifetimes := fun d hd y hy hy' =>
        hav y hy (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨d, List.mem_toFinset.2 hd, hy'⟩))
      rcases List.mem_cons.1 hb with hb₀ | hb₁ <;> rcases List.mem_cons.1 hc' with hc₀ | hc₁
      · exact absurd (hb₀.trans hc₀.symm) hbc
      · subst hb₀; simp only [Function.update_self] at hx; rw [hupd c hc₁]; exact hapart c hc₁ x hx
      · subst hc₀; rw [hupd b hb₁] at hx; simp only [Function.update_self]; exact fun h => hapart b hb₁ x h hx
      · rw [hupd b hb₁] at hx; rw [hupd c hc₁]; exact hdis b hb₁ c hc₁ hbc x hx

end Apart

variable {W : Type*} [Worlds W A]

/-- A node whose shape is not closed has no server: a reading is closed and well formed, so its shape is closed. -/
theorem servesBC_not_closed [Adts] {v : W} {kw : BCLeaf} {asw : List A} {sk : Ty} {sh : Shape} {as : List A}
    (hsh : ¬ sh.Closed) : ¬ servesBC v kw asw (.ty sk sh) as := by
  intro h
  obtain ⟨g, shs, sk', sh', e₁, e₂, e₃, hD, τv, τ, ρ, -, hw, hr, ha, hS⟩ := servesBC_iff.1 h
  cases e₂
  exact hsh (hr.2.2 ▸ Ty.shape_closed hw.allTypeVars_empty)

section AddLives
variable {W : Type*} [Worlds W A]

/-- Fresh live names read by fresh atoms: a model of `Γ` extended by names it does not know, read by any atoms. -/
theorem models_addLives {ρ ρ' : Option Lifetime → A} {Γ : LftCtx} {w : W} (hm : Models ρ Γ w) {N : List Lifetime}
    (hN : ∀ x ∈ N, x ∉ Γ.live) (h0 : ρ' none = ρ none) (hout : ∀ x, x ∉ N → ρ' (some x) = ρ (some x)) :
    Models ρ' (Γ.addLives N) w := by
  have hdead : ∀ {α}, LftDead (Γ.addLives N) α → Worlds.dead w (ρ' α) := fun {α} hα => by
    rcases hα with ⟨e, hx⟩ | e
    · subst e
      rw [LftCtx.addLives_live, Finset.mem_union, not_or, List.mem_toFinset] at hx
      rw [hout _ hx.2]; exact hm.dead (.dead rfl hx.1)
    · subst e; rw [h0]; exact hm.dead (.emptyDead rfl)
  have key : ∀ {α β}, LftLe (Γ.addLives N) α β → ∀ v, w ≤ v → Worlds.dead v (ρ' β) → Worlds.dead v (ρ' α) := by
    intro α β hl
    induction hl with
    | refl e => subst e; exact fun _ _ h => h
    | assum hc =>
      rw [LftCtx.addLives_constraints] at hc
      have h1 := Γ.liveValid _ hc
      rw [hout _ fun h => hN _ h h1.1, hout _ fun h => hN _ h h1.2]
      exact hm.le (.assum hc)
    | trans _ _ ih₁ ih₂ => exact fun v hv h => ih₁ v hv (ih₂ v hv h)
    | deadLe hd => exact fun v hv _ => Worlds.dead_mono hv (hdead hd)
  exact ⟨key, hdead⟩

end AddLives

/-- A derivation moves to a context extended by live names it does not mention. -/
theorem _root_.BorrowCheck.BC.SubtypeM.addLives_fresh {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {m : SubtypeMode} {τ τ' : Ty}
    (h : SubtypeM D Δ Γ ∅ m τ τ') {N : List Lifetime} (hN : ∀ x ∈ N, x ∉ Γ.live)
    (hτ : ∀ x ∈ N, x ∉ τ.fullLifetimes) (hτ' : ∀ x ∈ N, x ∉ τ'.fullLifetimes) :
    SubtypeM D Δ (Γ.addLives N) ∅ m τ τ' := by
  obtain ⟨z, hz⟩ := Lifetime.exists_fresh ((Γ.addLives N).live ∪ N.toFinset)
  simp only [Finset.mem_union, not_or] at hz
  have hle : Ctx.LeExcept N.toFinset Γ (Γ.addLives N) := by
    refine ⟨fun c hc => .assum (by rw [LftCtx.addLives_constraints]; exact hc), fun x hx hl => .dead rfl ?_⟩
    rw [LftCtx.addLives_live, Finset.mem_union, not_or]
    exact ⟨hl, hx⟩
  have hc := h.collapse (LftMorph.ofLeExcept hle (fun x hx => hN x (List.mem_toFinset.1 hx)) hz.1)
  have e₁ : ∀ x ∈ τ.fullLifetimes, (if x ∈ N.toFinset then z else x) = x := fun x hx => ite_eq_right fun h => hτ x (List.mem_toFinset.1 h) hx
  have e₂ : ∀ x ∈ τ'.fullLifetimes, (if x ∈ N.toFinset then z else x) = x := fun x hx => ite_eq_right fun h => hτ' x (List.mem_toFinset.1 h) hx
  rwa [Finset.image_empty, Ty.substLifetimes_eq_self e₁, Ty.substLifetimes_eq_self e₂] at hc

section SubstReading
open Classical
variable [Adts]

/-- **The substituted type reads the node.** A well-formed type whose variables are replaced by readings (apart
    from each other and from the type's names, without `∅` slot), its conditionals resolved by `ι.sym`, reads the
    node of the type under `ι`: same code, same shape, and its slots are named exactly onto the node's atoms. -/
theorem reads_subst {ι : Interp A} {T : Ty} {Tv : List String} (hTv : ∀ a ∈ T.allTypeVars, a ∈ Tv)
    {R : String → Ty × (Option Lifetime → A)}
    (hR : ∀ a ∈ Tv, (none ∉ (R a).1.slots ∨ (R a).2 none = ι.lft none) ∧ ι.args.Reads a (R a).1 (R a).2)
    (hdis : ∀ a ∈ Tv, ∀ b ∈ Tv, a ≠ b → ∀ x ∈ (R a).1.fullLifetimes, x ∉ (R b).1.fullLifetimes)
    (hX : ∀ a ∈ Tv, ∀ x ∈ (R a).1.fullLifetimes, x ∉ T.fullLifetimes)
    {σ : Subst} (hσty : ∀ a ∈ T.allTypeVars, σ.tyVars a = (R a).1)
    (hσl : ∀ x ∈ T.fullLifetimes, σ.lftVars x = some x)
    (hwf : (T.subst σ).WellFormed Adts.decls TyVarCtx.empty) :
    ((T.subst σ).resolveIte ι.sym).ReadsCode ((T.resolve ι.sym).skelIn ι.args.codeSk) (ι.shapeOf T) ∧
    ((T.subst σ).resolveIte ι.sym).slots.map (combName ι Tv R) = (T.resolve ι.sym).atomsIn ι.lft ι.args.codeAtoms := by
  have hite : ∀ a ∈ T.allTypeVars, (R a).1.resolveIte (fun _ _ => default) = (R a).1 := fun a ha =>
    (hR a (hTv a ha)).2.2.1.1
  refine ⟨⟨Ty.resolveIte_resolveIte_any _ _ _, ?_, ?_⟩, ?_⟩
  · rw [Ty.resolve_resolveIte_any, Ty.resolve_subst, Ty.skel_eq_subst, Ty.skelIn,
      Ty.subst_comp (T.resolve ι.sym) (σ.resolve ι.sym) _
        ⟨fun _ => none, fun a => ((σ.resolve ι.sym).tyVars a).subst ⟨fun _ => none, Ty.var⟩⟩
        (fun α => by cases (σ.resolve ι.sym).lftVars α <;> rfl) (fun _ => rfl)]
    refine subst_congr_allTypeVars _ _ _ rfl fun a ha => ?_
    have ha' := Ty.allTypeVars_resolve ι.sym T ha
    change ((σ.tyVars a).resolve ι.sym).subst _ = _
    rw [hσty a ha', ← Ty.skel_eq_subst, Ty.resolve_of_iteFree _ _ (hite a ha')]
    exact (hR a (hTv a ha')).2.2.1.2.1
  · rw [hwf.formed.shape_resolveIte ι.sym, Ty.shape_subst]
    unfold Interp.shapeOf
    exact shapeSubst_shape_congr T fun a ha => by rw [hσty a ha]; exact (hR a (hTv a ha)).2.2.1.2.2
  · rw [Ty.slots_resolveIte_eq_resolve, Ty.resolve_subst, Ty.slots_map_eq_atomsIn, Ty.atomsIn_subst]
    refine Ty.atomsIn_congr _ (fun x hx => ?_) (fun a ha => ?_)
    · rcases x with _ | n
      · rfl
      · have hn : n ∈ T.fullLifetimes :=
          Ty.lifetimes_subset_fullLifetimes _ (Ty.mem_lifetimes_of_slot_resolve (sym := ι.sym) T hx)
        change combName ι Tv R ((some n).bind σ.lftVars) = ι.lft (some n)
        rw [Option.bind_some, hσl n hn]
        exact combName_out fun a ha h => hX a ha n h hn
    · have ha' := Ty.allTypeVars_resolve ι.sym T ha
      obtain ⟨hn, -, hrc, hs⟩ := hR a (hTv a ha')
      change ((σ.tyVars a).resolve ι.sym).atomsIn _ _ = _
      rw [hσty a ha', ← Ty.slots_map_eq_atomsIn, Ty.resolve_of_iteFree _ _ (hite a ha'),
        ← Ty.slots_resolveIte_eq_resolve, hite a ha', ← hs]
      refine List.map_congr_left fun x hx => ?_
      rcases x with _ | m
      · rcases hn with hn | h0
        · exact absurd hx hn
        · exact h0.symm
      · exact combName_in hdis (hTv a ha') (Ty.mem_fullLifetimes_of_slot _ hx)


/-- **`Subtype-FnPtr` at the node of an open pointer type** (§71). Below BC's derivation `τ ≤ τ'` in the `fnptr`
    mode, in a context modelled by `ι`, every server of the node of `τ` serves the node of `τ'`, when the variables
    are read (`ReadsOn`) and the source is well formed. -/
theorem servesBC_open_sub {W : Type*} [Worlds W A] (hD : Adts.decls.WellFormed) {ι : Interp A}
    {Δ : TyVarCtx} (hfin : Δ.names.Finite) (hR : ReadsOn ι.args) {Γ : LftCtx} {τ τ' : Ty}
    (hsub : SubtypeM Adts.decls Δ Γ ∅ .fnptr τ τ') (hτ : τ.WellFormed Adts.decls Δ)
    (hfn : ∃ n C τs τ₀, τ = .fnPtr n C τs τ₀) {w : W} (hm : Models ι.lft Γ w) {v : W} (hv : w ≤ v) {g : String}
    {shs : List Shape} (hSv : servesBC v (.item g shs) [] (.ty ((τ.resolve ι.sym).skelIn ι.args.codeSk) (ι.shapeOf τ))
      ((τ.resolve ι.sym).atomsIn ι.lft ι.args.codeAtoms)) :
    servesBC v (.item g shs) [] (.ty ((τ'.resolve ι.sym).skelIn ι.args.codeSk) (ι.shapeOf τ'))
      ((τ'.resolve ι.sym).atomsIn ι.lft ι.args.codeAtoms) := by
  classical
  have hfinS := hfin
  by_cases hcl : (ι.shapeOf τ).Closed
  swap; · exact absurd hSv (servesBC_not_closed hcl)
  have hτ' := hsub.wf_fwd hD hτ
  have hsh : τ.shape = τ'.shape := (hsub.wf_compat hD hτ).toShape
  set Tv := (τ.allTypeVars ∪ τ'.allTypeVars).toList with hTvdef
  have hTv : ∀ a ∈ Tv, a ∈ Δ.names ∧ τ.shape.Mentions a := fun a ha => by
    rcases Finset.mem_union.1 (Finset.mem_toList.1 ha) with h | h
    · exact ⟨allTypeVars_of_wellFormed hτ a h, hτ.mentions hD a h⟩
    · exact ⟨allTypeVars_of_wellFormed hτ' a h, hsh ▸ hτ'.mentions hD a h⟩
  have hread : ∀ a ∈ Tv, ∃ (R : Ty) (ρ : Option Lifetime → A), ι.args.Reads a R ρ := fun a ha =>
    (hR a).resolve_right fun hn =>
      Shape.not_closed_shapeSubst (hTv a ha).2 hn hcl
  set X := Γ.live ∪ τ.fullLifetimes ∪ τ'.fullLifetimes with hXdef
  obtain ⟨R, hRp, hdis⟩ := ReadsOn.choose hD ι.lft Tv (Finset.nodup_toList _) hread X
  set N := Tv.flatMap fun a => (R a).1.fullLifetimes.toList with hNdef
  have hNX : ∀ x ∈ N, x ∉ X := fun x hx => by
    obtain ⟨a, ha, hx⟩ := List.mem_flatMap.1 hx
    exact (hRp a ha).1 x (Finset.mem_toList.1 hx)
  have hNX' : ∀ x ∈ N, x ∉ Γ.live ∧ x ∉ τ.fullLifetimes ∧ x ∉ τ'.fullLifetimes := fun x hx => by
    have := hNX x hx; simp only [hXdef, Finset.mem_union, not_or] at this; exact ⟨this.1.1, this.1.2, this.2⟩
  set ns := X.toList ++ N with hnsdef
  set vs := hfinS.toFinset.toList with hvsdef
  have hvs : ∀ a ∈ Δ.names, a ∈ vs := fun a ha => Finset.mem_toList.2 (hfinS.mem_toFinset.2 ha)
  set θ : String → Ty := fun a => if a ∈ Tv then (R a).1 else .lit .bool with hθ
  set σθ := (instDecl ns vs).substParams (ns.map some) (vs.map θ) with hσθ
  have hθwf : ∀ t ∈ vs.map θ, t.WellFormed Adts.decls TyVarCtx.empty := fun t ht => by
    obtain ⟨a, -, rfl⟩ := List.mem_map.1 ht
    by_cases ha : a ∈ Tv
    · simpa [θ, ha] using (hRp a ha).2.2.1
    · simp only [θ, ha, ite_false]; exact .lit rfl
  have hsub₁ := hsub.addLives_fresh (N := N) (fun x hx => (hNX' x hx).1) (fun x hx => (hNX' x hx).2.1)
    (fun x hx => (hNX' x hx).2.2)
  have hns : ∀ x ∈ (Γ.addLives N).live, x ∈ ns := fun x hx => by
    rw [LftCtx.addLives_live, Finset.mem_union, List.mem_toFinset] at hx
    rcases hx with hx | hx
    · exact List.mem_append_left _ (Finset.mem_toList.2 (by simp [hXdef, hx]))
    · exact List.mem_append_right _ hx
  have hsub₂ := SubtypeM.instCodes hD hsub₁ hτ.toLayout hτ'.toLayout hns (by simp) hθwf hvs
  have hwfT : ∀ {T : Ty}, T.WellFormed Adts.decls Δ → (T.subst σθ).WellFormed Adts.decls TyVarCtx.empty :=
    fun {T} hT => by
      rw [hσθ, Ty.subst_substParams]
      refine Ty.WellFormed.substDecl hD (fun α hα => ?_) (by simp [instDecl]) hθwf
        (Ty.WellFormed.names_mono (fun a ha => ?_) T hT)
      · simp only [List.map_map, List.mem_map, Function.comp_def] at hα
        obtain ⟨x, -, rfl⟩ := hα
        trivial
      · simpa [TypeDecl.boundTyVarCtx, TypeDecl.boundTypeVars, instDecl] using hvs a ha
  have hsub₃ := SubtypeM.resolveIte_fnptr (s := ι.sym) hD hsub₂ rfl (hwfT hτ) (hwfT hτ')
  have hσty : ∀ a ∈ Tv, σθ.tyVars a = (R a).1 := fun a ha => by
    rw [hσθ, instDecl_substParams_ty ns vs θ (hvs a (hTv a ha).1)]
    simp [θ, ha]
  have hσl : ∀ x ∈ X, σθ.lftVars x = some x := fun x hx => by
    rw [hσθ, instDecl_substParams_lft]; simp [ns, hx]
  have hRd : ∀ a ∈ Tv, (none ∉ (R a).1.slots ∨ (R a).2 none = ι.lft none) ∧ ι.args.Reads a (R a).1 (R a).2 :=
    fun a ha => ⟨.inl (hRp a ha).2.1, (hRp a ha).2.2⟩
  have hX : ∀ a ∈ Tv, ∀ x ∈ (R a).1.fullLifetimes, x ∉ X := fun a ha => (hRp a ha).1
  have hrd := reads_subst (ι := ι) (T := τ) (fun a h => Finset.mem_toList.2 (Finset.mem_union_left _ h)) hRd hdis
    (fun a ha x hx h => hX a ha x hx (by simp [hXdef, h]))
    (fun a h => hσty a (Finset.mem_toList.2 (Finset.mem_union_left _ h)))
    (fun x h => hσl x (by simp [hXdef, h])) (hwfT hτ)
  have hrd' := reads_subst (ι := ι) (T := τ') (fun a h => Finset.mem_toList.2 (Finset.mem_union_right _ h)) hRd hdis
    (fun a ha x hx h => hX a ha x hx (by simp [hXdef, h]))
    (fun a h => hσty a (Finset.mem_toList.2 (Finset.mem_union_right _ h)))
    (fun x h => hσl x (by simp [hXdef, h])) (hwfT hτ')
  have hmod : Models (combName ι Tv R) (Γ.addLives N) w := models_addLives hm (fun x hx => (hNX' x hx).1) rfl
    fun x hx => combName_out fun a ha h => hx (List.mem_flatMap.2 ⟨a, ha, Finset.mem_toList.2 h⟩)
  have hfn' : ∃ n C τs τ₀, (τ.subst σθ).resolveIte ι.sym = .fnPtr n C τs τ₀ := by
    obtain ⟨n, C, τs, τ₀, rfl⟩ := hfn
    simp only [Ty.subst, Ty.resolveIte]
    exact ⟨_, _, _, _, rfl⟩
  rw [← hrd'.2]
  rw [← hrd.2] at hSv
  exact servesBC_subtype hmod hsub₃ ((hwfT hτ).resolveIte ι.sym) ((hwfT hτ').resolveIte ι.sym) hfn' hrd.1 hrd'.1
    hv hSv

/-- **A well-formed type of closed layout has a reading** of its code at `ι` when the variables are read. -/
theorem reads_of_wf (hD : Adts.decls.WellFormed) {ι : Interp A} {Δ : TyVarCtx} (hfinS : Δ.names.Finite)
    (hR : ReadsOn ι.args) {T : Ty} (hT : T.WellFormed Adts.decls Δ) (hcl : (ι.shapeOf T).Closed) :
    ∃ (R : Ty) (ρ : Option Lifetime → A), R.WellFormed Adts.decls TyVarCtx.empty ∧
      R.ReadsCode ((T.resolve ι.sym).skelIn ι.args.codeSk) (ι.shapeOf T) ∧
      R.slots.map ρ = (T.resolve ι.sym).atomsIn ι.lft ι.args.codeAtoms := by
  classical
  set Tv := T.allTypeVars.toList with hTvdef
  have hTv : ∀ a ∈ Tv, a ∈ Δ.names ∧ T.shape.Mentions a := fun a ha =>
    ⟨allTypeVars_of_wellFormed hT a (Finset.mem_toList.1 ha), hT.mentions hD a (Finset.mem_toList.1 ha)⟩
  have hread : ∀ a ∈ Tv, ∃ (R : Ty) (ρ : Option Lifetime → A), ι.args.Reads a R ρ := fun a ha =>
    (hR a).resolve_right fun hn => Shape.not_closed_shapeSubst (hTv a ha).2 hn hcl
  obtain ⟨R, hRp, hdis⟩ := ReadsOn.choose hD ι.lft Tv (Finset.nodup_toList _) hread T.fullLifetimes
  set ns := T.fullLifetimes.toList with hnsdef
  set vs := hfinS.toFinset.toList with hvsdef
  have hvs : ∀ a ∈ Δ.names, a ∈ vs := fun a ha => Finset.mem_toList.2 (hfinS.mem_toFinset.2 ha)
  set θ : String → Ty := fun a => if a ∈ Tv then (R a).1 else .lit .bool with hθ
  set σθ := (instDecl ns vs).substParams (ns.map some) (vs.map θ) with hσθ
  have hθwf : ∀ t ∈ vs.map θ, t.WellFormed Adts.decls TyVarCtx.empty := fun t ht => by
    obtain ⟨a, -, rfl⟩ := List.mem_map.1 ht
    by_cases ha : a ∈ Tv
    · simpa [θ, ha] using (hRp a ha).2.2.1
    · simp only [θ, ha, ite_false]; exact .lit rfl
  have hwf : (T.subst σθ).WellFormed Adts.decls TyVarCtx.empty := by
    rw [hσθ, Ty.subst_substParams]
    refine Ty.WellFormed.substDecl hD (fun α hα => ?_) (by simp [instDecl]) hθwf
      (Ty.WellFormed.names_mono (fun a ha => ?_) T hT)
    · simp only [List.map_map, List.mem_map, Function.comp_def] at hα
      obtain ⟨x, -, rfl⟩ := hα
      trivial
    · simpa [TypeDecl.boundTyVarCtx, TypeDecl.boundTypeVars, instDecl] using hvs a ha
  have hσty : ∀ a ∈ Tv, σθ.tyVars a = (R a).1 := fun a ha => by
    rw [hσθ, instDecl_substParams_ty ns vs θ (hvs a (hTv a ha).1)]
    simp [θ, ha]
  have hσl : ∀ x ∈ T.fullLifetimes, σθ.lftVars x = some x := fun x hx => by
    rw [hσθ, instDecl_substParams_lft]; simp [ns, hx]
  have hrd := reads_subst (ι := ι) (T := T) (fun a h => Finset.mem_toList.2 h) (fun a ha => ⟨.inl (hRp a ha).2.1, (hRp a ha).2.2⟩) hdis
    (fun a ha => (hRp a ha).1) (fun a h => hσty a (Finset.mem_toList.2 h)) hσl hwf
  exact ⟨_, _, hwf.resolveIte ι.sym, hrd.1, hrd.2⟩

/-- **`ReadsOn` is kept by a substitution** whose images are well formed in a finite context, or variables. -/
theorem ReadsOn.subst (hD : Adts.decls.WellFormed) {ι : Interp A} {Δ : TyVarCtx} (hR : ReadsOn ι.args)
    (hfin : Δ.names.Finite) {σ : Subst}
    (hσ : ∀ b, (σ.tyVars b).WellFormed Adts.decls Δ ∨ ∃ c, σ.tyVars b = .var c) :
    ReadsOn (ι.subst σ).args := fun b => by
  rcases hσ b with hw | ⟨c, hc⟩
  · by_cases hcl : (ι.shapeOf (σ.tyVars b)).Closed
    · obtain ⟨R, ρ, hw, hr, hs⟩ := reads_of_wf hD hfin hR hw hcl
      exact .inl ⟨R, ρ, hw, hr, hs⟩
    · exact .inr hcl
  · have e₁ : (ι.subst σ).args.codeSk b = ι.args.codeSk c := by
      simp [hc, Ty.resolve, Ty.skelIn, Ty.subst]
    have e₂ : (ι.subst σ).args.codeAtoms b = ι.args.codeAtoms c := by
      simp [hc, Ty.resolve, Ty.atomsIn]
    have e₃ : (ι.subst σ).args.shp b = ι.args.shp c := by
      show ι.shapeOf (σ.tyVars b) = _
      simp [hc, Interp.shapeOf, Ty.shape, shapeSubst]
    rcases hR c with ⟨R, ρ, h⟩ | h
    · exact .inl ⟨R, ρ, by simpa [TyArgs.Reads, e₁, e₂, e₃] using h⟩
    · exact .inr (e₃ ▸ h)

end SubstReading

end BorrowCheck.BL.FromBC
