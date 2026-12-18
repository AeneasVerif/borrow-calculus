module

public import BorrowCheck.BL.Typing.InvShape
public import BorrowCheck.BL.Typing.RuleMatchI
public import BorrowCheck.BL.Typing.RuleSymI
public import BorrowCheck.BL.Sem.SeenI
public import BorrowCheck.BC.Proofs.ExpandAnnotations

@[expose] public noncomputable section

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false

/-! L6: the conditional types. `Reorg-AddIfThenElse-True` / `-False` read the symbol off a place seen at its
    singleton (a void share is never seen), then rewrite one place; `Eval-Switch-Symbolic` reads the symbol at the
    switch and expands the environment in each branch. -/

namespace BorrowCheck.BL.RulesI

variable [Adts]

open BorrowCheck.BC FromBC BorrowCheck.BL.Clock BorrowCheck.BL.RawI BorrowCheck.BL.IslandsI
open BorrowCheck.PL.Logic (PLHeapGS WpGS stateInterp curEnv wp wpB)
open Iris Iris.BI

section Pure

theorem pm_mem_of {K V : Type} [DecidableEq K] {m : PartialMap K V} {k : K} {v : V} (h : m[k]? = some v) :
    k ∈ m := by
  change m.lookup k = some v at h
  unfold PartialMap.lookup at h
  split at h
  · assumption
  · cases h

theorem pm_get_of {K V : Type} [DecidableEq K] {m : PartialMap K V} {k : K} {v : V} (hm : k ∈ m)
    (h : m[k]? = some v) : m[k] = v := by
  change m.lookup k = some v at h
  unfold PartialMap.lookup at h
  have hm' : k ∈ m.dom := hm
  simp only [hm', ↓reduceDIte] at h
  exact Option.some.inj h

theorem expand_mem {s : SymbolicId} {b : Bool} {Ω Ω' : Env} (he : Env.Expand s b Ω Ω') {x : String} {τ' : Ty}
    (hm : (x, τ') ∈ Ω'.bindings) : ∃ τ, (x, τ) ∈ Ω.bindings ∧ Ty.Expand s b τ τ' := by
  obtain ⟨l⟩ := Ω
  obtain ⟨l'⟩ := Ω'
  simp only [Env.Expand] at he hm ⊢
  induction he with
  | nil => cases hm
  | @cons a a' l l' h _ ih =>
    rcases List.mem_cons.1 hm with e | hm'
    · subst e
      obtain ⟨e₁, e₂⟩ := h
      exact ⟨a.2, by rw [show a = (x, a.2) from Prod.ext e₁ rfl]; exact List.mem_cons_self, e₂⟩
    · obtain ⟨τ, h₁, h₂⟩ := ih hm'
      exact ⟨τ, List.mem_cons_of_mem _ h₁, h₂⟩

end Pure

variable {GF : BundledGFunctors} [PLHeapGS GF] [WpGS GF] {D : DeclCtx} [AdtsDecls D] [PLDecls D]
  [IslandsTok GF CI] [IslandsIdxTok0 GF CI] [IslandsExTok GF] [IslandsTokBind GF CI] [LeafI GF BCK]
  [IslandsG GF CI interpI] [IslandsIdxTok GF CI interpI] [IslandsO GF CI interpI]
  [IslandsOpenTriv GF CI interpI] [IslandsEx GF CI interpI]
  [IslandsIdx GF CI interpI] [IslandsIdxW GF CI interpI] [IslandsIdxHead GF CI interpI] [IslandsFin GF CI interpI]

local notation "T" => tProp GF CI

/-- A place seen at a void share: nothing. -/
theorem env_voidG (O : PlaceOracle GF D) {Γ : LftCtx} {Ω : Env} {p : Place} {τ : Ty} {π : Path}
    (hp : O.ok Γ Ω p .immut τ π) (hok : EnvOk D Γ Ω) (η : String → PLoc) {ι : Interp CAtom}
    (hbs : EnvSolid ι Ω) {F : Iface} {J : T} {b : BC.Shape} (hv : shareIn ι τ = .variant b []) :
    ClG ι F Γ iprop(envOwnI GF D η ι Ω ∗ J) ⊢ |==> (False : IProp GF) := by
  refine (env_seenG O hp hok η hbs).trans ((BIUpdate.mono (exists_elim fun Bk => ?_)).trans BIUpdate.trans)
  rw [hv]
  refine (clGo_mono ((sep_mono_left (exists_elim fun ℓ => seen_void (GF := GF) (Bk := Bk) (ℓ := ℓ))).trans
    (IslandsG.upd_frame_r (interp := interpI)))).trans (clGo_run.trans (BIUpdate.mono ?_))
  refine (clGo_mono ((sep_elim_left).trans (false_elim : iprop(False) ⊢@{T}
    iprop(Timed.liftI (iprop(⌜False⌝) : IProp GF) ∗ emp)))).trans (clGo_embed.mp.trans ?_)
  iintro ⟨%h, _⟩
  exact h.elim

/-- Writing at a place a type of the same share and shape leaves the environment's share. -/
theorem envOwnI_write_congr {η : String → PLoc} {ι : Interp CAtom} {Γ : LftCtx} {Ω Ω₁ : Env} {p : Place}
    {kk : Capa} {υ υ₁ : Ty} {π : Path} (hp : Env.PlaceProj Γ Ω p kk υ π) (hw : Env.Write Ω π υ₁ Ω₁)
    (he : shareIn ι υ₁ = shareIn ι υ) (hsh : υ₁.shape = υ.shape) :
    envOwnI GF D η ι Ω₁ ⊣⊢ envOwnI GF D η ι Ω := by
  obtain ⟨e₁, e₂, hx, hl, htp⟩ := hp
  subst e₁ e₂
  rename_i x P i τx Pi
  have hb := binding_of_pos hx hl
  obtain ⟨l⟩ := Ω
  obtain ⟨hi, hgi⟩ := List.getElem?_eq_some_iff.1 hb
  obtain ⟨ea, rfl, hla, hwa⟩ := hw
  simp only [Path.mk.injEq] at ea
  obtain ⟨rfl, rfl⟩ := ea
  rw [hl] at hla
  cases hla
  rename_i τa
  have e₁ := shareIn_write_congr (ι := ι) htp hwa he hsh
  have hua : Env.update ⟨l⟩ i τa = ⟨l.set i (x, τa)⟩ := by simp [Env.update, hb]
  rw [hua]
  refine envOwnI_congr2 (List.ext_getElem (by simp) fun j h₁ h₂ => ?_)
  simp only [List.getElem_map, List.getElem_set]
  split_ifs with hij
  · subst hij
    simp only [hgi, e₁]
  · rfl

/-- Expanding a symbol that `ι` reads as `b` leaves the share of a formed environment. -/
theorem envOwnI_expand {η : String → PLoc} {ι : Interp CAtom} {s : SymbolicId} {b : Bool} {Ω Ω' : Env}
    (he : Env.Expand s b Ω Ω') (hI : Env.Formed D Ω)
    (hb : ι.sym s .bool = .bool b) : envOwnI GF D η ι Ω' ⊣⊢ envOwnI GF D η ι Ω := by
  obtain ⟨l⟩ := Ω
  obtain ⟨l'⟩ := Ω'
  refine envOwnI_congr2 ?_
  simp only [Env.Expand, Env.Formed] at he hI
  induction he with
  | nil => rfl
  | @cons a a' l l' h _ ih =>
    obtain ⟨e₁, e₂⟩ := h
    simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq]
    exact ⟨⟨by rw [e₁], shareIn_expand e₂ (hI a.1 a.2 List.mem_cons_self) hb⟩,
      ih fun x τ hm => hI x τ (List.mem_cons_of_mem _ hm)⟩

theorem symLeaf_void {c c₀ : Literal.Val} (h : c ≠ c₀) :
    (symLeaf c (.val c₀) : Share CAtom BCK BC.Shape) = .variant (.lit (Literal.Ty.val c₀).shape) [] := by
  unfold symLeaf
  have hne : ¬ (c.ty = .val c₀ ∨ Literal.Ty.val c = .val c₀) := by
    rintro (e | e)
    · cases c <;> simp [Literal.Val.ty] at e
    · exact h (Literal.Ty.val.inj e)
  simp only [hne, ↓reduceIte]

/-- `Reorg-AddIfThenElse`, both rules: `ite` written on the side the symbol is read. -/
theorem reorgI_addIfThenElse (O : PlaceOracle GF D) {Δ : TyVarCtx} {Γ : LftCtx} {Ω Ω' : Env} {s : SymbolicId}
    {p p' : Place} {π π' : Path} {τ τ' τ₀ τ₁ : Ty} {c : Bool}
    (hp : O.ok Γ Ω p .immut (.symbolic s (.val (.bool c))) π) (hp' : O.ok Γ Ω p' .mut τ π')
    (hc : Compat D τ τ') (hτ : (c = true → τ₀ = τ ∧ τ₁ = τ') ∧ (c = false → τ₀ = τ' ∧ τ₁ = τ))
    (hw : Env.Write Ω π' (.ifThenElse s τ₀ τ₁) Ω') : SemReorgI GF D Δ Γ Ω Γ Ω' := by
  have hsh : τ.shape = τ'.shape := hc.toShape
  have hs' : (Ty.ifThenElse s τ₀ τ₁).shape = τ.shape := by
    cases c
    · obtain ⟨rfl, -⟩ := hτ.2 rfl; simp [Ty.shape, hsh]
    · obtain ⟨rfl, -⟩ := hτ.1 rfl; simp [Ty.shape]
  refine ⟨Inv.write_shapes (O.toBC hp') hs' hw, fun η σ ι F J hA hJ hok => ?_⟩
  by_cases hb : ι.sym s .bool = .bool c
  · have hite : shareIn ι (.ifThenElse s τ₀ τ₁) = shareIn ι τ ∧ (Ty.ifThenElse s τ₀ τ₁).shape = τ.shape := by
      cases c with
      | true =>
        obtain ⟨rfl, rfl⟩ := hτ.1 rfl
        exact ⟨by rw [shareIn_ifThenElse]; simp only [hsh, hb, ↓reduceIte], by simp [Ty.shape]⟩
      | false =>
        obtain ⟨rfl, rfl⟩ := hτ.2 rfl
        have hb' : ι.sym s .bool ≠ .bool true := by rw [hb]; simp
        exact ⟨by rw [shareIn_ifThenElse]; simp only [hsh.symm, hb', ↓reduceIte], by simp [Ty.shape, hsh]⟩
    have he := envOwnI_write_congr (GF := GF) (D := D) (η := η) (O.toBC hp') hw hite.1 hite.2
    refine (clG_mono (sep_mono_left he.2)).trans ?_
    iintro H
    imodintro
    iexists ι
    isplitr
    · ipureintro; exact Iface.Keeps.refl
    · iexact H
  · refine (env_voidG O hp hok.ok η (envSolid_of_agree hA Ω) (b := .lit (Literal.Ty.val (.bool c)).shape) ?_).trans (BIUpdate.mono false_elim)
    rw [shareIn_symbolic]
    exact symLeaf_void (by simpa [Literal.Ty.shape, Literal.Val.ty] using hb)

theorem val_of_hasType {c c₀ : Literal.Val} (h : c.HasType (.lit (.val c₀))) : c = c₀ := by
  rcases h with e | e
  · cases c <;> simp [Literal.Val.toType, Literal.Val.ty] at e
  · exact Literal.Ty.val.inj (Ty.lit.inj e)

/-- A boolean symbol seen: the state reads the boolean `ι` gives the symbol. -/
theorem seen_look_sym [LeafValI GF D] {ι : Interp CAtom} {s : SymbolicId} (S : PL.State) :
    LookS (GF := GF) D S (fun ℓ => ∃ b, PL.Logic.StateReadC S ℓ.path ℓ.kind.tags (.lit (.bool b)) ∧
      ι.sym s .bool = .bool b) (shareIn ι (.symbolic s .bool)) := by
  intro Bk ℓ
  rw [shareIn_symbolic, show Literal.Ty.bool.shape = Literal.Ty.bool from rfl]
  generalize hc : ι.sym s .bool = c
  unfold symLeaf
  by_cases h : c.ty = .bool ∨ Literal.Ty.val c = .bool
  · simp only [h, ↓reduceIte]
    obtain ⟨b, rfl⟩ : ∃ b, c = .bool b := by
      rcases h with h | h
      · cases c with
        | bool b => exact ⟨b, rfl⟩
        | int _ _ => simp [Literal.Val.ty] at h
      · cases h
    refine (seen_look_lit (GF := GF) (D := D) (l := .val (.bool b)) S Bk ℓ).trans (IslandsG.upd_mono ?_)
    iintro ⟨%u, H⟩
    iexists ⟨(), let ⟨_, hr, ht⟩ := u.2; ⟨b, val_of_hasType ht ▸ hr, rfl⟩⟩
    iexact H
  · simp only [h, ↓reduceIte]
    exact (sep_elim_right.trans (seen_void (GF := GF))).trans (IslandsG.upd_mono false_elim)

variable {hD : D.WellFormed}

theorem plFrame_expand {E : PL.Env} {s : SymbolicId} {b : Bool} {Ω Ω' : Env} (he : Env.Expand s b Ω Ω')
    (hΩ : Env.Formed D Ω) : plFrame (GF := GF) D σ E Ω ⊢ plFrame D σ E Ω' :=
  plFrame_mono (Inv.expand_shapes he hΩ)

/-- One branch of `Eval-Switch-Symbolic`: the environment expanded on the side the symbol is read. -/
theorem switchSym_branch {Δ : TyVarCtx} {Γ : LftCtx} {Ω Ω' : Env} {s : SymbolicId} {c : Bool} {blk : Block}
    {Out' Out : Set Outcome} (he : Env.Expand s c Ω Ω')
    (hsub : Out' ⊆ Out) (hb : SemBI GF D hD Δ Γ Ω' blk Out') {E : PL.Env} {σ : Subst} {ι : Interp CAtom}
    {F : Iface} {J : T} (hA : AgreeI D Δ ι σ F) (hAdm : Adm F J) (hok : EnvInv D Δ Γ Ω)
    (hs : ι.sym s .bool = .bool c) :
    iprop(▷ ContractsI GF D hD) ∗ plFrame D σ E Ω ∗ ClG ι F Γ iprop(envOwnI GF D (envLoc E) ι Ω ∗ J) ⊢
      wpB D (Block.subst σ blk) (postI GF D σ E F ι J Out) := by
  have hok' : EnvInv D Δ Γ Ω' := ⟨fun x τ' hm => by
    obtain ⟨τ, h, hx⟩ := expand_mem he hm
    exact hx.allValid (hok.1 x τ h), he.formed hok.2.1, Inv.expand_wf PLDecls.wf he hok.2.2⟩
  refine (sep_mono_right (sep_mono (plFrame_expand he hok.2.1) (clG_mono (sep_mono_left
    (envOwnI_expand he hok.2.1 hs).2)))).trans ((hb E σ ι F J hA hAdm hok').trans (wpB_monoI (postI_mono hsub)))

/-- `Eval-Switch-Symbolic`. -/
theorem stmtI_switchSymbolic [LeafValI GF D] (O : PlaceOracle GF D) (hE : ClExists GF CI interpI)
    {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} {stmt : Statement} {Out : Set Outcome} {p : Place}
    {π : Path} {s : SymbolicId} {branches : PartialMap Literal.Val Block} {b_true b_false : Block}
    {Ω_true Ω_false : Env} {Out_true Out_false : Set Outcome}
    (h₁ : stmt = .switch p branches none)
    (ht : branches[Literal.Val.bool true]? = some b_true) (hf : branches[Literal.Val.bool false]? = some b_false)
    (hp : O.ok Γ Ω p .immut (.symbolic s .bool) π) (het : Env.Expand s true Ω Ω_true)
    (hef : Env.Expand s false Ω Ω_false) (hsub : Out_true ∪ Out_false ⊆ Out)
    (hbt : SemBI GF D hD Δ Γ Ω_true b_true Out_true) (hbf : SemBI GF D hD Δ Γ Ω_false b_false Out_false) :
    SemSI GF D hD Δ Γ Ω stmt Out := by
  subst h₁
  intro E σ ι F J hA hAdm hok
  simp only [Statement.subst]
  refine PL.Logic.wp_switch (Lv := fun lv => ∃ c, lv = .bool c ∧ ι.sym s .bool = .bool c) (fun S => ?_)
    (fun lv h hl => ?_) (fun lv b hl hnm hfb => ?_) (fun lv hl => ?_)
  · unfold plFrame
    iintro HS ⟨HC, ⟨Hc, %hn, #HLf⟩, HCl⟩
    imod (env_lookI O hE hp hok.ok hn (envSolid_of_agree hA Ω) S
      (φ := fun ℓ => ∃ c, PL.Logic.StateReadC S ℓ.path ℓ.kind.tags (.lit (.bool c)) ∧ ι.sym s .bool = .bool c)
      (seen_look_sym (GF := GF) (D := D) S)) $$ [HS HCl] with ⟨%hr, HS, HCl⟩
    · iframe
    icases +keep PL.Logic.curEnv_agree (D := D) $$ HS Hc with %hEnv
    imodintro
    isplitr
    · ipureintro
      obtain ⟨ℓ', hR, c, hc, hs⟩ := hr
      exact ⟨.bool c, ℓ'.path, hR _ hc hEnv, c, rfl, hs⟩
    iframe
    isplitr
    · ipureintro; exact hn
    · iexact HLf
  · obtain ⟨c, rfl, hs⟩ := hl
    rw [substLitBranches_get' h]
    cases c with
    | true =>
      rw [pm_get_of (pm_mem_of ht) ht]
      exact switchSym_branch het (Set.subset_union_left.trans hsub) hbt hA hAdm hok hs
    | false =>
      rw [pm_get_of (pm_mem_of hf) hf]
      exact switchSym_branch hef (Set.subset_union_right.trans hsub) hbf hA hAdm hok hs
  · simp [Statement.substFallback] at hfb
  · obtain ⟨c, rfl, -⟩ := hl
    left
    rw [substLitBranches_mem']
    cases c
    · exact pm_mem_of hf
    · exact pm_mem_of ht

end BorrowCheck.BL.RulesI
