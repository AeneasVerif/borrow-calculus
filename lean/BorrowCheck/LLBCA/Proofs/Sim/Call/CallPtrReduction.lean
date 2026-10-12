module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FreshBelow
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.FrozenForgetTransport
public import BorrowCheck.BC.Proofs.Callable
public import BorrowCheck.BC.Proofs.DeepTF.SubstEmpty
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Body.Operations.BodyPathWellFormed

@[expose] public section

/-!
# The BC side of the reduction of `Eval-CallPtr` to `Eval-Call`

`Eval-CallPtr-Body-Return` runs the callee in `Γ₀ = Γ.freshBelow γ`, with the `∅`
lifetimes of the instantiation of the function pointer replaced by `γ`. This file
collects the BC facts which carry the premises of BC `Eval-CallPtr` in `Γ` over to
the premises of BC `Eval-Call` in `Γ₀`.
-/

namespace BorrowCheck.LLBCA.Call

open BorrowCheck.LLBCA.FrozenForget

/-- Ending nothing but the lifetimes dead in `Γ` sends `Γ` into `Γ.freshBelow γ`. -/
theorem freshBelow_morphism {Γ : BC.LftCtx} {γ : Lifetime} :
    LftMorphism Γ.killOpt Γ (Γ.freshBelow γ) := by
  have hdead : ∀ {α}, BC.LftDead Γ α → BC.LftDead (Γ.freshBelow γ) (Γ.killOpt α) := by
    intro α hd
    cases hd with
    | mem hn => rw [BC.LftCtx.killOpt, if_neg (show ¬ BC.LftLive Γ _ from hn)]; exact .empty
    | empty => exact .empty
  have hle : ∀ {α β}, BC.LftLe Γ α β →
      BC.LftDead Γ α ∨ BC.LftLe (Γ.freshBelow γ) α β := by
    intro α β h
    induction h with
    | refl he => exact Or.inr (.refl he)
    | assum hc => exact Or.inr (.assum (Finset.mem_union_left _ hc))
    | trans h₁ _ ih₁ ih₂ =>
        rcases ih₁ with hd | h₁'
        · exact Or.inl hd
        · rcases ih₂ with hd | h₂'
          · exact Or.inl (hd.leDead h₁)
          · exact Or.inr (.trans h₁' h₂')
    | deadLe hd => exact Or.inl hd
  refine ⟨rfl, ?_, hdead⟩
  intro α β h
  rcases hle h with hd | h'
  · exact .deadLe (hdead hd)
  · cases α with
    | none => exact .deadLe .empty
    | some a =>
        by_cases ha : BC.LftLive Γ a
        · cases β with
          | none => exact absurd ((BC.LftDead.empty).leDead h) (by
              intro hd
              cases hd with
              | mem hn => exact hn ha)
          | some b =>
              by_cases hb : BC.LftLive Γ b
              · rw [BC.LftCtx.killOpt, if_pos ha, BC.LftCtx.killOpt, if_pos hb]
                exact h'
              · exact absurd ((BC.LftDead.mem hb).leDead h) (by
                  intro hd
                  cases hd with
                  | mem hn => exact hn ha)
        · exact .deadLe (hdead (.mem ha))

private theorem killRels_self_of {Ξ : BC.LftCtx} {τs : List BC.Value}
    (h : ∀ τ ∈ τs, BC.KillRel Ξ τ τ) : BC.KillRels Ξ τs τs := by
  induction τs with
  | nil => trivial
  | cons τ τs ih =>
      exact ⟨h τ (by simp), ih (fun υ hυ => h υ (by simp [hυ]))⟩

/-- Valid lifetimes are fixed by ending the lifetimes dead in `Γ`. -/
theorem allValid_killRel {Γ : BC.LftCtx} {τ : BC.Value}
    (h : τ.AllValidLifetimes Γ) : BC.KillRel Γ τ τ := by
  have hopt : ∀ {α}, BC.LftLiveOpt Γ α → α = Γ.killOpt α := by
    intro α hα
    cases α with
    | none => rfl
    | some a => rw [BC.LftCtx.killOpt, if_pos (show BC.LftLive Γ a from hα)]
  have hmap : ∀ {αs : List (Option Lifetime)},
      (∀ α ∈ αs, BC.LftLiveOpt Γ α) → αs = αs.map Γ.killOpt := by
    intro αs hf
    calc
      αs = αs.map id := by simp
      _ = αs.map Γ.killOpt := List.map_congr_left (fun α hα => hopt (hf α hα))
  induction τ using BC.Value.induct with
  | lit | var | bot => rfl
  | symbolic s l => exact ⟨rfl, rfl⟩
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      rw [BC.Value.AllValidLifetimes] at h
      exact ⟨rfl, ih₀ h.1, ih₁ h.2⟩
  | tuple τs ih =>
      rw [BC.Value.AllValidLifetimes, BC.Values.allValid_iff] at h
      exact killRels_self_of (fun τ hτ => ih τ hτ (h τ hτ))
  | fnPtr τs τ ihs ih =>
      rw [BC.Value.AllValidLifetimes, BC.Values.allValid_iff] at h
      exact ⟨killRels_self_of (fun τ hτ => ihs τ hτ (h.1 τ hτ)), ih h.2⟩
  | mutBorrow α τ_p τ_c ihp ihc =>
      rw [BC.Value.AllValidLifetimes] at h
      exact ⟨hopt h.1, ihp h.2.1, ihc h.2.2⟩
  | shrBorrow α τ ih | mutLoan α τ ih | shrLoan α τ ih =>
      rw [BC.Value.AllValidLifetimes] at h
      exact ⟨hopt h.1, ih h.2⟩
  | resLoan α p c β f ihp ihc ihf =>
      simp only [BC.Value.AllValidLifetimes] at h
      exact ⟨hopt h.1, hopt h.2.1, ihp h.2.2.1, ihc h.2.2.2.1, ihf h.2.2.2.2⟩
  | resBorrow α p β f ihp ihf =>
      simp only [BC.Value.AllValidLifetimes] at h
      exact ⟨hopt h.1, hopt h.2.1, ihp h.2.2.1, ihf h.2.2.2⟩
  | box τ ih =>
      rw [BC.Value.AllValidLifetimes] at h
      exact ih h
  | adt T αs τs ih =>
      rw [BC.Value.AllValidLifetimes, BC.Values.allValid_iff] at h
      exact ⟨rfl, hmap h.1, killRels_self_of (fun τ hτ => ih τ hτ (h.2 τ hτ))⟩
  | cons T n τs υs ihτ ihυ =>
      rw [BC.Value.AllValidLifetimes, BC.Values.allValid_iff] at h
      exact ⟨rfl, rfl, rfl, killRels_self_of (fun υ hυ => ihυ υ hυ (h υ hυ))⟩

/-- Subtyping between types valid in `Γ` carries over to `Γ.freshBelow γ`. -/
theorem Subtype.freshBelow {D : BC.DeclCtx} (hD : D.WellFormed) {Δ : BC.TyVarCtx}
    {Γ : BC.LftCtx} {γ : Lifetime} {a b : BC.Value}
    (h : BC.Subtype D Δ Γ ∅ a b) (hwa : a.WellFormed D Δ) (hwb : b.WellFormed D Δ)
    (hva : a.AllValidLifetimes Γ) (hvb : b.AllValidLifetimes Γ) :
    BC.Subtype D Δ (Γ.freshBelow γ) ∅ a b := by
  simpa only [Finset.image_empty] using
    subtype_morphism hD h _ freshBelow_morphism hwa hwb hwa hwb
      (allValid_killRel hva) (allValid_killRel hvb)

/-- Forgettability of a type valid in `Γ` carries over to `Γ.freshBelow γ`. -/
theorem Forgettable.freshBelow {D : BC.DeclCtx} (hD : D.WellFormed) {Δ : BC.TyVarCtx}
    {Γ : BC.LftCtx} {γ : Lifetime} {inside : Bool} {τ : BC.Value}
    (h : BC.Forgettable D Δ Γ ∅ inside τ) (hw : τ.WellFormed D Δ)
    (hv : τ.AllValidLifetimes Γ) :
    BC.Forgettable D Δ (Γ.freshBelow γ) ∅ inside τ := by
  simpa only [Finset.image_empty] using
    forgettable_morphism hD h _ freshBelow_morphism hw hw (allValid_killRel hv)

/-- Inversion of BC subtyping between two function-pointer types. -/
theorem Subtype.fnPtr_inv {D : BC.DeclCtx} (hD : D.WellFormed) {Δ : BC.TyVarCtx}
    {Γ : BC.LftCtx} {Α : BC.LftSet} {ins τs : List BC.Value} {out τ : BC.Value}
    (h : BC.Subtype D Δ Γ Α (.fnPtr ins out) (.fnPtr τs τ))
    (hw : (BC.Value.fnPtr ins out).WellFormed D Δ) :
    ∃ hlen : ins.length = τs.length,
      (∀ k (hk : k < ins.length), BC.Subtype D Δ Γ ∅ τs[k] ins[k]) ∧
      BC.Subtype D Δ Γ ∅ out τ := by
  have htf := BC.Subtype.toTransFree hD hw h
  cases htf with
  | refl he =>
      injection he with hins hout
      subst hins hout
      exact ⟨rfl, fun k _ => .refl rfl, .refl rfl⟩
  | fnPtr h₀ h₁ hlen hin hout =>
      injection h₀ with h₀a h₀b
      injection h₁ with h₁a h₁b
      subst h₀a h₀b h₁a h₁b
      exact ⟨hlen, hin, hout⟩
  | literalValue h₀ _ | symbolicElim h₀ _ | symbolicSubtype h₀ _ _ | ifThenElse h₀ _ _ _
  | symbolicLeft h₀ _ | mutBorrow h₀ _ _ _ _ | shrBorrow h₀ _ _ _ | mutLoan h₀ _ _ _
  | shrLoan h₀ _ _ _ | resLoan h₀ _ _ _ _ _ _ | resBorrow h₀ _ _ _ _ _
  | resLoanLeft h₀ _ _ _ _ _ _ | resBorrowLeft h₀ _ _ | shrLoanSubsumed h₀ _ _ _ _
  | box h₀ _ _ | tuple h₀ _ _ _ | mutLoanDeadLeft h₀ _ _ _ | shrLoanDeadLeft h₀ _ _ _
  | adt h₀ _ _ _ _ _ _ | cons h₀ _ _ _ _ _ | consAdt h₀ _ _ _ _ _ _ _ _ _
  | adtStruct h₀ _ _ _ _ _ _ _ _ _ | adtStructAdt h₀ _ _ _ _ _ _ _ _ =>
      cases h₀
  | resLoanRight h₁ _ _ _ _ | resBorrowRight h₁ _ | bot _ h₁ _ _ | mutLoanRight _ h₁ _ _
  | mutLoanSame _ h₁ _ | shrLoanRight _ h₁ _ =>
      cases h₁

/-- A lifetime map sending valid lifetimes to live ones makes valid types live. -/
theorem allValid_mapOpt_allLive {Γ : BC.LftCtx}
    {g : Option Lifetime → Option Lifetime}
    (hg : ∀ α, BC.LftLiveOpt Γ α → BC.LftLiveNonempty Γ (g α)) :
    ∀ (τ : BC.Value), τ.AllValidLifetimes Γ → (τ.mapOptLifetimes g).AllLiveLifetimes Γ := by
  intro τ
  induction τ using BC.Value.induct with
  | lit => intro _; simp only [BC.Value.mapOptLifetimes, BC.Value.AllLiveLifetimes]
  | var => intro _; simp only [BC.Value.mapOptLifetimes, BC.Value.AllLiveLifetimes]
  | tuple τs ih =>
      intro h
      simp only [BC.Value.mapOptLifetimes, BC.Value.AllValidLifetimes,
        BC.Value.AllLiveLifetimes] at h ⊢
      rw [BC.Values.allValid_iff] at h
      rw [BC.Values.allLive_iff]
      intro τ hτ
      obtain ⟨σ, hσ, rfl⟩ := List.mem_map.mp hτ
      exact ih σ hσ (h σ hσ)
  | mutBorrow α τ_p τ_c ihp ihc =>
      intro h
      simp only [BC.Value.mapOptLifetimes, BC.Value.AllValidLifetimes,
        BC.Value.AllLiveLifetimes] at h ⊢
      exact ⟨hg _ h.1, ihp h.2.1, ihc h.2.2⟩
  | shrBorrow α τ ih | mutLoan α τ ih | shrLoan α τ ih =>
      intro h
      simp only [BC.Value.mapOptLifetimes, BC.Value.AllValidLifetimes,
        BC.Value.AllLiveLifetimes] at h ⊢
      exact ⟨hg _ h.1, ih h.2⟩
  | resLoan α τ_p τ_c β τ_f ihp ihc ihf =>
      intro h
      simp only [BC.Value.mapOptLifetimes, BC.Value.AllValidLifetimes,
        BC.Value.AllLiveLifetimes] at h ⊢
      exact ⟨hg _ h.1, hg _ h.2.1, ihp h.2.2.1, ihc h.2.2.2.1, ihf h.2.2.2.2⟩
  | resBorrow α τ_p β τ_f ihp ihf =>
      intro h
      simp only [BC.Value.mapOptLifetimes, BC.Value.AllValidLifetimes,
        BC.Value.AllLiveLifetimes] at h ⊢
      exact ⟨hg _ h.1, hg _ h.2.1, ihp h.2.2.1, ihf h.2.2.2⟩
  | box τ ih =>
      intro h
      simp only [BC.Value.mapOptLifetimes, BC.Value.AllValidLifetimes,
        BC.Value.AllLiveLifetimes] at h ⊢
      exact ih h
  | adt T αs τs ih =>
      intro h
      simp only [BC.Value.mapOptLifetimes, BC.Value.AllValidLifetimes,
        BC.Value.AllLiveLifetimes] at h ⊢
      rw [BC.Values.allValid_iff] at h
      rw [BC.Values.allLive_iff]
      refine ⟨fun α hα => ?_, fun τ hτ => ?_⟩
      · obtain ⟨β, hβ, rfl⟩ := List.mem_map.mp hα
        exact hg _ (h.1 β hβ)
      · obtain ⟨σ, hσ, rfl⟩ := List.mem_map.mp hτ
        exact ih σ hσ (h.2 σ hσ)
  | cons T n τs υs _ ihυ =>
      intro h
      simp only [BC.Value.mapOptLifetimes, BC.Value.AllValidLifetimes,
        BC.Value.AllLiveLifetimes] at h ⊢
      rw [BC.Values.allValid_iff] at h
      rw [BC.Values.allLive_iff]
      intro υ hυ
      obtain ⟨σ, hσ, rfl⟩ := List.mem_map.mp hυ
      exact ihυ σ hσ (h σ hσ)
  | bot => intro _; simp only [BC.Value.mapOptLifetimes, BC.Value.AllLiveLifetimes]
  | fnPtr τs τ ihs ih =>
      intro h
      simp only [BC.Value.mapOptLifetimes, BC.Value.AllValidLifetimes,
        BC.Value.AllLiveLifetimes] at h ⊢
      rw [BC.Values.allValid_iff] at h
      rw [BC.Values.allLive_iff]
      refine ⟨fun τ' hτ' => ?_, ih h.2⟩
      obtain ⟨σ, hσ, rfl⟩ := List.mem_map.mp hτ'
      exact ihs σ hσ (h.1 σ hσ)
  | symbolic => intro _; simp only [BC.Value.mapOptLifetimes, BC.Value.AllLiveLifetimes]
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro h
      simp only [BC.Value.mapOptLifetimes, BC.Value.AllValidLifetimes,
        BC.Value.AllLiveLifetimes] at h ⊢
      exact ⟨ih₀ h.1, ih₁ h.2⟩

/-- `∅ ↦ γ` sends valid lifetimes to live ones when `γ` is live. -/
theorem LftLiveOpt.substEmpty {Γ : BC.LftCtx} {γ : Lifetime} (hγ : BC.LftLive Γ γ) :
    ∀ α, BC.LftLiveOpt Γ α →
      BC.LftLiveNonempty Γ ((fun α => some (BC.Lifetime.substEmpty γ α)) α)
  | none, _ => hγ
  | some _, h => h

/-- `∅ ↦ γ` turns a type valid in `Γ` into a type live in `Γ`. -/
theorem Value.allLive_substEmpty {Γ : BC.LftCtx} {γ : Lifetime} (hγ : BC.LftLive Γ γ)
    {τ : BC.Value} (h : τ.AllValidLifetimes Γ) : (τ.substEmpty γ).AllLiveLifetimes Γ :=
  allValid_mapOpt_allLive (LftLiveOpt.substEmpty hγ) τ h

/-- `∅ ↦ γ` preserves well-formedness. -/
theorem Value.wellFormed_substEmpty {D : BC.DeclCtx} (hD : D.WellFormed) {Δ : BC.TyVarCtx}
    {γ : Lifetime} {τ : BC.Value} (h : τ.WellFormed D Δ) :
    (τ.substEmpty γ).WellFormed D Δ :=
  (BC.Compat.wellFormed_iff hD (BC.Value.compat_mapOptLifetimes hD _ h)).mp h

/-- `∅ ↦ γ` turns a type callable when `∅` is considered live into a callable type. -/
theorem Value.callable_substEmpty {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {γ : Lifetime} (hγ : BC.LftLive Γ γ) {τ : BC.Value}
    (h : τ.CallableAt D Δ (BC.LftLiveOpt Γ)) :
    (τ.substEmpty γ).Callable D Δ Γ :=
  BC.Value.CallableAt.mapOpt (LftLiveOpt.substEmpty hγ) τ h

/-- In `Γ.freshBelow γ`, mapping `∅ ↦ γ` preserves the order between valid
    lifetimes: `γ` lies below every live lifetime. -/
theorem LftLe.substEmpty_freshBelow {Γ : BC.LftCtx} {γ : Lifetime}
    {a b : Option Lifetime} (hle : BC.LftLe (Γ.freshBelow γ) a b)
    (ha : BC.LftLiveOpt (Γ.freshBelow γ) a) (hb : BC.LftLiveOpt (Γ.freshBelow γ) b) :
    BC.LftLe (Γ.freshBelow γ) (some (BC.Lifetime.substEmpty γ a))
      (some (BC.Lifetime.substEmpty γ b)) := by
  have hbelow : ∀ {l : Lifetime}, BC.LftLive (Γ.freshBelow γ) l →
      BC.LftLe (Γ.freshBelow γ) (some γ) (some l) := by
    intro l hl
    rcases Finset.mem_insert.mp hl with rfl | hl
    · exact .refl rfl
    · exact .assum (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨l, hl, rfl⟩))
  have hnotle : ∀ {l : Lifetime}, BC.LftLive (Γ.freshBelow γ) l →
      ¬ BC.LftLe (Γ.freshBelow γ) (some l) none := by
    intro l hl h
    cases (BC.LftDead.empty).leDead h with
    | mem hn => exact hn hl
  cases a with
  | none =>
      cases b with
      | none => exact .refl rfl
      | some l => exact hbelow hb
  | some l =>
      cases b with
      | none => exact absurd hle (hnotle ha)
      | some m => exact hle

/-- Instantiating a bound lifetime commutes with any map of the arguments. -/
theorem FunDecl.lftArg_map_of_mem {f_d : BC.FunDecl} {αs : List (Option Lifetime)}
    {x : Lifetime} (g : Option Lifetime → Option Lifetime) (hx : x ∈ f_d.lifetimes)
    (hlen : αs.length = f_d.lifetimes.length) :
    f_d.binders.lftArg (αs.map g) x = g (f_d.binders.lftArg αs x) := by
  simp only [BC.TypeDecl.lftArg, BC.FunDecl.binders, List.findIdx?_map, Function.comp_def]
  cases h : f_d.lifetimes.findIdx? (fun β => decide (β = x)) with
  | none =>
      exact absurd (List.findIdx?_eq_none_iff.mp h x hx) (by simp)
  | some i =>
      have hi : i < αs.length := by
        rw [hlen]
        exact (List.findIdx?_eq_some_iff_getElem.mp h).1
      simp only [List.getElem?_map, List.getElem?_eq_getElem hi, Option.map_some,
        Option.getD_some]

private theorem lftArg_liveOpt {Γ : BC.LftCtx} {T_d : BC.TypeDecl}
    {αs : List (Option Lifetime)} (h : ∀ α ∈ αs, BC.LftLiveOpt Γ α) (x : Lifetime) :
    BC.LftLiveOpt Γ (T_d.lftArg αs x) := by
  unfold BC.TypeDecl.lftArg
  cases T_d.lifetimes.findIdx? (fun b => b.name = x) with
  | none => trivial
  | some i =>
      show BC.LftLiveOpt Γ (αs[i]?.getD none)
      cases hget : αs[i]? with
      | none => trivial
      | some α => exact h α (List.mem_of_getElem? hget)

/-- The lifetime constraints of `f` hold in `Γ.freshBelow γ` for the instantiation
    `αs[∅ ↦ γ]`, in the form of the premise of BC `Eval-Call`. -/
theorem callPtr_constraints {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {γ : Lifetime}
    {f : String} {αs : List (Option Lifetime)} {τs_v : List BC.Value} {τ_fn : BC.Value}
    (hwfv : (Value.fnPtr f αs τs_v τ_fn).WellFormed D Δ (Γ.freshBelow γ) ∅)
    (hvalid : (Value.fnPtr f αs τs_v τ_fn).AllValidLifetimes (Γ.freshBelow γ))
    {f_d : BC.FunDecl} (hdecl : D.HasFunDecl f f_d) (hwf : f_d.WellFormed D) :
    ∀ c ∈ f_d.lifetimeConstraints,
      BC.LftLe (Γ.freshBelow γ) (f_d.lftSubst (αs.map (BC.Lifetime.substEmpty γ)) c.shorter)
        (f_d.lftSubst (αs.map (BC.Lifetime.substEmpty γ)) c.longer) := by
  obtain ⟨f_d', hdecl', hlenα, -, -, -, -, -, hsat, -⟩ := hwfv
  obtain rfl := hdecl.unique hdecl'
  intro c hc
  have hbound := hwf.validLftCtx c hc
  have hle := BC.FunDecl.satisfies_sig_iff.mp hsat c hc
  have hαs : ∀ α ∈ αs, BC.LftLiveOpt (Γ.freshBelow γ) α := hvalid.1
  have hmap := LftLe.substEmpty_freshBelow hle (lftArg_liveOpt hαs _) (lftArg_liveOpt hαs _)
  have hcomp : (αs.map (BC.Lifetime.substEmpty γ)).map some =
      αs.map (fun α => some (BC.Lifetime.substEmpty γ α)) := by
    simp only [List.map_map, Function.comp_def]
  rw [BC.FunDecl.lftSubst_eq_lftArg, BC.FunDecl.lftSubst_eq_lftArg, hcomp,
    FunDecl.lftArg_map_of_mem _ hbound.1 hlenα,
    FunDecl.lftArg_map_of_mem _ hbound.2 hlenα]
  exact hmap

/-- Reading a valid value gives a valid value. -/
theorem read_allValid {Γ : BC.LftCtx} {τ τ' : BC.Value} {Pi : BC.PathElems}
    (h : BC.Read τ Pi τ') : τ.AllValidLifetimes Γ → τ'.AllValidLifetimes Γ := by
  induction h with
  | base hp he => subst he; exact id
  | derefBox hv hp hs ih => subst hv; simpa only [BC.Value.AllValidLifetimes] using ih
  | derefMutBorrow hv hp hs ih =>
      subst hv
      intro hw
      simp only [BC.Value.AllValidLifetimes] at hw
      exact ih hw.2.2
  | derefShrBorrow hv hp hs ih =>
      subst hv
      intro hw
      simp only [BC.Value.AllValidLifetimes] at hw
      exact ih hw.2
  | mutLoan hv hp hs ih =>
      subst hv
      intro hw
      simp only [BC.Value.AllValidLifetimes] at hw
      exact ih hw.2
  | shrLoan hv hp hs ih =>
      subst hv
      intro hw
      simp only [BC.Value.AllValidLifetimes] at hw
      exact ih hw.2
  | resLoan hv hp hs ih =>
      subst hv
      intro hw
      simp only [BC.Value.AllValidLifetimes] at hw
      exact ih hw.2.2.2.1
  | fieldTuple hv hg hp hs ih =>
      subst hv
      intro hw
      rw [BC.Value.AllValidLifetimes, BC.Values.allValid_iff] at hw
      exact ih (hw _ (List.mem_of_getElem? hg))
  | fieldCons hv hg hp hs ih =>
      subst hv
      intro hw
      rw [BC.Value.AllValidLifetimes, BC.Values.allValid_iff] at hw
      exact ih (hw _ (List.mem_of_getElem? hg))

/-- A value accessed in a valid environment is valid. -/
theorem envAccess_allValid {Γ Γ' : BC.LftCtx} {Ω : BC.Env} {p : BC.Place} {k : BC.Capa}
    {τ : BC.Value} {π : BC.Path} (hΩ : BC.Env.AllValidLifetimes Γ Ω)
    (h : BC.EnvAccess Γ' Ω p k τ π) : τ.AllValidLifetimes Γ := by
  cases envAccess_read h with
  | @base τ₀ hl hr =>
      apply read_allValid hr
      cases hg : Ω.bindings[π.pos]? with
      | none => simp only [BC.Env.lookup, hg, Option.map_none, reduceCtorEq] at hl
      | some q =>
          have he : q.2 = τ₀ := by
            simpa only [BC.Env.lookup, hg, Option.map_some, Option.some.injEq] using hl
          exact he ▸ hΩ q (List.mem_of_getElem? hg)

/-- A copy of a valid value is valid. -/
theorem copy_allValid {Γ : BC.LftCtx} {Δ : BC.TyVarCtx} {τ τ' : BC.Value}
    (h : BC.Copy Δ τ τ') : τ.AllValidLifetimes Γ → τ'.AllValidLifetimes Γ := by
  induction h with
  | lit hv hv' | var hv hv' _ | shrBorrow hv hv' | symbolic hv hv' | fnPtr hv hv' =>
      subst hv hv'
      exact id
  | tuple hv hv' hlen _ ih =>
      subst hv hv'
      intro hw
      rw [BC.Value.AllValidLifetimes, BC.Values.allValid_iff] at hw ⊢
      intro τ hτ
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hτ
      exact ih i (by omega) (hw _ (List.getElem_mem _))
  | shrLoan hv _ ih =>
      subst hv
      intro hw
      exact ih hw.2
  | ifThenElse hv hv' _ _ ih₀ ih₁ =>
      subst hv hv'
      intro hw
      exact ⟨ih₀ hw.1, ih₁ hw.2⟩

/-- An operand evaluated in a valid environment has a valid value. -/
theorem evalOp_value_allValid {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx} :
    ∀ {Ω : BC.Env} {op : BC.Operand} {τ : BC.Value} {Ω' : BC.Env},
      BC.EvalOp D Δ Γ Ω op τ Ω' → BC.Env.AllValidLifetimes Γ Ω →
        τ.AllValidLifetimes Γ := by
  intro Ω op τ Ω' h
  induction h with
  | move hop hacc hm hw =>
      intro hΩ
      exact envAccess_allValid hΩ hacc
  | copy hop hacc hc hΩ' =>
      intro hΩ
      exact copy_allValid hc (envAccess_allValid hΩ hacc)
  | lit hop hτ hΩ' =>
      intro _
      subst hτ
      trivial
  | literalValue hop hτ hΩ' =>
      intro _
      subst hτ
      trivial
  | tuple hop hτ henvs h0 hlast htypes hsteps ih =>
      intro hΩ
      rename_i Ωs
      subst hτ
      have hvalid : ∀ i (hi : i < Ωs.length), BC.Env.AllValidLifetimes Γ Ωs[i] := by
        intro i
        induction i with
        | zero => intro _; simpa [h0] using hΩ
        | succ i ihi =>
            intro hi
            exact (BC.EvalOp.freshBelow (γ := ⟨""⟩) (hsteps i (by omega))
              (ihi (by omega))).2
      rw [BC.Value.AllValidLifetimes, BC.Values.allValid_iff]
      intro τ hτ
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hτ
      exact ih i (by omega) (hvalid i (by omega))
  | cons hop hτ hdecl hn hlα hlτ hαs hwτ henvs h0 hlast htypes hsteps hf hlenf hcompat ih =>
      intro hΩ
      rename_i Ωs _
      subst hτ
      have hvalid : ∀ i (hi : i < Ωs.length), BC.Env.AllValidLifetimes Γ Ωs[i] := by
        intro i
        induction i with
        | zero => intro _; simpa [h0] using hΩ
        | succ i ihi =>
            intro hi
            exact (BC.EvalOp.freshBelow (γ := ⟨""⟩) (hsteps i (by omega))
              (ihi (by omega))).2
      rw [BC.Value.AllValidLifetimes, BC.Values.allValid_iff]
      intro τ hτ
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hτ
      exact ih i (by omega) (hvalid i (by omega))

/-- A callable type has valid lifetimes. -/
theorem Value.CallableAt.allValid {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {live : Option Lifetime → Prop}
    (hlive : ∀ α, live α → BC.LftLiveOpt Γ α) :
    ∀ τ : BC.Value, τ.CallableAt D Δ live → τ.AllValidLifetimes Γ := by
  intro τ
  induction τ using BC.Value.induct with
  | lit | var | bot | symbolic =>
      intro _
      simp only [BC.Value.AllValidLifetimes]
  | tuple τs ih =>
      intro h
      simp only [BC.Value.CallableAt] at h
      rw [BC.Value.AllValidLifetimes, BC.Values.allValid_iff]
      exact fun τ hτ => ih τ hτ (h τ hτ)
  | mutBorrow α τ_p τ_c ihp ihc =>
      intro h
      simp only [BC.Value.CallableAt] at h
      exact ⟨hlive _ h.1, ihp h.2.1, ihc h.2.2⟩
  | shrBorrow α τ ih =>
      intro h
      simp only [BC.Value.CallableAt] at h
      exact ⟨hlive _ h.1, ih h.2⟩
  | mutLoan | shrLoan | resLoan | resBorrow | ifThenElse =>
      intro h
      simp only [BC.Value.CallableAt] at h
  | box τ ih =>
      intro h
      simp only [BC.Value.CallableAt] at h
      exact ih h
  | adt T αs τs ih =>
      intro h
      simp only [BC.Value.CallableAt] at h
      obtain ⟨_, _, _, hαs, hτs⟩ := h
      rw [BC.Value.AllValidLifetimes, BC.Values.allValid_iff]
      exact ⟨fun α hα => hlive α (hαs α hα), fun τ hτ => ih τ hτ (hτs τ hτ)⟩
  | cons T n τs υs _ ihυ =>
      intro h
      simp only [BC.Value.CallableAt] at h
      rw [BC.Value.AllValidLifetimes, BC.Values.allValid_iff]
      exact fun υ hυ => ihυ υ hυ (h υ hυ)
  | fnPtr τs τ ihs ih =>
      intro h
      simp only [BC.Value.CallableAt] at h
      rw [BC.Value.AllValidLifetimes, BC.Values.allValid_iff]
      exact ⟨fun τ' hτ' => ihs τ' hτ' (h.1 τ' hτ'), ih h.2⟩

/-- A callable type has valid lifetimes. -/
theorem Value.Callable.allValid {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {τ : BC.Value} (h : τ.Callable D Δ Γ) : τ.AllValidLifetimes Γ :=
  Value.CallableAt.allValid (fun _ hα => BC.LftLiveNonempty.liveOpt hα) τ h

/-- Writing along a path does not depend on the written value. -/
theorem write_exists {v a b o : BC.Value} {P : BC.PathElems} (h : BC.Write v P a o) :
    ∃ o', BC.Write v P b o' := by
  induction h with
  | base hp _ => exact ⟨b, .base hp rfl⟩
  | derefBox hv hp _ _ ih =>
      obtain ⟨o', h'⟩ := ih
      exact ⟨_, .derefBox hv hp rfl h'⟩
  | derefMutBorrow hv hp _ _ ih =>
      obtain ⟨o', h'⟩ := ih
      exact ⟨_, .derefMutBorrow hv hp rfl h'⟩
  | mutLoan hv hp _ _ ih =>
      obtain ⟨o', h'⟩ := ih
      exact ⟨_, .mutLoan hv hp rfl h'⟩
  | derefShrBorrow hv hp _ _ ih =>
      obtain ⟨o', h'⟩ := ih
      exact ⟨_, .derefShrBorrow hv hp rfl h'⟩
  | shrLoan hv hp _ _ ih =>
      obtain ⟨o', h'⟩ := ih
      exact ⟨_, .shrLoan hv hp rfl h'⟩
  | resLoan hv hp _ _ ih =>
      obtain ⟨o', h'⟩ := ih
      exact ⟨_, .resLoan hv hp rfl h'⟩
  | fieldTuple hv hg hp _ _ ih =>
      obtain ⟨o', h'⟩ := ih
      exact ⟨_, .fieldTuple hv hg hp rfl h'⟩
  | fieldCons hv hg hp _ _ ih =>
      obtain ⟨o', h'⟩ := ih
      exact ⟨_, .fieldCons hv hg hp rfl h'⟩

/-- Writing at an environment path does not depend on the written value. -/
theorem envWrite_exists {Ω Ω' : BC.Env} {π : BC.Path} {a : BC.Value} (b : BC.Value)
    (h : BC.EnvWrite Ω π a Ω') : ∃ Ω'', BC.EnvWrite Ω π b Ω'' := by
  cases h with
  | base hl hw _ =>
      obtain ⟨o', h'⟩ := write_exists (b := b) hw
      exact ⟨_, .base hl h' rfl⟩

/-- Writing related values at the same path gives related values. -/
theorem write_subtype_congr {D : BC.DeclCtx} (hD : D.WellFormed) {Δ : BC.TyVarCtx}
    {Γ : BC.LftCtx} {a b : BC.Value}
    (hab : ∀ Α, BC.Subtype D Δ Γ Α a b) :
    ∀ {v o o' : BC.Value} {P : BC.PathElems}, BC.Write v P a o → BC.Write v P b o' →
      o.WellFormed D Δ → ∀ Α, BC.Subtype D Δ Γ Α o o' := by
  intro v o o' P hw₁ hw₂
  induction hw₁ generalizing o' with
  | base hp ho =>
      subst hp ho
      cases hw₂ with
      | base _ ho' =>
          subst ho'
          intro _ Α
          exact hab Α
      | derefBox _ hp' _ _ | derefMutBorrow _ hp' _ _ | mutLoan _ hp' _ _
      | derefShrBorrow _ hp' _ _ | shrLoan _ hp' _ _ | resLoan _ hp' _ _
      | fieldTuple _ _ hp' _ _ | fieldCons _ _ hp' _ _ => cases hp'
  | derefBox hv hp ho hinner ih =>
      cases hw₂ with
      | derefBox hv' hp' ho' hinner' =>
            subst hv hp ho
            injection hv' with hτ
            injection hp' with _ hPi
            subst hτ hPi ho'
            intro hwo Α
            simp only [BC.Value.WellFormed] at hwo
            exact .box rfl rfl (ih hab hinner' hwo Α)
      | base hp' _ =>
          subst hp
          cases hp'
      | derefMutBorrow hv' _ _ _
      | mutLoan hv' _ _ _
      | derefShrBorrow hv' _ _ _
      | shrLoan hv' _ _ _
      | resLoan hv' _ _ _
      | fieldTuple hv' _ _ _ _
      | fieldCons hv' _ _ _ _ =>
          subst hv
          cases hv'
  | derefMutBorrow hv hp ho hinner ih =>
      cases hw₂ with
      | derefMutBorrow hv' hp' ho' hinner' =>
            subst hv hp ho
            injection hv' with hα hτp hτc
            injection hp' with _ hPi
            subst hα hτp hτc hPi ho'
            intro hwo Α
            simp only [BC.Value.WellFormed] at hwo
            exact .mutBorrow rfl rfl (.refl rfl) (.refl rfl) (ih hab hinner' hwo.2.2 _)
      | base hp' _ =>
          subst hp
          cases hp'
      | derefBox hv' _ _ _
      | mutLoan hv' _ _ _
      | derefShrBorrow hv' _ _ _
      | shrLoan hv' _ _ _
      | resLoan hv' _ _ _
      | fieldTuple hv' _ _ _ _
      | fieldCons hv' _ _ _ _ =>
          subst hv
          cases hv'
  | mutLoan hv hp ho hinner ih =>
      cases hw₂ with
      | mutLoan hv' hp' ho' hinner' =>
            subst hv hp ho
            injection hv' with hα hτ
            injection hp' with _ hPi
            subst hα hτ hPi ho'
            intro hwo Α
            simp only [BC.Value.WellFormed] at hwo
            exact .mutLoan rfl rfl (.refl rfl) (ih hab hinner' hwo Α)
      | base hp' _ =>
          subst hp
          cases hp'
      | derefBox hv' _ _ _
      | derefMutBorrow hv' _ _ _
      | derefShrBorrow hv' _ _ _
      | shrLoan hv' _ _ _
      | resLoan hv' _ _ _
      | fieldTuple hv' _ _ _ _
      | fieldCons hv' _ _ _ _ =>
          subst hv
          cases hv'
  | derefShrBorrow hv hp ho hinner ih =>
      cases hw₂ with
      | derefShrBorrow hv' hp' ho' hinner' =>
            subst hv hp ho
            injection hv' with hα hτ
            injection hp' with _ hPi
            subst hα hτ hPi ho'
            intro hwo Α
            simp only [BC.Value.WellFormed] at hwo
            exact .shrBorrow rfl rfl (.refl rfl) (BC.Subtype.toShared hD (ih hab hinner' hwo ∅) hwo)
      | base hp' _ =>
          subst hp
          cases hp'
      | derefBox hv' _ _ _
      | derefMutBorrow hv' _ _ _
      | mutLoan hv' _ _ _
      | shrLoan hv' _ _ _
      | resLoan hv' _ _ _
      | fieldTuple hv' _ _ _ _
      | fieldCons hv' _ _ _ _ =>
          subst hv
          cases hv'
  | shrLoan hv hp ho hinner ih =>
      cases hw₂ with
      | shrLoan hv' hp' ho' hinner' =>
            subst hv hp ho
            injection hv' with hα hτ
            injection hp' with _ hPi
            subst hα hτ hPi ho'
            intro hwo Α
            simp only [BC.Value.WellFormed] at hwo
            exact .shrLoan rfl rfl (.refl rfl) (ih hab hinner' hwo _)
      | base hp' _ =>
          subst hp
          cases hp'
      | derefBox hv' _ _ _
      | derefMutBorrow hv' _ _ _
      | mutLoan hv' _ _ _
      | derefShrBorrow hv' _ _ _
      | resLoan hv' _ _ _
      | fieldTuple hv' _ _ _ _
      | fieldCons hv' _ _ _ _ =>
          subst hv
          cases hv'
  | resLoan hv hp ho hinner ih =>
      cases hw₂ with
      | resLoan hv' hp' ho' hinner' =>
            subst hv hp ho
            injection hv' with hα hτp hτc hβ hτf
            injection hp' with _ hPi
            subst hα hτp hτc hβ hτf hPi ho'
            intro hwo Α
            exact .resLoan rfl rfl (.refl rfl) (.refl rfl) (.refl rfl)
              (ih hab hinner' (BC.Value.WellFormed.resLoan_iff.mp hwo).2.2.2.1 _) (.refl rfl)
      | base hp' _ =>
          subst hp
          cases hp'
      | derefBox hv' _ _ _
      | derefMutBorrow hv' _ _ _
      | mutLoan hv' _ _ _
      | derefShrBorrow hv' _ _ _
      | shrLoan hv' _ _ _
      | fieldTuple hv' _ _ _ _
      | fieldCons hv' _ _ _ _ =>
          subst hv
          cases hv'
  | @fieldTuple _ _ _ _ _ _ i _ _ hv hg hp ho hinner ih =>
      cases hw₂ with
      | fieldTuple hv' hg' hp' ho' hinner' =>
            subst hv hp ho
            injection hv' with hτs
            injection hp' with hi hPi
            injection hi with hi
            subst hτs hi hPi ho'
            rw [hg] at hg'
            injection hg' with hτ
            subst hτ
            intro hwo Α
            have hlt : _ < _ := (List.getElem?_eq_some_iff.mp hg).1
            refine .tuple rfl rfl (by simp) (fun j hj => ?_)
            by_cases hji : j = i
            · subst hji
              simp only [List.getElem_set_self]
              simp only [BC.Value.WellFormed] at hwo
              exact ih hab hinner' (hwo _ (List.getElem_mem (by simpa using hj))
                |> (by simpa only [List.getElem_set_self] using ·)) Α
            · simp only [List.getElem_set_ne (Ne.symm hji)]
              exact .refl rfl
      | base hp' _ =>
          subst hp
          cases hp'
      | derefBox hv' _ _ _
      | derefMutBorrow hv' _ _ _
      | mutLoan hv' _ _ _
      | derefShrBorrow hv' _ _ _
      | shrLoan hv' _ _ _
      | resLoan hv' _ _ _
      | fieldCons hv' _ _ _ _ =>
          subst hv
          cases hv'
  | @fieldCons _ _ _ _ _ _ _ _ _ i _ _ hv hg hp ho hinner ih =>
      cases hw₂ with
      | fieldCons hv' hg' hp' ho' hinner' =>
            subst hv hp ho
            injection hv' with hT hn hτs hυs
            injection hp' with hi hPi
            injection hi with hi
            subst hT hn hτs hυs hi hPi ho'
            rw [hg] at hg'
            injection hg' with hτ
            subst hτ
            intro hwo Α
            refine .cons rfl rfl rfl (fun j _ => .refl rfl) (by simp) (fun j hj => ?_)
            by_cases hji : j = i
            · subst hji
              simp only [List.getElem_set_self]
              simp only [BC.Value.WellFormed] at hwo
              exact ih hab hinner' (hwo.2.2 _ (List.getElem_mem (by simpa using hj))
                |> (by simpa only [List.getElem_set_self] using ·)) Α
            · simp only [List.getElem_set_ne (Ne.symm hji)]
              exact .refl rfl
      | base hp' _ =>
          subst hp
          cases hp'
      | derefBox hv' _ _ _
      | derefMutBorrow hv' _ _ _
      | mutLoan hv' _ _ _
      | derefShrBorrow hv' _ _ _
      | shrLoan hv' _ _ _
      | resLoan hv' _ _ _
      | fieldTuple hv' _ _ _ _ =>
          subst hv
          cases hv'

/-- Writing related values at the same environment path gives related
    environments. -/
theorem envWrite_subtype_congr {D : BC.DeclCtx} (hD : D.WellFormed) {Δ : BC.TyVarCtx}
    {Γ : BC.LftCtx} {a b : BC.Value} {E Ω₁ Ω₂ : BC.Env} {π : BC.Path}
    (hab : ∀ Α, BC.Subtype D Δ Γ Α a b)
    (h₁ : BC.EnvWrite E π a Ω₁) (h₂ : BC.EnvWrite E π b Ω₂)
    (hw : ∀ q ∈ Ω₁.bindings, q.2.WellFormed D Δ) :
    BC.EnvSubtype D Δ Γ Ω₁ Ω₂ := by
  cases h₁ with
  | @base root o hl hw₁ he₁ =>
      cases h₂ with
      | @base root' o' hl' hw₂ he₂ =>
          rw [hl] at hl'
          injection hl' with hroot
          subst hroot he₁ he₂
          cases hg : E.bindings[π.pos]? with
          | none => simp only [BC.Env.lookup, hg, Option.map_none, reduceCtorEq] at hl
          | some q =>
              obtain ⟨x, υ⟩ := q
              have hwo : o.WellFormed D Δ := by
                apply hw (x, o)
                simp only [BC.Env.update, hg]
                exact List.mem_set (List.getElem?_eq_some_iff.mp hg).1 _
              have hsub := write_subtype_congr hD hab hw₁ hw₂ hwo ∅
              simp only [BC.EnvSubtype, BC.Env.update, hg]
              have hlt : π.pos < E.bindings.length := (List.getElem?_eq_some_iff.mp hg).1
              apply List.forall₂_iff_get.mpr
              refine ⟨by simp, fun i h₁ h₂ => ?_⟩
              by_cases hi : i = π.pos
              · subst hi
                simp only [List.get_eq_getElem, List.getElem_set_self]
                exact ⟨trivial, hsub⟩
              · simp only [List.get_eq_getElem, List.getElem_set_ne (Ne.symm hi)]
                exact ⟨trivial, .refl rfl⟩

/-- **The move and forget clauses after `∅ ↦ γ`** (`Eval-CallPtr-Body-Return`):
    once the `∅` lifetimes of the instantiation of a well-formed function pointer
    are replaced by the lifetime `γ` of `Γ₀ = Γ.freshBelow γ`, the move and forget
    clauses still hold in `Γ₀`. This is the last (*) condition of the
    function-pointer well-formedness, whose fresh lifetime is renamed into `γ`
    (`FnPtrFresh.below`). -/
theorem callPtr_substEmpty_clauses {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {γ : Lifetime} {f : String} {αs : List (Option Lifetime)}
    {τs_v : List BC.Value} {τ_fn : BC.Value} {f_d : BC.FunDecl} (hD : D.WellFormed)
    (hwfv : (Value.fnPtr f αs τs_v τ_fn).WellFormed D Δ (Γ.freshBelow γ) ∅)
    (hvalid : (Value.fnPtr f αs τs_v τ_fn).AllValidLifetimes (Γ.freshBelow γ))
    (hdecl : D.HasFunDecl f f_d) :
    (∀ j τ_j, (τs_v.map (BC.Value.substEmpty γ))[j]? = some τ_j →
      f_d.moveClause j = true → τ_j.isMoveable D Δ.toBC) ∧
    (∀ j τ_j, (τs_v.map (BC.Value.substEmpty γ))[j]? = some τ_j →
      f_d.forgetClause j = true → BC.Forgettable D Δ.toBC (Γ.freshBelow γ) ∅ false τ_j) := by
  have hstar := Value.WellFormed.fnPtr_star hdecl hwfv
  simp only [Bool.false_eq_true, if_false] at hstar
  obtain ⟨-, -, -, -, -, -, -, -, -, hwτs, -⟩ := hwfv
  have hbelow : ∀ l, BC.LftLive (Γ.freshBelow γ) l →
      BC.LftLe (Γ.freshBelow γ) (some γ) (some l) := by
    intro l hl
    rcases Finset.mem_insert.mp hl with rfl | hl
    · exact .refl rfl
    · exact BC.LftLe.freshBelow_fresh hl
  have hcl := FnPtrFresh.below hD (Finset.mem_insert_self _ _) hbelow hwτs hvalid.2.1
    hstar.2.2.2.2
  refine ⟨fun j τ_j hj hm => ?_, fun j τ_j hj hf => ?_⟩
  · simp only [List.getElem?_map, Option.map_eq_some_iff] at hj
    obtain ⟨τ₀, hτ₀, rfl⟩ := hj
    exact (hcl j τ₀ hτ₀).1 hm
  · simp only [List.getElem?_map, Option.map_eq_some_iff] at hj
    obtain ⟨τ₀, hτ₀, rfl⟩ := hj
    exact (hcl j τ₀ hτ₀).2 hf

/-- **The `∅ ↦ γ` instantiation lemma for the signature**
    (`Eval-CallPtr-Body-Return`): once the `∅` lifetimes of the instantiation of a
    function pointer are replaced by the fresh `γ`, the instantiated signature is
    still a subtype of the (callable) visible type, in `Γ₀ = Γ.freshBelow γ`.

    The shared subtyping between the signature and the visible type is normalized
    into a deep trans-free derivation (`SharedSubtype.toDeepTF`), which, between a
    callable source and a callable target, is also a regular one
    (`SharedDTF.toSubtypeDTF`). In it, between a source
    callable when `∅` is considered live and a callable target, no type contains a
    loan; `∅` is then only ever compared with a target lifetime from below, and
    `γ`, below every live lifetime of `Γ₀`, can replace it
    (`SubtypeDTF.substEmpty`). -/
theorem callPtr_substEmpty_signature {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {γ : Lifetime} {ν : SymbolId → SymbolId} {f : String} {αs : List (Option Lifetime)}
    {τs_v : List BC.Value} {τ_fn : BC.Value} {τs : List BC.Value} {τ_out : BC.Value}
    {f_d : BC.FunDecl} (hD : D.WellFormed)
    (hwfv : (Value.fnPtr f αs τs_v τ_fn).WellFormed D Δ (Γ.freshBelow γ) ∅)
    (hτfn : τ_fn.substSymbols ν = .fnPtr τs τ_out)
    (hcallable : (BC.Value.fnPtr τs τ_out).Callable D Δ.toBC Γ)
    (hdecl : D.HasFunDecl f f_d) :
    BC.Subtype D Δ.toBC (Γ.freshBelow γ) ∅
      (f_d.sig ((αs.map (BC.Lifetime.substEmpty γ)).map some)
        (τs_v.map (BC.Value.substEmpty γ))).type (.fnPtr τs τ_out) := by
  obtain ⟨f_d', hdecl', hlenα, hlenτ, -, -, hsub, hcall, -, hwτs, hsym, -⟩ := id hwfv
  cases hdecl.unique hdecl'
  simp only [Bool.false_eq_true, if_false] at hcall
  -- the source: the instantiated signature, symbol free and well formed
  have hwA : (f_d.sig αs τs_v).type.WellFormed D Δ.toBC :=
    BC.FunDecl.sig_wellFormed hD hdecl hlenτ hwτs
  have hsymA : (f_d.sig αs τs_v).type.symbols = ∅ :=
    BC.FunDecl.sig_symbols (hD.2 f f_d hdecl) hsym
  have hsubν := BC.SharedSubtype.substSymbols_of_compat (ρ := ν) hD
    (fun hw => hw.compat_substSymbols ν) hsub hwA
  rw [BC.Value.substSymbols_eq_self_of_symbols _ hsymA, hτfn] at hsubν
  have hwB : (BC.Value.fnPtr τs τ_out).WellFormed D Δ.toBC :=
    (hsubν.wellFormed_iff hD).mp hwA
  -- the polarity lemma, in `Γ.freshBelow γ`
  have hS : BC.SubstEmptyCtx (Γ.freshBelow γ) γ (BC.LftLiveNonempty Γ) := by
    refine ⟨fun β hβ => ?_, fun β hβ hd => ?_⟩
    · cases β with
      | none => exact hβ.elim
      | some l => exact .assum (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨l, hβ, rfl⟩))
    · cases β with
      | none => exact hβ.elim
      | some l =>
          cases hd with
          | mem hn => exact hn (Finset.mem_insert_of_mem hβ)
  have hsrc : BC.CallWF D Δ.toBC (fun _ => True) (f_d.sig αs τs_v).type :=
    ⟨BC.Value.CallableAt.mono (fun _ _ => trivial) _ hcall, hwA⟩
  have hdtf : BC.SubtypeDTF D Δ.toBC (Γ.freshBelow γ) ∅ (f_d.sig αs τs_v).type
      (.fnPtr τs τ_out) :=
    (hsubν.toDeepTF hD hwA).toSubtypeDTF hD hsrc ⟨hcallable, hwB⟩ ∅
  have hres := (hdtf.substEmpty hD hS).1 hsrc ⟨hcallable, hwB⟩
  rw [BC.FunDecl.sig_substEmpty hD hdecl hlenα] at hres
  simpa only [List.map_map, Function.comp_def] using hres

end BorrowCheck.LLBCA.Call

end
