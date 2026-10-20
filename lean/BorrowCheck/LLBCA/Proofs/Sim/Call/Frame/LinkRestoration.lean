module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Body.Context.BodyContext
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.Substitution
import BorrowCheck.Tactics.Termination

/-! # Restoring well-formedness from links read in the target context

`PN-TODO(link-transport-O1-return)` (`reports/o1-return-design.md`). Moving a well-formed
environment from the body context `Γ_b` back to the caller context `Γ` (`Γ_b ≡ Γ` up to frozen
sets) transports every conjunct of `Value.WellFormed` along the context order, except the
*links*: the `±Γ_b` subtypings and typings, `subtypeSequence`, and the `+Γ_b` pins of function
pointers, whose `-FnPtr-Neg-Kill` leaves are protected by lifetimes frozen in `Γ_b` that need
not be frozen in `Γ`. Here the links are separated (`Value.LinksAt`, `Env.CrossLinksAt`) and
the restoration takes them *at the target context* instead of transporting them
(`value_wf_relink`, `simInvariant_relink`). Proof-side auxiliaries: no reference rule uses them. -/

@[expose] public section

namespace BorrowCheck.LLBCA

mutual
/-- The link conjuncts of `Value.WellFormed D Δ Γ Α v allowDead`, with the same recursion: those
    read at `±Γ` (`subtypeSequence`, the `.pm Γ` subtypings and typings) and, for a function
    pointer, its whole well-formedness (its pins are read at `+Γ`). -/
def Value.LinksAt (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LLBCA.LftCtx) (Α : BC.LftSet)
    (v : Value) (allowDead : Bool) : Prop :=
  match v with
  | .lit _ _ => True
  | .var _ w => w.LinksAt D Δ Γ Α true
  | .tuple vs => Values.LinksAt D Δ Γ Α vs allowDead
  | .mutLoan _ _ _ _ τ_f τs => subtypeSequence D Δ Γ Α τ_f τs
  | .mutBorrow _ α₀ _ _ _ w => w.LinksAt D Δ Γ (BC.LftSet.filterLe Γ (some α₀) Α) allowDead
  | .deadMutBorrow .. => True
  | .cyclicMutLoan _ _ _ _ τ_f τs => subtypeSequence D Δ Γ Α τ_f τs
  | .cyclicMutBorrow _ Α_c _ _ _ _ τ_c w =>
      HasTypeGhostPol D Δ Γ (.pm Γ) ∅ w τ_c ∧ w.LinksAt D Δ Γ Α_c true
  | .virtualMutLoan α₀ _ w τ_f τs =>
      w.LinksAt D Δ Γ Α allowDead ∧
        HasTypeGhostPol D Δ (Γ.kill (some α₀)) (.pm Γ) Α w τ_f ∧
        subtypeSequence D Δ Γ Α τ_f τs
  | .fakeMutLoan _ w => w.LinksAt D Δ Γ Α allowDead
  | .shrLoan vis _ α w => w.LinksAt D Δ Γ (if vis then insert α Α else Α) allowDead
  | .shrBorrow .. => True
  | .deadShrBorrow .. => True
  | .resBorrow _ _ _ _ τ_p τs β₀ _ τ_f_0 τ_f =>
      subtypeSequence D Δ Γ (BC.LftSet.filterLe Γ (some β₀) Α) τ_p τs ∧
        SubtypeGhostPol D Δ Γ (.pm Γ) ∅ τ_f τ_f_0
  | .activatedResBorrow _ τ_p β τ_f v_b =>
      v_b.LinksAt D Δ Γ Α allowDead ∧
        HasTypeGhostPol D Δ Γ (.pm Γ) Α v_b (.mutBorrow β τ_f τ_p)
  | .cyclicResBorrow _ _ β₀ _ τ_f_0 τ_f τ_p τs =>
      SubtypeGhostPol D Δ Γ (.pm Γ) ∅ τ_f τ_f_0 ∧
        subtypeSequence D Δ Γ (BC.LftSet.filterLe Γ (some β₀) Α) τ_p τs
  | .resLoan res _ α₀ _ τ_p v_c _ _ _ τ_f τs =>
      v_c.LinksAt D Δ Γ (BC.LftSet.filterLe Γ (some α₀) Α) allowDead ∧
        subtypeSequence D Δ Γ Α τ_f τs ∧
        (res = false → HasTypeGhostPol D Δ Γ (.pm Γ) ∅ v_c τ_p)
  | .activatedResLoan _ _ _ β τ_f v_l =>
      v_l.LinksAt D Δ Γ Α allowDead ∧
        HasTypeGhostPol D Δ Γ (.pm Γ) Α v_l (.mutLoan β τ_f)
  | .cyclicResLoan _ _ Α_c _ _ τ_f τs v_c =>
      subtypeSequence D Δ Γ Α τ_f τs ∧ v_c.LinksAt D Δ Γ Α_c true
  | .box w => w.LinksAt D Δ Γ Α allowDead
  | .adt T n cons αs? τs vs =>
      (∀ T_d, D.HasTypeDecl T T_d → ∀ τf,
        T_d.fieldTypes n (αs?.getD (List.replicate T_d.lifetimes.length none)) τs = τf →
          cons = false → ∀ k (hk : k < vs.length) (hk' : k < τf.length),
            HasTypeGhostPol D Δ Γ (.pm Γ) Α vs[k] τf[k]) ∧
        Values.LinksAt D Δ Γ Α vs allowDead
  | .bot none _ => True
  | .bot (some w) _ => w.LinksAt D Δ Γ Α allowDead
  | .ifThenElse _ _ w _ _ => w.LinksAt D Δ Γ Α allowDead
  | .fnPtr f τs τ_fn τ_fn_0 => (Value.fnPtr f τs τ_fn τ_fn_0).WellFormed D Δ Γ Α allowDead

/-- `Value.LinksAt` of every value of a list. -/
def Values.LinksAt (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LLBCA.LftCtx) (Α : BC.LftSet)
    (vs : List Value) (allowDead : Bool) : Prop :=
  match vs with
  | [] => True
  | v :: tl => v.LinksAt D Δ Γ Α allowDead ∧ Values.LinksAt D Δ Γ Α tl allowDead
end

theorem Values.LinksAt.get {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LLBCA.LftCtx}
    {Α : BC.LftSet} {allowDead : Bool} {vs : List Value}
    (h : Values.LinksAt D Δ Γ Α vs allowDead) (i : Nat) (hi : i < vs.length) :
    vs[i].LinksAt D Δ Γ Α allowDead := by
  induction vs generalizing i with
  | nil => simp at hi
  | cons v vs ih =>
      cases i with
      | zero => exact h.1
      | succ i => exact ih h.2 i (by simp at hi; omega)

theorem Values.LinksAt.of_get {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LLBCA.LftCtx}
    {Α : BC.LftSet} {allowDead : Bool} {vs : List Value}
    (h : ∀ i (hi : i < vs.length), vs[i].LinksAt D Δ Γ Α allowDead) :
    Values.LinksAt D Δ Γ Α vs allowDead := by
  induction vs with
  | nil => trivial
  | cons v vs ih =>
      exact ⟨h 0 (by simp), ih (fun i hi => h (i + 1) (by simp; omega))⟩

/-- A well-formed value has its links in its own context. -/
theorem Value.WellFormed.linksAt {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LLBCA.LftCtx}
    {Α : BC.LftSet} {allowDead : Bool} {v : Value}
    (h : v.WellFormed D Δ Γ Α allowDead) : v.LinksAt D Δ Γ Α allowDead := by
  cases v with
  | ifThenElse s b child τ_i_0 other =>
      obtain ⟨hc, _⟩ := h
      exact Value.WellFormed.linksAt (v := child) hc
  | resLoan res ℓ a₀ α p current vis b₀ β f ts =>
      exact ⟨Value.WellFormed.linksAt h.2.2.2.1, h.2.2.2.2.2.2.1,
        fun hr => (h.2.2.2.2.2.2.2.1 hr).2.1⟩
  | resBorrow res_b ℓ a₀ α p ts b₀ β f₀ f => exact ⟨h.2.2.2.2.1, h.2.2.2.2.2.2.1⟩
  | cyclicResLoan vis ℓ Α_c b₀ β f ts current =>
      exact ⟨h.2.2.1, Value.WellFormed.linksAt h.2.2.2.1⟩
  | cyclicResBorrow ℓ Α_c b₀ β f₀ f p ts => exact ⟨h.2.2.2.1, h.2.2.2.2.1⟩
  | activatedResLoan α p c β f current => exact ⟨Value.WellFormed.linksAt h.2.2.1, h.2.2.2⟩
  | activatedResBorrow α p β f current => exact ⟨Value.WellFormed.linksAt h.2.1, h.2.2⟩
  | lit q l => trivial
  | fnPtr f τs τ_fn => exact h
  | var name w =>
      obtain ⟨_, _, hw, _⟩ := h
      exact Value.WellFormed.linksAt (v := w) hw
  | tuple vs =>
      exact Values.LinksAt.of_get
        (fun i hi => Value.WellFormed.linksAt (Values.WellFormed.get h i hi))
  | mutLoan vis ℓ α₀ α τ_f τs => exact h.2.2.1
  | mutBorrow ℓ α₀ α τ_p_0 τ_p w => exact Value.WellFormed.linksAt (v := w) h.2.2.2.1
  | deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c => trivial
  | cyclicMutLoan vis ℓ Α_c α τ_f τs => exact h.2.2.1
  | cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c w =>
      exact ⟨h.2.2.1, Value.WellFormed.linksAt h.2.2.2.1⟩
  | virtualMutLoan α₀ α w τ_f τs =>
      obtain ⟨hw, _, ht, hseq, _⟩ := h
      exact ⟨Value.WellFormed.linksAt hw, ht, hseq⟩
  | fakeMutLoan α w =>
      change w.WellFormed D Δ Γ Α allowDead at h
      exact Value.WellFormed.linksAt (v := w) h
  | shrLoan vis ℓ α w => exact Value.WellFormed.linksAt (v := w) h.2
  | shrBorrow ℓ α₀ τ₀ α τ => trivial
  | deadShrBorrow α τ₀ τ => trivial
  | box w =>
      change w.WellFormed D Δ Γ Α allowDead at h
      exact Value.WellFormed.linksAt (v := w) h
  | adt T n cons αs τs vs =>
      obtain ⟨⟨T_d, hd, _, _, _, _, hfields⟩, hvs, _⟩ := h
      refine ⟨?_, Values.LinksAt.of_get
        (fun i hi => Value.WellFormed.linksAt (hvs.get i hi))⟩
      intro T_d' hd' τf he hcons k hk hk'
      obtain rfl := hd.unique hd'
      exact (hfields τf he).2.2 hcons k hk hk'
  | bot w τ =>
      cases w with
      | none => trivial
      | some w => exact Value.WellFormed.linksAt (v := w) h.2.2.1
termination_by sizeOf v
decreasing_by
  all_goals
    remove_invImage_assumptions
    subst_vars
    first
      | decreasing_tactic
      | have hs := List.sizeOf_lt_of_mem (List.getElem_mem hi)
        simp only [Value.tuple.sizeOf_spec, Value.adt.sizeOf_spec]
        omega

end BorrowCheck.LLBCA

namespace BorrowCheck.LLBCA.Call

/-- Mutually weakening contexts have the same lifetime filters. -/
theorem filterLe_eq_of_le {Γ Γ' : BC.LftCtx} (hΓ : BC.Ctx.Le Γ Γ') (hΓ' : BC.Ctx.Le Γ' Γ)
    (μ : Option Lifetime) (Α : BC.LftSet) :
    BC.LftSet.filterLe Γ μ Α = BC.LftSet.filterLe Γ' μ Α := by
  have hlive : ∀ {Ξ Ξ' : BC.LftCtx}, BC.Ctx.Le Ξ Ξ' → ∀ x, x ∈ Ξ'.live → x ∈ Ξ.live := by
    intro Ξ Ξ' h x hx
    by_contra hn
    exact (h.2 x hn).not_live hx
  cases μ with
  | none => rfl
  | some α =>
      have he : Γ.live = Γ'.live :=
        Finset.ext fun x => ⟨hlive hΓ' x, hlive hΓ x⟩
      simp only [BC.LftSet.filterLe, he]
      ext x
      simp only [Finset.mem_image, Finset.mem_filter]
      constructor
      · rintro ⟨γ, ⟨hγ, h₁, β, hβ, h₂⟩, rfl⟩
        exact ⟨γ, ⟨hγ, hΓ.lftLe h₁, β, hβ, hΓ.lftLe h₂⟩, rfl⟩
      · rintro ⟨γ, ⟨hγ, h₁, β, hβ, h₂⟩, rfl⟩
        exact ⟨γ, ⟨hγ, hΓ'.lftLe h₁, β, hβ, hΓ'.lftLe h₂⟩, rfl⟩

private theorem values_wf_of_get_relink {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LLBCA.LftCtx}
    {Α : BC.LftSet} {allowDead : Bool} {vs : List Value}
    (h : ∀ i (hi : i < vs.length), vs[i].WellFormed D Δ Γ Α allowDead) :
    Values.WellFormed D Δ Γ Α vs allowDead := by
  induction vs with
  | nil => trivial
  | cons v vs ih =>
      exact ⟨h 0 (by simp), ih (fun i hi => h (i + 1) (by simp; omega))⟩

/-- Restoring well-formedness between mutually weakening contexts with the same ghosts, the
    links being supplied at the target context `Γ'` (`Value.LinksAt`) instead of transported:
    every other conjunct moves along the context order, and opaque payloads keep their frozen
    provenance at `Γ'` (`hvars`). No frozen-set inclusion is needed. -/
theorem value_wf_relink {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LLBCA.LftCtx}
    {Α : BC.LftSet} {allowDead : Bool} {v : Value}
    (hΓ : BC.Ctx.Le Γ Γ') (hΓ' : BC.Ctx.Le Γ' Γ) (hgh : Γ.ghosts = Γ'.ghosts)
    (hvars : ∀ {P name w}, Read v P (.var name w) → w.Frozen Γ')
    (hl : v.LinksAt D Δ Γ' Α allowDead)
    (h : v.WellFormed D Δ Γ Α allowDead) :
    v.WellFormed D Δ Γ' Α allowDead := by
  have hdead : ∀ α, BC.LftDead Γ' α → BC.LftDead Γ α := fun _ hd => hΓ'.lftDead hd
  have hg : BC.Ctx.Le Γ.killGhosts Γ'.killGhosts := by
    rw [LftCtx.killGhosts_def, LftCtx.killGhosts_def, ← hgh]
    exact hΓ.killSet _
  have hfl : ∀ μ Α₀, BC.LftSet.filterLe Γ.toLftCtx μ Α₀ = BC.LftSet.filterLe Γ'.toLftCtx μ Α₀ :=
    filterLe_eq_of_le hΓ hΓ'
  cases v with
  | ifThenElse s b child τ_i_0 other =>
      obtain ⟨hc, hw, hcomp, hsub, hw0⟩ := h
      exact ⟨value_wf_relink hΓ hΓ' hgh (fun hr => hvars (.ifThenElse rfl rfl hr)) hl hc,
        hw, hcomp, hsub.mono hΓ hg, hw0⟩
  | resLoan res ℓ a₀ α p current vis b₀ β f ts =>
      obtain ⟨ha, hb, hab, hc, hcp, hpf, _, hh, hvis, hp, hf, hts⟩ := h
      obtain ⟨hlc, hlseq, hlh⟩ := hl
      rw [hfl] at hc
      refine ⟨hΓ.lftLe ha, hΓ.lftLe hb, hΓ.lftLe hab,
        value_wf_relink hΓ hΓ' hgh (fun hr => hvars (.resLoan rfl rfl hr)) hlc hc,
        hcp, hpf, hlseq, ?_, (fun hv => hΓ.lftDead (hvis hv)), hp, hf, hts⟩
      intro hv
      obtain ⟨hd, _, hforget⟩ := hh hv
      exact ⟨hΓ.lftDead hd, hlh hv, hforget.mono hΓ hg⟩
  | resBorrow res_b ℓ a₀ α p ts b₀ β f₀ f =>
      obtain ⟨h₁, h₂, h₃, h₄, _, h₆, _, h₈⟩ := h
      exact ⟨hΓ.lftLe h₁, hΓ.lftLe h₂, hΓ.lftLe h₃, fun hr => hΓ.lftDead (h₄ hr),
        hl.1, h₆, hl.2, h₈⟩
  | cyclicResLoan vis ℓ Α_c b₀ β f ts current =>
      obtain ⟨h₁, h₂, _, hc, hforget, h₆⟩ := h
      obtain ⟨hlseq, hlc⟩ := hl
      exact ⟨hΓ.lftLe h₁, fun hv => hΓ.lftDead (h₂ hv), hlseq,
        value_wf_relink hΓ hΓ' hgh (fun hr => hvars (.cyclicResLoan rfl rfl hr)) hlc hc,
        hforget.mono hΓ hg, h₆⟩
  | cyclicResBorrow ℓ Α_c b₀ β f₀ f p ts =>
      obtain ⟨h₁, hcov, h₃, _, _, h₆⟩ := h
      rw [hfl] at hcov
      exact ⟨hΓ.lftLe h₁, CyclicCover.mono hΓ (fun _ => hdead) hcov, h₃, hl.1, hl.2, h₆⟩
  | activatedResLoan α p c β f current =>
      obtain ⟨h₁, h₂, hc, _⟩ := h
      obtain ⟨hlc, hlt⟩ := hl
      exact ⟨hΓ.lftDead h₁, h₂,
        value_wf_relink hΓ hΓ' hgh (fun hr => hvars (.activatedResLoan rfl rfl hr)) hlc hc, hlt⟩
  | activatedResBorrow α p β f current =>
      obtain ⟨h₁, hc, _⟩ := h
      obtain ⟨hlc, hlt⟩ := hl
      exact ⟨h₁,
        value_wf_relink hΓ hΓ' hgh (fun hr => hvars (.activatedResBorrow rfl rfl hr)) hlc hc,
        hlt⟩
  | lit q l => trivial
  | fnPtr f τs τ_fn => exact hl
  | var name w =>
      obtain ⟨τ, ht, hw, htype, _, hwt, hforget⟩ := h
      exact ⟨τ, ht, value_wf_relink hΓ hΓ' hgh (fun hr => hvars (.var rfl rfl hr)) hl hw,
        htype.mono hΓ hg, hvars (.base rfl rfl), hwt, fun hi => (hforget hi).mono hΓ hg⟩
  | tuple vs =>
      apply values_wf_of_get_relink
      intro i hi
      have hli := Values.LinksAt.get hl i hi
      have hwi := Values.WellFormed.get h i hi
      exact value_wf_relink hΓ hΓ' hgh
        (fun hr => hvars (.fieldTuple rfl (List.getElem?_eq_getElem hi) rfl hr)) hli hwi
  | mutLoan vis ℓ α₀ α τ_f τs =>
      obtain ⟨h₁, h₂, _, h₄⟩ := h
      exact ⟨hΓ.lftLe h₁, fun hv => hΓ.lftDead (h₂ hv), hl, h₄⟩
  | mutBorrow ℓ α₀ α τ_p_0 τ_p w =>
      obtain ⟨h₁, h₂, h₃, hw, h₅⟩ := h
      rw [hfl] at hw
      exact ⟨hΓ.lftLe h₁, h₂, h₃.mono hΓ hg,
        value_wf_relink hΓ hΓ' hgh (fun hr => hvars (.derefMutBorrow rfl rfl hr)) hl hw, h₅⟩
  | deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c =>
      exact ⟨h.1, hΓ.lftDead h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1.mono hΓ hg,
        h.2.2.2.2.2.1.mono hΓ hg, h.2.2.2.2.2.2⟩
  | cyclicMutLoan vis ℓ Α_c α τ_f τs =>
      obtain ⟨h₁, hcov, _, h₄⟩ := h
      exact ⟨fun hv => hΓ.lftDead (h₁ hv), CyclicCover.mono hΓ (fun _ => hdead) hcov, hl, h₄⟩
  | cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c w =>
      obtain ⟨h₁, h₂, _, hw, h₅, h₆, h₇, h₈, h₉⟩ := h
      obtain ⟨hlt, hlw⟩ := hl
      exact ⟨h₁, hΓ.lftDead h₂, hlt,
        value_wf_relink hΓ hΓ' hgh (fun hr => hvars (.cyclicMutBorrow rfl rfl hr)) hlw hw,
        h₅, h₆, h₇.mono hΓ hg, h₈.mono hΓ hg, h₉⟩
  | virtualMutLoan α₀ α w τ_f τs =>
      obtain ⟨hw, h₂, _, _, hforget, h₆, h₇⟩ := h
      obtain ⟨hlw, hlt, hlseq⟩ := hl
      exact ⟨value_wf_relink hΓ hΓ' hgh (fun hr => hvars (.virtualMutLoan rfl rfl hr)) hlw hw,
        hΓ.lftLe h₂, hlt, hlseq, hforget.mono hΓ hg, h₆, h₇⟩
  | fakeMutLoan α w =>
      change w.WellFormed D Δ Γ Α allowDead at h
      change w.LinksAt D Δ Γ' Α allowDead at hl
      change w.WellFormed D Δ Γ' Α allowDead
      exact value_wf_relink hΓ hΓ' hgh (fun hr => hvars (.fakeMutLoan rfl rfl hr)) hl h
  | shrLoan vis ℓ α w =>
      obtain ⟨hh, hw⟩ := h
      refine ⟨?_, value_wf_relink hΓ hΓ' hgh (fun hr => hvars (.shrLoan rfl rfl hr)) hl hw⟩
      intro hv
      rcases hh hv with hd | ⟨γ, hγ, hle, hn⟩
      · exact Or.inl ⟨hd.1, hΓ.lftDead hd.2⟩
      · exact Or.inr ⟨γ, hγ, hΓ.lftLe hle, fun hd => hn (hdead γ hd)⟩
  | shrBorrow ℓ α₀ τ₀ α τ =>
      exact ⟨hΓ.lftLe h.1, h.2.1.mono hΓ hg, h.2.2.1, h.2.2.2⟩
  | deadShrBorrow α τ₀ τ => exact ⟨hΓ.lftDead h.1, h.2.1, h.2.2.1.mono hΓ hg, h.2.2.2⟩
  | box w =>
      change w.WellFormed D Δ Γ Α allowDead at h
      change w.LinksAt D Δ Γ' Α allowDead at hl
      change w.WellFormed D Δ Γ' Α allowDead
      exact value_wf_relink hΓ hΓ' hgh (fun hr => hvars (.derefBox rfl rfl hr)) hl h
  | adt T n cons αs τs vs =>
      obtain ⟨⟨T_d, hd, hshape, hα, hτ, hmlt, hfields⟩, hvs, hwt⟩ := h
      obtain ⟨hlf, hlvs⟩ := hl
      refine ⟨⟨T_d, hd, hshape, hα, hτ, hmlt, ?_⟩, ?_, hwt⟩
      · dsimp only
        intro τf he
        obtain ⟨hlen, hc, _⟩ := hfields τf he
        exact ⟨hlen, hc, fun hcons i hi hi' => hlf T_d hd τf he hcons i hi hi'⟩
      · apply values_wf_of_get_relink
        intro i hi
        have hli := Values.LinksAt.get hlvs i hi
        have hwi := hvs.get i hi
        exact value_wf_relink hΓ hΓ' hgh
          (fun hr => hvars (.fieldAdt rfl (List.getElem?_eq_getElem hi) rfl hr)) hli hwi
  | bot w τ =>
      cases w with
      | none => exact h
      | some w =>
          obtain ⟨hforget, hcomp, hw, hwt⟩ := h
          exact ⟨hforget.mono hΓ hg, hcomp,
            value_wf_relink hΓ hΓ' hgh (fun hr => hvars (.bot rfl rfl hr)) hl hw, hwt⟩
termination_by sizeOf v
decreasing_by
  all_goals
    remove_invImage_assumptions
    subst_vars
    first
      | decreasing_tactic
      | have hs := List.sizeOf_lt_of_mem (List.getElem_mem hi)
        simp only [Value.tuple.sizeOf_spec, Value.adt.sizeOf_spec]
        omega

/-- The cross-value link conjuncts of `Env.WellFormed D Δ Γ Ω` (the matching of loans and
    borrows, whose relations are read at `±Γ`, and the shared-borrow typing `sbToSl`), stated
    verbatim at the context `Γ`. -/
structure Env.CrossLinksAt (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LLBCA.LftCtx) (Ω : Env) :
    Prop where
  mlToMb : ∀ {π_l : Path} {vis : Bool} {ℓ : LoanId} {α_l₀ α_l : Lifetime}
      {τ_f : BC.Value} {τs : List BC.Value},
      EnvRead Ω π_l (.mutLoan vis ℓ α_l₀ α_l τ_f τs) →
      ∃ (π_b : Path) (α_b₀ : Lifetime) (α_b : Option Lifetime)
        (τ_p_0 τ_p : BC.Value) (v_cur : Value),
        EnvRead Ω π_b (.mutBorrow ℓ α_b₀ α_b τ_p_0 τ_p v_cur) ∧
        relatedMutb D Δ Γ α_l₀ α_b₀ τ_f τ_p
  mbToMl : ∀ {π_b : Path} {ℓ : LoanId} {α_b₀ : Lifetime}
      {α_b : Option Lifetime} {τ_p_0 τ_p : BC.Value} {v_cur : Value},
      EnvRead Ω π_b (.mutBorrow ℓ α_b₀ α_b τ_p_0 τ_p v_cur) →
      ∃ (π_l : Path) (vis : Bool) (α_l₀ α_l : Lifetime)
        (τ_f : BC.Value) (τs : List BC.Value),
        EnvRead Ω π_l (.mutLoan vis ℓ α_l₀ α_l τ_f τs) ∧
        relatedMutb D Δ Γ α_l₀ α_b₀ τ_f τ_p
  cmlToCmb : ∀ {π_l : Path} {vis : Bool} {ℓ : LoanId} {Α_c : BC.LftSet}
      {α : Option Lifetime} {τ_f : BC.Value} {τs : List BC.Value},
      EnvRead Ω π_l (.cyclicMutLoan vis ℓ Α_c α τ_f τs) →
      ∃ (π_b : Path) (β : Option Lifetime) (τ_p_0 τ_p τ_c_0 τ_c : BC.Value) (v_c : Value),
        EnvRead Ω π_b (.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v_c) ∧
        HasTypeGhostPol D Δ Γ (.pm Γ) ∅ v_c τ_f
  cmbToCml : ∀ {π_b : Path} {ℓ : LoanId} {Α_c : BC.LftSet} {β : Option Lifetime}
      {τ_p_0 τ_p τ_c_0 τ_c : BC.Value} {v_c : Value},
      EnvRead Ω π_b (.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v_c) →
      ∃ (π_l : Path) (vis : Bool) (α : Option Lifetime)
        (τ_f : BC.Value) (τs : List BC.Value),
        EnvRead Ω π_l (.cyclicMutLoan vis ℓ Α_c α τ_f τs) ∧
        HasTypeGhostPol D Δ Γ (.pm Γ) ∅ v_c τ_f
  rlToRb : ∀ {π_l : Path} {res vis : Bool} {ℓ : LoanId}
      {α₀ β₀ : Lifetime} {β_l α_l : Option Lifetime}
      {τ_p_l τ_f_l : BC.Value} {τ_s_l : List BC.Value} {v_c : Value},
      EnvRead Ω π_l (.resLoan res ℓ α₀ α_l τ_p_l v_c vis β₀ β_l τ_f_l τ_s_l) →
      ∃ (π_b : Path) (res_b : Bool) (α_b : Lifetime) (β_b : Option Lifetime)
        (τ_p_b τ_f_b_0 τ_f_b : BC.Value) (τ_s_b : List BC.Value),
        EnvRead Ω π_b (.resBorrow res_b ℓ α₀ α_b τ_p_b τ_s_b β₀ β_b τ_f_b_0 τ_f_b) ∧
        SubtypeGhostPol D Δ Γ (.pm Γ) ∅ τ_p_l τ_p_b ∧
        SubtypeGhostPol D Δ Γ (.pm Γ) ∅ τ_f_b τ_f_l
  rbToRl : ∀ {π_b : Path} {res_b : Bool} {ℓ : LoanId} {α₀ α_b β₀ : Lifetime}
      {β_b : Option Lifetime} {τ_p_b τ_f_b_0 τ_f_b : BC.Value} {τ_s_b : List BC.Value},
      EnvRead Ω π_b (.resBorrow res_b ℓ α₀ α_b τ_p_b τ_s_b β₀ β_b τ_f_b_0 τ_f_b) →
      ∃ (π_l : Path) (res vis : Bool) (α_l β_l : Option Lifetime)
        (τ_p_l τ_f_l : BC.Value) (τ_s_l : List BC.Value) (v_c : Value),
        EnvRead Ω π_l (.resLoan res ℓ α₀ α_l τ_p_l v_c vis β₀ β_l τ_f_l τ_s_l) ∧
        SubtypeGhostPol D Δ Γ (.pm Γ) ∅ τ_p_l τ_p_b ∧
        SubtypeGhostPol D Δ Γ (.pm Γ) ∅ τ_f_b τ_f_l
  crlToCrb : ∀ {π_l : Path} {vis : Bool} {ℓ : LoanId} {Α_c : BC.LftSet}
      {β₀ β_l : Lifetime} {τ_f_l : BC.Value} {τ_s_l : List BC.Value} {v_c : Value},
      EnvRead Ω π_l (.cyclicResLoan vis ℓ Α_c β₀ β_l τ_f_l τ_s_l v_c) →
      ∃ (π_b : Path) (β_b : Option Lifetime) (τ_f_b_0 τ_f_b τ_p : BC.Value)
        (τ_s_b : List BC.Value),
        EnvRead Ω π_b (.cyclicResBorrow ℓ Α_c β₀ β_b τ_f_b_0 τ_f_b τ_p τ_s_b) ∧
        HasTypeGhostPol D Δ Γ (.pm Γ) ∅ v_c τ_p ∧
        SubtypeGhostPol D Δ Γ (.pm Γ) ∅ τ_f_b τ_f_l
  crbToCrl : ∀ {π_b : Path} {ℓ : LoanId} {Α_c : BC.LftSet} {β₀ : Lifetime}
      {β_b : Option Lifetime} {τ_f_b_0 τ_f_b τ_p : BC.Value} {τ_s_b : List BC.Value},
      EnvRead Ω π_b (.cyclicResBorrow ℓ Α_c β₀ β_b τ_f_b_0 τ_f_b τ_p τ_s_b) →
      ∃ (π_l : Path) (vis : Bool) (β_l : Lifetime) (τ_f_l : BC.Value)
        (τ_s_l : List BC.Value) (v_c : Value),
        EnvRead Ω π_l (.cyclicResLoan vis ℓ Α_c β₀ β_l τ_f_l τ_s_l v_c) ∧
        HasTypeGhostPol D Δ Γ (.pm Γ) ∅ v_c τ_p ∧
        SubtypeGhostPol D Δ Γ (.pm Γ) ∅ τ_f_b τ_f_l
  sbToSl : ∀ {π_b : Path} {ℓ : LoanId}
      {α₀ : Lifetime} {τ₀ : BC.Value}
      {α : Option Lifetime} {τ : BC.Value},
      EnvRead Ω π_b (.shrBorrow ℓ α₀ τ₀ α τ) →
      ∃ (π_l : Path) (vis : Bool) (β : Option Lifetime) (v_l : Value),
        EnvRead Ω π_l (.shrLoan vis ℓ β v_l) ∧ BC.LftLe Γ (some α₀) β ∧
        SharedSubtypeVT D Δ Γ v_l τ₀

/-- A well-formed environment has its cross-value links in its own context. -/
theorem Env.WellFormed.crossLinksAt {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LLBCA.LftCtx}
    {Ω : Env} {allowDead : Bool} (h : Env.WellFormed D Δ Γ Ω allowDead) :
    Env.CrossLinksAt D Δ Γ Ω :=
  ⟨h.mlToMb, h.mbToMl, h.cmlToCmb, h.cmbToCml, h.rlToRb, h.rbToRl, h.crlToCrb, h.crbToCrl,
    h.sbToSl⟩

/-- `wellFormedAndLive_restore` with the links supplied at the target context. -/
theorem wellFormedAndLive_relink {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ Γ' : LLBCA.LftCtx} {Ω : Env}
    (hΓ : BC.Ctx.Le Γ Γ') (hΓ' : BC.Ctx.Le Γ' Γ) (hgh : Γ.ghosts = Γ'.ghosts)
    (hty : TyVarCtx.WellFormed D Δ Γ')
    (hvars : ∀ p ∈ Ω.bindings, ∀ {P name w}, Read p.2 P (.var name w) → w.Frozen Γ')
    (hlinks : ∀ p ∈ Ω.bindings, p.2.LinksAt D Δ Γ' ∅ false)
    (hcross : Env.CrossLinksAt D Δ Γ' Ω)
    (h : Env.WellFormedAndLive D Δ Γ Ω) :
    Env.WellFormedAndLive D Δ Γ' Ω := by
  have hlive : ∀ α, BC.LftLive Γ α → BC.LftLive Γ' α := by
    intro α ha
    by_contra hn
    cases hΓ'.2 α hn with
    | mem hd => exact hd ha
  exact
    { declsWf := h.declsWf
      tyVarsWf := hty
      bindingsWf := fun p hp =>
        value_wf_relink hΓ hΓ' hgh (hvars p hp) (hlinks p hp) (h.bindingsWf p hp)
      symbolicAgreement := h.symbolicAgreement
      symbolicConditionalAgreement := h.symbolicConditionalAgreement
      conditionalAgreement := h.conditionalAgreement
      mlToMb := hcross.mlToMb
      mbToMl := hcross.mbToMl
      cmlToCmb := hcross.cmlToCmb
      cmbToCml := hcross.cmbToCml
      rlToRb := hcross.rlToRb
      rbToRl := hcross.rbToRl
      crlToCrb := hcross.crlToCrb
      crbToCrl := hcross.crbToCrl
      loanUnique := h.loanUnique
      borrowUnique := h.borrowUnique
      sbToSl := hcross.sbToSl
      allLive := fun p hp => Value.AllValidLifetimes.monoLive hlive (h.allLive p hp) }

/-- `simInvariant_restore_held` with the links supplied at the target context. -/
theorem simInvariant_relink {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ Γ' : LLBCA.LftCtx} {held : List Value} {Ω : Env}
    (hΓ : BC.Ctx.Le Γ Γ') (hΓ' : BC.Ctx.Le Γ' Γ) (hgh : Γ.ghosts = Γ'.ghosts)
    (hty : TyVarCtx.WellFormed D Δ Γ')
    (hvars : ∀ p ∈ (Env.consAnonList held Ω).bindings,
      ∀ {P name w}, Read p.2 P (.var name w) → w.Frozen Γ')
    (hlinks : ∀ p ∈ (Env.consAnonList held Ω).bindings, p.2.LinksAt D Δ Γ' ∅ false)
    (hcross : Env.CrossLinksAt D Δ Γ' (Env.consAnonList held Ω))
    (houter : Env.OuterFramesFrozen Γ' Ω) (hgf : Γ'.GhostsFrozen)
    (h : Env.SimInvariant D Δ Γ held Ω) :
    Env.SimInvariant D Δ Γ' held Ω :=
  ⟨⟨wellFormedAndLive_relink hΓ hΓ' hgh hty hvars hlinks hcross h.core.wellFormedAndLive,
    Env.AnonDroppable.mono hΓ
      (by rw [LftCtx.killGhosts_def, LftCtx.killGhosts_def, ← hgh]; exact hΓ.killSet _)
      h.core.anonDroppable, houter⟩, h.closedCycles,
    h.borrowDepAcyclic, hgf⟩

end BorrowCheck.LLBCA.Call

end
