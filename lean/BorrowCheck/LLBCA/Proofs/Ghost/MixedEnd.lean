/-
  BorrowCheck.LLBCA.Proofs.Ghost.MixedEnd — the mixed judgements `⊢_G` under lifetime ending.

  Mirrors BC's transport along `Value.EndLifetimes` (`BC/Proofs/StrongEnd/Transport.lean`,
  `SharedSubtype.endLifetimesRec`, `Subtype.endLifetimesCtx_imageRec`) for the mixed family: the
  lifetime skeleton follows an `EndCtx` triple of the machine contexts, the function-pointer
  leaves an `EndCtx` triple of the typing contexts `kill(Γ, G)` (L6.6, `EndCtx.flat`), on which
  BC's transport is applied. The induction runs directly on the mixed derivation; the
  intermediate value of `Trans` is well formed and closed by `toKill` (`wellFormedL_iff`,
  `closed_iff`), so no sanitization is needed.
-/
module

public import BorrowCheck.LLBCA.Proofs.Ghost.MixedMeta
public import BorrowCheck.Tactics.PolarityCirc
public import BorrowCheck.BC.Proofs.StrongEnd.Transport
public import BorrowCheck.BC.Proofs.StrongEnd.SubstDecl
public import BorrowCheck.BC.Proofs.Reorganization

@[expose] public section

namespace BorrowCheck.BC.MixedEndAux

theorem Value.EndLifetimes.symbolic_inv {D : DeclCtx} {Ξ : LftCtx}
    {s : SymbolId} {l : Literal.Ty} {out : Value}
    (h : (Value.symbolic s l).EndLifetimes D Ξ out) : out = .symbolic s l := by
  cases h with
  | symbolic he ho => cases he; exact ho
  | lit he | var he | tuple he | box he | bot he | adt he | cons he
  | mutBorrowDead he | mutBorrowLive he | shrBorrowDead he | shrBorrowLive he
  | mutLoanDead he | mutLoanLive he | shrLoanDead he | shrLoanLive he
  | resLoan he | resBorrow he | ifThenElse he | fnPtr he => cases he

theorem Value.EndLifetimes.ifThenElse_inv {D : DeclCtx} {Ξ : LftCtx}
    {s : SymbolId} {τ₀ τ₁ out : Value}
    (h : (Value.ifThenElse s τ₀ τ₁).EndLifetimes D Ξ out) :
    ∃ τ'₀ τ'₁, out = .ifThenElse s τ'₀ τ'₁ ∧
      τ₀.EndLifetimes D Ξ τ'₀ ∧ τ₁.EndLifetimes D Ξ τ'₁ := by
  cases h with
  | ifThenElse he ho h₀ h₁ => cases he; exact ⟨_, _, ho, h₀, h₁⟩
  | lit he | var he | tuple he | box he | bot he | adt he | cons he
  | mutBorrowDead he | mutBorrowLive he | shrBorrowDead he | shrBorrowLive he
  | mutLoanDead he | mutLoanLive he | shrLoanDead he | shrLoanLive he
  | resLoan he | resBorrow he | symbolic he | fnPtr he => cases he

attribute [local simp] LftLiveNonempty.not_dead

theorem Value.EndLifetimes.resLoan_inv {D : DeclCtx} {Ξ : LftCtx}
    {α β : Option Lifetime} {τ_p τ_c τ_f out : Value}
    (h : (Value.resLoan α τ_p τ_c β τ_f).EndLifetimes D Ξ out) :
    ∃ p c f, out = .resLoan (LftCtx.endLft Ξ α) p c (LftCtx.endLft Ξ β) f ∧
      τ_p.EndLifetimes D Ξ p ∧ τ_c.EndLifetimes D Ξ c ∧ τ_f.EndLifetimes D Ξ f := by
  cases h with
  | resLoan hs ho hα hβ hp hc hf =>
      injection hs
      subst_free
      exact ⟨_, _, _, rfl, hp, hc, hf⟩
  | _ => simp only [reduceCtorEq] at *

theorem Value.EndLifetimes.resBorrow_inv {D : DeclCtx} {Ξ : LftCtx}
    {α β : Option Lifetime} {τ_p τ_f out : Value}
    (h : (Value.resBorrow α τ_p β τ_f).EndLifetimes D Ξ out) :
    ∃ p f, out = .resBorrow (LftCtx.endLft Ξ α) p (LftCtx.endLft Ξ β) f ∧
      τ_p.EndLifetimes D Ξ p ∧ τ_f.EndLifetimes D Ξ f := by
  cases h with
  | resBorrow hs ho hα hβ hp hf =>
      injection hs
      subst_free
      exact ⟨_, _, rfl, hp, hf⟩
  | _ => simp only [reduceCtorEq] at *

theorem Value.EndLifetimes.mutBorrow_normalize {D : DeclCtx} {Ξ : LftCtx}
    {α : Option Lifetime} {p p' c c' : Value}
    (hp : p.EndLifetimes D Ξ p') (hc : c.EndLifetimes D Ξ c') :
    (Value.mutBorrow α p c).EndLifetimes D Ξ (.mutBorrow (LftCtx.endLft Ξ α) p' c') := by
  by_cases hd : LftDead Ξ α
  · exact .mutBorrowDead rfl (by simp [LftCtx.endLft, hd]) hd hp hc
  · exact .mutBorrowLive rfl (by simp [LftCtx.endLft, hd]) (LftLiveNonempty.of_not_dead hd) hp hc

theorem Value.EndLifetimes.mutLoan_normalize {D : DeclCtx} {Ξ : LftCtx}
    {α : Option Lifetime} {τ τ' : Value} (h : τ.EndLifetimes D Ξ τ') :
    (Value.mutLoan α τ).EndLifetimes D Ξ (.mutLoan (LftCtx.endLft Ξ α) τ') := by
  by_cases hd : LftDead Ξ α
  · exact .mutLoanDead rfl (by simp [LftCtx.endLft, hd]) hd h
  · exact .mutLoanLive rfl (by simp [LftCtx.endLft, hd]) (LftLiveNonempty.of_not_dead hd) h

theorem fieldTypes_LC_of {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {T : String} {T_d : TypeDecl} {n : Nat} {αs : List (Option Lifetime)}
    {τs τf : List Value} (hd : D.HasTypeDecl T T_d)
    (hl : (Value.adt T (αs.map LftVar.ofOpt) τs).ClosedIn [])
    (hw : (Value.adt T (αs.map LftVar.ofOpt) τs).WellFormedL D Δ)
    (hf : T_d.fieldTypes n αs τs = τf) :
    ∀ k (hk : k < τf.length), τf[k].ClosedIn [] := by
  subst hf
  intro k hk
  exact (TypeDecl.fieldTypes_wellFormed hD hd (hw.toWF hl) k hk).closed

theorem endCtx_weaken {A A' B B' Ξ : BC.LftCtx} (h₁ : BC.Ctx.Le A' A)
    (h₂ : BC.Ctx.Le B B') (h : BC.EndCtx A B Ξ) : BC.EndCtx A' B' Ξ :=
  ⟨fun hab => h₂.lftLe (h.lftLe (h₁.lftLe hab)), fun hd => h₂.lftDead (h.lftDead (h₁.lftDead hd))⟩

/-- The leaf triple survives killing the same lifetime (`MutableLoan-Right`). -/
theorem leafKill {Γ Γ' : LLBCA.LftCtx} {G G' : Finset Lifetime} {Ξ : BC.LftCtx}
    (h : BC.EndCtx (Γ.toLftCtx.killSet G) (Γ'.toLftCtx.killSet G') Ξ) (α : Option Lifetime) :
    BC.EndCtx ((Γ.toLftCtx.kill α).killSet G) ((Γ'.toLftCtx.kill (LftCtx.endLft Ξ α)).killSet G') Ξ :=
  endCtx_weaken (BC.Ctx.Le.kill_killSet _ α G) (BC.Ctx.Le.killSet_kill _ _ G') (h.kill α)

/-- The per-subset typing triples of the `-FnPtr-Neg-Kill` leaves (proof-only, RC-22): a leaf
    read in `kill(Γ, G₀)`, `G₀ ⊆ G`, is ended into `kill(Γ′, G₀ ∩ G′)`. -/
def EndLeaf (Γ Γ' Ξ : BC.LftCtx) (G G' : Finset Lifetime) : Prop :=
  ∀ G₀ ⊆ G, BC.EndCtx (Γ.killSet G₀) (Γ'.killSet (G₀ ∩ G')) Ξ

/-- The triple of the whole `G` (read by `-FnPtr` at `∘`). -/
theorem EndLeaf.full {Γ Γ' Ξ : BC.LftCtx} {G G' : Finset Lifetime} (h : EndLeaf Γ Γ' Ξ G G') :
    BC.EndCtx (Γ.killSet G) (Γ'.killSet G') Ξ :=
  endCtx_weaken (BC.Ctx.Le.refl _) (BC.Ctx.Le.killSet_subset Γ' Finset.inter_subset_right)
    (h G subset_rfl)

theorem EndLeaf.kill {Γ Γ' : LLBCA.LftCtx} {G G' : Finset Lifetime} {Ξ : BC.LftCtx}
    (h : EndLeaf Γ.toLftCtx Γ'.toLftCtx Ξ G G') (α : Option Lifetime) :
    EndLeaf (Γ.toLftCtx.kill α) (Γ'.toLftCtx.kill (LftCtx.endLft Ξ α)) Ξ G G' :=
  fun G₀ h₀ => endCtx_weaken (BC.Ctx.Le.kill_killSet _ α G₀)
    (BC.Ctx.Le.killSet_kill _ _ (G₀ ∩ G')) ((h G₀ h₀).kill α)

theorem EndLeaf.flat_self (Γ : BC.LftCtx) (G : Finset Lifetime) : EndLeaf Γ Γ Γ G G :=
  fun G₀ h₀ => by
    rw [Finset.inter_eq_left.mpr h₀]
    exact BC.EndCtx.flat_self Γ G₀

private theorem dead_of_not_liveNonempty {Γ : BC.LftCtx} {a : Option Lifetime}
    (h : ¬ LftLiveNonempty Γ a) : LftDead Γ a := by
  rcases a with _ | x
  · exact .empty
  · exact LftDead.mem fun hx => h (LftLiveNonempty.iff_exists.mpr ⟨x, rfl, hx⟩)

/-- An ending triple survives killing the same set on both sides. -/
theorem endCtx_killSet_both {Γ Γ' Ξ : BC.LftCtx} (h : BC.EndCtx Γ Γ' Ξ) (G : Finset Lifetime) :
    BC.EndCtx (Γ.killSet G) (Γ'.killSet G) Ξ := by
  classical
  have hdead : ∀ {a : Option Lifetime}, LftDead (Γ.killSet G) a →
      LftDead (Γ'.killSet G) (Ξ.endLft a) := by
    intro a hd
    by_cases hl : LftLiveNonempty (Γ.killSet G) a
    · exact absurd hd (fun hd' => LftLiveNonempty.not_le_none hl (.deadLe hd'))
    · rcases a with _ | x
      · exact (h.lftDead .empty).killSet_mono G
      · by_cases hx : LftLive Γ x
        · obtain ⟨g, hg, hle⟩ : ∃ g ∈ G, LftLe Γ (some x) (some g) := by
            by_contra hn
            exact hl (LftLiveNonempty.iff_exists.mpr ⟨x, rfl, Finset.mem_filter.mpr ⟨hx, hn⟩⟩)
          have hle' := h.lftLe hle
          by_cases hgd : LftDead Ξ (some g)
          · have hn : Ξ.endLft (some g) = none := by simp [LftCtx.endLft, hgd]
            rw [hn] at hle'
            by_cases hl' : LftLiveNonempty Γ' (Ξ.endLft (some x))
            · exact absurd hle' (fun hle'' => LftLiveNonempty.not_le_none hl' hle'')
            · exact (dead_of_not_liveNonempty hl').killSet_mono G
          · have hs : Ξ.endLft (some g) = some g := by simp [LftCtx.endLft, hgd]
            rw [hs] at hle'
            exact .leDead (LftDead.killSet_mem Γ' hg) (hle'.killSet_mono G)
        · exact (h.lftDead (LftDead.mem hx)).killSet_mono G
  refine ⟨fun {a b} hab => ?_, hdead⟩
  by_cases hl : LftLiveNonempty (Γ.killSet G) a
  · exact (h.lftLe (hab.killSet_live_inv hl)).killSet_mono G
  · exact .deadLe (hdead (dead_of_not_liveNonempty hl))

/-- The per-subset triples from the triple of the contexts, when no ghost is dropped. -/
theorem EndLeaf.of_ctx {Γ Γ' Ξ : BC.LftCtx} {G G' : Finset Lifetime} (h : BC.EndCtx Γ Γ' Ξ)
    (hG : G ⊆ G') : EndLeaf Γ Γ' Ξ G G' := fun G₀ h₀ => by
  rw [Finset.inter_eq_left.mpr (h₀.trans hG)]
  exact endCtx_killSet_both h G₀

/-- A target context whose ghosts outside `G′` are dead: the per-subset triples follow from
    the triples at every subset `G₀` with the same ghosts on both sides. -/
theorem EndLeaf.of_same {Γ Γ' Ξ : BC.LftCtx} {G G' : Finset Lifetime}
    (h : ∀ G₀ ⊆ G, BC.EndCtx (Γ.killSet G₀) (Γ'.killSet G₀) Ξ)
    (hd : ∀ g ∈ G, g ∉ G' → g ∉ Γ'.live) : EndLeaf Γ Γ' Ξ G G' := fun G₀ h₀ => by
  have he : G₀ ∩ G' = G₀ \ (G₀ \ G') := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_sdiff]
    tauto
  rw [he]
  exact endCtx_weaken (BC.Ctx.Le.refl _) (BC.Ctx.Le.killSet_sdiff_dead fun a ha =>
    hd a (h₀ (Finset.mem_sdiff.mp ha).1) (Finset.mem_sdiff.mp ha).2) (h G₀ h₀)

set_option hygiene false in
local macro "wfr_close" : tactic => `(tactic| first
  | assumption
  | (simp only [Value.WellFormedL.tuple_iff, Value.WellFormedL.mutBorrow_iff,
      Value.WellFormedL.shrBorrow_iff, Value.WellFormedL.mutLoan_iff,
      Value.WellFormedL.shrLoan_iff, Value.WellFormedL.box_iff,
      Value.WellFormedL.resLoan_iff, Value.WellFormedL.resBorrow_iff,
      Value.WellFormedL.bot_iff, Value.WellFormedL.fnPtr_iff,
      Value.WellFormedL.ifThenElse_iff] at hwT ⊢
     first | assumption | simp_all))

set_option maxHeartbeats 1000000 in
/-- **`⊢_G ≤&` under lifetime ending.** -/
theorem sharedMixed_endTransport {D : DeclCtx} (hD : D.WellFormed) {Δ : LLBCA.TyVarCtx} :
    ∀ {Γ : LLBCA.LftCtx} {G : Finset Lifetime} {v w : Value},
      LLBCA.SharedSubtypeMixed D Δ Γ G .circ v w →
      v.WellFormedL D Δ.toBC → w.WellFormedL D Δ.toBC → v.ClosedIn [] → w.ClosedIn [] →
      ∀ {Ξ : LftCtx} {Γ' : LLBCA.LftCtx} {G' : Finset Lifetime} {τ'₀ τ'₁ : Value},
        EndCtx Γ.toLftCtx Γ'.toLftCtx Ξ →
        EndCtx (Γ.toLftCtx.killSet G) (Γ'.toLftCtx.killSet G') Ξ →
        v.EndLifetimes D Ξ τ'₀ → w.EndLifetimes D Ξ τ'₁ →
        LLBCA.SharedSubtypeMixed D Δ Γ' G' .circ τ'₀ τ'₁ := by
  intro Γ G v w h
  refine @LLBCA.SharedSubtypeMixed.rec D Δ
    (motive_1 := fun Γ G ε v w _ => ε = .circ → v.WellFormedL D Δ.toBC → w.WellFormedL D Δ.toBC →
      v.ClosedIn [] → w.ClosedIn [] →
      ∀ {Ξ : LftCtx} {Γ' : LLBCA.LftCtx} {G' : Finset Lifetime} {τ'₀ τ'₁ : Value},
        EndCtx Γ.toLftCtx Γ'.toLftCtx Ξ →
        EndCtx (Γ.toLftCtx.killSet G) (Γ'.toLftCtx.killSet G') Ξ →
        v.EndLifetimes D Ξ τ'₀ → w.EndLifetimes D Ξ τ'₁ →
        LLBCA.SharedSubtypeMixed D Δ Γ' G' .circ τ'₀ τ'₁)
    (motive_2 := fun Γ G ε p v w _ => ε = .circ → v.WellFormedL D Δ.toBC → w.WellFormedL D Δ.toBC →
      v.ClosedIn [] → w.ClosedIn [] →
      ∀ {Ξ : LftCtx} {Γ' : LLBCA.LftCtx} {G' : Finset Lifetime} {τ'₀ τ'₁ : Value},
        EndCtx Γ.toLftCtx Γ'.toLftCtx Ξ →
        EndCtx (Γ.toLftCtx.killSet G) (Γ'.toLftCtx.killSet G') Ξ →
        v.EndLifetimes D Ξ τ'₀ → w.EndLifetimes D Ξ τ'₁ →
        LLBCA.SharedSubtypeMixedV D Δ Γ' G' .circ p τ'₀ τ'₁)
    ?refl ?transRule ?literalValue ?mutBorrow ?shrBorrow ?mutLoan ?shrLoan ?resBorrow
    ?resBorrowActivate ?resBorrowRight ?resLoan ?resLoanActivate ?resLoanDeadRight ?box ?bot
    ?mutLoanDeadLeft ?shrLoanLeft ?mutLoanRight ?shrLoanRight ?tuple ?adt ?cons ?consAdt
    ?adtStruct ?fnPtr ?fnPtrPos ?fnPtrLink ?fnPtrNegKill ?fnPtrNegLocal ?symbolicElim ?symbolicSubtype ?ifThenElse ?covariant ?contravariant
    ?invariant _ _ _ _ _ h rfl
  case transRule =>
    pn_circ_intros; rename_i Γ G v₀ v₁ v₂ h₀₁ _ ih₀ ih₁ hw₀ hw₂ hc₀ hc₂ Ξ Γ' G' τ'₀ τ'₂ hctx hleaf e₀ e₂
    have hc₁ : v₁.ClosedIn [] := (h₀₁.closed_iff hD).mp hc₀
    have hw₁ := (h₀₁.wellFormedL_iff hD hc₀).mp hw₀
    obtain ⟨m, hm⟩ := Value.exists_endLifetimes (D := D) Ξ _ (Value.ClosedIn.toLCv hc₁)
    exact .transRule (ih₀ hw₀ hw₁ hc₀ hc₁ hctx hleaf e₀ hm) (ih₁ hw₁ hw₂ hc₁ hc₂ hctx hleaf hm e₂)
  case fnPtr =>
    pn_circ_intros; rename_i Γ G τ_fn τ'_fn n C C' τs τs' τ τ' he₀ he₁ hfn hw₀ hw₁ hc₀ hc₁ Ξ Γ' G' σ₀ σ₁ hctx hleaf
      e₀ e₁
    subst he₀ he₁
    obtain ⟨C₀, τe₀, τ₀, rfl, -⟩ := e₀.fnPtr_inv
    obtain ⟨C₁, τe₁, τ₁, rfl, -⟩ := e₁.fnPtr_inv
    exact .fnPtr rfl rfl rfl (hfn.endLifetimesRec hD hleaf hw₀ e₀ e₁ hc₀ hc₁)
  case literalValue =>
      pn_circ_intros; rename_i he₀ he₁ hw hwT hlS hlT Ξ Γ' G' τ'₀ τ'₁ hctx hleaf h₀ h₁
      subst he₀; subst he₁
      have ho₀ := h₀.lit_inv
      have ho₁ := h₁.lit_inv
      rw [ho₀, ho₁]
      exact .literalValue rfl rfl
  case fnPtrPos => pn_circ_absurd
  case fnPtrLink => pn_circ_absurd
  case fnPtrNegKill => pn_circ_absurd
  case fnPtrNegLocal => pn_circ_absurd
  case symbolicElim =>
      pn_circ_intros; rename_i he₀ he₁ hw hwT hlS hlT Ξ Γ' G' τ'₀ τ'₁ hctx hleaf h₀ h₁
      subst he₀; subst he₁
      rw [MixedEndAux.Value.EndLifetimes.symbolic_inv h₀, h₁.lit_inv]
      exact .symbolicElim rfl rfl
  case symbolicSubtype =>
      pn_circ_intros; rename_i he₀ he₁ hs ih hw hwT hlS hlT Ξ Γ' G' τ'₀ τ'₁ hctx hleaf h₀ h₁
      subst he₀; subst he₁
      rw [MixedEndAux.Value.EndLifetimes.symbolic_inv h₀, MixedEndAux.Value.EndLifetimes.symbolic_inv h₁]
      exact .symbolicSubtype rfl rfl
        (ih (by simp) (by simp) (by simp [Value.ClosedIn]) (by simp [Value.ClosedIn]) hctx hleaf (.lit rfl rfl)
          (.lit rfl rfl))
  case ifThenElse =>
      pn_circ_intros; rename_i he₀ he₁ hs₀ hs₁ ih₀ ih₁ hw hwT hlS hlT Ξ Γ' G' τ'₀ τ'₁ hctx hleaf h₀ h₁
      subst he₀; subst he₁
      obtain ⟨a₀, a₁, ho₀, ha₀, ha₁⟩ := MixedEndAux.Value.EndLifetimes.ifThenElse_inv h₀
      obtain ⟨b₀, b₁, ho₁, hb₀, hb₁⟩ := MixedEndAux.Value.EndLifetimes.ifThenElse_inv h₁
      rw [ho₀, ho₁]
      have hr := Value.WellFormedL.ifThenElse_iff.mp hw
      exact .ifThenElse rfl rfl (ih₀ hr.2.1 (by wfr_close) (by lcv_close) (by lcv_close) hctx hleaf ha₀ hb₀)
        (ih₁ hr.2.2 (by wfr_close) (by lcv_close) (by lcv_close) hctx hleaf ha₁ hb₁)
  case resLoan =>
      pn_circ_intros; rename_i he₀ he₁ hα hβ hpc hc hf ihc ihf hw hwT hlS hlT Ξ Γ' G' τ'₀ τ'₁ hctx hleaf h₀ h₁
      subst he₀; subst he₁
      obtain ⟨ap, ac, af, ho₀, hep₀, hec₀, hef₀⟩ := MixedEndAux.Value.EndLifetimes.resLoan_inv h₀
      obtain ⟨bp, bc, bf, ho₁, hep₁, hec₁, hef₁⟩ := MixedEndAux.Value.EndLifetimes.resLoan_inv h₁
      rw [ho₀, ho₁]
      have hr := Value.WellFormedL.resLoan_iff.mp hw
      exact .resLoan rfl rfl (hctx.lftLe hα) (hctx.lftLe hβ)
        (hpc.endLifetimesRec hD hr.2.2.1 hep₀ hep₁)
        (ihc hr.2.2.2.1 (by wfr_close) (by lcv_close) (by lcv_close) hctx hleaf hec₀ hec₁)
        (ihf hr.2.2.2.2 (by wfr_close) (by lcv_close) (by lcv_close) hctx hleaf hef₀ hef₁)
  case resBorrow =>
      pn_circ_intros; rename_i he₀ he₁ hα hβ hp hf ihp ihf hw hwT hlS hlT Ξ Γ' G' τ'₀ τ'₁ hctx hleaf h₀ h₁
      subst he₀; subst he₁
      obtain ⟨ap, af, ho₀, hep₀, hef₀⟩ := MixedEndAux.Value.EndLifetimes.resBorrow_inv h₀
      obtain ⟨bp, bf, ho₁, hep₁, hef₁⟩ := MixedEndAux.Value.EndLifetimes.resBorrow_inv h₁
      rw [ho₀, ho₁]
      have hr := Value.WellFormedL.resBorrow_iff.mp hw
      exact .resBorrow rfl rfl (hctx.lftLe hα) (hctx.lftLe hβ)
        (ihp hr.2.1 (by wfr_close) (by lcv_close) (by lcv_close) hctx hleaf hep₀ hep₁)
        (ihf ((hf.wellFormedL_iff hD).mpr hr.2.2) (by wfr_close) (by lcv_close) (by lcv_close) hctx hleaf hef₁ hef₀)
  case resLoanActivate =>
      pn_circ_intros; rename_i he₀ he₁ hd hpc hcf hw hwT hlS hlT Ξ Γ' G' τ'₀ τ'₁ hctx hleaf h₀ h₁
      subst he₀; subst he₁
      obtain ⟨ap, ac, af, ho₀, hep₀, hec₀, hef₀⟩ := MixedEndAux.Value.EndLifetimes.resLoan_inv h₀
      obtain ⟨bf, ho₁, hef₁⟩ := h₁.mutLoan_inv
      rw [ho₀, ho₁]
      have hr := Value.WellFormedL.resLoan_iff.mp hw
      exact .transRule (.resLoanActivate rfl rfl (hctx.lftDead hd)
        (hpc.endLifetimesRec hD hr.2.2.1 hep₀ hec₀)
        (hcf.endLifetimesRec hD hr.2.2.2.1 hec₀ hef₀))
        (.mutLoan rfl rfl (.refl rfl) (LLBCA.SharedSubtypeMixed.of_bc (BC.Value.EndLifetimes.relatedRec hD hef₀ hr.2.2.2.2 (by lcv_close) hef₁).2.2.1))
  case resBorrowActivate =>
      pn_circ_intros; rename_i he₀ he₁ hd hw hwT hlS hlT Ξ Γ' G' τ'₀ τ'₁ hctx hleaf h₀ h₁
      subst he₀; subst he₁
      obtain ⟨ap, af, ho₀, hep₀, hef₀⟩ := MixedEndAux.Value.EndLifetimes.resBorrow_inv h₀
      obtain ⟨bf, bp, ho₁, hef₁, hep₁⟩ := h₁.mutBorrow_inv
      rw [ho₀, ho₁]
      have hr := Value.WellFormedL.resBorrow_iff.mp hw
      exact .transRule (.resBorrowActivate rfl rfl (hctx.lftDead hd))
        (.mutBorrow rfl rfl (.refl rfl)
          (LLBCA.SharedSubtypeMixed.of_bc (BC.Value.EndLifetimes.relatedRec hD hef₀ hr.2.2 (by lcv_close) hef₁).2.2.2)
          (LLBCA.SharedSubtypeMixed.of_bc (BC.Value.EndLifetimes.relatedRec hD hep₀ hr.2.1 (by lcv_close) hep₁).2.2.1))
  case resLoanDeadRight =>
      pn_circ_intros; rename_i he₀ he₁ hd hpc hcf hw hwT hlS hlT Ξ Γ' G' τ'₀ τ'₁ hctx hleaf h₀ h₁
      subst he₀; subst he₁
      obtain ⟨af, ho₀, hef₀⟩ := h₀.mutLoan_inv
      obtain ⟨bp, bc, bf, ho₁, hep₁, hec₁, hef₁⟩ := MixedEndAux.Value.EndLifetimes.resLoan_inv h₁
      rw [ho₀, ho₁]
      have hwf := Value.WellFormedL.mutLoan_iff.mp hw
      have hwc := (Compat.wellFormedL_iff hD hcf).mpr hwf
      have hwp := (Compat.wellFormedL_iff hD hpc).mpr hwc
      exact .transRule
        (.mutLoan rfl rfl (.refl rfl) (LLBCA.SharedSubtypeMixed.of_bc (BC.Value.EndLifetimes.relatedRec hD hef₀ hwf (by lcv_close) hef₁).2.2.1))
        (.resLoanDeadRight rfl rfl (hctx.lftDead hd)
          (hpc.endLifetimesRec hD hwp hep₁ hec₁) (hcf.endLifetimesRec hD hwc hec₁ hef₁))
  case resBorrowRight =>
      pn_circ_intros; rename_i he₀ he₁ hw hwT hlS hlT Ξ Γ' G' τ'₀ τ'₁ hctx hleaf h₀ h₁
      subst he₀; subst he₁
      obtain ⟨af, ap, ho₀, hef₀, hep₀⟩ := h₀.mutBorrow_inv
      obtain ⟨bp, bf, ho₁, hep₁, hef₁⟩ := MixedEndAux.Value.EndLifetimes.resBorrow_inv h₁
      rw [ho₀, ho₁]
      have hr := Value.WellFormedL.mutBorrow_iff.mp hw
      exact .transRule
        (.mutBorrow rfl rfl (.refl rfl)
          (LLBCA.SharedSubtypeMixed.of_bc (BC.Value.EndLifetimes.relatedRec hD hef₀ hr.2.1 (by lcv_close) hef₁).2.2.2)
          (LLBCA.SharedSubtypeMixed.of_bc (BC.Value.EndLifetimes.relatedRec hD hep₀ hr.2.2 (by lcv_close) hep₁).2.2.1))
        (.resBorrowRight rfl rfl)
  case refl =>
      pn_circ_intros; rename_i heq hw hwT hlS hlT Ξ Γ' G' τ'₀ τ'₁ hctx hleaf h₀ h₁
      subst heq
      -- `End-Bottom` is non-deterministic, so the two endings need not be
      -- equal; they are however related by shared subtyping
      exact (LLBCA.SharedSubtypeMixed.of_bc (BC.Value.EndLifetimes.relatedRec hD h₀ hw (by lcv_close) h₁).2.2.1)
  case mutBorrow =>
      pn_circ_intros; rename_i he₀ he₁ hle hp hinner ihp ih hw hwT hlS hlT Ξ Γ' G' τ'₀ τ'₁ hctx hleaf h₀ h₁
      subst he₀
      subst he₁
      obtain ⟨a_p, a_c, hout₀, ha_p, ha_c⟩ :=
        Value.EndLifetimes.mutBorrow_inv (out := τ'₀) h₀
      obtain ⟨b_p, b_c, hout₁, hb_p, hb_c⟩ :=
        Value.EndLifetimes.mutBorrow_inv (out := τ'₁) h₁
      rw [hout₀]
      rw [hout₁]
      have hwb := Value.WellFormedL.mutBorrow_iff.mp hw
      exact .mutBorrow rfl rfl (hctx.lftLe hle)
        (ihp ((hp.wellFormedL_iff hD).mpr hwb.2.1) (by wfr_close) (by lcv_close) (by lcv_close) hctx hleaf hb_p ha_p)
        (ih hwb.2.2 (by wfr_close) (by lcv_close) (by lcv_close) hctx hleaf ha_c hb_c)
  case shrBorrow =>
      pn_circ_intros; rename_i he₀ he₁ hle hinner ih hw hwT hlS hlT Ξ Γ' G' τ'₀ τ'₁ hctx hleaf h₀ h₁
      subst he₀
      subst he₁
      obtain ⟨a, hout₀, ha⟩ :=
        Value.EndLifetimes.shrBorrow_inv (out := τ'₀) h₀
      obtain ⟨b, hout₁, hb⟩ :=
        Value.EndLifetimes.shrBorrow_inv (out := τ'₁) h₁
      rw [hout₀]
      rw [hout₁]
      exact .shrBorrow rfl rfl (hctx.lftLe hle)
        (ih (Value.WellFormedL.shrBorrow_iff.mp hw) (by wfr_close) (by lcv_close) (by lcv_close) hctx hleaf ha hb)
  case mutLoan =>
      pn_circ_intros; rename_i he₀ he₁ hle hinner ih hw hwT hlS hlT Ξ Γ' G' τ'₀ τ'₁ hctx hleaf h₀ h₁
      subst he₀
      subst he₁
      obtain ⟨a, hout₀, ha⟩ :=
        Value.EndLifetimes.mutLoan_inv (out := τ'₀) h₀
      obtain ⟨b, hout₁, hb⟩ :=
        Value.EndLifetimes.mutLoan_inv (out := τ'₁) h₁
      rw [hout₀]
      rw [hout₁]
      exact .mutLoan rfl rfl (hctx.lftLe hle)
        (ih (Value.WellFormedL.mutLoan_iff.mp hw) (by wfr_close) (by lcv_close) (by lcv_close) hctx hleaf ha hb)
  case shrLoan =>
      pn_circ_intros; rename_i he₀ he₁ hinner ih hw hwT hlS hlT Ξ Γ' G' τ'₀ τ'₁ hctx hleaf h₀ h₁
      subst he₀
      subst he₁
      obtain ⟨a, hout₀, ha⟩ :=
        Value.EndLifetimes.shrLoan_inv (out := τ'₀) h₀
      obtain ⟨b, hout₁, hb⟩ :=
        Value.EndLifetimes.shrLoan_inv (out := τ'₁) h₁
      rw [hout₀]
      rw [hout₁]
      exact .shrLoan rfl rfl (ih (Value.WellFormedL.shrLoan_iff.mp hw) (by wfr_close)
        (by lcv_close) (by lcv_close) hctx hleaf ha hb)
  case box =>
      pn_circ_intros; rename_i he₀ he₁ hinner ih hw hwT hlS hlT Ξ Γ' G' τ'₀ τ'₁ hctx hleaf h₀ h₁
      subst he₀
      subst he₁
      cases h₀ with
      | box hsource hout₀ ha =>
        injection hsource
        subst_vars
        cases h₁ with
        | box hsource hout₁ hb =>
          injection hsource
          subst_vars
          exact .box rfl rfl (ih (Value.WellFormedL.box_iff.mp hw) (by wfr_close) (by lcv_close)
            (by lcv_close) hctx hleaf ha hb)
        | _ => simp only [reduceCtorEq] at *
      | _ => simp only [reduceCtorEq] at *
  case tuple =>
      pn_circ_intros; rename_i τs τs' he₀ he₁ hlen hsubs ih hw hwT hlS hlT Ξ Γ' G' τ'₀ τ'₁ hctx hleaf h₀ h₁
      subst he₀
      subst he₁
      cases h₀ with
      | tuple hsource hout₀ hlenA ha =>
        injection hsource
        subst_vars
        cases h₁ with
        | tuple hsource hout₁ hlenB hb =>
          injection hsource
          subst_vars
          exact .tuple rfl rfl
            (hlenA.symm.trans (hlen.trans hlenB))
            (fun i hi =>
              ih i (by grind) (Value.WellFormedL.tuple_iff.mp hw _ (List.getElem_mem (by grind)))
                (by wfr_close) (by lcv_close) (by lcv_close) hctx hleaf
                (ha i (by grind))
                (hb i (by grind)))
        | _ => simp only [reduceCtorEq] at *
      | _ => simp only [reduceCtorEq] at *
  case bot =>
      pn_circ_intros; rename_i he₀ he₁ hc hw hwT hlS hlT Ξ Γ' G' τ'₀ τ'₁ hctx hleaf h₀ h₁
      subst he₀
      subst he₁
      cases h₁ with
      | bot hsource hout hcb =>
        injection hsource with hsource
        subst hsource
        subst hout
        exact .bot rfl rfl
          (Compat.trans ((h₀.wellFormedL_compat hD (Δ := Δ.toBC)).2 hw).symm
            (hc.trans hcb))
      | _ => simp only [reduceCtorEq] at *
  case mutLoanDeadLeft =>
      pn_circ_intros; rename_i he₀ he₁ hdead hinner ih hw hwT hlS hlT Ξ Γ' G' τ'₀ τ'₁ hctx hleaf h₀ h₁
      subst he₀
      subst he₁
      obtain ⟨a, hout₀, ha⟩ :=
        Value.EndLifetimes.mutLoan_inv (out := τ'₀) h₀
      rw [hout₀]
      exact .mutLoanDeadLeft rfl rfl
        (hctx.lftDead hdead) (ih (Value.WellFormedL.mutLoan_iff.mp hw) (by wfr_close)
          (by lcv_close) (by lcv_close) hctx hleaf ha h₁)
  case shrLoanLeft =>
      pn_circ_intros; rename_i he₀ he₁ hinner ih hw hwT hlS hlT Ξ Γ' G' τ'₀ τ'₁ hctx hleaf h₀ h₁
      subst he₀
      subst he₁
      obtain ⟨a, hout₀, ha⟩ :=
        Value.EndLifetimes.shrLoan_inv (out := τ'₀) h₀
      rw [hout₀]
      apply LLBCA.SharedSubtypeMixed.shrLoanLeft
      · rfl
      · rfl
      · exact ih (Value.WellFormedL.shrLoan_iff.mp hw) (by wfr_close) (by lcv_close) (by lcv_close) hctx hleaf ha h₁
  case mutLoanRight =>
      pn_circ_intros; rename_i v₀ v₁ α τ τ' he₀ he₁ hinner ih hw hwT hlS hlT Ξ Γ' G' τ'₀ τ'₁ hctx hleaf h₀ h₁
      subst he₀
      subst he₁
      obtain ⟨b, hout₁, hb⟩ :=
        Value.EndLifetimes.mutLoan_inv (out := τ'₁) h₁
      rw [hout₁]
      apply LLBCA.SharedSubtypeMixed.mutLoanRight
      · rfl
      · rfl
      · exact ih (Γ' := Γ'.kill (LftCtx.endLft Ξ α)) hw (by wfr_close) (by lcv_close)
          (by lcv_close) (hctx.kill α) (leafKill hleaf α) h₀ hb
  case shrLoanRight =>
      pn_circ_intros; rename_i he₀ he₁ hinner ih hw hwT hlS hlT Ξ Γ' G' τ'₀ τ'₁ hctx hleaf h₀ h₁
      subst he₀
      subst he₁
      obtain ⟨b, hout₁, hb⟩ :=
        Value.EndLifetimes.shrLoan_inv (out := τ'₁) h₁
      rw [hout₁]
      exact .shrLoanRight rfl rfl (ih hw (by wfr_close) (by lcv_close) (by lcv_close) hctx hleaf h₀ hb)
  case adt =>
      pn_circ_intros
      rename_i he₀ he₁ hd hlenα hlenτ hlfts hargs _ ih hw hwT hlS hlT Ξ Γ' G' τ'₀ τ'₁ hctx hleaf h₀ h₁
      subst he₀
      subst he₁
      obtain ⟨τe₀, hout₀, hlen₀, hend₀⟩ :=
        Value.EndLifetimes.adt_inv (out := τ'₀) h₀
      obtain ⟨τe₁, hout₁, hlen₁, hend₁⟩ :=
        Value.EndLifetimes.adt_inv (out := τ'₁) h₁
      subst hout₀
      subst hout₁
      refine .adt rfl rfl hd (by simpa [endLftArgs] using hlenα)
        (by omega) (fun i hi => ?_) (fun j hj => ?_) (fun _ _ hne => absurd rfl hne)
      · have hlft := hlfts i (by simpa [endLftArgs] using hi)
        simpa only [endLftArgs_eq_map, List.getElem_map] using
          hctx.lftComp hlft
      · exact ih j (by omega) ((Value.WellFormedL.adt_iff.mp hw).2 _ (List.getElem_mem (by omega)))
          ((Value.WellFormedL.adt_iff.mp hwT).2 _ (List.getElem_mem (by omega)))
          (by lcv_close) (by lcv_close) hctx hleaf
          (hend₀ j (by omega)) (hend₁ j (by omega))
  case cons =>
      pn_circ_intros; rename_i he₀ he₁ hlenτ hcompat hlenυ hfields ihυ hw hwT hlS hlT Ξ Γ' G' τ'₀ τ'₁ hctx hleaf h₀ h₁
      subst he₀
      subst he₁
      obtain ⟨τe₀, υe₀, hout₀, hlenτ₀, hlenυ₀, hendτ₀, hendυ₀⟩ :=
        Value.EndLifetimes.cons_inv (out := τ'₀) h₀
      obtain ⟨τe₁, υe₁, hout₁, hlenτ₁, hlenυ₁, hendτ₁, hendυ₁⟩ :=
        Value.EndLifetimes.cons_inv (out := τ'₁) h₁
      subst hout₀
      subst hout₁
      have hwc := Value.WellFormedL.cons_iff.mp hw
      refine .cons rfl rfl (by omega) ?_ (by omega) (fun k hk => ?_)
      · intro j hj
        exact (hendτ₀ j (by omega)).symm.trans
          ((hcompat j (by omega)).trans (hendτ₁ j (by omega)))
      · exact ihυ k (by omega) (hwc.2.2 _ (List.getElem_mem (by omega)))
          ((Value.WellFormedL.cons_iff.mp hwT).2.2 _ (List.getElem_mem (by omega)))
          (by lcv_close) (by lcv_close) hctx hleaf
          (hendυ₀ k (by omega)) (hendυ₁ k (by omega))
  case consAdt =>
      pn_circ_intros; rename_i he₀ he₁ hd hlenα hlenτ hcompat hn hf hlenυ hfields ihυ hw hwT hlS
        hlT Ξ Γ' G' τ'₀ τ'₁ hctx hleaf h₀ h₁
      -- The declared field types are instantiated at the *current* arguments,
      -- and `TypeDecl.fieldTypes_endLifetimes` says instantiation commutes
      -- with ending. No bottom-freedom condition is needed: `End-Bottom` may
      -- replace a bottom annotation by any compatible type, and
      -- instantiation preserves the layout.
      subst he₀
      subst he₁
      obtain ⟨τe₀, υe₀, hout₀, hlenτ₀, hlenυ₀, hendτ₀, hendυ₀⟩ :=
        Value.EndLifetimes.cons_inv (out := τ'₀) h₀
      obtain ⟨τe₁, hout₁, hlen₁, hend₁⟩ :=
        Value.EndLifetimes.adt_inv (out := τ'₁) h₁
      subst hout₀
      subst hout₁
      have hwc := Value.WellFormedL.cons_iff.mp hw
      have hwa := Value.WellFormedL.adt_iff.mp
        ((LLBCA.SharedSubtypeMixed.consAdt rfl rfl hd hlenα hlenτ hcompat hn hf hlenυ
          hfields).wellFormedL_iff hD |>.mp hw)
      obtain ⟨T_da, hda, _, hlena⟩ := hwa.1
      obtain rfl := hda.unique hd
      have hokf : SubstWfOk D T_da Δ.toBC _ _ :=
        ⟨hD, hlena, hlena.trans hlen₁, hwa.2,
          (fun v hv => by
            obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hv
            exact ((hend₁ j (by omega)).wellFormedL_iff hD).mp
              (hwa.2 _ (List.getElem_mem (by omega)))),
          List.ext_getElem (by simpa using hlen₁) (fun j hj _ => by
            simp only [List.getElem_map]
            exact ((hend₁ j (by simpa using hj)).shape).symm),
          (by
            have hc := hlT
            simp only [Value.ClosedIn, Values.LC_iff] at hc
            exact hc.2),
          (fun v hv => by
            obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hv
            have hc := hlT
            simp only [Value.ClosedIn, Values.LC_iff] at hc
            exact Value.EndLifetimes.closed hD (hend₁ j (by omega))
              (hc.2 _ (List.getElem_mem (by omega))))⟩
      obtain ⟨hlenf, hendf⟩ :=
        TypeDecl.fieldTypes_endLifetimes (Δ := Δ.toBC)
          (hD.wellFormedCtors hd) hokf hlen₁ hend₁ hf
      refine .consAdt rfl rfl hd (by simpa [endLftArgs] using hlenα)
        (by omega) ?_ hn rfl (by omega) (fun k hk => ?_)
      · intro j hj
        exact (hendτ₀ j (by omega)).symm.trans
          ((hcompat j (by omega)).trans
            (((hend₁ j (by omega)).wellFormedL_compat hD).2
              (hwa.2 _ (List.getElem_mem (by omega)))))
      · exact ihυ k (by omega) (hwc.2.2 _ (List.getElem_mem (by omega)))
          ((hf ▸ TypeDecl.fieldTypes_wellFormedL hD hd hwT) k (by omega))
          (by lcv_close) (fieldTypes_LC_of hD hd hlT hwT hf k (by omega)) hctx hleaf
          (hendυ₀ k (by omega)) (hendf k (by omega))
  case adtStruct =>
      pn_circ_intros; rename_i he₀ he₁ hd hlenα hone hlenτ hcompat hf hlenυ hfields ihυ hw hwT hlS
        hlT Ξ Γ' G' τ'₀ τ'₁ hctx hleaf h₀ h₁
      subst he₀
      subst he₁
      obtain ⟨τe₀, hout₀, hlen₀, hend₀⟩ :=
        Value.EndLifetimes.adt_inv (out := τ'₀) h₀
      obtain ⟨τe₁, υe₁, hout₁, hlenτ₁, hlenυ₁, hendτ₁, hendυ₁⟩ :=
        Value.EndLifetimes.cons_inv (out := τ'₁) h₁
      subst hout₀
      subst hout₁
      have hwa := Value.WellFormedL.adt_iff.mp hw
      obtain ⟨T_da, hda, _, hlena⟩ := hwa.1
      obtain rfl := hda.unique hd
      have hτfwf := hf ▸ TypeDecl.fieldTypes_wellFormedL hD hd hw
      have hokf : SubstWfOk D T_da Δ.toBC _ _ :=
        ⟨hD, hlena, hlena.trans hlen₀, hwa.2,
          (fun v hv => by
            obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hv
            exact ((hend₀ j (by omega)).wellFormedL_iff hD).mp
              (hwa.2 _ (List.getElem_mem (by omega)))),
          List.ext_getElem (by simpa using hlen₀) (fun j hj _ => by
            simp only [List.getElem_map]
            exact ((hend₀ j (by simpa using hj)).shape).symm),
          (by
            have hc := hlS
            simp only [Value.ClosedIn, Values.LC_iff] at hc
            exact hc.2),
          (fun v hv => by
            obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hv
            have hc := hlS
            simp only [Value.ClosedIn, Values.LC_iff] at hc
            exact Value.EndLifetimes.closed hD (hend₀ j (by omega))
              (hc.2 _ (List.getElem_mem (by omega))))⟩
      obtain ⟨hlenf, hendf⟩ :=
        TypeDecl.fieldTypes_endLifetimes (Δ := Δ.toBC)
          (hD.wellFormedCtors hd) hokf hlen₀ hend₀ hf
      refine .adtStruct rfl rfl hd (by simpa [endLftArgs] using hlenα)
        hone (by omega) ?_ rfl (by omega) (fun k hk => ?_)
      · intro j hj
        exact (((hend₀ j (by omega)).wellFormedL_compat hD).2
          (hwa.2 _ (List.getElem_mem (by omega)))).symm.trans
          ((hcompat j (by omega)).trans (hendτ₁ j (by omega)))
      · exact ihυ k (by omega) (hτfwf k (by omega))
          ((Value.WellFormedL.cons_iff.mp hwT).2.2 _ (List.getElem_mem (by omega)))
          (fieldTypes_LC_of hD hd hlS hw hf k (by omega)) (by lcv_close) hctx hleaf
          (hendf k (by omega)) (hendυ₁ k (by omega))
  case covariant =>
      pn_circ_intros; rename_i _ ih hwv hwT hlS hlT Ξ Γ' G' σ₀ σ₁ hctx' hleaf hs₀ hs₁
      exact .covariant (ih hwv (by wfr_close) (by lcv_close) (by lcv_close) hctx' hleaf hs₀ hs₁)
  case contravariant =>
      pn_circ_intros; rename_i hs ih hwv hwT hlS hlT Ξ Γ' G' σ₀ σ₁ hctx' hleaf hs₀ hs₁
      exact .contravariant (ih ((hs.wellFormedL_iff hD).mpr hwv) (by wfr_close) (by lcv_close)
        (by lcv_close) hctx' hleaf hs₁ hs₀)
  case invariant =>
      pn_circ_intros; rename_i hs _ ih ih' hwv hwT hlS hlT Ξ Γ' G' σ₀ σ₁ hctx' hleaf hs₀ hs₁
      exact .invariant (ih hwv (by wfr_close) (by lcv_close) (by lcv_close) hctx' hleaf hs₀ hs₁)
        (ih' ((hs.wellFormedL_iff hD).mp hwv) (by wfr_close) (by lcv_close) (by lcv_close) hctx' hleaf hs₁ hs₀)
set_option maxHeartbeats 1000000 in
/-- **`⊢_G ≤` and `⊢_G^inside ≤ ⊥` under lifetime ending** (proven together). -/
private theorem endBlock {D : DeclCtx} (hD : D.WellFormed) {Δ : LLBCA.TyVarCtx} :
    (∀ {Γ : LLBCA.LftCtx} {G : Finset Lifetime} {ε : LLBCA.Polarity} {Α : LftSet} {v w : Value},
      LLBCA.SubtypeMixed D Δ Γ G ε Α v w → ε = .circ → v.WellFormedL D Δ.toBC → w.WellFormedL D Δ.toBC →
      v.ClosedIn [] → w.ClosedIn [] →
      ∀ {Ξ : LftCtx} {Γ' : LLBCA.LftCtx} {G' : Finset Lifetime} {σ₀ σ₁ : Value},
        EndCtx Γ.toLftCtx Γ'.toLftCtx Ξ →
        EndCtx (Γ.toLftCtx.killSet G) (Γ'.toLftCtx.killSet G') Ξ →
        v.EndLifetimes D Ξ σ₀ → w.EndLifetimes D Ξ σ₁ →
        LLBCA.SubtypeMixed D Δ Γ' G' .circ (Α.image (LftCtx.endLft Ξ)) σ₀ σ₁) ∧
    (∀ {Γ : LLBCA.LftCtx} {G : Finset Lifetime} {ε : LLBCA.Polarity} {Α : LftSet} {inside : Bool} {v : Value},
      LLBCA.ForgettableMixed D Δ Γ G ε Α inside v → ε = .circ → v.WellFormedL D Δ.toBC → v.ClosedIn [] →
      ∀ {Ξ : LftCtx} {Γ' : LLBCA.LftCtx} {G' : Finset Lifetime} {σ : Value},
        EndCtx Γ.toLftCtx Γ'.toLftCtx Ξ →
        EndCtx (Γ.toLftCtx.killSet G) (Γ'.toLftCtx.killSet G') Ξ →
        v.EndLifetimes D Ξ σ →
        LLBCA.ForgettableMixed D Δ Γ' G' .circ (Α.image (LftCtx.endLft Ξ)) inside σ) := by
  refine ⟨@LLBCA.SubtypeMixed.rec D Δ
    (motive_1 := fun Γ G ε Α v w _ => ε = .circ → v.WellFormedL D Δ.toBC → w.WellFormedL D Δ.toBC →
      v.ClosedIn [] → w.ClosedIn [] →
      ∀ {Ξ : LftCtx} {Γ' : LLBCA.LftCtx} {G' : Finset Lifetime} {σ₀ σ₁ : Value},
        EndCtx Γ.toLftCtx Γ'.toLftCtx Ξ →
        EndCtx (Γ.toLftCtx.killSet G) (Γ'.toLftCtx.killSet G') Ξ →
        v.EndLifetimes D Ξ σ₀ → w.EndLifetimes D Ξ σ₁ →
        LLBCA.SubtypeMixed D Δ Γ' G' .circ (Α.image (LftCtx.endLft Ξ)) σ₀ σ₁)
    (motive_2 := fun Γ G ε p v w _ => ε = .circ → v.WellFormedL D Δ.toBC → w.WellFormedL D Δ.toBC →
      v.ClosedIn [] → w.ClosedIn [] →
      ∀ {Ξ : LftCtx} {Γ' : LLBCA.LftCtx} {G' : Finset Lifetime} {σ₀ σ₁ : Value},
        EndCtx Γ.toLftCtx Γ'.toLftCtx Ξ →
        EndCtx (Γ.toLftCtx.killSet G) (Γ'.toLftCtx.killSet G') Ξ →
        v.EndLifetimes D Ξ σ₀ → w.EndLifetimes D Ξ σ₁ →
        LLBCA.SubtypeMixedV D Δ Γ' G' .circ p σ₀ σ₁)
    (motive_3 := fun Γ G ε Α inside v _ => ε = .circ → v.WellFormedL D Δ.toBC → v.ClosedIn [] →
      ∀ {Ξ : LftCtx} {Γ' : LLBCA.LftCtx} {G' : Finset Lifetime} {σ : Value},
        EndCtx Γ.toLftCtx Γ'.toLftCtx Ξ →
        EndCtx (Γ.toLftCtx.killSet G) (Γ'.toLftCtx.killSet G') Ξ →
        v.EndLifetimes D Ξ σ →
        LLBCA.ForgettableMixed D Δ Γ' G' .circ (Α.image (LftCtx.endLft Ξ)) inside σ)
    ?refl ?transRule ?literalValue ?mutBorrow ?shrBorrow ?mutLoan ?resBorrow ?resBorrowActivate
    ?resBorrowRight ?resLoan ?resLoanActivate ?resLoanDeadRight ?shrLoan ?shrLoanSubsumed ?box
    ?bot ?mutLoanDeadLeft ?shrLoanDeadLeft ?mutLoanRight ?mutLoanSame ?shrLoanRight ?tuple ?adt
    ?cons ?consAdt ?adtStruct ?fnPtr ?fnPtrPos ?fnPtrLink ?fnPtrNegKill ?fnPtrNegLocal ?symbolicElim ?symbolicSubtype ?ifThenElse ?covariant
    ?contravariant ?invariant ?fVar ?fBox ?fLit ?fShrBorrow ?fBot ?fFnPtr ?fTuple ?fMutLoan
    ?fShrLoan ?fMutBorrow ?fResBorrow ?fResLoan ?fAdt ?fCons ?fStruct ?fSymbolic ?fIfThenElse,
    @LLBCA.ForgettableMixed.rec D Δ
    (motive_1 := fun Γ G ε Α v w _ => ε = .circ → v.WellFormedL D Δ.toBC → w.WellFormedL D Δ.toBC →
      v.ClosedIn [] → w.ClosedIn [] →
      ∀ {Ξ : LftCtx} {Γ' : LLBCA.LftCtx} {G' : Finset Lifetime} {σ₀ σ₁ : Value},
        EndCtx Γ.toLftCtx Γ'.toLftCtx Ξ →
        EndCtx (Γ.toLftCtx.killSet G) (Γ'.toLftCtx.killSet G') Ξ →
        v.EndLifetimes D Ξ σ₀ → w.EndLifetimes D Ξ σ₁ →
        LLBCA.SubtypeMixed D Δ Γ' G' .circ (Α.image (LftCtx.endLft Ξ)) σ₀ σ₁)
    (motive_2 := fun Γ G ε p v w _ => ε = .circ → v.WellFormedL D Δ.toBC → w.WellFormedL D Δ.toBC →
      v.ClosedIn [] → w.ClosedIn [] →
      ∀ {Ξ : LftCtx} {Γ' : LLBCA.LftCtx} {G' : Finset Lifetime} {σ₀ σ₁ : Value},
        EndCtx Γ.toLftCtx Γ'.toLftCtx Ξ →
        EndCtx (Γ.toLftCtx.killSet G) (Γ'.toLftCtx.killSet G') Ξ →
        v.EndLifetimes D Ξ σ₀ → w.EndLifetimes D Ξ σ₁ →
        LLBCA.SubtypeMixedV D Δ Γ' G' .circ p σ₀ σ₁)
    (motive_3 := fun Γ G ε Α inside v _ => ε = .circ → v.WellFormedL D Δ.toBC → v.ClosedIn [] →
      ∀ {Ξ : LftCtx} {Γ' : LLBCA.LftCtx} {G' : Finset Lifetime} {σ : Value},
        EndCtx Γ.toLftCtx Γ'.toLftCtx Ξ →
        EndCtx (Γ.toLftCtx.killSet G) (Γ'.toLftCtx.killSet G') Ξ →
        v.EndLifetimes D Ξ σ →
        LLBCA.ForgettableMixed D Δ Γ' G' .circ (Α.image (LftCtx.endLft Ξ)) inside σ)
    ?refl ?transRule ?literalValue ?mutBorrow ?shrBorrow ?mutLoan ?resBorrow ?resBorrowActivate
    ?resBorrowRight ?resLoan ?resLoanActivate ?resLoanDeadRight ?shrLoan ?shrLoanSubsumed ?box
    ?bot ?mutLoanDeadLeft ?shrLoanDeadLeft ?mutLoanRight ?mutLoanSame ?shrLoanRight ?tuple ?adt
    ?cons ?consAdt ?adtStruct ?fnPtr ?fnPtrPos ?fnPtrLink ?fnPtrNegKill ?fnPtrNegLocal ?symbolicElim ?symbolicSubtype ?ifThenElse ?covariant
    ?contravariant ?invariant ?fVar ?fBox ?fLit ?fShrBorrow ?fBot ?fFnPtr ?fTuple ?fMutLoan
    ?fShrLoan ?fMutBorrow ?fResBorrow ?fResLoan ?fAdt ?fCons ?fStruct ?fSymbolic ?fIfThenElse⟩
  case transRule =>
    pn_circ_intros; rename_i Γ G Α v₀ v₁ v₂ h₀₁ _ ih₀ ih₁ hw₀ hw₂ hc₀ hc₂ Ξ Γ' G' σ₀ σ₂ hctx hleaf e₀ e₂
    have hc₁ : v₁.ClosedIn [] := (h₀₁.closed_iff hD).mp hc₀
    have hw₁ := (h₀₁.wellFormedL_iff hD hc₀).mp hw₀
    obtain ⟨m, hm⟩ := Value.exists_endLifetimes (D := D) Ξ _ (Value.ClosedIn.toLCv hc₁)
    exact .transRule (ih₀ hw₀ hw₁ hc₀ hc₁ hctx hleaf e₀ hm) (ih₁ hw₁ hw₂ hc₁ hc₂ hctx hleaf hm e₂)
  case shrBorrow =>
    pn_circ_intros; rename_i Γ G Α v₀ v₁ α β τ τ' he₀ he₁ hle hs hw hwT hlS hlT Ξ Γ' G' σ₀ σ₁ hctx hleaf h₀ h₁
    subst he₀ he₁
    obtain ⟨a, hout₀, ha⟩ := Value.EndLifetimes.shrBorrow_inv h₀
    obtain ⟨b, hout₁, hb⟩ := Value.EndLifetimes.shrBorrow_inv h₁
    rw [hout₀, hout₁]
    exact .shrBorrow rfl rfl (hctx.lftLe hle)
      (sharedMixed_endTransport hD hs (Value.WellFormedL.shrBorrow_iff.mp hw) (by wfr_close)
        (by lcv_close) (by lcv_close) hctx hleaf ha hb)
  case fnPtr =>
    pn_circ_intros; rename_i Γ G Α τ_fn τ'_fn n C C' τs τs' τ τ' he₀ he₁ hfn hw₀ hw₁ hc₀ hc₁ Ξ Γ' G' σ₀ σ₁ hctx
      hleaf e₀ e₁
    subst he₀ he₁
    obtain ⟨C₀, τe₀, τ₀, rfl, -⟩ := e₀.fnPtr_inv
    obtain ⟨C₁, τe₁, τ₁, rfl, -⟩ := e₁.fnPtr_inv
    exact .fnPtr rfl rfl rfl (hfn.endLifetimesCtx_imageRec hD hleaf hw₀ e₀ e₁ hc₀ hc₁)
  case literalValue =>
      pn_circ_intros; rename_i he₀ he₁ hw hwT hlS hlT Ξ Γ' G' σ₀ σ₁ hctx hleaf h₀ h₁
      subst he₀; subst he₁
      rw [h₀.lit_inv, h₁.lit_inv]
      exact .literalValue rfl rfl
  case fnPtrPos => pn_circ_absurd
  case fnPtrLink => pn_circ_absurd
  case fnPtrNegKill => pn_circ_absurd
  case fnPtrNegLocal => pn_circ_absurd
  case symbolicElim =>
      pn_circ_intros; rename_i he₀ he₁ hw hwT hlS hlT Ξ Γ' G' σ₀ σ₁ hctx hleaf h₀ h₁
      subst he₀; subst he₁
      rw [MixedEndAux.Value.EndLifetimes.symbolic_inv h₀, h₁.lit_inv]
      exact .symbolicElim rfl rfl
  case symbolicSubtype =>
      pn_circ_intros; rename_i he₀ he₁ hs ih hw hwT hlS hlT Ξ Γ' G' σ₀ σ₁ hctx hleaf h₀ h₁
      subst he₀; subst he₁
      rw [MixedEndAux.Value.EndLifetimes.symbolic_inv h₀, MixedEndAux.Value.EndLifetimes.symbolic_inv h₁]
      exact .symbolicSubtype rfl rfl
        (ih (by simp) (by simp) (by simp [Value.ClosedIn]) (by simp [Value.ClosedIn]) hctx hleaf (.lit rfl rfl)
          (.lit rfl rfl))
  case ifThenElse =>
      pn_circ_intros; rename_i he₀ he₁ hs₀ hs₁ ih₀ ih₁ hw hwT hlS hlT Ξ Γ' G' σ₀ σ₁ hctx hleaf h₀ h₁
      subst he₀; subst he₁
      obtain ⟨a₀, a₁, ho₀, ha₀, ha₁⟩ := MixedEndAux.Value.EndLifetimes.ifThenElse_inv h₀
      obtain ⟨b₀, b₁, ho₁, hb₀, hb₁⟩ := MixedEndAux.Value.EndLifetimes.ifThenElse_inv h₁
      rw [ho₀, ho₁]
      have hr := Value.WellFormedL.ifThenElse_iff.mp hw
      exact .ifThenElse rfl rfl (ih₀ hr.2.1 (by wfr_close) (by lcv_close) (by lcv_close) hctx hleaf ha₀ hb₀)
        (ih₁ hr.2.2 (by wfr_close) (by lcv_close) (by lcv_close) hctx hleaf ha₁ hb₁)
  case resLoan =>
      pn_circ_intros; rename_i he₀ he₁ hα hβ hp hc hf ihp ihc ihf hw hwT hlS hlT Ξ Γ' G' _ _ hctx hleaf h₀ h₁
      subst he₀; subst he₁
      obtain ⟨ap, ac, af, ho₀, hep₀, hec₀, hef₀⟩ := MixedEndAux.Value.EndLifetimes.resLoan_inv h₀
      obtain ⟨bp, bc, bf, ho₁, hep₁, hec₁, hef₁⟩ := MixedEndAux.Value.EndLifetimes.resLoan_inv h₁
      rw [ho₀, ho₁]
      have hr := Value.WellFormedL.resLoan_iff.mp hw
      have hsp := ihp ((hp.wellFormedL_iff hD).mpr hr.2.2.1) (by wfr_close) (by lcv_close)
        (by lcv_close) hctx hleaf hep₁ hep₀
      have hsc := ihc hr.2.2.2.1 (by wfr_close) (by lcv_close) (by lcv_close) hctx hleaf hec₀ hec₁
      rw [Finset.image_empty] at hsp
      exact .resLoan rfl rfl (hctx.lftLe hα) (hctx.lftLe hβ) hsp
        (hsc.change_alpha hctx.filterLe)
        (ihf hr.2.2.2.2 (by wfr_close) (by lcv_close) (by lcv_close) hctx hleaf hef₀ hef₁)
  case resBorrow =>
      pn_circ_intros; rename_i he₀ he₁ hα hβ hp hf ihp ihf hw hwT hlS hlT Ξ Γ' G' _ _ hctx hleaf h₀ h₁
      subst he₀; subst he₁
      obtain ⟨ap, af, ho₀, hep₀, hef₀⟩ := MixedEndAux.Value.EndLifetimes.resBorrow_inv h₀
      obtain ⟨bp, bf, ho₁, hep₁, hef₁⟩ := MixedEndAux.Value.EndLifetimes.resBorrow_inv h₁
      rw [ho₀, ho₁]
      have hr := Value.WellFormedL.resBorrow_iff.mp hw
      have hsp := ihp hr.2.1 (by wfr_close) (by lcv_close) (by lcv_close) hctx hleaf hep₀ hep₁
      have hsf := ihf ((hf.wellFormedL_iff hD).mpr hr.2.2) (by wfr_close) (by lcv_close) (by lcv_close) hctx hleaf hef₁ hef₀
      rw [Finset.image_empty] at hsf
      exact .resBorrow rfl rfl (hctx.lftLe hα) (hctx.lftLe hβ)
        (hsp.change_alpha hctx.filterLe) hsf
  case resLoanActivate =>
      pn_circ_intros; rename_i he₀ he₁ hd hcf _ ihg hw hwT hlS hlT Ξ Γ' G' _ _ hctx hleaf h₀ h₁
      subst he₀; subst he₁
      obtain ⟨ap, ac, af, ho₀, hep₀, hec₀, hef₀⟩ := MixedEndAux.Value.EndLifetimes.resLoan_inv h₀
      obtain ⟨bf, ho₁, hef₁⟩ := h₁.mutLoan_inv
      rw [ho₀, ho₁]
      have hr := Value.WellFormedL.resLoan_iff.mp hw
      have hfg := ihg (Value.WellFormedL.mutBorrow_iff.mpr ⟨hr.1, hr.2.2.1, hr.2.2.2.1⟩)
        (by lcv_close) hctx hleaf
        (MixedEndAux.Value.EndLifetimes.mutBorrow_normalize hep₀ hec₀)
      rw [Finset.image_empty] at hfg
      exact .transRule (.resLoanActivate rfl rfl (hctx.lftDead hd)
        (hcf.endLifetimesRec hD hr.2.2.2.1 hec₀ hef₀) hfg)
        (.mutLoan rfl rfl (.refl rfl) (LLBCA.SubtypeMixed.of_bc (BC.Value.EndLifetimes.relatedRec hD hef₀ hr.2.2.2.2 (by lcv_close) hef₁).1.of_empty_alpha))
  case resBorrowActivate =>
      pn_circ_intros; rename_i he₀ he₁ hd hw hwT hlS hlT Ξ Γ' G' _ _ hctx hleaf h₀ h₁
      subst he₀; subst he₁
      obtain ⟨ap, af, ho₀, hep₀, hef₀⟩ := MixedEndAux.Value.EndLifetimes.resBorrow_inv h₀
      obtain ⟨bf, bp, ho₁, hef₁, hep₁⟩ := h₁.mutBorrow_inv
      rw [ho₀, ho₁]
      have hr := Value.WellFormedL.resBorrow_iff.mp hw
      exact .transRule (.resBorrowActivate rfl rfl (hctx.lftDead hd))
        (.mutBorrow rfl rfl (.refl rfl)
          (LLBCA.SubtypeMixed.of_bc (BC.Value.EndLifetimes.relatedRec hD hef₀ hr.2.2 (by lcv_close) hef₁).2.1)
          (LLBCA.SubtypeMixed.of_bc (BC.Value.EndLifetimes.relatedRec hD hep₀ hr.2.1 (by lcv_close) hep₁).1.of_empty_alpha))
  case resLoanDeadRight =>
      pn_circ_intros; rename_i he₀ he₁ hd hpc hcf hw hwT hlS hlT Ξ Γ' G' _ _ hctx hleaf h₀ h₁
      subst he₀; subst he₁
      obtain ⟨af, ho₀, hef₀⟩ := h₀.mutLoan_inv
      obtain ⟨bp, bc, bf, ho₁, hep₁, hec₁, hef₁⟩ := MixedEndAux.Value.EndLifetimes.resLoan_inv h₁
      rw [ho₀, ho₁]
      have hwf := Value.WellFormedL.mutLoan_iff.mp hw
      have hwc := (Compat.wellFormedL_iff hD hcf).mpr hwf
      have hwp := (Compat.wellFormedL_iff hD hpc).mpr hwc
      exact .transRule
        (.mutLoan rfl rfl (.refl rfl) (LLBCA.SubtypeMixed.of_bc (BC.Value.EndLifetimes.relatedRec hD hef₀ hwf (by lcv_close) hef₁).1.of_empty_alpha))
        (.resLoanDeadRight rfl rfl (hctx.lftDead hd)
          (hpc.endLifetimesRec hD hwp hep₁ hec₁) (hcf.endLifetimesRec hD hwc hec₁ hef₁))
  case resBorrowRight =>
      pn_circ_intros; rename_i he₀ he₁ hw hwT hlS hlT Ξ Γ' G' _ _ hctx hleaf h₀ h₁
      subst he₀; subst he₁
      obtain ⟨af, ap, ho₀, hef₀, hep₀⟩ := h₀.mutBorrow_inv
      obtain ⟨bp, bf, ho₁, hep₁, hef₁⟩ := MixedEndAux.Value.EndLifetimes.resBorrow_inv h₁
      rw [ho₀, ho₁]
      have hr := Value.WellFormedL.mutBorrow_iff.mp hw
      exact .transRule
        (.mutBorrow rfl rfl (.refl rfl)
          (LLBCA.SubtypeMixed.of_bc (BC.Value.EndLifetimes.relatedRec hD hef₀ hr.2.1 (by lcv_close) hef₁).2.1)
          (LLBCA.SubtypeMixed.of_bc (BC.Value.EndLifetimes.relatedRec hD hep₀ hr.2.2 (by lcv_close) hep₁).1.of_empty_alpha))
        (.resBorrowRight rfl rfl)
  case refl =>
      pn_circ_intros
      rename_i he₀ hw hwT hlS hlT Ξ _ _ _ _ _ _ h₀ h₁
      subst he₀
      -- `End-Bottom` is non-deterministic, so the two endings need not be
      -- equal; they are however related by subtyping
      exact (LLBCA.SubtypeMixed.of_bc (BC.Value.EndLifetimes.relatedRec hD h₀ hw (by lcv_close) h₁).1.of_empty_alpha)
  case mutBorrow =>
      pn_circ_intros
      rename_i he₀ he₁ hle hp hc ihp ihc hw hwT hlS hlT Ξ Γ' G' _ _ hctx hleaf h₀ h₁
      subst he₀
      subst he₁
      obtain ⟨a_p, a_c, hout₀, ha_p, ha_c⟩ :=
        Value.EndLifetimes.mutBorrow_inv h₀
      obtain ⟨b_p, b_c, hout₁, hb_p, hb_c⟩ :=
        Value.EndLifetimes.mutBorrow_inv h₁
      rw [hout₀, hout₁]
      have hw' := ((LLBCA.SubtypeMixed.mutBorrow (D := D) (Δ := Δ)
        rfl rfl hle hp hc).wellFormedL_iff hD).mp hw
      have hsp : _ := ihp (Value.WellFormedL.mutBorrow_iff.mp hw').2.1 (by wfr_close)
        (by lcv_close) (by lcv_close) hctx hleaf hb_p ha_p
      have hsc : _ := ihc (Value.WellFormedL.mutBorrow_iff.mp hw).2.2 (by wfr_close)
        (by lcv_close) (by lcv_close) hctx hleaf ha_c hb_c
      rw [Finset.image_empty] at hsp
      exact .mutBorrow rfl rfl (hctx.lftLe hle) hsp (hsc.change_alpha hctx.filterLe)
  case mutLoan =>
      pn_circ_intros
      rename_i he₀ he₁ hle hinner ih hw hwT hlS hlT Ξ Γ' G' _ _ hctx hleaf h₀ h₁
      subst he₀
      subst he₁
      obtain ⟨a, hout₀, ha⟩ :=
        Value.EndLifetimes.mutLoan_inv h₀
      obtain ⟨b, hout₁, hb⟩ :=
        Value.EndLifetimes.mutLoan_inv h₁
      rw [hout₀, hout₁]
      exact .mutLoan rfl rfl (hctx.lftLe hle) (ih (Value.WellFormedL.mutLoan_iff.mp hw)
        (by wfr_close) (by lcv_close) (by lcv_close) hctx hleaf ha hb)
  case shrLoan =>
      pn_circ_intros
      rename_i he₀ he₁ hle hinner ih hw hwT hlS hlT Ξ Γ' G' _ _ hctx hleaf h₀ h₁
      subst he₀
      subst he₁
      obtain ⟨a, hout₀, ha⟩ :=
        Value.EndLifetimes.shrLoan_inv h₀
      obtain ⟨b, hout₁, hb⟩ :=
        Value.EndLifetimes.shrLoan_inv h₁
      rw [hout₀, hout₁]
      have hin : _ := ih (Value.WellFormedL.shrLoan_iff.mp hw) (by wfr_close) (by lcv_close) (by lcv_close) hctx hleaf ha hb
      rw [Finset.image_insert] at hin
      exact .shrLoan rfl rfl (hctx.lftLe hle) hin
  case shrLoanSubsumed =>
      /- The enclosing target-side shared loan is still recorded in the index
         after ending, so the source's shared loan is still subsumed. -/
      pn_circ_intros
      rename_i he₀ he₁ hmem hle hinner ih hw hwT hlS hlT Ξ Γ' G' _ _ hctx hleaf h₀ h₁
      subst he₀
      subst he₁
      obtain ⟨a, hout₀, ha⟩ :=
        Value.EndLifetimes.shrLoan_inv h₀
      rw [hout₀]
      exact .shrLoanSubsumed rfl rfl (Finset.mem_image_of_mem _ hmem)
        (hctx.lftLe hle) (ih (Value.WellFormedL.shrLoan_iff.mp hw) (by wfr_close) (by lcv_close)
          (by lcv_close) hctx hleaf ha h₁)
  case box =>
      pn_circ_intros
      rename_i he₀ he₁ hinner ih hw hwT hlS hlT Ξ Γ' G' _ _ hctx hleaf h₀ h₁
      subst he₀
      subst he₁
      obtain ⟨a, hout₀, ha⟩ :=
        Value.EndLifetimes.box_inv h₀
      obtain ⟨b, hout₁, hb⟩ :=
        Value.EndLifetimes.box_inv h₁
      rw [hout₀, hout₁]
      exact .box rfl rfl (ih (Value.WellFormedL.box_iff.mp hw) (by wfr_close) (by lcv_close)
        (by lcv_close) hctx hleaf ha hb)
  case tuple =>
      pn_circ_intros
      rename_i he₀ he₁ hlen hsubs ih hw hwT hlS hlT Ξ Γ' G' _ _ hctx hleaf h₀ h₁
      subst he₀
      subst he₁
      obtain ⟨a, hout₀, hlenA, ha⟩ :=
        Value.EndLifetimes.tuple_inv h₀
      obtain ⟨b, hout₁, hlenB, hb⟩ :=
        Value.EndLifetimes.tuple_inv h₁
      subst hout₀
      subst hout₁
      exact .tuple rfl rfl (by omega)
        (fun i hi => ih i (by omega) (Value.WellFormedL.tuple_iff.mp hw _ (List.getElem_mem (by omega)))
          (by wfr_close) (by lcv_close) (by lcv_close) hctx hleaf
          (ha i (by omega)) (hb i (by omega)))
  case bot =>
      pn_circ_intros
      rename_i he₀ he₁ _ hc ihf hw hwT hlS hlT Ξ Γ' G' _ _ hctx hleaf h₀ h₁
      subst he₀
      subst he₁
      obtain ⟨b, hout₁, hcb⟩ :=
        Value.EndLifetimes.bot_inv h₁
      subst hout₁
      exact .bot rfl rfl (ihf hw (by lcv_close) hctx hleaf h₀)
        (Compat.trans hcb.symm
          (Compat.trans hc ((h₀.wellFormedL_compat hD (Δ := Δ.toBC)).2 hw)))
  case mutLoanDeadLeft =>
      pn_circ_intros
      rename_i he₀ he₁ hdead hinner ih hw hwT hlS hlT Ξ Γ' G' _ _ hctx hleaf h₀ h₁
      subst he₀
      subst he₁
      obtain ⟨a, hout₀, ha⟩ :=
        Value.EndLifetimes.mutLoan_inv h₀
      rw [hout₀]
      exact .mutLoanDeadLeft rfl rfl
        (hctx.lftDead hdead) (ih (Value.WellFormedL.mutLoan_iff.mp hw) (by wfr_close)
          (by lcv_close) (by lcv_close) hctx hleaf ha h₁)
  case shrLoanDeadLeft =>
      pn_circ_intros
      rename_i he₀ he₁ hdead hinner ih hw hwT hlS hlT Ξ Γ' G' _ _ hctx hleaf h₀ h₁
      subst he₀
      subst he₁
      obtain ⟨a, hout₀, ha⟩ :=
        Value.EndLifetimes.shrLoan_inv h₀
      rw [hout₀]
      exact .shrLoanDeadLeft rfl rfl
        (hctx.lftDead hdead) (ih (Value.WellFormedL.shrLoan_iff.mp hw) (by wfr_close)
          (by lcv_close) (by lcv_close) hctx hleaf ha h₁)
  case mutLoanRight =>
      pn_circ_intros; rename_i Γ G Α v₀ v₁ α τ τ' he₀ he₁ hinner hforget ih ihf hw hwT hlS hlT Ξ Γ' G' σ₀ σ₁ hctx hleaf
        h₀ h₁
      subst he₀
      subst he₁
      obtain ⟨b, hout₁, hb⟩ :=
        Value.EndLifetimes.mutLoan_inv h₁
      rw [hout₁]
      exact .mutLoanRight rfl rfl
        (ih (Γ' := Γ'.kill (LftCtx.endLft Ξ α)) hw (by wfr_close) (by lcv_close) (by lcv_close)
          (hctx.kill α) (leafKill hleaf α) h₀ hb)
        (ihf hw (by lcv_close) hctx hleaf h₀)
  case mutLoanSame =>
      pn_circ_intros
      rename_i he₀ he₁ hinner ih hw hwT hlS hlT Ξ Γ' G' _ _ hctx hleaf h₀ h₁
      subst he₀
      subst he₁
      obtain ⟨b, hout₁, hb⟩ :=
        Value.EndLifetimes.mutLoan_inv h₁
      rw [hout₁]
      exact .mutLoanSame rfl rfl (ih hw (by wfr_close) (by lcv_close) (by lcv_close) hctx hleaf h₀ hb)
  case shrLoanRight =>
      pn_circ_intros
      rename_i he₀ he₁ hinner ih hw hwT hlS hlT Ξ Γ' G' _ _ hctx hleaf h₀ h₁
      subst he₀
      subst he₁
      obtain ⟨b, hout₁, hb⟩ :=
        Value.EndLifetimes.shrLoan_inv h₁
      rw [hout₁]
      have hin : _ := ih hw (by wfr_close) (by lcv_close) (by lcv_close) hctx hleaf h₀ hb
      rw [Finset.image_insert] at hin
      exact .shrLoanRight rfl rfl hin
  case adt =>
      pn_circ_intros
      rename_i he₀ he₁ hd hlenα hlenτ hlfts hargs _ ih hw hwT hlS hlT Ξ Γ' G' _ _ hctx hleaf h₀ h₁
      subst he₀
      subst he₁
      obtain ⟨τe₀, hout₀, hlen₀, hend₀⟩ :=
        Value.EndLifetimes.adt_inv h₀
      obtain ⟨τe₁, hout₁, hlen₁, hend₁⟩ :=
        Value.EndLifetimes.adt_inv h₁
      subst hout₀
      subst hout₁
      refine .adt rfl rfl hd (by simpa [endLftArgs] using hlenα)
        (by omega) (fun i hi => ?_) (fun j hj => ?_) (fun _ _ h => absurd rfl h)
      · have hlft := hlfts i (by simpa [endLftArgs] using hi)
        simpa only [endLftArgs_eq_map, List.getElem_map] using
          hctx.lftComp hlft
      · exact ih j (by omega) ((Value.WellFormedL.adt_iff.mp hw).2 _ (List.getElem_mem (by omega)))
          ((Value.WellFormedL.adt_iff.mp hwT).2 _ (List.getElem_mem (by omega)))
          (by lcv_close) (by lcv_close) hctx hleaf
          (hend₀ j (by omega)) (hend₁ j (by omega))
  case cons =>
      pn_circ_intros
      rename_i he₀ he₁ hlenτ hcompat hlenυ hfields ihυ hw hwT hlS hlT Ξ Γ' G' _ _ hctx hleaf h₀ h₁
      subst he₀
      subst he₁
      obtain ⟨τe₀, υe₀, hout₀, hlenτ₀, hlenυ₀, hendτ₀, hendυ₀⟩ :=
        Value.EndLifetimes.cons_inv h₀
      obtain ⟨τe₁, υe₁, hout₁, hlenτ₁, hlenυ₁, hendτ₁, hendυ₁⟩ :=
        Value.EndLifetimes.cons_inv h₁
      subst hout₀
      subst hout₁
      have hwc := Value.WellFormedL.cons_iff.mp hw
      refine .cons rfl rfl (by omega) ?_ (by omega) (fun k hk => ?_)
      · intro j hj
        exact (hendτ₀ j (by omega)).symm.trans
          ((hcompat j (by omega)).trans (hendτ₁ j (by omega)))
      · exact ihυ k (by omega) (hwc.2.2 _ (List.getElem_mem (by omega)))
          ((Value.WellFormedL.cons_iff.mp hwT).2.2 _ (List.getElem_mem (by omega)))
          (by lcv_close) (by lcv_close) hctx hleaf
          (hendυ₀ k (by omega)) (hendυ₁ k (by omega))
  case consAdt =>
      pn_circ_intros
      rename_i he₀ he₁ hd hlenα hlenτ hcompat hn hf hlenυ hfields ihυ hw hwT hlS hlT Ξ Γ' G' _ _ hctx hleaf h₀ h₁
      -- `TypeDecl.fieldTypes_endLifetimes` says that instantiating the
      -- declared field types commutes with ending; the field induction
      -- hypothesis then applies at the ended field types.
      subst he₀
      subst he₁
      obtain ⟨τe₀, υe₀, hout₀, hlenτ₀, hlenυ₀, hendτ₀, hendυ₀⟩ :=
        Value.EndLifetimes.cons_inv h₀
      obtain ⟨τe₁, hout₁, hlen₁, hend₁⟩ :=
        Value.EndLifetimes.adt_inv h₁
      subst hout₀
      subst hout₁
      have hwc := Value.WellFormedL.cons_iff.mp hw
      have hwa := Value.WellFormedL.adt_iff.mp
        ((LLBCA.SubtypeMixed.consAdt rfl rfl hd hlenα hlenτ hcompat hn hf hlenυ
          hfields).wellFormedL_iff hD |>.mp hw)
      obtain ⟨T_da, hda, _, hlena⟩ := hwa.1
      obtain rfl := hda.unique hd
      have hokf : SubstWfOk D T_da Δ.toBC _ _ :=
        ⟨hD, hlena, hlena.trans hlen₁, hwa.2,
          (fun v hv => by
            obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hv
            exact ((hend₁ j (by omega)).wellFormedL_iff hD).mp
              (hwa.2 _ (List.getElem_mem (by omega)))),
          List.ext_getElem (by simpa using hlen₁) (fun j hj _ => by
            simp only [List.getElem_map]
            exact ((hend₁ j (by simpa using hj)).shape).symm),
          (by
            have hc := hlT
            simp only [Value.ClosedIn, Values.LC_iff] at hc
            exact hc.2),
          (fun v hv => by
            obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hv
            have hc := hlT
            simp only [Value.ClosedIn, Values.LC_iff] at hc
            exact Value.EndLifetimes.closed hD (hend₁ j (by omega))
              (hc.2 _ (List.getElem_mem (by omega))))⟩
      obtain ⟨hlenf, hendf⟩ :=
        TypeDecl.fieldTypes_endLifetimes (Δ := Δ.toBC)
          (hD.wellFormedCtors hd) hokf hlen₁ hend₁ hf
      refine .consAdt rfl rfl hd (by simpa [endLftArgs] using hlenα)
        (by omega) ?_ hn rfl (by omega) (fun k hk => ?_)
      · intro j hj
        exact (hendτ₀ j (by omega)).symm.trans
          ((hcompat j (by omega)).trans
            (((hend₁ j (by omega)).wellFormedL_compat hD).2
              (hwa.2 _ (List.getElem_mem (by omega)))))
      · exact ihυ k (by omega) (hwc.2.2 _ (List.getElem_mem (by omega)))
          ((hf ▸ TypeDecl.fieldTypes_wellFormedL hD hd hwT) k (by omega))
          (by lcv_close) (fieldTypes_LC_of hD hd hlT hwT hf k (by omega)) hctx hleaf
          (hendυ₀ k (by omega)) (hendf k (by omega))
  case adtStruct =>
      pn_circ_intros
      rename_i he₀ he₁ hd hlenα hone hlenτ hcompat hf hlenυ hfields ihυ hw hwT hlS hlT Ξ Γ' G' _ _ hctx hleaf h₀ h₁
      /- Mirror of `Subtype-Cons-Adt` with source and target swapped: the
         source ADT is unfolded at its own arguments, so its declared field
         types are the ones ended (via `TypeDecl.fieldTypes_endLifetimes`),
         and the target constructor application supplies the field endings on
         the other side. -/
      subst he₀
      subst he₁
      obtain ⟨τe₀, hout₀, hlen₀, hend₀⟩ :=
        Value.EndLifetimes.adt_inv h₀
      obtain ⟨τe₁, υe₁, hout₁, hlenτ₁, hlenυ₁, hendτ₁, hendυ₁⟩ :=
        Value.EndLifetimes.cons_inv h₁
      subst hout₀
      subst hout₁
      have hwa := Value.WellFormedL.adt_iff.mp hw
      obtain ⟨T_da, hda, _, hlena⟩ := hwa.1
      obtain rfl := hda.unique hd
      have hτfwf := hf ▸ TypeDecl.fieldTypes_wellFormedL hD hd hw
      have hokf : SubstWfOk D T_da Δ.toBC _ _ :=
        ⟨hD, hlena, hlena.trans hlen₀, hwa.2,
          (fun v hv => by
            obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hv
            exact ((hend₀ j (by omega)).wellFormedL_iff hD).mp
              (hwa.2 _ (List.getElem_mem (by omega)))),
          List.ext_getElem (by simpa using hlen₀) (fun j hj _ => by
            simp only [List.getElem_map]
            exact ((hend₀ j (by simpa using hj)).shape).symm),
          (by
            have hc := hlS
            simp only [Value.ClosedIn, Values.LC_iff] at hc
            exact hc.2),
          (fun v hv => by
            obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hv
            have hc := hlS
            simp only [Value.ClosedIn, Values.LC_iff] at hc
            exact Value.EndLifetimes.closed hD (hend₀ j (by omega))
              (hc.2 _ (List.getElem_mem (by omega))))⟩
      obtain ⟨hlenf, hendf⟩ :=
        TypeDecl.fieldTypes_endLifetimes (Δ := Δ.toBC)
          (hD.wellFormedCtors hd) hokf hlen₀ hend₀ hf
      refine .adtStruct rfl rfl hd (by simpa [endLftArgs] using hlenα)
        hone (by omega) ?_ rfl (by omega) (fun k hk => ?_)
      · intro j hj
        exact (((hend₀ j (by omega)).wellFormedL_compat hD).2
          (hwa.2 _ (List.getElem_mem (by omega)))).symm.trans
          ((hcompat j (by omega)).trans (hendτ₁ j (by omega)))
      · exact ihυ k (by omega) (hτfwf k (by omega))
          ((Value.WellFormedL.cons_iff.mp hwT).2.2 _ (List.getElem_mem (by omega)))
          (fieldTypes_LC_of hD hd hlS hw hf k (by omega)) (by lcv_close) hctx hleaf
          (hendf k (by omega)) (hendυ₁ k (by omega))
  case covariant =>
      pn_circ_intros
      rename_i hsub ih hw hwT hlS hlT Ξ Γ' G' _ _ hctx hleaf h₀ h₁
      exact .covariant (ih hw (by wfr_close) (by lcv_close) (by lcv_close) hctx hleaf h₀ h₁)
  case contravariant =>
      pn_circ_intros
      rename_i hsub ih hw hwT hlS hlT Ξ Γ' G' _ _ hctx hleaf h₀ h₁
      exact .contravariant (ih ((hsub.wellFormedL_iff hD).mpr hw) (by wfr_close) (by lcv_close)
        (by lcv_close) hctx hleaf h₁ h₀)
  case invariant =>
      pn_circ_intros
      rename_i hsub hsub' ih ih' hw hwT hlS hlT Ξ Γ' G' _ _ hctx hleaf h₀ h₁
      exact .invariant (ih hw (by wfr_close) (by lcv_close) (by lcv_close) hctx hleaf h₀ h₁)
        (ih' ((hsub.wellFormedL_iff hD).mp hw) (by wfr_close) (by lcv_close) (by lcv_close) hctx hleaf h₁ h₀)
  case fVar =>
      pn_circ_intros; rename_i hv hc hw hlS Ξ Γ' G' σ hctx hleaf hend
      subst hv
      rw [Value.EndLifetimes.var_inv hend]
      exact .var rfl hc
  case fBox =>
      pn_circ_intros; rename_i hv _ ih hw hlS Ξ Γ' G' σ hctx hleaf hend
      subst hv
      obtain ⟨a, hout, ha⟩ := Value.EndLifetimes.box_inv hend
      subst hout
      exact .box rfl (ih (Value.WellFormedL.box_iff.mp hw) (by lcv_close) hctx hleaf ha)
  case fLit =>
      pn_circ_intros; rename_i hv hw hlS Ξ Γ' G' σ hctx hleaf hend
      subst hv
      rw [Value.EndLifetimes.lit_inv hend]
      exact .lit rfl
  case fShrBorrow =>
      pn_circ_intros; rename_i hv hw hlS Ξ Γ' G' σ hctx hleaf hend
      subst hv
      obtain ⟨out, hout, -⟩ := Value.EndLifetimes.shrBorrow_inv hend
      rw [hout]
      exact .shrBorrow rfl
  case fBot =>
      pn_circ_intros; rename_i hv hw hlS Ξ Γ' G' σ hctx hleaf hend
      subst hv
      obtain ⟨out, hout, -⟩ := Value.EndLifetimes.bot_inv hend
      subst hout
      exact .bot rfl
  case fFnPtr =>
      pn_circ_intros; rename_i hv hw hlS Ξ Γ' G' σ hctx hleaf hend
      subst hv
      obtain ⟨C₀, τe₀, τ₀, rfl, -⟩ := hend.fnPtr_inv
      exact .fnPtr rfl
  case fTuple =>
      pn_circ_intros; rename_i hv _ ih hw hlS Ξ Γ' G' σ hctx hleaf hend
      subst hv
      obtain ⟨a, hout, hlenA, ha⟩ := Value.EndLifetimes.tuple_inv hend
      subst hout
      exact .tuple rfl (fun i hi => ih i (by omega)
        (Value.WellFormedL.tuple_iff.mp hw _ (List.getElem_mem (by omega))) (by lcv_close)
        hctx hleaf (ha i (by omega)))
  case fMutLoan =>
      pn_circ_intros; rename_i hv _ hallow ih hw hlS Ξ Γ' G' σ hctx hleaf hend
      subst hv
      obtain ⟨out, hout, houtInner⟩ := Value.EndLifetimes.mutLoan_inv hend
      rw [hout]
      exact .mutLoan rfl
        (ih (Value.WellFormedL.mutLoan_iff.mp hw) (by lcv_close) hctx hleaf houtInner)
        (hallow.imp_right hctx.lftDead)
  case fShrLoan =>
      pn_circ_intros; rename_i hv _ hallow ih hw hlS Ξ Γ' G' σ hctx hleaf hend
      subst hv
      obtain ⟨out, hout, houtInner⟩ := Value.EndLifetimes.shrLoan_inv hend
      rw [hout]
      refine .shrLoan rfl
        (ih (Value.WellFormedL.shrLoan_iff.mp hw) (by lcv_close) hctx hleaf houtInner) ?_
      rcases hallow with hins | hdead | ⟨γ, hγ, hle⟩
      · exact Or.inl hins
      · exact Or.inr (Or.inl (hctx.lftDead hdead))
      · exact Or.inr (Or.inr ⟨LftCtx.endLft Ξ γ, Finset.mem_image_of_mem _ hγ, hctx.lftLe hle⟩)
  case fMutBorrow =>
      pn_circ_intros; rename_i β _ _ hv _ _ ihsub ihcur hw hlS Ξ Γ' G' σ hctx hleaf hend
      subst hv
      obtain ⟨out_p, out_c, hout, hp, hc⟩ := Value.EndLifetimes.mutBorrow_inv hend
      rw [hout]
      have hwb := Value.WellFormedL.mutBorrow_iff.mp hw
      have hs := ihsub hwb.2.2 hwb.2.1 (by lcv_close) (by lcv_close)
        (Γ' := Γ'.kill (LftCtx.endLft Ξ β)) (hctx.kill β) (leafKill hleaf β) hc hp
      have hcc := ihcur hwb.2.2 (by lcv_close) hctx hleaf hc
      rw [Finset.image_empty] at hs hcc
      exact .mutBorrow rfl hs hcc
  case fResBorrow =>
      pn_circ_intros; rename_i hv _ ih hw hlS Ξ Γ' G' σ hctx hleaf hend
      subst hv
      obtain ⟨p, f, ho, hp, hf⟩ := MixedEndAux.Value.EndLifetimes.resBorrow_inv hend
      rw [ho]
      have hr := Value.WellFormedL.resBorrow_iff.mp hw
      exact .resBorrow rfl
        (ih (Value.WellFormedL.mutBorrow_iff.mpr ⟨hr.1.symm, hr.2.2, hr.2.1⟩) (by lcv_close)
          hctx hleaf (MixedEndAux.Value.EndLifetimes.mutBorrow_normalize hf hp))
  case fResLoan =>
      pn_circ_intros; rename_i hv _ _ ihc ihf hw hlS Ξ Γ' G' σ hctx hleaf hend
      subst hv
      obtain ⟨p, c, f, ho, hp, hc, hf⟩ := MixedEndAux.Value.EndLifetimes.resLoan_inv hend
      rw [ho]
      have hr := Value.WellFormedL.resLoan_iff.mp hw
      exact .resLoan rfl
        (ihc (Value.WellFormedL.mutBorrow_iff.mpr ⟨hr.1, hr.2.2.1, hr.2.2.2.1⟩) (by lcv_close)
          hctx hleaf (MixedEndAux.Value.EndLifetimes.mutBorrow_normalize hp hc))
        (ihf (Value.WellFormedL.mutLoan_iff.mpr hr.2.2.2.2) (by lcv_close) hctx hleaf
          (MixedEndAux.Value.EndLifetimes.mutLoan_normalize hf))
  case fAdt =>
      pn_circ_intros; rename_i hv hd hlenα hlenτ hlft _ _ ih hw hlS Ξ Γ' G' σ hctx hleaf hend
      subst hv
      obtain ⟨τe, hout, hlen, hends⟩ := Value.EndLifetimes.adt_inv hend
      subst hout
      exact .adt rfl hd (by simpa only [endLftArgs, List.length_map] using hlenα)
        (hlenτ.trans hlen) (AdtLftForgettable.endLifetimes hlft hctx)
        (fun j hj hC => by
          have h' := ih j (by omega) hC
            ((Value.WellFormedL.adt_iff.mp hw).2 _ (List.getElem_mem (by omega)))
            (by lcv_close) hctx hleaf (hends j (by omega))
          rwa [Finset.image_empty] at h') (fun _ _ h => absurd rfl h)
  case fCons =>
      pn_circ_intros; rename_i hv hd hlenτd hn hlenυd _ ih hw hlS Ξ Γ' G' σ hctx hleaf hend
      subst hv
      obtain ⟨τe, υe, hout, hlenτ, hlenυ, hendτ, hendυ⟩ := Value.EndLifetimes.cons_inv hend
      subst hout
      exact .cons rfl hd (hlenτd.trans hlenτ) hn (by rw [← hlenυ]; exact hlenυd)
        (fun k hk => ih k (by omega)
          ((Value.WellFormedL.cons_iff.mp hw).2.2 _ (List.getElem_mem (by omega)))
          (by lcv_close) hctx hleaf (hendυ k (by omega)))
  case fStruct =>
      pn_circ_intros; rename_i τf hv hd hlenα hlenτ hone hτf _ ih hw hlS Ξ Γ' G' σ hctx hleaf hend
      subst hv
      obtain ⟨τe, hout, hlen, hends⟩ := Value.EndLifetimes.adt_inv hend
      subst hout
      have hwa := Value.WellFormedL.adt_iff.mp hw
      obtain ⟨T_da, hda, _, hlena⟩ := hwa.1
      obtain rfl := hda.unique hd
      have hτfwf := hτf ▸ TypeDecl.fieldTypes_wellFormedL hD hd hw
      have hokf : SubstWfOk D T_da Δ.toBC _ _ :=
        ⟨hD, hlena, hlena.trans hlen, hwa.2,
          (fun v hv => by
            obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hv
            exact ((hends j (by omega)).wellFormedL_iff hD).mp
              (hwa.2 _ (List.getElem_mem (by omega)))),
          List.ext_getElem (by simpa using hlen) (fun j hj _ => by
            simp only [List.getElem_map]
            exact ((hends j (by simpa using hj)).shape).symm),
          (by
            have hc := hlS
            simp only [Value.ClosedIn, Values.LC_iff] at hc
            exact hc.2),
          (fun v hv => by
            obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hv
            have hc := hlS
            simp only [Value.ClosedIn, Values.LC_iff] at hc
            exact Value.EndLifetimes.closed hD (hends j (by omega))
              (hc.2 _ (List.getElem_mem (by omega))))⟩
      obtain ⟨hlenf, hendf⟩ :=
        TypeDecl.fieldTypes_endLifetimes (D := D) (Δ := Δ.toBC)
          (hD.wellFormedCtors hd) hokf hlen hends hτf
      exact .struct rfl hd (by simpa only [endLftArgs, List.length_map] using hlenα)
        (hlenτ.trans hlen) hone rfl (fun k hk =>
        ih k (by omega) (hτfwf k (by omega)) (fieldTypes_LC_of hD hd hlS hw hτf k (by omega))
          hctx hleaf (hendf k (by omega)))
  case fSymbolic =>
      pn_circ_intros; rename_i hv hw hlS Ξ Γ' G' σ hctx hleaf hend
      subst hv
      rw [MixedEndAux.Value.EndLifetimes.symbolic_inv hend]
      exact .symbolic rfl
  case fIfThenElse =>
      pn_circ_intros; rename_i hv _ _ ih₀ ih₁ hw hlS Ξ Γ' G' σ hctx hleaf hend
      subst hv
      obtain ⟨a₀, a₁, ho, ha₀, ha₁⟩ := MixedEndAux.Value.EndLifetimes.ifThenElse_inv hend
      rw [ho]
      have hr := Value.WellFormedL.ifThenElse_iff.mp hw
      exact .ifThenElse rfl (ih₀ hr.2.1 (by lcv_close) hctx hleaf ha₀)
        (ih₁ hr.2.2 (by lcv_close) hctx hleaf ha₁)

/-- **`⊢_G ≤` under lifetime ending.** -/
theorem subMixed_endTransport {D : DeclCtx} (hD : D.WellFormed) {Δ : LLBCA.TyVarCtx} :
    ∀ {Γ : LLBCA.LftCtx} {G : Finset Lifetime} {Α : LftSet} {v w : Value},
      LLBCA.SubtypeMixed D Δ Γ G .circ Α v w → v.WellFormedL D Δ.toBC → w.WellFormedL D Δ.toBC →
      v.ClosedIn [] → w.ClosedIn [] →
      ∀ {Ξ : LftCtx} {Γ' : LLBCA.LftCtx} {G' : Finset Lifetime} {σ₀ σ₁ : Value},
        EndCtx Γ.toLftCtx Γ'.toLftCtx Ξ →
        EndCtx (Γ.toLftCtx.killSet G) (Γ'.toLftCtx.killSet G') Ξ →
        v.EndLifetimes D Ξ σ₀ → w.EndLifetimes D Ξ σ₁ →
        LLBCA.SubtypeMixed D Δ Γ' G' .circ (Α.image (LftCtx.endLft Ξ)) σ₀ σ₁ :=
  fun h => (endBlock hD).1 h rfl

/-- **`⊢_G^inside ≤ ⊥` under lifetime ending.** -/
theorem forgetMixed_endTransport {D : DeclCtx} (hD : D.WellFormed) {Δ : LLBCA.TyVarCtx} :
    ∀ {Γ : LLBCA.LftCtx} {G : Finset Lifetime} {Α : LftSet} {inside : Bool} {v : Value},
      LLBCA.ForgettableMixed D Δ Γ G .circ Α inside v → v.WellFormedL D Δ.toBC → v.ClosedIn [] →
      ∀ {Ξ : LftCtx} {Γ' : LLBCA.LftCtx} {G' : Finset Lifetime} {σ : Value},
        EndCtx Γ.toLftCtx Γ'.toLftCtx Ξ →
        EndCtx (Γ.toLftCtx.killSet G) (Γ'.toLftCtx.killSet G') Ξ →
        v.EndLifetimes D Ξ σ →
        LLBCA.ForgettableMixed D Δ Γ' G' .circ (Α.image (LftCtx.endLft Ξ)) inside σ :=
  fun h => (endBlock hD).2 h rfl
end BorrowCheck.BC.MixedEndAux

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftDead LftLe LftCtx.endLft EndCtx)
open BorrowCheck.BC.MixedEndAux


/-- **`⊢_G ≤&` under lifetime ending** (`SharedSubtype.endLifetimesRec` for the mixed family):
    the lifetime skeleton follows the machine triple `hctx`, the function-pointer leaves the
    typing triple `hleaf`. -/
theorem SharedSubtypeMixed.endLifetimesRec {D : BC.DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ Γ' : LftCtx} {G G' : Finset BC.Lifetime} {Ξ : BC.LftCtx}
    (hctx : EndCtx Γ.toLftCtx Γ'.toLftCtx Ξ)
    (hleaf : EndCtx (Γ.toLftCtx.killSet G) (Γ'.toLftCtx.killSet G') Ξ)
    {τ₀ τ₁ τ'₀ τ'₁ : BC.Value} (h : SharedSubtypeMixed D Δ Γ G .circ τ₀ τ₁)
    (hw : τ₀.WellFormedL D Δ.toBC) (h₀ : τ₀.EndLifetimes D Ξ τ'₀) (h₁ : τ₁.EndLifetimes D Ξ τ'₁)
    (hl₀ : τ₀.ClosedIn [] := by lcv_close) (hl₁ : τ₁.ClosedIn [] := by lcv_close) :
    SharedSubtypeMixed D Δ Γ' G' .circ τ'₀ τ'₁ :=
  sharedMixed_endTransport hD h hw ((h.wellFormedL_iff hD hl₀).mp hw) hl₀ hl₁ hctx hleaf h₀ h₁

/-- **`⊢_G ≤` under lifetime ending**, at the ended enclosing set. -/
theorem SubtypeMixed.endLifetimesCtx_imageRec {D : BC.DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ Γ' : LftCtx} {G G' : Finset BC.Lifetime} {Ξ : BC.LftCtx} {Α : BC.LftSet}
    (hctx : EndCtx Γ.toLftCtx Γ'.toLftCtx Ξ)
    (hleaf : EndCtx (Γ.toLftCtx.killSet G) (Γ'.toLftCtx.killSet G') Ξ)
    {τ₀ τ₁ σ₀ σ₁ : BC.Value} (h : SubtypeMixed D Δ Γ G .circ Α τ₀ τ₁)
    (hw : τ₀.WellFormedL D Δ.toBC) (h₀ : τ₀.EndLifetimes D Ξ σ₀) (h₁ : τ₁.EndLifetimes D Ξ σ₁)
    (hl₀ : τ₀.ClosedIn [] := by lcv_close) (hl₁ : τ₁.ClosedIn [] := by lcv_close) :
    SubtypeMixed D Δ Γ' G' .circ (Α.image (LftCtx.endLft Ξ)) σ₀ σ₁ :=
  subMixed_endTransport hD h hw ((h.wellFormedL_iff hD hl₀).mp hw) hl₀ hl₁ hctx hleaf h₀ h₁

/-- **`⊢_G ≤` under lifetime ending**, at the empty enclosing set. -/
theorem SubtypeMixed.endLifetimesCtxRec {D : BC.DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ Γ' : LftCtx} {G G' : Finset BC.Lifetime} {Ξ : BC.LftCtx}
    (hctx : EndCtx Γ.toLftCtx Γ'.toLftCtx Ξ)
    (hleaf : EndCtx (Γ.toLftCtx.killSet G) (Γ'.toLftCtx.killSet G') Ξ)
    {τ₀ τ₁ σ₀ σ₁ : BC.Value} (h : SubtypeMixed D Δ Γ G .circ ∅ τ₀ τ₁)
    (hw : τ₀.WellFormedL D Δ.toBC) (h₀ : τ₀.EndLifetimes D Ξ σ₀) (h₁ : τ₁.EndLifetimes D Ξ σ₁)
    (hl₀ : τ₀.ClosedIn [] := by lcv_close) (hl₁ : τ₁.ClosedIn [] := by lcv_close) :
    SubtypeMixed D Δ Γ' G' .circ ∅ σ₀ σ₁ := by
  have h' := h.endLifetimesCtx_imageRec hD hctx hleaf hw h₀ h₁ hl₀ hl₁
  rwa [Finset.image_empty] at h'

/-- `SubtypeMixed.endLifetimesCtxRec` from a well-formed source. -/
theorem SubtypeMixed.endLifetimesCtx {D : BC.DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ Γ' : LftCtx} {G G' : Finset BC.Lifetime} {Ξ : BC.LftCtx}
    (hctx : EndCtx Γ.toLftCtx Γ'.toLftCtx Ξ)
    (hleaf : EndCtx (Γ.toLftCtx.killSet G) (Γ'.toLftCtx.killSet G') Ξ)
    {τ₀ τ₁ σ₀ σ₁ : BC.Value} (h : SubtypeMixed D Δ Γ G .circ ∅ τ₀ τ₁)
    (hw : τ₀.WellFormed D Δ.toBC) (h₀ : τ₀.EndLifetimes D Ξ σ₀) (h₁ : τ₁.EndLifetimes D Ξ σ₁)
    (hl₁ : τ₁.ClosedIn [] := by lcv_close) :
    SubtypeMixed D Δ Γ' G' .circ ∅ σ₀ σ₁ :=
  h.endLifetimesCtxRec hD hctx hleaf hw.toL h₀ h₁ hw.closed hl₁

/-- `SharedSubtypeMixed.endLifetimesRec` from a well-formed source. -/
theorem SharedSubtypeMixed.endLifetimes {D : BC.DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ Γ' : LftCtx} {G G' : Finset BC.Lifetime} {Ξ : BC.LftCtx}
    (hctx : EndCtx Γ.toLftCtx Γ'.toLftCtx Ξ)
    (hleaf : EndCtx (Γ.toLftCtx.killSet G) (Γ'.toLftCtx.killSet G') Ξ)
    {τ₀ τ₁ τ'₀ τ'₁ : BC.Value} (h : SharedSubtypeMixed D Δ Γ G .circ τ₀ τ₁)
    (hw : τ₀.WellFormed D Δ.toBC) (h₀ : τ₀.EndLifetimes D Ξ τ'₀) (h₁ : τ₁.EndLifetimes D Ξ τ'₁)
    (hl₁ : τ₁.ClosedIn [] := by lcv_close) :
    SharedSubtypeMixed D Δ Γ' G' .circ τ'₀ τ'₁ :=
  h.endLifetimesRec hD hctx hleaf hw.toL h₀ h₁ hw.closed hl₁

/-- `SharedSubtypeMixed.endLifetimesRec` between endings of the sanitized endpoints (which are
    the endpoints themselves, both being closed). -/
theorem SharedSubtypeMixed.endLifetimesSan {D : BC.DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ Γ' : LftCtx} {G G' : Finset BC.Lifetime} {Ξ : BC.LftCtx}
    (hctx : EndCtx Γ.toLftCtx Γ'.toLftCtx Ξ)
    (hleaf : EndCtx (Γ.toLftCtx.killSet G) (Γ'.toLftCtx.killSet G') Ξ)
    {τ₀ τ₁ τ'₀ τ'₁ : BC.Value} (h : SharedSubtypeMixed D Δ Γ G .circ τ₀ τ₁)
    (hw : τ₀.WellFormedL D Δ.toBC) (h₀ : (τ₀.sanitize []).EndLifetimes D Ξ τ'₀)
    (h₁ : (τ₁.sanitize []).EndLifetimes D Ξ τ'₁)
    (hl₀ : τ₀.Closed := by lcv_close) (hl₁ : τ₁.Closed := by lcv_close) :
    SharedSubtypeMixed D Δ Γ' G' .circ τ'₀ τ'₁ := by
  rw [BC.Value.sanitize_of_LC _ [] hl₀] at h₀
  rw [BC.Value.sanitize_of_LC _ [] hl₁] at h₁
  exact h.endLifetimesRec hD hctx hleaf hw h₀ h₁ hl₀ hl₁

/-- `SubtypeMixed.endLifetimesCtxRec` between endings of the sanitized endpoints. -/
theorem SubtypeMixed.endLifetimesSan {D : BC.DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ Γ' : LftCtx} {G G' : Finset BC.Lifetime} {Ξ : BC.LftCtx}
    (hctx : EndCtx Γ.toLftCtx Γ'.toLftCtx Ξ)
    (hleaf : EndCtx (Γ.toLftCtx.killSet G) (Γ'.toLftCtx.killSet G') Ξ)
    {τ₀ τ₁ τ'₀ τ'₁ : BC.Value} (h : SubtypeMixed D Δ Γ G .circ ∅ τ₀ τ₁)
    (hw : τ₀.WellFormedL D Δ.toBC) (h₀ : (τ₀.sanitize []).EndLifetimes D Ξ τ'₀)
    (h₁ : (τ₁.sanitize []).EndLifetimes D Ξ τ'₁)
    (hl₀ : τ₀.Closed := by lcv_close) (hl₁ : τ₁.Closed := by lcv_close) :
    SubtypeMixed D Δ Γ' G' .circ ∅ τ'₀ τ'₁ := by
  rw [BC.Value.sanitize_of_LC _ [] hl₀] at h₀
  rw [BC.Value.sanitize_of_LC _ [] hl₁] at h₁
  exact h.endLifetimesCtxRec hD hctx hleaf hw h₀ h₁ hl₀ hl₁

/-- **`⊢_G^inside ≤ ⊥` under lifetime ending**, at the ended enclosing set (as
    `BC.Forgettable.endLifetimesCtx_imageRec`). -/
theorem ForgettableMixed.endLifetimesCtx_imageRec {D : BC.DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ Γ' : LftCtx} {G G' : Finset BC.Lifetime} {Ξ : BC.LftCtx} {Α : BC.LftSet}
    (hctx : EndCtx Γ.toLftCtx Γ'.toLftCtx Ξ)
    (hleaf : EndCtx (Γ.toLftCtx.killSet G) (Γ'.toLftCtx.killSet G') Ξ)
    {inside : Bool} {τ τ' : BC.Value} (h : ForgettableMixed D Δ Γ G .circ Α inside τ)
    (hw : τ.WellFormedL D Δ.toBC) (hend : τ.EndLifetimes D Ξ τ')
    (hl : τ.ClosedIn [] := by lcv_close) :
    ForgettableMixed D Δ Γ' G' .circ (Α.image (LftCtx.endLft Ξ)) inside τ' :=
  forgetMixed_endTransport hD h hw hl hctx hleaf hend

/-- `ForgettableMixed.endLifetimesCtx_imageRec` at the empty enclosing set. -/
theorem ForgettableMixed.endLifetimesCtxRec {D : BC.DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ Γ' : LftCtx} {G G' : Finset BC.Lifetime} {Ξ : BC.LftCtx}
    (hctx : EndCtx Γ.toLftCtx Γ'.toLftCtx Ξ)
    (hleaf : EndCtx (Γ.toLftCtx.killSet G) (Γ'.toLftCtx.killSet G') Ξ)
    {inside : Bool} {τ τ' : BC.Value} (h : ForgettableMixed D Δ Γ G .circ ∅ inside τ)
    (hw : τ.WellFormedL D Δ.toBC) (hend : τ.EndLifetimes D Ξ τ')
    (hl : τ.ClosedIn [] := by lcv_close) :
    ForgettableMixed D Δ Γ' G' .circ ∅ inside τ' := by
  have h' := h.endLifetimesCtx_imageRec hD hctx hleaf hw hend hl
  rwa [Finset.image_empty] at h'

end BorrowCheck.LLBCA

end
