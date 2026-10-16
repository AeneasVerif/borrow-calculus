module

public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Constructors.SourceConstructorRefines
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Constructors.ConstructorPullback
public import BorrowCheck.LLBCA.Proofs.Typing.CoherentReservedCurrent
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Constructors.CoherentConstructorView
public import BorrowCheck.LLBCA.Proofs.Typing.SharedCore

@[expose] public section

namespace BorrowCheck.BC

def SourceConstructorRefines.Pullback (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx)
    (base target : Value) : Prop :=
  ∀ {initial source : Value}, initial.WellFormedV D Δ →
    initial.AllValidLifetimes Γ → base.AllValidLifetimes Γ → base.LCv [] →
    source.AllValidLifetimes Γ → AccessCoherent D Δ Γ source →
    SharedSubtype D Δ Γ initial base → SharedSubtype D Δ Γ source initial →
    SharedSubtype D Δ Γ source target →
    ∃ ζ, SourceConstructorRefines D Γ initial ζ ∧ SharedSubtype D Δ Γ source ζ ∧
      SharedSubtype D Δ Γ ζ target

theorem SourceConstructorRefines.pullback_legacy
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {base target : Value}
    (hD : D.WellFormed) (h : ConstructorRefines D base target) :
    Pullback D Δ Γ base target := by
  intro initial source hw hli hlb hbc hls hco hb hs ht
  obtain ⟨ζ, hc, hv, ht⟩ := hb.constructor_pullback hD hw hli hlb hbc h hs ht
  exact ⟨ζ, .legacy hc, hv, ht⟩

theorem SourceConstructorRefines.pullback_trans
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {base middle target : Value}
    (hD : D.WellFormed)
    (h₀ : SourceConstructorRefines D Γ base middle)
    (h₁ : SourceConstructorRefines D Γ middle target)
    (ih₀ : Pullback D Δ Γ base middle) (ih₁ : Pullback D Δ Γ middle target) :
    Pullback D Δ Γ base target := by
  intro initial source hw hli hlb hbc hls hco hb hs ht
  have hwb : base.WellFormedV D Δ := ⟨hbc, (hb.wellFormedL_iff hD).mp hw.toL⟩
  have hwm := h₀.wellFormedV hD hwb
  have hlm := (h₀.initial_supportRec hD hwb.2).1 Γ hlb
  obtain ⟨ζ₀, hc₀, hs₀, ht₀⟩ := ih₀ hw hli hlb hbc hls hco hb hs
    (.transRule ht (h₁.sharedSubtypeRec hD hwm.2))
  have hw₀ := hc₀.wellFormedV hD hw
  have hl₀ := (hc₀.initial_supportRec hD hw.2).1 Γ hli
  obtain ⟨ζ₁, hc₁, hs₁, ht₁⟩ := ih₁ hw₀ hl₀ hlm hwm.1 hls hco ht₀ hs₀ ht
  exact ⟨ζ₁, .trans hc₀ hc₁, hs₁, ht₁⟩

theorem SourceConstructorRefines.pullback_reserved
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {a : Lifetime} {b : LftVar} {p f old new initial source : Value}
    (hD : D.WellFormed) (ha : LftLive Γ a) (hb : LftLiveOpt Γ (some b))
    (h : SourceConstructorRefines D Γ old new) (ih : Pullback D Δ Γ old new)
    (hw : initial.WellFormedV D Δ) (hli : initial.AllValidLifetimes Γ)
    (hlb : (Value.resLoan (some a) p old (some b) f).AllValidLifetimes Γ)
    (hbc : (Value.resLoan (some a) p old (some b) f).LCv [])
    (hls : source.AllValidLifetimes Γ) (hco : AccessCoherent D Δ Γ source)
    (hbase : SharedSubtype D Δ Γ initial (.resLoan (some a) p old (some b) f))
    (hold : SharedSubtype D Δ Γ source initial)
    (hnew : SharedSubtype D Δ Γ source (.resLoan (some a) p new (some b) f)) :
    ∃ ζ, SourceConstructorRefines D Γ initial ζ ∧ SharedSubtype D Δ Γ source ζ ∧
      SharedSubtype D Δ Γ ζ (.resLoan (some a) p new (some b) f) := by
  have hci : AccessCoherent D Δ Γ initial := hco.mono hold
  have hws := (hold.wellFormedL_iff hD).mpr hw.toL
  rcases hbase.live_reserved_source ha with ⟨α, p₀, c₀, β, f₀, rfl⟩ | hml | hsl
  · cases β with
    | none =>
      -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
      sorry
    | some β =>
      -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
      sorry
  · obtain ⟨α, child, rfl⟩ := hml
    have hd : LftDead Γ α := by
      by_contra hn
      have blocked : LLBCA.SharedReservedRoot D Δ Γ false none (.tuple []) (.mutLoan α child) :=
        fun hd => (hn hd).elim
      have ho := LLBCA.SharedReservedRoot.transport hbase blocked
      rcases ho.1 with hd | ho
      · exact hd.not_live ha
      · cases ho.1
    cases α with
    | some α =>
      -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
      sorry
    | none =>
      -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
      sorry
  · -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
    sorry
termination_by sizeOf initial

private theorem pullback_initial_loans
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {base target initial source : Value}
    (hD : D.WellFormed) (hhead : base.ConstructorHead)
    (direct : ∀ {initial source : Value}, initial.WellFormedV D Δ →
      initial.AllValidLifetimes Γ → base.AllValidLifetimes Γ → base.LCv [] →
      source.AllValidLifetimes Γ → AccessCoherent D Δ Γ source →
      SharedSubtype D Δ Γ initial base → SharedSubtype D Δ Γ source initial →
      SharedSubtype D Δ Γ source target →
      (∀ α c, initial ≠ .mutLoan α c) →
      (∀ α c, initial ≠ .shrLoan α c) →
      (∀ α p c β f, initial ≠ .resLoan α p c β f) →
      ∃ ζ, SourceConstructorRefines D Γ initial ζ ∧ SharedSubtype D Δ Γ source ζ ∧
        SharedSubtype D Δ Γ ζ target)
    (hw : initial.WellFormedV D Δ) (hli : initial.AllValidLifetimes Γ)
    (hlb : base.AllValidLifetimes Γ) (hbc : base.LCv [])
    (hls : source.AllValidLifetimes Γ)
    (hco : AccessCoherent D Δ Γ source)
    (hbase : SharedSubtype D Δ Γ initial base) (hold : SharedSubtype D Δ Γ source initial)
    (hnew : SharedSubtype D Δ Γ source target) :
    ∃ ζ, SourceConstructorRefines D Γ initial ζ ∧ SharedSubtype D Δ Γ source ζ ∧
      SharedSubtype D Δ Γ ζ target := by
  classical
  by_cases hm : ∃ α c, initial = .mutLoan α c
  · obtain ⟨α, c, rfl⟩ := hm
    have hd := hbase.constructor_mutLoan_dead rfl hlb hhead
    cases α with
    | some α =>
      -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
      sorry
    | none =>
      -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
      sorry
  by_cases hsl : ∃ α c, initial = .shrLoan α c
  · -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
    sorry
  by_cases hrl : ∃ α p c β f, initial = .resLoan α p c β f
  · obtain ⟨α, p, c, β, f, rfl⟩ := hrl
    have hd := hbase.constructor_resLoan_dead rfl hlb hhead
    cases β with
    | some β =>
      -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
      sorry
    | none =>
      -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
      sorry
  exact direct hw hli hlb hbc hls hco hbase hold hnew
    (by simpa only [not_exists] using hm) (by simpa only [not_exists] using hsl)
    (by simpa only [not_exists] using hrl)
termination_by sizeOf initial

theorem SourceConstructorRefines.pullback_box
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {old new : Value}
    (hD : D.WellFormed) (ih : Pullback D Δ Γ old new) :
    Pullback D Δ Γ (.box old) (.box new) := by
  intro initial source hw hli hlb hbc hls hco hbase hold hnew
  apply pullback_initial_loans (base := .box old) hD trivial ?_ hw hli hlb hbc hls hco hbase hold hnew
  intro initial source hw hli hlb hbc hls hco hbase hold hnew hm hsl hrl
  obtain ⟨i, rfl, hb⟩ := hbase.box_source hm hsl hrl
  have hws := (hold.wellFormedL_iff hD).mpr hw.toL
  obtain ⟨s, he, hn, hs⟩ := hold.box_source_viewRec hws
  obtain ⟨s', he', hn', hs'⟩ := hnew.box_source_viewRec hws
  cases Value.box.inj (he.symm.trans he')
  have hslive := Value.accessHead_allLive hls
  rw [he] at hslive
  simp only [Value.AllValidLifetimes] at hslive hli hlb
  have hsc : AccessCoherent D Δ Γ (.box s) := hco.mono hn
  obtain ⟨ζ, hc, hv, ht⟩ := ih (Value.WellFormedV.box_iff.mp hw)
    hli hlb hbc hslive hsc.box hb hs hs'
  exact ⟨_, .box hc, .transRule hn (.box rfl rfl hv), .box rfl rfl ht⟩


theorem accessHead_borrowCurrent (v : Value) :
    (accessHead v).borrowCurrent = v.borrowCurrent := by
  cases v with
  | mutLoan α c | shrLoan α c => exact accessHead_borrowCurrent c
  | resLoan α p c β f => exact accessHead_borrowCurrent f
  | lit | symbolic | ifThenElse | var | tuple | mutBorrow | shrBorrow | resBorrow
  | box | adt | cons | bot | fnPtr => rfl

theorem SourceConstructorRefines.pullback_mutBorrow
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {a : Lifetime} {p old new : Value}
    (hD : D.WellFormed) (ih : Pullback D Δ Γ old new) :
    Pullback D Δ Γ (.mutBorrow (some a) p old) (.mutBorrow (some a) p new) := by
  -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
  sorry

theorem SourceConstructorRefines.pullback_shrBorrow
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {a : Lifetime} {old new : Value}
    (hD : D.WellFormed) (ih : Pullback D Δ Γ old new) :
    Pullback D Δ Γ (.shrBorrow (some a) old) (.shrBorrow (some a) new) := by
  -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
  sorry

theorem SourceConstructorRefines.pullback_mutLoan
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {old new : Value}
    (ih : Pullback D Δ Γ old new) :
    Pullback D Δ Γ (.mutLoan none old) (.mutLoan none new) := by
  -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
  sorry

theorem SourceConstructorRefines.pullback_shrLoan
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {a : Option LftVar} {old new : Value}
    (ih : Pullback D Δ Γ old new) :
    Pullback D Δ Γ (.shrLoan a old) (.shrLoan a new) := by
  -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
  sorry

theorem SourceConstructorRefines.pullback_resLoanFuture
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {a : Option LftVar} {p c old new : Value}
    (hD : D.WellFormed) (h : SourceConstructorRefines D Γ old new)
    (ih : Pullback D Δ Γ old new) :
    Pullback D Δ Γ (.resLoan a p c none old) (.resLoan a p c none new) := by
  -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
  sorry

theorem SourceConstructorRefines.pullback_resBorrowCurrent
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {b : LftVar} {f old new : Value}
    (hD : D.WellFormed) (ih : Pullback D Δ Γ old new) :
    Pullback D Δ Γ (.resBorrow none old (some b) f) (.resBorrow none new (some b) f) := by
  -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
  sorry

theorem SourceConstructorRefines.pullback_tuple
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {vs : List Value} {i : Nat} {new : Value}
    (hD : D.WellFormed) (hi : i < vs.length) (ih : Pullback D Δ Γ vs[i] new) :
    Pullback D Δ Γ (.tuple vs) (.tuple (vs.set i new)) := by
  -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
  sorry

theorem SourceConstructorRefines.pullback_cons
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {T : String} {n : Nat}
    {args vs : List Value} {i : Nat} {new : Value}
    (hD : D.WellFormed) (hi : i < vs.length) (ih : Pullback D Δ Γ vs[i] new) :
    Pullback D Δ Γ (.cons T n args vs) (.cons T n args (vs.set i new)) := by
  -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
  sorry

theorem SourceConstructorRefines.pullback
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {base target : Value}
    (hD : D.WellFormed) (h : SourceConstructorRefines D Γ base target) :
    Pullback D Δ Γ base target := by
  induction h using SourceConstructorRefines.shapeRec with
  | legacy h => exact pullback_legacy hD h
  | resLoanCurrent ha hb h ih => exact pullback_reserved hD ha hb h ih
  | box h ih => exact pullback_box hD ih
  | mutBorrow h ih => exact pullback_mutBorrow hD ih
  | shrBorrow h ih => exact pullback_shrBorrow hD ih
  | mutLoan h ih => exact pullback_mutLoan ih
  | shrLoan h ih => exact pullback_shrLoan ih
  | tuple_at hi h ih => exact pullback_tuple hD hi ih
  | cons_at hi h ih => exact pullback_cons hD hi ih
  | resLoanFuture h ih => exact pullback_resLoanFuture hD h ih
  | resBorrowCurrent h ih => exact pullback_resBorrowCurrent hD ih
  | trans h₀ h₁ ih₀ ih₁ => exact pullback_trans hD h₀ h₁ ih₀ ih₁

end BorrowCheck.BC

namespace BorrowCheck.LLBCA

theorem SharedSubtypeVT.pending_current
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Α : BC.LftSet}
    {res vis allow : Bool} {ℓ : LoanId} {a₀ b₀ a : Lifetime}
    {β α : Option Lifetime} {b : Option BC.LftVar} {p f promise current future : BC.Value}
    {ts : List BC.Value} {v_c : Value}
    (hD : D.WellFormed)
    (hw : (Value.resLoan res ℓ a₀ α p v_c vis b₀ β f ts).WellFormed D Δ Γ Α allow)
    (hl : (Value.resLoan res ℓ a₀ α p v_c vis b₀ β f ts).AllValidLifetimes Γ)
    (ha : BC.LftLive Γ a)
    (hs : SharedSubtypeVT D Δ Γ (.resLoan res ℓ a₀ α p v_c vis b₀ β f ts)
      (.resLoan (some a) promise current b future)) :
    ∃ view, view ∈ f :: ts ∧ BC.LftGe Γ (some a₀) (some a) ∧
      BC.LftLe Γ (some b₀) b ∧ BC.Compat D p promise ∧
      SharedSubtypeVT D Δ Γ v_c current ∧
      BC.SharedSubtype D Δ.toBC Γ view future := by
  cases hs with
  | resLoan hv hα hβ hp hc hm hs =>
      cases hv
      have hn : ¬ BC.LftDead Γ _ := fun hd => (hd.leDead hβ).not_live hl.2.2.1
      obtain ⟨hα', hβ', hp', hc', hf'⟩ := hs.live_reserved_current ha hn
      exact ⟨_, hm, .trans hα' hα, .trans hβ hβ', hp.trans hp',
        hc.trans hD hw.2.2.2.1 hc', hf'⟩
  | resLoanDeadRight ht hd hp hc hi =>
      cases ht
      exact (hd.not_live ha).elim
  | resBorrowRight ht => cases ht
  | symbolicElim hv | symbolicSubtype hv | ifThenElseTrue hv
  | ifThenElseFalse hv => cases hv
  | lit hv | var hv | tuple hv | mutBorrow hv | cyclicMutBorrow hv
  | deadMutBorrow hv | shrBorrow hv | deadShrBorrow hv
  | mutLoan hv | virtualMutLoan hv | cyclicMutLoan hv
  | fakeMutLoan hv | virtualMutLoanSkip hv | fakeMutLoanSkip hv | shrLoan hv
  | box hv | botBot hv | botEnter hv | adt hv | cons hv | bot hv
  | shrLoanLeft hv | resBorrow hv | cyclicResLoan hv | cyclicResBorrow hv
  | activatedResLoan hv | activatedResBorrow hv | activatedResLoanSkip hv
  | activatedResBorrowSkip hv | fnPtr hv => cases hv
  | mutLoanRight ht | shrLoanRight ht => cases ht

/-- The LLBCα pullback of a source-constructor refinement `base → target`:
    every value having shared views `initial ⊑ base` and `target` has a shared
    view refining `initial` and bounding `target`. The shared core of the value
    is a common all-valid lower bound of both views, so the BC pullback
    applies to it. -/
theorem SharedSubtypeVT.source_constructor_pullback
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    {pre : Path} {v : Value} {initial base target : BC.Value}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hacyc : Ω.BorrowDepAcyclic)
    (hr : EnvRead Ω pre v)
    (hw : initial.WellFormedV D Δ.toBC) (hli : initial.AllValidLifetimes Γ)
    (hlb : base.AllValidLifetimes Γ) (hbc : base.LCv [])
    (hbase : BC.SharedSubtype D Δ.toBC Γ initial base)
    (hctor : BC.SourceConstructorRefines D Γ base target)
    (hold : SharedSubtypeVT D Δ Γ v initial) (hnew : SharedSubtypeVT D Δ Γ v target) :
    ∃ ζ, BC.SourceConstructorRefines D Γ initial ζ ∧
      SharedSubtypeVT D Δ Γ v ζ ∧ BC.SharedSubtype D Δ.toBC Γ ζ target := by
  have hD := hwf.declsWf
  have hvw := Env.wellFormed_read_at hwf.bindingsWf hr
  have hσ := v.sharedCore_shared D Δ Γ hvw
  obtain ⟨ζ, hc, hs, ht⟩ := hctor.pullback hD hw hli hlb hbc
    (Value.sharedCore_allLive (hwf.allLive_of_envRead hr)) (hwf.accessCoherent hacyc hr hσ)
    hbase (hold.toSharedCore hD hvw) (hnew.toSharedCore hD hvw)
  exact ⟨ζ, hc, hσ.trans hD hvw hs, ht⟩

end BorrowCheck.LLBCA


end
