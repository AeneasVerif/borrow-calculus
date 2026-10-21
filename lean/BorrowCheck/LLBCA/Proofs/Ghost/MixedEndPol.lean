/-
  BorrowCheck.LLBCA.Proofs.Ghost.MixedEndPol — the mixed judgements `⊢_G` under lifetime ending,
  at every polarity.

  The polarity-general version of `MixedEnd.lean` (whose `∘` blocks are kept unchanged): the
  polarity `∘` is kept and the protection context `Γ_b` of `+Γ_b`, `±Γ_b`, `−Γ_b` is related to
  the ended one by a relation `R` (`Polarity.EndRel`). Used for the ending of the links read at
  `±` (spec § 7, R2 `mixed_endLifetimes`).
-/
module

public import BorrowCheck.LLBCA.Proofs.Ghost.MixedEnd
public import BorrowCheck.LLBCA.Proofs.Ghost.MixedMonoPos
public import BorrowCheck.LLBCA.Proofs.Ghost.MixedPolarity

@[expose] public section

namespace BorrowCheck.LLBCA

/-- The ending of the polarity along a relation `R` between protection contexts (proof-only):
    `∘` is kept, and the protection context `Γ_b` of `+Γ_b`, `±Γ_b`, `−Γ_b` becomes a `Γ_b'`
    with `R Γ_b Γ_b'`. -/
def Polarity.EndRel (R : LftCtx → LftCtx → Prop) : Polarity → Polarity → Prop
  | .circ, .circ => True
  | .pos Γ_b, .pos Γ_b' => R Γ_b Γ_b'
  | .pm Γ_b, .pm Γ_b' => R Γ_b Γ_b'
  | .neg Γ_b, .neg Γ_b' => R Γ_b Γ_b'
  | _, _ => False

theorem Polarity.EndRel.circ_left {R : LftCtx → LftCtx → Prop} {ε' : Polarity}
    (h : Polarity.EndRel R .circ ε') : ε' = .circ := by
  cases ε' with
  | circ => rfl
  | pos _ => exact h.elim
  | pm _ => exact h.elim
  | neg _ => exact h.elim

/-- The lifetimes of an ended protection context are among those of the source (proof-only;
    the binders of `-FnPtr-Pos`, fresh for the source base, are then fresh for the target). -/
def Polarity.EndLft (R : LftCtx → LftCtx → Prop) : Prop :=
  ∀ {Γ_b Γ_b' : LftCtx}, R Γ_b Γ_b' → ∀ x ∈ Γ_b'.lifetimes, x ∈ Γ_b.lifetimes

/-- The relation `Q Ξ G G′` carried by the ending (proof-only) between the ending context `Ξ`
    and the ghosts `G`, `G′` of the source and target reading contexts is stable under the
    opening of `-FnPtr-Pos`: the target binders `η⃗` are added to `Ξ` and renamed back to the
    source binders `β⃗` by a permutation `ρ` fixing every other lifetime. -/
def Polarity.EndQ (R : LftCtx → LftCtx → Prop)
    (Q : BC.LftCtx → Finset BC.Lifetime → Finset BC.Lifetime → Prop) : Prop :=
  ∀ {Γ_b Γ_b' : LftCtx} {Ξ : BC.LftCtx} {G Gt : Finset BC.Lifetime} {βs ηs : List BC.Lifetime}
    {ρ : Equiv.Perm BC.Lifetime}, R Γ_b Γ_b' → Q Ξ G Gt →
    (∀ x, x ∉ βs → x ∉ ηs → ρ.symm x = x) →
    (∀ x ∈ Γ_b.lifetimes, x ∉ βs) → (∀ x ∈ Γ_b'.lifetimes, x ∉ ηs) →
    (∀ x ∈ G, x ∉ βs ∧ x ∉ ηs) →
    Q (BC.LftCtx.substLifetimes ρ.symm (Ξ.addLives ηs)) G (Gt.image ρ.symm)

/-- The protection of the negative leaves survives the ending (proof-only; the hypothesis of
    the transport at `+/−/±`, `-Neg-Kill` case): a leaf protected against `G₀ ⊆ G` is protected
    against `G₀ ∩ G′` (RC-22). -/
def Polarity.EndProt (D : BC.DeclCtx) (Δ : BC.TyVarCtx) (R : LftCtx → LftCtx → Prop)
    (Q : BC.LftCtx → Finset BC.Lifetime → Finset BC.Lifetime → Prop) : Prop :=
  ∀ {Γ_b Γ_b' : LftCtx} {G G' G₀ : Finset BC.Lifetime} {Γ Γ' : LftCtx} {Ξ : BC.LftCtx}
    {τ τ' : BC.Value}, R Γ_b Γ_b' →
    BC.EndCtx Γ.toLftCtx Γ'.toLftCtx Ξ →
    BC.EndCtx (Γ.toLftCtx.killSet G₀) (Γ'.toLftCtx.killSet (G₀ ∩ G')) Ξ → Q Ξ G G' → G₀ ⊆ G →
    τ.WellFormedL D Δ → τ.ClosedIn [] → τ.EndLifetimes D Ξ τ' →
    Protected Γ_b G₀ D Γ τ → Protected Γ_b' (G₀ ∩ G') D Γ' τ'

/-! ### Shape facts at every polarity (through P-kill) -/

theorem SharedSubtypeMixed.wellFormedL_iff_pol {D : BC.DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : LftCtx} {G : Finset BC.Lifetime} {ε : Polarity} {v₀ v₁ : BC.Value}
    (h : SharedSubtypeMixed D Δ Γ G ε v₀ v₁) (hc : v₀.Closed := by lcv_close) :
    v₀.WellFormedL D Δ.toBC ↔ v₁.WellFormedL D Δ.toBC :=
  h.pkill.wellFormedL_iff hD hc

theorem SharedSubtypeMixed.closed_iff_pol {D : BC.DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : LftCtx} {G : Finset BC.Lifetime} {ε : Polarity} {v₀ v₁ : BC.Value}
    (h : SharedSubtypeMixed D Δ Γ G ε v₀ v₁) : v₀.Closed ↔ v₁.Closed :=
  h.pkill.closed_iff hD

theorem SubtypeMixed.wellFormedL_iff_pol {D : BC.DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : LftCtx} {G : Finset BC.Lifetime} {ε : Polarity} {Α : BC.LftSet} {v₀ v₁ : BC.Value}
    (h : SubtypeMixed D Δ Γ G ε Α v₀ v₁) (hc : v₀.Closed := by lcv_close) :
    v₀.WellFormedL D Δ.toBC ↔ v₁.WellFormedL D Δ.toBC :=
  h.pkill.wellFormedL_iff hD hc

theorem SubtypeMixed.closed_iff_pol {D : BC.DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : LftCtx} {G : Finset BC.Lifetime} {ε : Polarity} {Α : BC.LftSet} {v₀ v₁ : BC.Value}
    (h : SubtypeMixed D Δ Γ G ε Α v₀ v₁) : v₀.Closed ↔ v₁.Closed :=
  h.pkill.closed_iff hD

end BorrowCheck.LLBCA

namespace BorrowCheck.BC.MixedEndAux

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

/-- `EndCtx` is invariant under renaming along a permutation (BC's private
    `EndCtx.substLifetimes`, `StrongEnd/Transport.lean`). -/
private theorem endCtx_rename (ρ : Equiv.Perm Lifetime) {Γ Γ' Ξ : LftCtx}
    (h : EndCtx Γ Γ' Ξ) :
    EndCtx (Γ.substLifetimes ρ) (Γ'.substLifetimes ρ) (Ξ.substLifetimes ρ) := by
  refine ⟨fun {a b} hle => ?_, fun {a} hd => ?_⟩
  · have hle' : LftLe Γ (a.map ρ.symm) (b.map ρ.symm) := by
      simpa using LftLe.substLifetimes ρ.symm hle
    have := LftLe.substLifetimes ρ (h.lftLe hle')
    rw [← LftCtx.endLft_substLifetimes, ← LftCtx.endLft_substLifetimes] at this
    simpa [Option.map_map] using this
  · have hd' : LftDead Γ (a.map ρ.symm) := by
      simpa using LftDead.substLifetimes ρ.symm hd
    have := LftDead.substLifetimes ρ (h.lftDead hd')
    rw [← LftCtx.endLft_substLifetimes] at this
    simpa [Option.map_map] using this

/-- Opening a binder with lifetimes fresh for the ending context (BC's private
    `EndCtx.extend`, `StrongEnd/Transport.lean`). -/
theorem endCtx_extend {Γ Γt Ξ : LftCtx} (h : EndCtx Γ Γt Ξ) {ηs : List Lifetime}
    (hηΞ : ∀ η ∈ ηs, η ∉ Ξ.live) (hηΓ : ∀ η ∈ ηs, η ∉ Γ.live) (C : List LftOptConstraint) :
    EndCtx (Γ.extend ηs C) (Γt.extend ηs (endConstraints (Ξ.addLives ηs) C))
      (Ξ.addLives ηs) := by
  have himg : ∀ (a : Option Lifetime), ∀ η ∈ ηs, Ξ.endLft a ≠ some η := by
    intro a η hη heq
    rcases a with _ | x
    · simp [LftCtx.endLft, LftDead.empty] at heq
    · by_cases hd : LftDead Ξ (some x)
      · simp [LftCtx.endLft, hd] at heq
      · simp only [LftCtx.endLft, if_neg hd, Option.some.injEq] at heq
        subst heq
        exact hηΞ x hη (by simpa [LftLive] using hd)
  have hagree : ∀ (a : Option Lifetime), (∀ η ∈ ηs, a ≠ some η) →
      (Ξ.addLives ηs).endLft a = Ξ.endLft a := by
    intro a ha
    rcases a with _ | x
    · simp [LftCtx.endLft, LftDead.empty]
    · have hx : x ∉ ηs := fun hx => ha x hx rfl
      have hiff : LftDead (Ξ.addLives ηs) (some x) ↔ LftDead Ξ (some x) := by
        simp only [LftDead.some_iff, LftLive, LftCtx.addLives, LftCtx.extend_nil_live]
        tauto
      simp only [LftCtx.endLft, hiff]
  have hfree : ∀ x, (Ξ.addLives ηs).endLft (some x) = none ∨
      ∃ y, (Ξ.addLives ηs).endLft (some x) = some y := by
    intro x
    rcases (Ξ.addLives ηs).endLft (some x) with _ | y
    · exact Or.inl rfl
    · exact Or.inr ⟨y, rfl⟩
  have hm := LftCtx.extend_map (Γ_d := Γ) (Γ := Γt) (βs := ηs) (C := C)
    ((Ξ.addLives ηs).endLft) Ξ.endLft h.lftLe h.lftDead himg hagree hfree hηΓ
  exact ⟨hm.1, hm.2⟩

/-- The typing triple of the function-pointer leaves survives opening a binder with fresh
    lifetimes (`kill` and `extend` commute, `Ctx.Le.killSet_extend_comm`). -/
private theorem leafExtend {Γ Γt Ξ : LftCtx} {G Gt : Finset Lifetime}
    (h : EndCtx (Γ.killSet G) (Γt.killSet Gt) Ξ) {ηs : List Lifetime}
    (hηΞ : ∀ η ∈ ηs, η ∉ Ξ.live) (hηΓ : ∀ η ∈ ηs, η ∉ Γ.live) (hηG : ∀ η ∈ ηs, η ∉ G)
    (C : List LftOptConstraint) :
    EndCtx ((Γ.extend ηs C).killSet G)
      ((Γt.extend ηs (endConstraints (Ξ.addLives ηs) C)).killSet Gt) (Ξ.addLives ηs) :=
  endCtx_weaken (Ctx.Le.killSet_extend_comm C hηΓ hηG)
    (Ctx.Le.extend_killSet_comm Γt Gt ηs _)
    (endCtx_extend h hηΞ (fun η hη hl => hηΓ η hη (LftLive.of_killSet hl)) C)

/-- BC's variance-indexed shared subtyping under lifetime ending (the guarded type arguments of
    `SharedSubtypeMixed-Adt`, RC-18b). -/
private theorem SharedSubtypeV.endLifetimesCtxRecV {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ Γ' Ξ : LftCtx} (hctx : EndCtx Γ Γ' Ξ) {p : Variance}
    {τ₀ τ₁ τ'₀ τ'₁ : Value}
    (h : SharedSubtypeV D Δ Γ p τ₀ τ₁) (hw₀ : τ₀.WellFormedL D Δ) (hw₁ : τ₁.WellFormedL D Δ)
    (h₀ : τ₀.EndLifetimes D Ξ τ'₀) (h₁ : τ₁.EndLifetimes D Ξ τ'₁) (hl₀ : τ₀.ClosedIn [])
    (hl₁ : τ₁.ClosedIn []) : SharedSubtypeV D Δ Γ' p τ'₀ τ'₁ := by
  cases h with
  | covariant h => exact .covariant (h.endLifetimesRec hD hctx hw₀ h₀ h₁ hl₀ hl₁)
  | contravariant h => exact .contravariant (h.endLifetimesRec hD hctx hw₁ h₁ h₀ hl₁ hl₀)
  | invariant h h' =>
      exact .invariant (h.endLifetimesRec hD hctx hw₀ h₀ h₁ hl₀ hl₁)
        (h'.endLifetimesRec hD hctx hw₁ h₁ h₀ hl₁ hl₀)

set_option maxHeartbeats 1000000 in
/-- **`⊢_G ≤&` under lifetime ending.** -/
theorem sharedMixed_endTransportPol {D : DeclCtx} (hD : D.WellFormed) {Δ : LLBCA.TyVarCtx}
    {R : LLBCA.LftCtx → LLBCA.LftCtx → Prop} (hRlft : LLBCA.Polarity.EndLft R)
    {Q : LftCtx → Finset Lifetime → Finset Lifetime → Prop}
    (hRq : LLBCA.Polarity.EndQ R Q) (hRprot : LLBCA.Polarity.EndProt D Δ.toBC R Q) {ε ε' : LLBCA.Polarity}
    (hε₀ : LLBCA.Polarity.EndRel R ε ε') :
    ∀ {Γ : LLBCA.LftCtx} {G : Finset Lifetime} {v w : Value},
      LLBCA.SharedSubtypeMixed D Δ Γ G ε v w →
      v.WellFormedL D Δ.toBC → w.WellFormedL D Δ.toBC → v.ClosedIn [] → w.ClosedIn [] →
      ∀ {Ξ : LftCtx} {Γ' : LLBCA.LftCtx} {G' : Finset Lifetime} {τ'₀ τ'₁ : Value},
        EndCtx Γ.toLftCtx Γ'.toLftCtx Ξ →
        EndLeaf Γ.toLftCtx Γ'.toLftCtx Ξ G G' →
        Q Ξ G G' →
        v.EndLifetimes D Ξ τ'₀ → w.EndLifetimes D Ξ τ'₁ →
        LLBCA.SharedSubtypeMixed D Δ Γ' G' ε' τ'₀ τ'₁ := by
  intro Γ G v w h
  refine @LLBCA.SharedSubtypeMixed.rec D Δ
    (motive_1 := fun Γ G ε v w _ => ∀ {ε' : LLBCA.Polarity}, LLBCA.Polarity.EndRel R ε ε' → v.WellFormedL D Δ.toBC → w.WellFormedL D Δ.toBC →
      v.ClosedIn [] → w.ClosedIn [] →
      ∀ {Ξ : LftCtx} {Γ' : LLBCA.LftCtx} {G' : Finset Lifetime} {τ'₀ τ'₁ : Value},
        EndCtx Γ.toLftCtx Γ'.toLftCtx Ξ →
        EndLeaf Γ.toLftCtx Γ'.toLftCtx Ξ G G' →
        Q Ξ G G' →
        v.EndLifetimes D Ξ τ'₀ → w.EndLifetimes D Ξ τ'₁ →
        LLBCA.SharedSubtypeMixed D Δ Γ' G' ε' τ'₀ τ'₁)
    (motive_2 := fun Γ G ε p v w _ => ∀ {ε' : LLBCA.Polarity}, LLBCA.Polarity.EndRel R ε ε' → v.WellFormedL D Δ.toBC → w.WellFormedL D Δ.toBC →
      v.ClosedIn [] → w.ClosedIn [] →
      ∀ {Ξ : LftCtx} {Γ' : LLBCA.LftCtx} {G' : Finset Lifetime} {τ'₀ τ'₁ : Value},
        EndCtx Γ.toLftCtx Γ'.toLftCtx Ξ →
        EndLeaf Γ.toLftCtx Γ'.toLftCtx Ξ G G' →
        Q Ξ G G' →
        v.EndLifetimes D Ξ τ'₀ → w.EndLifetimes D Ξ τ'₁ →
        LLBCA.SharedSubtypeMixedV D Δ Γ' G' ε' p τ'₀ τ'₁)
    ?refl ?transRule ?literalValue ?mutBorrow ?shrBorrow ?mutLoan ?shrLoan ?resBorrow
    ?resBorrowActivate ?resBorrowRight ?resLoan ?resLoanActivate ?resLoanDeadRight ?box ?bot
    ?mutLoanDeadLeft ?shrLoanLeft ?mutLoanRight ?shrLoanRight ?tuple ?adt ?cons ?consAdt
    ?adtStruct ?fnPtr ?fnPtrPos ?fnPtrLink ?fnPtrNegKill ?fnPtrNegLocal ?symbolicElim ?symbolicSubtype ?ifThenElse ?covariant ?contravariant
    ?invariant _ _ _ _ _ h (ε' := ε') hε₀
  case transRule =>
    pn_pol_intros; rename_i Γ G v₀ v₁ v₂ h₀₁ _ ih₀ ih₁ hw₀ hw₂ hc₀ hc₂ Ξ Γ' G' τ'₀ τ'₂ hctx hleaf hq e₀ e₂
    have hc₁ : v₁.ClosedIn [] := (h₀₁.closed_iff_pol hD).mp hc₀
    have hw₁ := (h₀₁.wellFormedL_iff_pol hD hc₀).mp hw₀
    obtain ⟨m, hm⟩ := Value.exists_endLifetimes (D := D) Ξ _ (Value.ClosedIn.toLCv hc₁)
    exact .transRule (ih₀ hw₀ hw₁ hc₀ hc₁ hctx hleaf hq e₀ hm) (ih₁ hw₁ hw₂ hc₁ hc₂ hctx hleaf hq hm e₂)
  case fnPtr =>
    pn_pol_intros; rename_i Γ G τ_fn τ'_fn n C C' τs τs' τ τ' hεc he₀ he₁ hfn hw₀ hw₁ hc₀ hc₁ Ξ Γ' G' σ₀ σ₁ hctx hleaf hq
      e₀ e₁
    subst he₀ he₁ hεc
    obtain rfl := LLBCA.Polarity.EndRel.circ_left hpε
    obtain ⟨C₀, τe₀, τ₀, rfl, -⟩ := e₀.fnPtr_inv
    obtain ⟨C₁, τe₁, τ₁, rfl, -⟩ := e₁.fnPtr_inv
    exact .fnPtr rfl rfl rfl (hfn.endLifetimesRec hD hleaf.full hw₀ e₀ e₁ hc₀ hc₁)
  case literalValue =>
      pn_pol_intros; rename_i he₀ he₁ hw hwT hlS hlT Ξ Γ' G' τ'₀ τ'₁ hctx hleaf hq h₀ h₁
      subst he₀; subst he₁
      have ho₀ := h₀.lit_inv
      have ho₁ := h₁.lit_inv
      rw [ho₀, ho₁]
      exact .literalValue rfl rfl
  case fnPtrPos =>
    pn_pol_intros; rename_i Γ Γe Γ_b G τ_fn τ'_fn n C C' τs τs' τ τ' βs hεmem hv₀ hv₁ hlen hfr
      hC'cl hΓe hCcl hsat _ _ ihargs ihret hw₀ hw₁ hc₀ hc₁ Ξ Γt Gt σ₀ σ₁ hctx hleaf hq hend₀ hend₁
    subst hv₀ hv₁ hΓe
    -- the ended protection context
    obtain ⟨Γ_b', hRb, hεmem'⟩ : ∃ Γ_b', R Γ_b Γ_b' ∧
        pε' ∈ ({.pos Γ_b', .pm Γ_b'} : Set LLBCA.Polarity) := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hεmem
      rcases hεmem with rfl | rfl
      · cases pε' with
        | circ => exact hpε.elim
        | pos b => exact ⟨b, hpε, by simp⟩
        | pm _ => exact hpε.elim
        | neg _ => exact hpε.elim
      · cases pε' with
        | circ => exact hpε.elim
        | pos _ => exact hpε.elim
        | pm b => exact ⟨b, hpε, by simp⟩
        | neg _ => exact hpε.elim
    obtain ⟨hCv₁, hτsv₁, hτv₁⟩ := Value.allLifetimes_fnPtr_components (n := n) (C := C')
      (τs := τs') (τ := τ')
    obtain ⟨hCv₀, hτsv₀, hτv₀⟩ := Value.allLifetimes_fnPtr_components (n := n) (C := C)
      (τs := τs) (τ := τ)
    obtain ⟨ηs, hη⟩ := Fresh.exists (Ξ.lifetimes ∪ Γ.lifetimes ∪ Γt.lifetimes ∪
      (Value.fnPtr n C τs τ).allLifetimes ∪ (Value.fnPtr n C' τs' τ').allLifetimes ∪
      σ₀.allLifetimes ∪ σ₁.allLifetimes ∪ βs.toFinset ∪ G ∪ Gt ∪ Γ_b'.lifetimes) n
    have hηX : ∀ η ∈ ηs, η ∉ Ξ.lifetimes ∧ η ∉ Γ.lifetimes ∧ η ∉ Γt.lifetimes ∧
        η ∉ (Value.fnPtr n C τs τ).allLifetimes ∧ η ∉ (Value.fnPtr n C' τs' τ').allLifetimes ∧
        η ∉ σ₀.allLifetimes ∧ η ∉ σ₁.allLifetimes ∧ η ∉ βs ∧ η ∉ G ∧ η ∉ Gt ∧
        η ∉ Γ_b'.lifetimes := by
      intro η hη'
      have h := hη.not_mem hη'
      simp only [Finset.mem_union, List.mem_toFinset, not_or] at h
      exact ⟨h.1.1.1.1.1.1.1.1.1.1, h.1.1.1.1.1.1.1.1.1.2, h.1.1.1.1.1.1.1.1.2,
        h.1.1.1.1.1.1.1.2, h.1.1.1.1.1.1.2, h.1.1.1.1.1.2, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2,
        h.1.2, h.2⟩
    have hβX : ∀ β ∈ βs, β ∉ Γ.lifetimes ∧ β ∉ Γ_b.lifetimes ∧ β ∉ G ∧
        β ∉ (Value.fnPtr n C τs τ).allLifetimes ∧
        β ∉ (Value.fnPtr n C' τs' τ').allLifetimes := by
      intro β hβ
      have h := hfr.not_mem hβ
      simp only [Finset.mem_union, not_or] at h
      exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩
    obtain ⟨es₀, e₀, hl₀, hes₀, he₀, -, rfl⟩ := hend₀.fnPtr_at (βs := ηs) (hη.mono (by
      intro x hx
      simp only [Finset.mem_union, List.mem_toFinset] at hx ⊢
      tauto))
    obtain ⟨es₁, e₁, hl₁, hes₁, he₁, -, rfl⟩ := hend₁.fnPtr_at (βs := ηs) (hη.mono (by
      intro x hx
      simp only [Finset.mem_union, List.mem_toFinset] at hx ⊢
      tauto))
    -- the permutation exchanging the opening lifetimes of the rule with `η⃗`
    set ρ := Lifetime.swapList βs ηs with hρ
    have hβη : βs.map ρ = ηs := Lifetime.swapList_map hfr.2.1 hη.2.1
      (fun β hβ hη' => (hηX β hη').2.2.2.2.2.2.2.1 hβ) (hfr.1.trans hη.1.symm)
    have hηβ : ηs.map ρ.symm = βs := by
      rw [← hβη, List.map_map]
      conv_rhs => rw [← List.map_id βs]
      exact List.map_congr_left (fun x _ => by simp)
    have hfixρ : ∀ x, x ∉ βs → x ∉ ηs → ρ.symm x = x := by
      intro x hxβ hxη
      have h : ρ x = x := Lifetime.swapList_fix hxβ hxη
      conv_lhs => rw [← h]
      simp
    have hfixρ' : ∀ x, x ∉ βs → x ∉ ηs → ρ x = x := fun x hxβ hxη =>
      Lifetime.swapList_fix hxβ hxη
    have hfix : ∀ (X : Finset Lifetime), (∀ β ∈ βs, β ∉ X) → (∀ η ∈ ηs, η ∉ X) →
        ∀ x ∈ X, ρ.symm x = x := fun X hβ hη' x hx =>
      hfixρ x (fun h => hβ x h hx) (fun h => hη' x h hx)
    have hclosed₀ := hc₀
    have hclosed₁ := hc₁
    simp only [Value.ClosedIn, Values.LC_iff] at hclosed₀ hclosed₁
    have hnβ : (βs.map some).length = n := by simp [hfr.1]
    have hnη : (ηs.map some).length = n := by simp [hη.1]
    -- the target opened context
    set Cη := endConstraints (Ξ.addLives ηs) (LftVarConstraint.openFree (ηs.map some) C')
      with hCη
    set Γte := Γt.liftExtend ηs Cη with hΓte
    have hηΞ : ∀ η ∈ ηs, η ∉ Ξ.live := fun η hη' hl =>
      (hηX η hη').1 (by simp [LftCtx.lifetimes, hl])
    have hηΓ : ∀ η ∈ ηs, η ∉ Γ.toLftCtx.live := fun η hη' hl =>
      (hηX η hη').2.1 (by simp [LftCtx.lifetimes, hl])
    -- the ending contexts, opened at `η⃗` and renamed back to `β⃗`
    have hctxη := endCtx_extend hctx hηΞ hηΓ (LftVarConstraint.openFree (ηs.map some) C')
    have hleafη : EndLeaf (Γ.toLftCtx.extend ηs (LftVarConstraint.openFree (ηs.map some) C'))
        (Γt.toLftCtx.extend ηs (endConstraints (Ξ.addLives ηs)
          (LftVarConstraint.openFree (ηs.map some) C'))) (Ξ.addLives ηs) G Gt :=
      fun G₀ h₀ => leafExtend (hleaf G₀ h₀) hηΞ hηΓ
        (fun η hη' hm => (hηX η hη').2.2.2.2.2.2.2.2.1 (h₀ hm))
        (LftVarConstraint.openFree (ηs.map some) C')
    have hsrc : (Γ.toLftCtx.extend ηs (LftVarConstraint.openFree (ηs.map some) C')).substLifetimes
        ρ.symm = Γ.toLftCtx.extend βs (LftVarConstraint.openFree (βs.map some) C') := by
      rw [LftCtx.extend_substLifetimes, LftVarConstraint.substLifetimes_openFree, hηβ,
        LftCtx.substLifetimes_eq_self ρ.symm (hfix _ (fun β hβ => (hβX β hβ).1)
          (fun η hη' => (hηX η hη').2.1)),
        LftVarConstraint.substLifetimes_eq_self (fun x hx => hfix _
          (fun β hβ => (hβX β hβ).2.2.2.2) (fun η hη' => (hηX η hη').2.2.2.2.1) x (hCv₁ x hx))]
    have hGfix : G.image ρ.symm = G := by
      conv_rhs => rw [← Finset.image_id (s := G)]
      exact Finset.image_congr (fun x hx => hfixρ x (fun h => (hβX x h).2.2.1 hx)
        (fun h => (hηX x h).2.2.2.2.2.2.2.2.1 hx))
    have hctxβ := endCtx_rename ρ.symm hctxη
    rw [hsrc] at hctxβ
    have hleafβ : EndLeaf (Γ.liftExtend βs (LftVarConstraint.openFree (βs.map some) C')).toLftCtx
        (LLBCA.LftCtx.substLifetimes ρ.symm Γte).toLftCtx
        (BC.LftCtx.substLifetimes ρ.symm (Ξ.addLives ηs)) G (Gt.image ρ.symm) := by
      intro G₀ h₀
      have h := endCtx_rename ρ.symm (hleafη G₀ h₀)
      have hG₀fix : G₀.image ρ.symm = G₀ := by
        conv_rhs => rw [← Finset.image_id (s := G₀)]
        exact Finset.image_congr (fun x hx => hfixρ x (fun h => (hβX x h).2.2.1 (h₀ hx))
          (fun h => (hηX x h).2.2.2.2.2.2.2.2.1 (h₀ hx)))
      rw [LftCtx.killSet_substLifetimes, LftCtx.killSet_substLifetimes, hsrc,
        Finset.image_inter _ _ ρ.symm.injective, hG₀fix] at h
      exact h
    -- renaming an opened component from `η⃗` to `β⃗`
    have hopen : ∀ x : Value, (∀ y ∈ x.allLifetimes, ρ.symm y = y) →
        (x.openBody (ηs.map some)).substLifetimes ρ.symm = x.openBody (βs.map some) := by
      intro x hx
      rw [Value.substLifetimes_openBody, hηβ, Value.substLifetimes_eq_self hx]
    have hback : ∀ x : Value, (x.substLifetimes ρ.symm).substLifetimes ρ = x := by
      intro x
      rw [Value.substLifetimes_comp, show (⇑ρ ∘ ⇑ρ.symm) = id from funext (fun y => by simp),
        Value.substLifetimes_id]
    have hGtback : (Gt.image ρ.symm).image ρ = Gt := by
      rw [Finset.image_image, show (⇑ρ ∘ ⇑ρ.symm) = id from funext (fun y => by simp),
        Finset.image_id]
    have hΓteback : Γte.toLftCtx =
        BC.LftCtx.substLifetimes ρ (LLBCA.LftCtx.substLifetimes ρ.symm Γte).toLftCtx := by
      show _ = BC.LftCtx.substLifetimes ρ (BC.LftCtx.substLifetimes ρ.symm Γte.toLftCtx)
      rw [LftCtx.substLifetimes_symm']
    have hρb : ∀ x ∈ Γ_b'.toLftCtx.lifetimes, ρ x = x := fun x hx => hfixρ' x
        (fun h => (hβX x h).2.1 (hRlft hRb x hx))
        (fun h => (hηX x h).2.2.2.2.2.2.2.2.2.2 hx)
    have hbfix : Γ_b'.toLftCtx = BC.LftCtx.substLifetimes ρ Γ_b'.toLftCtx :=
      (LftCtx.substLifetimes_eq_self ρ hρb).symm
    have hbanc : ∀ g r, r ∈ Γ_b'.frozen → (g, r) ∈ Γ_b'.anchors → (ρ g, ρ r) ∈ Γ_b'.anchors :=
      fun g r hr ha => by
        have hg := Γ_b'.frozenLive (Γ_b'.anchorsFrozen _ ha).1
        rwa [hρb r (by unfold BC.LftCtx.lifetimes; simp [hr]),
          hρb g (by unfold BC.LftCtx.lifetimes; simp [hg])]
    have hqβ : Q (BC.LftCtx.substLifetimes ρ.symm (Ξ.addLives ηs)) G (Gt.image ρ.symm) :=
      hRq hRb hq hfixρ (fun x hx h => (hβX x h).2.1 hx)
        (fun x hx h => (hηX x h).2.2.2.2.2.2.2.2.2.2 hx)
        (fun x hx => ⟨fun h => (hβX x h).2.2.1 hx, fun h => (hηX x h).2.2.2.2.2.2.2.2.1 hx⟩)
    have hrel : ∀ {X X' : LLBCA.Polarity} {a b ea eb : Value},
        LLBCA.Polarity.EndRel R X X' → LLBCA.Polarity.RenameRel ρ X' X' →
        (∀ y ∈ a.allLifetimes, ρ.symm y = y) → (∀ y ∈ b.allLifetimes, ρ.symm y = y) →
        (a.openBody (βs.map some)).WellFormedL D Δ.toBC →
        (b.openBody (βs.map some)).WellFormedL D Δ.toBC →
        (a.openBody (βs.map some)).ClosedIn [] → (b.openBody (βs.map some)).ClosedIn [] →
        (a.openBody (ηs.map some)).EndLifetimes D (Ξ.addLives ηs) ea →
        (b.openBody (ηs.map some)).EndLifetimes D (Ξ.addLives ηs) eb →
        (∀ {ε' : LLBCA.Polarity}, LLBCA.Polarity.EndRel R X ε' →
          (a.openBody (βs.map some)).WellFormedL D Δ.toBC →
          (b.openBody (βs.map some)).WellFormedL D Δ.toBC →
          (a.openBody (βs.map some)).ClosedIn [] → (b.openBody (βs.map some)).ClosedIn [] →
          ∀ {Ξ' : LftCtx} {Γ'' : LLBCA.LftCtx} {G'' : Finset Lifetime} {x₀ x₁ : Value},
          EndCtx (Γ.liftExtend βs (LftVarConstraint.openFree (βs.map some) C')).toLftCtx
            Γ''.toLftCtx Ξ' →
          EndLeaf (Γ.liftExtend βs (LftVarConstraint.openFree (βs.map some) C')).toLftCtx
            Γ''.toLftCtx Ξ' G G'' →
          Q Ξ' G G'' →
          (a.openBody (βs.map some)).EndLifetimes D Ξ' x₀ →
          (b.openBody (βs.map some)).EndLifetimes D Ξ' x₁ →
          LLBCA.SharedSubtypeMixed D Δ Γ'' G'' ε' x₀ x₁) →
        LLBCA.SharedSubtypeMixed D Δ Γte Gt X' ea eb := by
      intro X X' a b ea eb hX hXρ hfa hfb hwa hwb hca hcb hea heb ih
      have hea' := hea.substLifetimes (ρ := ρ.symm)
      have heb' := heb.substLifetimes (ρ := ρ.symm)
      rw [hopen a hfa] at hea'
      rw [hopen b hfb] at heb'
      have h := ih hX hwa hwb hca hcb (Γ'' := LLBCA.LftCtx.substLifetimes ρ.symm Γte)
        (G'' := Gt.image ρ.symm) hctxβ hleafβ hqβ hea' heb'
      have h' := h.substLifetimes_pol ρ hΓteback hXρ
      rwa [hback, hback, hGtback] at h'
    have hsat' : (Γ.toLftCtx.extend βs (LftVarConstraint.openFree (βs.map some) C')).SatisfiesList
        (LftVarConstraint.openFree (βs.map some) C) := hsat
    have hwβ₀ := (Value.WellFormedL.fnPtr_iff_at hD βs hfr.1 hc₀).mp hw₀
    have hwβ₁ := (Value.WellFormedL.fnPtr_iff_at hD βs hfr.1 hc₁).mp hw₁
    refine .fnPtrPos (βs := ηs) (Γ' := Γte) hεmem' rfl rfl (by simp only [List.length_map]; omega)
      (hη.mono (by
        intro x hx
        simp only [Finset.mem_union, List.mem_toFinset] at hx ⊢
        tauto)) ?_ ?_ ?_ ?_ ?_ ?_
    · rw [LftOptConstraint.openBody_closeBody]
      exact LftVarConstraint.closed_map_toVar _
    · rw [LftOptConstraint.openFree_closeBody]
    · rw [LftOptConstraint.openBody_closeBody]
      exact LftVarConstraint.closed_map_toVar _
    · simp only [LftOptConstraint.openFree_closeBody]
      intro c hc
      simp only [endConstraints, List.mem_map] at hc
      obtain ⟨a, ha, rfl⟩ := hc
      apply hctxη.lftLe
      have ha' : a ∈ LftOptConstraint.substLifetimes ρ
          (LftVarConstraint.openFree (βs.map some) C) := by
        rw [LftVarConstraint.substLifetimes_openFree, hβη,
          LftVarConstraint.substLifetimes_eq_self (fun x hx => by
            have h := hfix _ (fun β hβ => (hβX β hβ).2.2.2.1) (fun η hη' => (hηX η hη').2.2.2.1)
              x (hCv₀ x hx)
            conv_lhs => rw [← h]
            simp)]
        exact ha
      obtain ⟨a₀, ha₀, rfl⟩ := LftOptConstraint.mem_substLifetimes.mp ha'
      have h := LftLe.substLifetimes ρ (hsat' a₀ ha₀)
      rwa [LftCtx.extend_substLifetimes, LftVarConstraint.substLifetimes_openFree, hβη,
        LftCtx.substLifetimes_eq_self ρ (fun x hx => by
          have h := hfix _ (fun β hβ => (hβX β hβ).1) (fun η hη' => (hηX η hη').2.1) x hx
          conv_lhs => rw [← h]
          simp),
        LftVarConstraint.substLifetimes_eq_self (fun x hx => by
          have h := hfix _ (fun β hβ => (hβX β hβ).2.2.2.2) (fun η hη' => (hηX η hη').2.2.2.2.1)
            x (hCv₁ x hx)
          conv_lhs => rw [← h]
          simp)] at h
    · intro k hk
      have hk₀ : k < τs.length := by simp only [List.length_map] at hk; omega
      have hk₁ : k < τs'.length := by omega
      simp only [List.getElem_map]
      have hcl₀ : (τs[k].openBody (ηs.map some)).Closed :=
        Value.LC_openBody hnη (hclosed₀.2.1 _ (List.getElem_mem hk₀))
      have hcl₁ : (τs'[k].openBody (ηs.map some)).Closed :=
        Value.LC_openBody hnη (hclosed₁.2.1 _ (List.getElem_mem hk₁))
      rw [Value.openBody_closeBody ηs (Value.EndLifetimes.closed hD (hes₀ k hk₀) hcl₀),
        Value.openBody_closeBody ηs (Value.EndLifetimes.closed hD (hes₁ k hk₁) hcl₁)]
      exact hrel (X := .neg Γ_b) hRb ⟨Γ_b', rfl, hbfix, hbanc⟩
        (fun y hy => hfix _ (fun β hβ => (hβX β hβ).2.2.2.2) (fun η hη' => (hηX η hη').2.2.2.2.1) y
          (hτsv₁ _ (List.getElem_mem hk₁) y hy))
        (fun y hy => hfix _ (fun β hβ => (hβX β hβ).2.2.2.1) (fun η hη' => (hηX η hη').2.2.2.1) y
          (hτsv₀ _ (List.getElem_mem hk₀) y hy))
        (hwβ₁.2.1 _ (List.getElem_mem hk₁)) (hwβ₀.2.1 _ (List.getElem_mem hk₀))
        (Value.LC_openBody hnβ (hclosed₁.2.1 _ (List.getElem_mem hk₁)))
        (Value.LC_openBody hnβ (hclosed₀.2.1 _ (List.getElem_mem hk₀)))
        (hes₁ k hk₁) (hes₀ k hk₀) (ihargs k hk₀)
    · have hcl₀ : (τ.openBody (ηs.map some)).Closed := Value.LC_openBody hnη hclosed₀.2.2
      have hcl₁ : (τ'.openBody (ηs.map some)).Closed := Value.LC_openBody hnη hclosed₁.2.2
      rw [Value.openBody_closeBody ηs (Value.EndLifetimes.closed hD he₀ hcl₀),
        Value.openBody_closeBody ηs (Value.EndLifetimes.closed hD he₁ hcl₁)]
      exact hrel (X := .pos Γ_b) hRb ⟨Γ_b', rfl, hbfix, hbanc⟩
        (fun y hy => hfix _ (fun β hβ => (hβX β hβ).2.2.2.1) (fun η hη' => (hηX η hη').2.2.2.1) y
          (hτv₀ y hy))
        (fun y hy => hfix _ (fun β hβ => (hβX β hβ).2.2.2.2) (fun η hη' => (hηX η hη').2.2.2.2.1) y
          (hτv₁ y hy))
        hwβ₀.2.2 hwβ₁.2.2 (Value.LC_openBody hnβ hclosed₀.2.2) (Value.LC_openBody hnβ hclosed₁.2.2)
        he₀ he₁ ihret
  case fnPtrLink =>
    pn_pol_intros; rename_i Γ Γ_b G τ_fn τ'_fn n C C' τs τs' τ τ' he₀ he₁ _ ih hw₀ hw₁ hc₀ hc₁
      Ξ Γ' G' σ₀ σ₁ hctx hleaf hq e₀ e₁
    subst he₀ he₁
    obtain ⟨C₀, τe₀, τ₀, rfl, -⟩ := e₀.fnPtr_inv
    obtain ⟨C₁, τe₁, τ₁, rfl, -⟩ := e₁.fnPtr_inv
    cases pε' with
    | circ => exact hpε.elim
    | pos _ => exact hpε.elim
    | pm Γ_b' =>
      exact .fnPtrLink rfl rfl (ih (ε' := .neg Γ_b') hpε hw₀ hw₁ hc₀ hc₁ hctx hleaf hq e₀ e₁)
    | neg _ => exact hpε.elim
  case fnPtrNegKill =>
    pn_pol_intros; rename_i Γ Γ_b G G₀ τ_fn τ'_fn n C C' τs τs' τ τ' he₀ he₁ hG₀ hfn hpure hprot hw₀ hw₁
      hc₀ hc₁ Ξ Γ' G' σ₀ σ₁ hctx hleaf hq e₀ e₁
    subst he₀ he₁
    have hfn' := hfn.endLifetimesRec hD (hleaf G₀ hG₀) hw₀ e₀ e₁ hc₀ hc₁
    obtain ⟨C₀, τe₀, τ₀, rfl, -⟩ := e₀.fnPtr_inv
    obtain ⟨C₁, τe₁, τ₁, rfl, -⟩ := e₁.fnPtr_inv
    cases pε' with
    | circ => exact hpε.elim
    | pos _ => exact hpε.elim
    | pm _ => exact hpε.elim
    | neg Γ_b' =>
      exact .fnPtrNegKill rfl rfl Finset.inter_subset_right hfn' (hpure.endLifetimes e₁)
        (hRprot hpε hctx (hleaf G₀ hG₀) hq hG₀ hw₁ hc₁ e₁ hprot)
  case fnPtrNegLocal =>
    pn_pol_intros; rename_i Γ Γ_b G τ_fn τ'_fn n C C' τs τs' τ τ' he₀ he₁ hfn hw₀ hw₁ hc₀ hc₁
      Ξ Γ' G' σ₀ σ₁ hctx hleaf hq e₀ e₁
    subst he₀ he₁
    have hfn' := hfn.endLifetimesRec hD hctx hw₀ e₀ e₁ hc₀ hc₁
    obtain ⟨C₀, τe₀, τ₀, rfl, -⟩ := e₀.fnPtr_inv
    obtain ⟨C₁, τe₁, τ₁, rfl, -⟩ := e₁.fnPtr_inv
    cases pε' with
    | circ => exact hpε.elim
    | pos _ => exact hpε.elim
    | pm _ => exact hpε.elim
    | neg _ => exact .fnPtrNegLocal rfl rfl hfn'
  case symbolicElim =>
      pn_pol_intros; rename_i he₀ he₁ hw hwT hlS hlT Ξ Γ' G' τ'₀ τ'₁ hctx hleaf hq h₀ h₁
      subst he₀; subst he₁
      rw [MixedEndAux.Value.EndLifetimes.symbolic_inv h₀, h₁.lit_inv]
      exact .symbolicElim rfl rfl
  case symbolicSubtype =>
      pn_pol_intros; rename_i he₀ he₁ hs ih hw hwT hlS hlT Ξ Γ' G' τ'₀ τ'₁ hctx hleaf hq h₀ h₁
      subst he₀; subst he₁
      rw [MixedEndAux.Value.EndLifetimes.symbolic_inv h₀, MixedEndAux.Value.EndLifetimes.symbolic_inv h₁]
      exact .symbolicSubtype rfl rfl
        (ih (by simp) (by simp) (by simp [Value.ClosedIn]) (by simp [Value.ClosedIn]) hctx hleaf hq (.lit rfl rfl)
          (.lit rfl rfl))
  case ifThenElse =>
      pn_pol_intros; rename_i he₀ he₁ hs₀ hs₁ ih₀ ih₁ hw hwT hlS hlT Ξ Γ' G' τ'₀ τ'₁ hctx hleaf hq h₀ h₁
      subst he₀; subst he₁
      obtain ⟨a₀, a₁, ho₀, ha₀, ha₁⟩ := MixedEndAux.Value.EndLifetimes.ifThenElse_inv h₀
      obtain ⟨b₀, b₁, ho₁, hb₀, hb₁⟩ := MixedEndAux.Value.EndLifetimes.ifThenElse_inv h₁
      rw [ho₀, ho₁]
      have hr := Value.WellFormedL.ifThenElse_iff.mp hw
      exact .ifThenElse rfl rfl (ih₀ hr.2.1 (by wfr_close) (by lcv_close) (by lcv_close) hctx hleaf hq ha₀ hb₀)
        (ih₁ hr.2.2 (by wfr_close) (by lcv_close) (by lcv_close) hctx hleaf hq ha₁ hb₁)
  case resLoan =>
      pn_pol_intros; rename_i he₀ he₁ hα hβ hpc hc hf ihc ihf hw hwT hlS hlT Ξ Γ' G' τ'₀ τ'₁ hctx hleaf hq h₀ h₁
      subst he₀; subst he₁
      obtain ⟨ap, ac, af, ho₀, hep₀, hec₀, hef₀⟩ := MixedEndAux.Value.EndLifetimes.resLoan_inv h₀
      obtain ⟨bp, bc, bf, ho₁, hep₁, hec₁, hef₁⟩ := MixedEndAux.Value.EndLifetimes.resLoan_inv h₁
      rw [ho₀, ho₁]
      have hr := Value.WellFormedL.resLoan_iff.mp hw
      exact .resLoan rfl rfl (hctx.lftLe hα) (hctx.lftLe hβ)
        (hpc.endLifetimesRec hD hr.2.2.1 hep₀ hep₁)
        (ihc hr.2.2.2.1 (by wfr_close) (by lcv_close) (by lcv_close) hctx hleaf hq hec₀ hec₁)
        (ihf hr.2.2.2.2 (by wfr_close) (by lcv_close) (by lcv_close) hctx hleaf hq hef₀ hef₁)
  case resBorrow =>
      pn_pol_intros; rename_i he₀ he₁ hα hβ hp hf ihp ihf hw hwT hlS hlT Ξ Γ' G' τ'₀ τ'₁ hctx hleaf hq h₀ h₁
      subst he₀; subst he₁
      obtain ⟨ap, af, ho₀, hep₀, hef₀⟩ := MixedEndAux.Value.EndLifetimes.resBorrow_inv h₀
      obtain ⟨bp, bf, ho₁, hep₁, hef₁⟩ := MixedEndAux.Value.EndLifetimes.resBorrow_inv h₁
      rw [ho₀, ho₁]
      have hr := Value.WellFormedL.resBorrow_iff.mp hw
      exact .resBorrow rfl rfl (hctx.lftLe hα) (hctx.lftLe hβ)
        (ihp hr.2.1 (by wfr_close) (by lcv_close) (by lcv_close) hctx hleaf hq hep₀ hep₁)
        (ihf ((hf.wellFormedL_iff_pol hD).mpr hr.2.2) (by wfr_close) (by lcv_close) (by lcv_close) hctx hleaf hq hef₁ hef₀)
  case resLoanActivate =>
      pn_pol_intros; rename_i he₀ he₁ hd hpc hcf hw hwT hlS hlT Ξ Γ' G' τ'₀ τ'₁ hctx hleaf hq h₀ h₁
      subst he₀; subst he₁
      obtain ⟨ap, ac, af, ho₀, hep₀, hec₀, hef₀⟩ := MixedEndAux.Value.EndLifetimes.resLoan_inv h₀
      obtain ⟨bf, ho₁, hef₁⟩ := h₁.mutLoan_inv
      rw [ho₀, ho₁]
      have hr := Value.WellFormedL.resLoan_iff.mp hw
      exact .transRule (.resLoanActivate rfl rfl (hctx.lftDead hd)
        (hpc.endLifetimesRec hD hr.2.2.1 hep₀ hec₀)
        (hcf.endLifetimesRec hD hr.2.2.2.1 hec₀ hef₀))
        (.mutLoan rfl rfl (.refl rfl) (LLBCA.SharedSubtypeMixed.of_bc_le_any (BC.Value.EndLifetimes.relatedRec hD hef₀ hr.2.2.2.2 (by lcv_close) hef₁).2.2.1 (BC.Ctx.Le.refl _)))
  case resBorrowActivate =>
      pn_pol_intros; rename_i he₀ he₁ hd hw hwT hlS hlT Ξ Γ' G' τ'₀ τ'₁ hctx hleaf hq h₀ h₁
      subst he₀; subst he₁
      obtain ⟨ap, af, ho₀, hep₀, hef₀⟩ := MixedEndAux.Value.EndLifetimes.resBorrow_inv h₀
      obtain ⟨bf, bp, ho₁, hef₁, hep₁⟩ := h₁.mutBorrow_inv
      rw [ho₀, ho₁]
      have hr := Value.WellFormedL.resBorrow_iff.mp hw
      exact .transRule (.resBorrowActivate rfl rfl (hctx.lftDead hd))
        (.mutBorrow rfl rfl (.refl rfl)
          (LLBCA.SharedSubtypeMixed.of_bc_le_any (BC.Value.EndLifetimes.relatedRec hD hef₀ hr.2.2 (by lcv_close) hef₁).2.2.2 (BC.Ctx.Le.refl _))
          (LLBCA.SharedSubtypeMixed.of_bc_le_any (BC.Value.EndLifetimes.relatedRec hD hep₀ hr.2.1 (by lcv_close) hep₁).2.2.1 (BC.Ctx.Le.refl _)))
  case resLoanDeadRight =>
      pn_pol_intros; rename_i he₀ he₁ hd hpc hcf hw hwT hlS hlT Ξ Γ' G' τ'₀ τ'₁ hctx hleaf hq h₀ h₁
      subst he₀; subst he₁
      obtain ⟨af, ho₀, hef₀⟩ := h₀.mutLoan_inv
      obtain ⟨bp, bc, bf, ho₁, hep₁, hec₁, hef₁⟩ := MixedEndAux.Value.EndLifetimes.resLoan_inv h₁
      rw [ho₀, ho₁]
      have hwf := Value.WellFormedL.mutLoan_iff.mp hw
      have hwc := (Compat.wellFormedL_iff hD hcf).mpr hwf
      have hwp := (Compat.wellFormedL_iff hD hpc).mpr hwc
      exact .transRule
        (.mutLoan rfl rfl (.refl rfl) (LLBCA.SharedSubtypeMixed.of_bc_le_any (BC.Value.EndLifetimes.relatedRec hD hef₀ hwf (by lcv_close) hef₁).2.2.1 (BC.Ctx.Le.refl _)))
        (.resLoanDeadRight rfl rfl (hctx.lftDead hd)
          (hpc.endLifetimesRec hD hwp hep₁ hec₁) (hcf.endLifetimesRec hD hwc hec₁ hef₁))
  case resBorrowRight =>
      pn_pol_intros; rename_i he₀ he₁ hw hwT hlS hlT Ξ Γ' G' τ'₀ τ'₁ hctx hleaf hq h₀ h₁
      subst he₀; subst he₁
      obtain ⟨af, ap, ho₀, hef₀, hep₀⟩ := h₀.mutBorrow_inv
      obtain ⟨bp, bf, ho₁, hep₁, hef₁⟩ := MixedEndAux.Value.EndLifetimes.resBorrow_inv h₁
      rw [ho₀, ho₁]
      have hr := Value.WellFormedL.mutBorrow_iff.mp hw
      exact .transRule
        (.mutBorrow rfl rfl (.refl rfl)
          (LLBCA.SharedSubtypeMixed.of_bc_le_any (BC.Value.EndLifetimes.relatedRec hD hef₀ hr.2.1 (by lcv_close) hef₁).2.2.2 (BC.Ctx.Le.refl _))
          (LLBCA.SharedSubtypeMixed.of_bc_le_any (BC.Value.EndLifetimes.relatedRec hD hep₀ hr.2.2 (by lcv_close) hep₁).2.2.1 (BC.Ctx.Le.refl _)))
        (.resBorrowRight rfl rfl)
  case refl =>
      pn_pol_intros; rename_i heq hw hwT hlS hlT Ξ Γ' G' τ'₀ τ'₁ hctx hleaf hq h₀ h₁
      subst heq
      -- `End-Bottom` is non-deterministic, so the two endings need not be
      -- equal; they are however related by shared subtyping
      exact (LLBCA.SharedSubtypeMixed.of_bc_le_any (BC.Value.EndLifetimes.relatedRec hD h₀ hw (by lcv_close) h₁).2.2.1 (BC.Ctx.Le.refl _))
  case mutBorrow =>
      pn_pol_intros; rename_i he₀ he₁ hle hp hinner ihp ih hw hwT hlS hlT Ξ Γ' G' τ'₀ τ'₁ hctx hleaf hq h₀ h₁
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
        (ihp ((hp.wellFormedL_iff_pol hD).mpr hwb.2.1) (by wfr_close) (by lcv_close) (by lcv_close) hctx hleaf hq hb_p ha_p)
        (ih hwb.2.2 (by wfr_close) (by lcv_close) (by lcv_close) hctx hleaf hq ha_c hb_c)
  case shrBorrow =>
      pn_pol_intros; rename_i he₀ he₁ hle hinner ih hw hwT hlS hlT Ξ Γ' G' τ'₀ τ'₁ hctx hleaf hq h₀ h₁
      subst he₀
      subst he₁
      obtain ⟨a, hout₀, ha⟩ :=
        Value.EndLifetimes.shrBorrow_inv (out := τ'₀) h₀
      obtain ⟨b, hout₁, hb⟩ :=
        Value.EndLifetimes.shrBorrow_inv (out := τ'₁) h₁
      rw [hout₀]
      rw [hout₁]
      exact .shrBorrow rfl rfl (hctx.lftLe hle)
        (ih (Value.WellFormedL.shrBorrow_iff.mp hw) (by wfr_close) (by lcv_close) (by lcv_close) hctx hleaf hq ha hb)
  case mutLoan =>
      pn_pol_intros; rename_i he₀ he₁ hle hinner ih hw hwT hlS hlT Ξ Γ' G' τ'₀ τ'₁ hctx hleaf hq h₀ h₁
      subst he₀
      subst he₁
      obtain ⟨a, hout₀, ha⟩ :=
        Value.EndLifetimes.mutLoan_inv (out := τ'₀) h₀
      obtain ⟨b, hout₁, hb⟩ :=
        Value.EndLifetimes.mutLoan_inv (out := τ'₁) h₁
      rw [hout₀]
      rw [hout₁]
      exact .mutLoan rfl rfl (hctx.lftLe hle)
        (ih (Value.WellFormedL.mutLoan_iff.mp hw) (by wfr_close) (by lcv_close) (by lcv_close) hctx hleaf hq ha hb)
  case shrLoan =>
      pn_pol_intros; rename_i he₀ he₁ hinner ih hw hwT hlS hlT Ξ Γ' G' τ'₀ τ'₁ hctx hleaf hq h₀ h₁
      subst he₀
      subst he₁
      obtain ⟨a, hout₀, ha⟩ :=
        Value.EndLifetimes.shrLoan_inv (out := τ'₀) h₀
      obtain ⟨b, hout₁, hb⟩ :=
        Value.EndLifetimes.shrLoan_inv (out := τ'₁) h₁
      rw [hout₀]
      rw [hout₁]
      exact .shrLoan rfl rfl (ih (Value.WellFormedL.shrLoan_iff.mp hw) (by wfr_close)
        (by lcv_close) (by lcv_close) hctx hleaf hq ha hb)
  case box =>
      pn_pol_intros; rename_i he₀ he₁ hinner ih hw hwT hlS hlT Ξ Γ' G' τ'₀ τ'₁ hctx hleaf hq h₀ h₁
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
            (by lcv_close) hctx hleaf hq ha hb)
        | _ => simp only [reduceCtorEq] at *
      | _ => simp only [reduceCtorEq] at *
  case tuple =>
      pn_pol_intros; rename_i τs τs' he₀ he₁ hlen hsubs ih hw hwT hlS hlT Ξ Γ' G' τ'₀ τ'₁ hctx hleaf hq h₀ h₁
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
              ih i (by grind) hpε (Value.WellFormedL.tuple_iff.mp hw _ (List.getElem_mem (by grind)))
                (by wfr_close) (by lcv_close) (by lcv_close) hctx hleaf hq
                (ha i (by grind))
                (hb i (by grind)))
        | _ => simp only [reduceCtorEq] at *
      | _ => simp only [reduceCtorEq] at *
  case bot =>
      pn_pol_intros; rename_i he₀ he₁ hc hw hwT hlS hlT Ξ Γ' G' τ'₀ τ'₁ hctx hleaf hq h₀ h₁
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
      pn_pol_intros; rename_i he₀ he₁ hdead hinner ih hw hwT hlS hlT Ξ Γ' G' τ'₀ τ'₁ hctx hleaf hq h₀ h₁
      subst he₀
      subst he₁
      obtain ⟨a, hout₀, ha⟩ :=
        Value.EndLifetimes.mutLoan_inv (out := τ'₀) h₀
      rw [hout₀]
      exact .mutLoanDeadLeft rfl rfl
        (hctx.lftDead hdead) (ih (Value.WellFormedL.mutLoan_iff.mp hw) (by wfr_close)
          (by lcv_close) (by lcv_close) hctx hleaf hq ha h₁)
  case shrLoanLeft =>
      pn_pol_intros; rename_i he₀ he₁ hinner ih hw hwT hlS hlT Ξ Γ' G' τ'₀ τ'₁ hctx hleaf hq h₀ h₁
      subst he₀
      subst he₁
      obtain ⟨a, hout₀, ha⟩ :=
        Value.EndLifetimes.shrLoan_inv (out := τ'₀) h₀
      rw [hout₀]
      apply LLBCA.SharedSubtypeMixed.shrLoanLeft
      · rfl
      · rfl
      · exact ih (Value.WellFormedL.shrLoan_iff.mp hw) (by wfr_close) (by lcv_close) (by lcv_close) hctx hleaf hq ha h₁
  case mutLoanRight =>
      pn_pol_intros; rename_i v₀ v₁ α τ τ' he₀ he₁ hinner ih hw hwT hlS hlT Ξ Γ' G' τ'₀ τ'₁ hctx hleaf hq h₀ h₁
      subst he₀
      subst he₁
      obtain ⟨b, hout₁, hb⟩ :=
        Value.EndLifetimes.mutLoan_inv (out := τ'₁) h₁
      rw [hout₁]
      apply LLBCA.SharedSubtypeMixed.mutLoanRight
      · rfl
      · rfl
      · exact ih (Γ' := Γ'.kill (LftCtx.endLft Ξ α)) hw (by wfr_close) (by lcv_close)
          (by lcv_close) (hctx.kill α) (hleaf.kill α) hq h₀ hb
  case shrLoanRight =>
      pn_pol_intros; rename_i he₀ he₁ hinner ih hw hwT hlS hlT Ξ Γ' G' τ'₀ τ'₁ hctx hleaf hq h₀ h₁
      subst he₀
      subst he₁
      obtain ⟨b, hout₁, hb⟩ :=
        Value.EndLifetimes.shrLoan_inv (out := τ'₁) h₁
      rw [hout₁]
      exact .shrLoanRight rfl rfl (ih hw (by wfr_close) (by lcv_close) (by lcv_close) hctx hleaf hq h₀ hb)
  case adt =>
      pn_pol_intros
      rename_i he₀ he₁ hd hlenα hlenτ hlfts hargs hbc ih hw hwT hlS hlT Ξ Γ' G' τ'₀ τ'₁ hctx hleaf hq h₀ h₁
      subst he₀
      subst he₁
      obtain ⟨τe₀, hout₀, hlen₀, hend₀⟩ :=
        Value.EndLifetimes.adt_inv (out := τ'₀) h₀
      obtain ⟨τe₁, hout₁, hlen₁, hend₁⟩ :=
        Value.EndLifetimes.adt_inv (out := τ'₁) h₁
      subst hout₀
      subst hout₁
      refine .adt rfl rfl hd (by simpa [endLftArgs] using hlenα)
        (by omega) (fun i hi => ?_) (fun j hj => ?_) (fun j hj hne hg => ?_)
      rotate_left 2
      · exact SharedSubtypeV.endLifetimesCtxRecV hD hctx
          (hbc j (by omega) (fun h => hne (by subst h; exact LLBCA.Polarity.EndRel.circ_left hpε)) hg)
          ((Value.WellFormedL.adt_iff.mp hw).2 _ (List.getElem_mem (by omega)))
          ((Value.WellFormedL.adt_iff.mp hwT).2 _ (List.getElem_mem (by omega)))
          (hend₀ j (by omega)) (hend₁ j (by omega)) (by lcv_close) (by lcv_close)
      · have hlft := hlfts i (by simpa [endLftArgs] using hi)
        simpa only [endLftArgs_eq_map, List.getElem_map] using
          hctx.lftComp hlft
      · exact ih j (by omega) hpε ((Value.WellFormedL.adt_iff.mp hw).2 _ (List.getElem_mem (by omega)))
          ((Value.WellFormedL.adt_iff.mp hwT).2 _ (List.getElem_mem (by omega)))
          (by lcv_close) (by lcv_close) hctx hleaf hq
          (hend₀ j (by omega)) (hend₁ j (by omega))
  case cons =>
      pn_pol_intros; rename_i he₀ he₁ hlenτ hcompat hlenυ hfields ihυ hw hwT hlS hlT Ξ Γ' G' τ'₀ τ'₁ hctx hleaf hq h₀ h₁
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
      · exact ihυ k (by omega) hpε (hwc.2.2 _ (List.getElem_mem (by omega)))
          ((Value.WellFormedL.cons_iff.mp hwT).2.2 _ (List.getElem_mem (by omega)))
          (by lcv_close) (by lcv_close) hctx hleaf hq
          (hendυ₀ k (by omega)) (hendυ₁ k (by omega))
  case consAdt =>
      pn_pol_intros; rename_i he₀ he₁ hd hlenα hlenτ hcompat hn hf hlenυ hfields ihυ hw hwT hlS
        hlT Ξ Γ' G' τ'₀ τ'₁ hctx hleaf hq h₀ h₁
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
          hfields).wellFormedL_iff_pol hD |>.mp hw)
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
      · exact ihυ k (by omega) hpε (hwc.2.2 _ (List.getElem_mem (by omega)))
          ((hf ▸ TypeDecl.fieldTypes_wellFormedL hD hd hwT) k (by omega))
          (by lcv_close) (fieldTypes_LC_of hD hd hlT hwT hf k (by omega)) hctx hleaf hq
          (hendυ₀ k (by omega)) (hendf k (by omega))
  case adtStruct =>
      pn_pol_intros; rename_i he₀ he₁ hd hlenα hone hlenτ hcompat hf hlenυ hfields ihυ hw hwT hlS
        hlT Ξ Γ' G' τ'₀ τ'₁ hctx hleaf hq h₀ h₁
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
      · exact ihυ k (by omega) hpε (hτfwf k (by omega))
          ((Value.WellFormedL.cons_iff.mp hwT).2.2 _ (List.getElem_mem (by omega)))
          (fieldTypes_LC_of hD hd hlS hw hf k (by omega)) (by lcv_close) hctx hleaf hq
          (hendf k (by omega)) (hendυ₁ k (by omega))
  case covariant =>
      pn_pol_intros; rename_i _ ih hwv hwT hlS hlT Ξ Γ' G' σ₀ σ₁ hctx' hleaf hq hs₀ hs₁
      exact .covariant (ih hwv (by wfr_close) (by lcv_close) (by lcv_close) hctx' hleaf hq hs₀ hs₁)
  case contravariant =>
      pn_pol_intros; rename_i hs ih hwv hwT hlS hlT Ξ Γ' G' σ₀ σ₁ hctx' hleaf hq hs₀ hs₁
      exact .contravariant (ih ((hs.wellFormedL_iff_pol hD).mpr hwv) (by wfr_close) (by lcv_close)
        (by lcv_close) hctx' hleaf hq hs₁ hs₀)
  case invariant =>
      pn_pol_intros; rename_i hs _ ih ih' hwv hwT hlS hlT Ξ Γ' G' σ₀ σ₁ hctx' hleaf hq hs₀ hs₁
      exact .invariant (ih hwv (by wfr_close) (by lcv_close) (by lcv_close) hctx' hleaf hq hs₀ hs₁)
        (ih' ((hs.wellFormedL_iff_pol hD).mp hwv) (by wfr_close) (by lcv_close) (by lcv_close) hctx' hleaf hq hs₁ hs₀)
/-- BC's variance-indexed subtyping under lifetime ending (the guarded type arguments of
    `SubtypeMixed-Adt`, RC-15). -/
private theorem SubtypeV.endLifetimesCtxRecV {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ Γ' Ξ : LftCtx} (hctx : EndCtx Γ Γ' Ξ) {p : Variance} {τ₀ τ₁ τ'₀ τ'₁ : Value}
    (h : SubtypeV D Δ Γ p τ₀ τ₁) (hw₀ : τ₀.WellFormedL D Δ) (hw₁ : τ₁.WellFormedL D Δ)
    (h₀ : τ₀.EndLifetimes D Ξ τ'₀) (h₁ : τ₁.EndLifetimes D Ξ τ'₁) (hl₀ : τ₀.ClosedIn [])
    (hl₁ : τ₁.ClosedIn []) : SubtypeV D Δ Γ' p τ'₀ τ'₁ := by
  cases h with
  | covariant h => exact .covariant (h.endLifetimesCtxRec hD hctx hw₀ h₀ h₁ hl₀ hl₁)
  | contravariant h => exact .contravariant (h.endLifetimesCtxRec hD hctx hw₁ h₁ h₀ hl₁ hl₀)
  | invariant h h' =>
      exact .invariant (h.endLifetimesCtxRec hD hctx hw₀ h₀ h₁ hl₀ hl₁)
        (h'.endLifetimesCtxRec hD hctx hw₁ h₁ h₀ hl₁ hl₀)

set_option maxHeartbeats 1000000 in
/-- **`⊢_G ≤` and `⊢_G^inside ≤ ⊥` under lifetime ending** (proven together). -/
private theorem endBlockPol {D : DeclCtx} (hD : D.WellFormed) {Δ : LLBCA.TyVarCtx}
    {R : LLBCA.LftCtx → LLBCA.LftCtx → Prop} (hRlft : LLBCA.Polarity.EndLft R)
    {Q : LftCtx → Finset Lifetime → Finset Lifetime → Prop}
    (hRq : LLBCA.Polarity.EndQ R Q) (hRprot : LLBCA.Polarity.EndProt D Δ.toBC R Q) :
    (∀ {Γ : LLBCA.LftCtx} {G : Finset Lifetime} {ε : LLBCA.Polarity} {Α : LftSet} {v w : Value},
      LLBCA.SubtypeMixed D Δ Γ G ε Α v w → ∀ {ε' : LLBCA.Polarity}, LLBCA.Polarity.EndRel R ε ε' → v.WellFormedL D Δ.toBC → w.WellFormedL D Δ.toBC →
      v.ClosedIn [] → w.ClosedIn [] →
      ∀ {Ξ : LftCtx} {Γ' : LLBCA.LftCtx} {G' : Finset Lifetime} {σ₀ σ₁ : Value},
        EndCtx Γ.toLftCtx Γ'.toLftCtx Ξ →
        EndLeaf Γ.toLftCtx Γ'.toLftCtx Ξ G G' →
        Q Ξ G G' →
        v.EndLifetimes D Ξ σ₀ → w.EndLifetimes D Ξ σ₁ →
        LLBCA.SubtypeMixed D Δ Γ' G' ε' (Α.image (LftCtx.endLft Ξ)) σ₀ σ₁) ∧
    (∀ {Γ : LLBCA.LftCtx} {G : Finset Lifetime} {ε : LLBCA.Polarity} {Α : LftSet} {inside : Bool} {v : Value},
      LLBCA.ForgettableMixed D Δ Γ G ε Α inside v → ∀ {ε' : LLBCA.Polarity}, LLBCA.Polarity.EndRel R ε ε' → v.WellFormedL D Δ.toBC → v.ClosedIn [] →
      ∀ {Ξ : LftCtx} {Γ' : LLBCA.LftCtx} {G' : Finset Lifetime} {σ : Value},
        EndCtx Γ.toLftCtx Γ'.toLftCtx Ξ →
        EndLeaf Γ.toLftCtx Γ'.toLftCtx Ξ G G' →
        Q Ξ G G' →
        v.EndLifetimes D Ξ σ →
        LLBCA.ForgettableMixed D Δ Γ' G' ε' (Α.image (LftCtx.endLft Ξ)) inside σ) := by
  refine ⟨@LLBCA.SubtypeMixed.rec D Δ
    (motive_1 := fun Γ G ε Α v w _ => ∀ {ε' : LLBCA.Polarity}, LLBCA.Polarity.EndRel R ε ε' → v.WellFormedL D Δ.toBC → w.WellFormedL D Δ.toBC →
      v.ClosedIn [] → w.ClosedIn [] →
      ∀ {Ξ : LftCtx} {Γ' : LLBCA.LftCtx} {G' : Finset Lifetime} {σ₀ σ₁ : Value},
        EndCtx Γ.toLftCtx Γ'.toLftCtx Ξ →
        EndLeaf Γ.toLftCtx Γ'.toLftCtx Ξ G G' →
        Q Ξ G G' →
        v.EndLifetimes D Ξ σ₀ → w.EndLifetimes D Ξ σ₁ →
        LLBCA.SubtypeMixed D Δ Γ' G' ε' (Α.image (LftCtx.endLft Ξ)) σ₀ σ₁)
    (motive_2 := fun Γ G ε p v w _ => ∀ {ε' : LLBCA.Polarity}, LLBCA.Polarity.EndRel R ε ε' → v.WellFormedL D Δ.toBC → w.WellFormedL D Δ.toBC →
      v.ClosedIn [] → w.ClosedIn [] →
      ∀ {Ξ : LftCtx} {Γ' : LLBCA.LftCtx} {G' : Finset Lifetime} {σ₀ σ₁ : Value},
        EndCtx Γ.toLftCtx Γ'.toLftCtx Ξ →
        EndLeaf Γ.toLftCtx Γ'.toLftCtx Ξ G G' →
        Q Ξ G G' →
        v.EndLifetimes D Ξ σ₀ → w.EndLifetimes D Ξ σ₁ →
        LLBCA.SubtypeMixedV D Δ Γ' G' ε' p σ₀ σ₁)
    (motive_3 := fun Γ G ε Α inside v _ => ∀ {ε' : LLBCA.Polarity}, LLBCA.Polarity.EndRel R ε ε' → v.WellFormedL D Δ.toBC → v.ClosedIn [] →
      ∀ {Ξ : LftCtx} {Γ' : LLBCA.LftCtx} {G' : Finset Lifetime} {σ : Value},
        EndCtx Γ.toLftCtx Γ'.toLftCtx Ξ →
        EndLeaf Γ.toLftCtx Γ'.toLftCtx Ξ G G' →
        Q Ξ G G' →
        v.EndLifetimes D Ξ σ →
        LLBCA.ForgettableMixed D Δ Γ' G' ε' (Α.image (LftCtx.endLft Ξ)) inside σ)
    ?refl ?transRule ?literalValue ?mutBorrow ?shrBorrow ?mutLoan ?resBorrow ?resBorrowActivate
    ?resBorrowRight ?resLoan ?resLoanActivate ?resLoanDeadRight ?shrLoan ?shrLoanSubsumed ?box
    ?bot ?mutLoanDeadLeft ?shrLoanDeadLeft ?mutLoanRight ?mutLoanSame ?shrLoanRight ?tuple ?adt
    ?cons ?consAdt ?adtStruct ?fnPtr ?fnPtrPos ?fnPtrLink ?fnPtrNegKill ?fnPtrNegLocal ?symbolicElim ?symbolicSubtype ?ifThenElse ?covariant
    ?contravariant ?invariant ?fVar ?fBox ?fLit ?fShrBorrow ?fBot ?fFnPtr ?fTuple ?fMutLoan
    ?fShrLoan ?fMutBorrow ?fResBorrow ?fResLoan ?fAdt ?fCons ?fStruct ?fSymbolic ?fIfThenElse,
    @LLBCA.ForgettableMixed.rec D Δ
    (motive_1 := fun Γ G ε Α v w _ => ∀ {ε' : LLBCA.Polarity}, LLBCA.Polarity.EndRel R ε ε' → v.WellFormedL D Δ.toBC → w.WellFormedL D Δ.toBC →
      v.ClosedIn [] → w.ClosedIn [] →
      ∀ {Ξ : LftCtx} {Γ' : LLBCA.LftCtx} {G' : Finset Lifetime} {σ₀ σ₁ : Value},
        EndCtx Γ.toLftCtx Γ'.toLftCtx Ξ →
        EndLeaf Γ.toLftCtx Γ'.toLftCtx Ξ G G' →
        Q Ξ G G' →
        v.EndLifetimes D Ξ σ₀ → w.EndLifetimes D Ξ σ₁ →
        LLBCA.SubtypeMixed D Δ Γ' G' ε' (Α.image (LftCtx.endLft Ξ)) σ₀ σ₁)
    (motive_2 := fun Γ G ε p v w _ => ∀ {ε' : LLBCA.Polarity}, LLBCA.Polarity.EndRel R ε ε' → v.WellFormedL D Δ.toBC → w.WellFormedL D Δ.toBC →
      v.ClosedIn [] → w.ClosedIn [] →
      ∀ {Ξ : LftCtx} {Γ' : LLBCA.LftCtx} {G' : Finset Lifetime} {σ₀ σ₁ : Value},
        EndCtx Γ.toLftCtx Γ'.toLftCtx Ξ →
        EndLeaf Γ.toLftCtx Γ'.toLftCtx Ξ G G' →
        Q Ξ G G' →
        v.EndLifetimes D Ξ σ₀ → w.EndLifetimes D Ξ σ₁ →
        LLBCA.SubtypeMixedV D Δ Γ' G' ε' p σ₀ σ₁)
    (motive_3 := fun Γ G ε Α inside v _ => ∀ {ε' : LLBCA.Polarity}, LLBCA.Polarity.EndRel R ε ε' → v.WellFormedL D Δ.toBC → v.ClosedIn [] →
      ∀ {Ξ : LftCtx} {Γ' : LLBCA.LftCtx} {G' : Finset Lifetime} {σ : Value},
        EndCtx Γ.toLftCtx Γ'.toLftCtx Ξ →
        EndLeaf Γ.toLftCtx Γ'.toLftCtx Ξ G G' →
        Q Ξ G G' →
        v.EndLifetimes D Ξ σ →
        LLBCA.ForgettableMixed D Δ Γ' G' ε' (Α.image (LftCtx.endLft Ξ)) inside σ)
    ?refl ?transRule ?literalValue ?mutBorrow ?shrBorrow ?mutLoan ?resBorrow ?resBorrowActivate
    ?resBorrowRight ?resLoan ?resLoanActivate ?resLoanDeadRight ?shrLoan ?shrLoanSubsumed ?box
    ?bot ?mutLoanDeadLeft ?shrLoanDeadLeft ?mutLoanRight ?mutLoanSame ?shrLoanRight ?tuple ?adt
    ?cons ?consAdt ?adtStruct ?fnPtr ?fnPtrPos ?fnPtrLink ?fnPtrNegKill ?fnPtrNegLocal ?symbolicElim ?symbolicSubtype ?ifThenElse ?covariant
    ?contravariant ?invariant ?fVar ?fBox ?fLit ?fShrBorrow ?fBot ?fFnPtr ?fTuple ?fMutLoan
    ?fShrLoan ?fMutBorrow ?fResBorrow ?fResLoan ?fAdt ?fCons ?fStruct ?fSymbolic ?fIfThenElse⟩
  case transRule =>
    pn_pol_intros; rename_i Γ G Α v₀ v₁ v₂ h₀₁ _ ih₀ ih₁ hw₀ hw₂ hc₀ hc₂ Ξ Γ' G' σ₀ σ₂ hctx hleaf hq e₀ e₂
    have hc₁ : v₁.ClosedIn [] := (h₀₁.closed_iff_pol hD).mp hc₀
    have hw₁ := (h₀₁.wellFormedL_iff_pol hD hc₀).mp hw₀
    obtain ⟨m, hm⟩ := Value.exists_endLifetimes (D := D) Ξ _ (Value.ClosedIn.toLCv hc₁)
    exact .transRule (ih₀ hw₀ hw₁ hc₀ hc₁ hctx hleaf hq e₀ hm) (ih₁ hw₁ hw₂ hc₁ hc₂ hctx hleaf hq hm e₂)
  case shrBorrow =>
    pn_pol_intros; rename_i Γ G Α v₀ v₁ α β τ τ' he₀ he₁ hle hs hw hwT hlS hlT Ξ Γ' G' σ₀ σ₁ hctx hleaf hq h₀ h₁
    subst he₀ he₁
    obtain ⟨a, hout₀, ha⟩ := Value.EndLifetimes.shrBorrow_inv h₀
    obtain ⟨b, hout₁, hb⟩ := Value.EndLifetimes.shrBorrow_inv h₁
    rw [hout₀, hout₁]
    exact .shrBorrow rfl rfl (hctx.lftLe hle)
      (sharedMixed_endTransportPol hD hRlft hRq hRprot hpε hs (Value.WellFormedL.shrBorrow_iff.mp hw) (by wfr_close)
        (by lcv_close) (by lcv_close) hctx hleaf hq ha hb)
  case fnPtr =>
    pn_pol_intros; rename_i Γ G Α τ_fn τ'_fn n C C' τs τs' τ τ' hεc he₀ he₁ hfn hw₀ hw₁ hc₀ hc₁ Ξ Γ' G' σ₀ σ₁ hctx
      hleaf hq e₀ e₁
    subst he₀ he₁ hεc
    obtain rfl := LLBCA.Polarity.EndRel.circ_left hpε
    obtain ⟨C₀, τe₀, τ₀, rfl, -⟩ := e₀.fnPtr_inv
    obtain ⟨C₁, τe₁, τ₁, rfl, -⟩ := e₁.fnPtr_inv
    exact .fnPtr rfl rfl rfl (hfn.endLifetimesCtx_imageRec hD hleaf.full hw₀ e₀ e₁ hc₀ hc₁)
  case literalValue =>
      pn_pol_intros; rename_i he₀ he₁ hw hwT hlS hlT Ξ Γ' G' σ₀ σ₁ hctx hleaf hq h₀ h₁
      subst he₀; subst he₁
      rw [h₀.lit_inv, h₁.lit_inv]
      exact .literalValue rfl rfl
  case fnPtrPos =>
    pn_pol_intros; rename_i Γ Γe Γ_b G Α τ_fn τ'_fn n C C' τs τs' τ τ' βs hεmem hv₀ hv₁ hlen hfr
      hC'cl hΓe hCcl hsat _ _ ihargs ihret hw₀ hw₁ hc₀ hc₁ Ξ Γt Gt σ₀ σ₁ hctx hleaf hq hend₀ hend₁
    subst hv₀ hv₁ hΓe
    -- the ended protection context
    obtain ⟨Γ_b', hRb, hεmem'⟩ : ∃ Γ_b', R Γ_b Γ_b' ∧
        pε' ∈ ({.pos Γ_b', .pm Γ_b'} : Set LLBCA.Polarity) := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hεmem
      rcases hεmem with rfl | rfl
      · cases pε' with
        | circ => exact hpε.elim
        | pos b => exact ⟨b, hpε, by simp⟩
        | pm _ => exact hpε.elim
        | neg _ => exact hpε.elim
      · cases pε' with
        | circ => exact hpε.elim
        | pos _ => exact hpε.elim
        | pm b => exact ⟨b, hpε, by simp⟩
        | neg _ => exact hpε.elim
    obtain ⟨hCv₁, hτsv₁, hτv₁⟩ := Value.allLifetimes_fnPtr_components (n := n) (C := C')
      (τs := τs') (τ := τ')
    obtain ⟨hCv₀, hτsv₀, hτv₀⟩ := Value.allLifetimes_fnPtr_components (n := n) (C := C)
      (τs := τs) (τ := τ)
    obtain ⟨ηs, hη⟩ := Fresh.exists (Ξ.lifetimes ∪ Γ.lifetimes ∪ Γt.lifetimes ∪
      (Value.fnPtr n C τs τ).allLifetimes ∪ (Value.fnPtr n C' τs' τ').allLifetimes ∪
      σ₀.allLifetimes ∪ σ₁.allLifetimes ∪ βs.toFinset ∪ G ∪ Gt ∪ Γ_b'.lifetimes) n
    have hηX : ∀ η ∈ ηs, η ∉ Ξ.lifetimes ∧ η ∉ Γ.lifetimes ∧ η ∉ Γt.lifetimes ∧
        η ∉ (Value.fnPtr n C τs τ).allLifetimes ∧ η ∉ (Value.fnPtr n C' τs' τ').allLifetimes ∧
        η ∉ σ₀.allLifetimes ∧ η ∉ σ₁.allLifetimes ∧ η ∉ βs ∧ η ∉ G ∧ η ∉ Gt ∧
        η ∉ Γ_b'.lifetimes := by
      intro η hη'
      have h := hη.not_mem hη'
      simp only [Finset.mem_union, List.mem_toFinset, not_or] at h
      exact ⟨h.1.1.1.1.1.1.1.1.1.1, h.1.1.1.1.1.1.1.1.1.2, h.1.1.1.1.1.1.1.1.2,
        h.1.1.1.1.1.1.1.2, h.1.1.1.1.1.1.2, h.1.1.1.1.1.2, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2,
        h.1.2, h.2⟩
    have hβX : ∀ β ∈ βs, β ∉ Γ.lifetimes ∧ β ∉ Γ_b.lifetimes ∧ β ∉ G ∧
        β ∉ (Value.fnPtr n C τs τ).allLifetimes ∧
        β ∉ (Value.fnPtr n C' τs' τ').allLifetimes := by
      intro β hβ
      have h := hfr.not_mem hβ
      simp only [Finset.mem_union, not_or] at h
      exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩
    obtain ⟨es₀, e₀, hl₀, hes₀, he₀, -, rfl⟩ := hend₀.fnPtr_at (βs := ηs) (hη.mono (by
      intro x hx
      simp only [Finset.mem_union, List.mem_toFinset] at hx ⊢
      tauto))
    obtain ⟨es₁, e₁, hl₁, hes₁, he₁, -, rfl⟩ := hend₁.fnPtr_at (βs := ηs) (hη.mono (by
      intro x hx
      simp only [Finset.mem_union, List.mem_toFinset] at hx ⊢
      tauto))
    -- the permutation exchanging the opening lifetimes of the rule with `η⃗`
    set ρ := Lifetime.swapList βs ηs with hρ
    have hβη : βs.map ρ = ηs := Lifetime.swapList_map hfr.2.1 hη.2.1
      (fun β hβ hη' => (hηX β hη').2.2.2.2.2.2.2.1 hβ) (hfr.1.trans hη.1.symm)
    have hηβ : ηs.map ρ.symm = βs := by
      rw [← hβη, List.map_map]
      conv_rhs => rw [← List.map_id βs]
      exact List.map_congr_left (fun x _ => by simp)
    have hfixρ : ∀ x, x ∉ βs → x ∉ ηs → ρ.symm x = x := by
      intro x hxβ hxη
      have h : ρ x = x := Lifetime.swapList_fix hxβ hxη
      conv_lhs => rw [← h]
      simp
    have hfixρ' : ∀ x, x ∉ βs → x ∉ ηs → ρ x = x := fun x hxβ hxη =>
      Lifetime.swapList_fix hxβ hxη
    have hfix : ∀ (X : Finset Lifetime), (∀ β ∈ βs, β ∉ X) → (∀ η ∈ ηs, η ∉ X) →
        ∀ x ∈ X, ρ.symm x = x := fun X hβ hη' x hx =>
      hfixρ x (fun h => hβ x h hx) (fun h => hη' x h hx)
    have hclosed₀ := hc₀
    have hclosed₁ := hc₁
    simp only [Value.ClosedIn, Values.LC_iff] at hclosed₀ hclosed₁
    have hnβ : (βs.map some).length = n := by simp [hfr.1]
    have hnη : (ηs.map some).length = n := by simp [hη.1]
    -- the target opened context
    set Cη := endConstraints (Ξ.addLives ηs) (LftVarConstraint.openFree (ηs.map some) C')
      with hCη
    set Γte := Γt.liftExtend ηs Cη with hΓte
    have hηΞ : ∀ η ∈ ηs, η ∉ Ξ.live := fun η hη' hl =>
      (hηX η hη').1 (by simp [LftCtx.lifetimes, hl])
    have hηΓ : ∀ η ∈ ηs, η ∉ Γ.toLftCtx.live := fun η hη' hl =>
      (hηX η hη').2.1 (by simp [LftCtx.lifetimes, hl])
    -- the ending contexts, opened at `η⃗` and renamed back to `β⃗`
    have hctxη := endCtx_extend hctx hηΞ hηΓ (LftVarConstraint.openFree (ηs.map some) C')
    have hleafη : EndLeaf (Γ.toLftCtx.extend ηs (LftVarConstraint.openFree (ηs.map some) C'))
        (Γt.toLftCtx.extend ηs (endConstraints (Ξ.addLives ηs)
          (LftVarConstraint.openFree (ηs.map some) C'))) (Ξ.addLives ηs) G Gt :=
      fun G₀ h₀ => leafExtend (hleaf G₀ h₀) hηΞ hηΓ
        (fun η hη' hm => (hηX η hη').2.2.2.2.2.2.2.2.1 (h₀ hm))
        (LftVarConstraint.openFree (ηs.map some) C')
    have hsrc : (Γ.toLftCtx.extend ηs (LftVarConstraint.openFree (ηs.map some) C')).substLifetimes
        ρ.symm = Γ.toLftCtx.extend βs (LftVarConstraint.openFree (βs.map some) C') := by
      rw [LftCtx.extend_substLifetimes, LftVarConstraint.substLifetimes_openFree, hηβ,
        LftCtx.substLifetimes_eq_self ρ.symm (hfix _ (fun β hβ => (hβX β hβ).1)
          (fun η hη' => (hηX η hη').2.1)),
        LftVarConstraint.substLifetimes_eq_self (fun x hx => hfix _
          (fun β hβ => (hβX β hβ).2.2.2.2) (fun η hη' => (hηX η hη').2.2.2.2.1) x (hCv₁ x hx))]
    have hGfix : G.image ρ.symm = G := by
      conv_rhs => rw [← Finset.image_id (s := G)]
      exact Finset.image_congr (fun x hx => hfixρ x (fun h => (hβX x h).2.2.1 hx)
        (fun h => (hηX x h).2.2.2.2.2.2.2.2.1 hx))
    have hctxβ := endCtx_rename ρ.symm hctxη
    rw [hsrc] at hctxβ
    have hleafβ : EndLeaf (Γ.liftExtend βs (LftVarConstraint.openFree (βs.map some) C')).toLftCtx
        (LLBCA.LftCtx.substLifetimes ρ.symm Γte).toLftCtx
        (BC.LftCtx.substLifetimes ρ.symm (Ξ.addLives ηs)) G (Gt.image ρ.symm) := by
      intro G₀ h₀
      have h := endCtx_rename ρ.symm (hleafη G₀ h₀)
      have hG₀fix : G₀.image ρ.symm = G₀ := by
        conv_rhs => rw [← Finset.image_id (s := G₀)]
        exact Finset.image_congr (fun x hx => hfixρ x (fun h => (hβX x h).2.2.1 (h₀ hx))
          (fun h => (hηX x h).2.2.2.2.2.2.2.2.1 (h₀ hx)))
      rw [LftCtx.killSet_substLifetimes, LftCtx.killSet_substLifetimes, hsrc,
        Finset.image_inter _ _ ρ.symm.injective, hG₀fix] at h
      exact h
    -- renaming an opened component from `η⃗` to `β⃗`
    have hopen : ∀ x : Value, (∀ y ∈ x.allLifetimes, ρ.symm y = y) →
        (x.openBody (ηs.map some)).substLifetimes ρ.symm = x.openBody (βs.map some) := by
      intro x hx
      rw [Value.substLifetimes_openBody, hηβ, Value.substLifetimes_eq_self hx]
    have hback : ∀ x : Value, (x.substLifetimes ρ.symm).substLifetimes ρ = x := by
      intro x
      rw [Value.substLifetimes_comp, show (⇑ρ ∘ ⇑ρ.symm) = id from funext (fun y => by simp),
        Value.substLifetimes_id]
    have hGtback : (Gt.image ρ.symm).image ρ = Gt := by
      rw [Finset.image_image, show (⇑ρ ∘ ⇑ρ.symm) = id from funext (fun y => by simp),
        Finset.image_id]
    have hΓteback : Γte.toLftCtx =
        BC.LftCtx.substLifetimes ρ (LLBCA.LftCtx.substLifetimes ρ.symm Γte).toLftCtx := by
      show _ = BC.LftCtx.substLifetimes ρ (BC.LftCtx.substLifetimes ρ.symm Γte.toLftCtx)
      rw [LftCtx.substLifetimes_symm']
    have hρb : ∀ x ∈ Γ_b'.toLftCtx.lifetimes, ρ x = x := fun x hx => hfixρ' x
        (fun h => (hβX x h).2.1 (hRlft hRb x hx))
        (fun h => (hηX x h).2.2.2.2.2.2.2.2.2.2 hx)
    have hbfix : Γ_b'.toLftCtx = BC.LftCtx.substLifetimes ρ Γ_b'.toLftCtx :=
      (LftCtx.substLifetimes_eq_self ρ hρb).symm
    have hbanc : ∀ g r, r ∈ Γ_b'.frozen → (g, r) ∈ Γ_b'.anchors → (ρ g, ρ r) ∈ Γ_b'.anchors :=
      fun g r hr ha => by
        have hg := Γ_b'.frozenLive (Γ_b'.anchorsFrozen _ ha).1
        rwa [hρb r (by unfold BC.LftCtx.lifetimes; simp [hr]),
          hρb g (by unfold BC.LftCtx.lifetimes; simp [hg])]
    have hqβ : Q (BC.LftCtx.substLifetimes ρ.symm (Ξ.addLives ηs)) G (Gt.image ρ.symm) :=
      hRq hRb hq hfixρ (fun x hx h => (hβX x h).2.1 hx)
        (fun x hx h => (hηX x h).2.2.2.2.2.2.2.2.2.2 hx)
        (fun x hx => ⟨fun h => (hβX x h).2.2.1 hx, fun h => (hηX x h).2.2.2.2.2.2.2.2.1 hx⟩)
    have hrel : ∀ {X X' : LLBCA.Polarity} {a b ea eb : Value},
        LLBCA.Polarity.EndRel R X X' → LLBCA.Polarity.RenameRel ρ X' X' →
        (∀ y ∈ a.allLifetimes, ρ.symm y = y) → (∀ y ∈ b.allLifetimes, ρ.symm y = y) →
        (a.openBody (βs.map some)).WellFormedL D Δ.toBC →
        (b.openBody (βs.map some)).WellFormedL D Δ.toBC →
        (a.openBody (βs.map some)).ClosedIn [] → (b.openBody (βs.map some)).ClosedIn [] →
        (a.openBody (ηs.map some)).EndLifetimes D (Ξ.addLives ηs) ea →
        (b.openBody (ηs.map some)).EndLifetimes D (Ξ.addLives ηs) eb →
        (∀ {ε' : LLBCA.Polarity}, LLBCA.Polarity.EndRel R X ε' →
          (a.openBody (βs.map some)).WellFormedL D Δ.toBC →
          (b.openBody (βs.map some)).WellFormedL D Δ.toBC →
          (a.openBody (βs.map some)).ClosedIn [] → (b.openBody (βs.map some)).ClosedIn [] →
          ∀ {Ξ' : LftCtx} {Γ'' : LLBCA.LftCtx} {G'' : Finset Lifetime} {x₀ x₁ : Value},
          EndCtx (Γ.liftExtend βs (LftVarConstraint.openFree (βs.map some) C')).toLftCtx
            Γ''.toLftCtx Ξ' →
          EndLeaf (Γ.liftExtend βs (LftVarConstraint.openFree (βs.map some) C')).toLftCtx
            Γ''.toLftCtx Ξ' G G'' →
          Q Ξ' G G'' →
          (a.openBody (βs.map some)).EndLifetimes D Ξ' x₀ →
          (b.openBody (βs.map some)).EndLifetimes D Ξ' x₁ →
          LLBCA.SubtypeMixed D Δ Γ'' G'' ε' ((∅ : LftSet).image (LftCtx.endLft Ξ')) x₀ x₁) →
        LLBCA.SubtypeMixed D Δ Γte Gt X' ∅ ea eb := by
      intro X X' a b ea eb hX hXρ hfa hfb hwa hwb hca hcb hea heb ih
      have hea' := hea.substLifetimes (ρ := ρ.symm)
      have heb' := heb.substLifetimes (ρ := ρ.symm)
      rw [hopen a hfa] at hea'
      rw [hopen b hfb] at heb'
      have h := ih hX hwa hwb hca hcb (Γ'' := LLBCA.LftCtx.substLifetimes ρ.symm Γte)
        (G'' := Gt.image ρ.symm) hctxβ hleafβ hqβ hea' heb'
      rw [Finset.image_empty] at h
      have h' := h.substLifetimes_pol ρ hΓteback hXρ
      rwa [hback, hback, hGtback, Finset.image_empty] at h'
    have hsat' : (Γ.toLftCtx.extend βs (LftVarConstraint.openFree (βs.map some) C')).SatisfiesList
        (LftVarConstraint.openFree (βs.map some) C) := hsat
    have hwβ₀ := (Value.WellFormedL.fnPtr_iff_at hD βs hfr.1 hc₀).mp hw₀
    have hwβ₁ := (Value.WellFormedL.fnPtr_iff_at hD βs hfr.1 hc₁).mp hw₁
    refine .fnPtrPos (βs := ηs) (Γ' := Γte) hεmem' rfl rfl (by simp only [List.length_map]; omega)
      (hη.mono (by
        intro x hx
        simp only [Finset.mem_union, List.mem_toFinset] at hx ⊢
        tauto)) ?_ ?_ ?_ ?_ ?_ ?_
    · rw [LftOptConstraint.openBody_closeBody]
      exact LftVarConstraint.closed_map_toVar _
    · rw [LftOptConstraint.openFree_closeBody]
    · rw [LftOptConstraint.openBody_closeBody]
      exact LftVarConstraint.closed_map_toVar _
    · simp only [LftOptConstraint.openFree_closeBody]
      intro c hc
      simp only [endConstraints, List.mem_map] at hc
      obtain ⟨a, ha, rfl⟩ := hc
      apply hctxη.lftLe
      have ha' : a ∈ LftOptConstraint.substLifetimes ρ
          (LftVarConstraint.openFree (βs.map some) C) := by
        rw [LftVarConstraint.substLifetimes_openFree, hβη,
          LftVarConstraint.substLifetimes_eq_self (fun x hx => by
            have h := hfix _ (fun β hβ => (hβX β hβ).2.2.2.1) (fun η hη' => (hηX η hη').2.2.2.1)
              x (hCv₀ x hx)
            conv_lhs => rw [← h]
            simp)]
        exact ha
      obtain ⟨a₀, ha₀, rfl⟩ := LftOptConstraint.mem_substLifetimes.mp ha'
      have h := LftLe.substLifetimes ρ (hsat' a₀ ha₀)
      rwa [LftCtx.extend_substLifetimes, LftVarConstraint.substLifetimes_openFree, hβη,
        LftCtx.substLifetimes_eq_self ρ (fun x hx => by
          have h := hfix _ (fun β hβ => (hβX β hβ).1) (fun η hη' => (hηX η hη').2.1) x hx
          conv_lhs => rw [← h]
          simp),
        LftVarConstraint.substLifetimes_eq_self (fun x hx => by
          have h := hfix _ (fun β hβ => (hβX β hβ).2.2.2.2) (fun η hη' => (hηX η hη').2.2.2.2.1)
            x (hCv₁ x hx)
          conv_lhs => rw [← h]
          simp)] at h
    · intro k hk
      have hk₀ : k < τs.length := by simp only [List.length_map] at hk; omega
      have hk₁ : k < τs'.length := by omega
      simp only [List.getElem_map]
      have hcl₀ : (τs[k].openBody (ηs.map some)).Closed :=
        Value.LC_openBody hnη (hclosed₀.2.1 _ (List.getElem_mem hk₀))
      have hcl₁ : (τs'[k].openBody (ηs.map some)).Closed :=
        Value.LC_openBody hnη (hclosed₁.2.1 _ (List.getElem_mem hk₁))
      rw [Value.openBody_closeBody ηs (Value.EndLifetimes.closed hD (hes₀ k hk₀) hcl₀),
        Value.openBody_closeBody ηs (Value.EndLifetimes.closed hD (hes₁ k hk₁) hcl₁)]
      exact hrel (X := .neg Γ_b) hRb ⟨Γ_b', rfl, hbfix, hbanc⟩
        (fun y hy => hfix _ (fun β hβ => (hβX β hβ).2.2.2.2) (fun η hη' => (hηX η hη').2.2.2.2.1) y
          (hτsv₁ _ (List.getElem_mem hk₁) y hy))
        (fun y hy => hfix _ (fun β hβ => (hβX β hβ).2.2.2.1) (fun η hη' => (hηX η hη').2.2.2.1) y
          (hτsv₀ _ (List.getElem_mem hk₀) y hy))
        (hwβ₁.2.1 _ (List.getElem_mem hk₁)) (hwβ₀.2.1 _ (List.getElem_mem hk₀))
        (Value.LC_openBody hnβ (hclosed₁.2.1 _ (List.getElem_mem hk₁)))
        (Value.LC_openBody hnβ (hclosed₀.2.1 _ (List.getElem_mem hk₀)))
        (hes₁ k hk₁) (hes₀ k hk₀) (ihargs k hk₀)
    · have hcl₀ : (τ.openBody (ηs.map some)).Closed := Value.LC_openBody hnη hclosed₀.2.2
      have hcl₁ : (τ'.openBody (ηs.map some)).Closed := Value.LC_openBody hnη hclosed₁.2.2
      rw [Value.openBody_closeBody ηs (Value.EndLifetimes.closed hD he₀ hcl₀),
        Value.openBody_closeBody ηs (Value.EndLifetimes.closed hD he₁ hcl₁)]
      exact hrel (X := .pos Γ_b) hRb ⟨Γ_b', rfl, hbfix, hbanc⟩
        (fun y hy => hfix _ (fun β hβ => (hβX β hβ).2.2.2.1) (fun η hη' => (hηX η hη').2.2.2.1) y
          (hτv₀ y hy))
        (fun y hy => hfix _ (fun β hβ => (hβX β hβ).2.2.2.2) (fun η hη' => (hηX η hη').2.2.2.2.1) y
          (hτv₁ y hy))
        hwβ₀.2.2 hwβ₁.2.2 (Value.LC_openBody hnβ hclosed₀.2.2) (Value.LC_openBody hnβ hclosed₁.2.2)
        he₀ he₁ ihret
  case fnPtrLink =>
    pn_pol_intros; rename_i Γ Γ_b G Α τ_fn τ'_fn n C C' τs τs' τ τ' he₀ he₁ _ ih hw₀ hw₁ hc₀ hc₁
      Ξ Γ' G' σ₀ σ₁ hctx hleaf hq e₀ e₁
    subst he₀ he₁
    obtain ⟨C₀, τe₀, τ₀, rfl, -⟩ := e₀.fnPtr_inv
    obtain ⟨C₁, τe₁, τ₁, rfl, -⟩ := e₁.fnPtr_inv
    cases pε' with
    | circ => exact hpε.elim
    | pos _ => exact hpε.elim
    | pm Γ_b' =>
      exact .fnPtrLink rfl rfl (ih (ε' := .neg Γ_b') hpε hw₀ hw₁ hc₀ hc₁ hctx hleaf hq e₀ e₁)
    | neg _ => exact hpε.elim
  case fnPtrNegKill =>
    pn_pol_intros; rename_i Γ Γ_b G G₀ Α τ_fn τ'_fn n C C' τs τs' τ τ' he₀ he₁ hG₀ hfn hpure hprot hw₀ hw₁
      hc₀ hc₁ Ξ Γ' G' σ₀ σ₁ hctx hleaf hq e₀ e₁
    subst he₀ he₁
    have hfn' := hfn.endLifetimesCtx_imageRec hD (hleaf G₀ hG₀) hw₀ e₀ e₁ hc₀ hc₁
    obtain ⟨C₀, τe₀, τ₀, rfl, -⟩ := e₀.fnPtr_inv
    obtain ⟨C₁, τe₁, τ₁, rfl, -⟩ := e₁.fnPtr_inv
    cases pε' with
    | circ => exact hpε.elim
    | pos _ => exact hpε.elim
    | pm _ => exact hpε.elim
    | neg Γ_b' =>
      exact .fnPtrNegKill rfl rfl Finset.inter_subset_right hfn' (hpure.endLifetimes e₁)
        (hRprot hpε hctx (hleaf G₀ hG₀) hq hG₀ hw₁ hc₁ e₁ hprot)
  case fnPtrNegLocal =>
    pn_pol_intros; rename_i Γ Γ_b G Α τ_fn τ'_fn n C C' τs τs' τ τ' he₀ he₁ hfn hw₀ hw₁ hc₀ hc₁
      Ξ Γ' G' σ₀ σ₁ hctx hleaf hq e₀ e₁
    subst he₀ he₁
    have hfn' := hfn.endLifetimesCtx_imageRec hD hctx hw₀ e₀ e₁ hc₀ hc₁
    obtain ⟨C₀, τe₀, τ₀, rfl, -⟩ := e₀.fnPtr_inv
    obtain ⟨C₁, τe₁, τ₁, rfl, -⟩ := e₁.fnPtr_inv
    cases pε' with
    | circ => exact hpε.elim
    | pos _ => exact hpε.elim
    | pm _ => exact hpε.elim
    | neg _ => exact .fnPtrNegLocal rfl rfl hfn'
  case symbolicElim =>
      pn_pol_intros; rename_i he₀ he₁ hw hwT hlS hlT Ξ Γ' G' σ₀ σ₁ hctx hleaf hq h₀ h₁
      subst he₀; subst he₁
      rw [MixedEndAux.Value.EndLifetimes.symbolic_inv h₀, h₁.lit_inv]
      exact .symbolicElim rfl rfl
  case symbolicSubtype =>
      pn_pol_intros; rename_i he₀ he₁ hs ih hw hwT hlS hlT Ξ Γ' G' σ₀ σ₁ hctx hleaf hq h₀ h₁
      subst he₀; subst he₁
      rw [MixedEndAux.Value.EndLifetimes.symbolic_inv h₀, MixedEndAux.Value.EndLifetimes.symbolic_inv h₁]
      exact .symbolicSubtype rfl rfl
        (ih (by simp) (by simp) (by simp [Value.ClosedIn]) (by simp [Value.ClosedIn]) hctx hleaf hq (.lit rfl rfl)
          (.lit rfl rfl))
  case ifThenElse =>
      pn_pol_intros; rename_i he₀ he₁ hs₀ hs₁ ih₀ ih₁ hw hwT hlS hlT Ξ Γ' G' σ₀ σ₁ hctx hleaf hq h₀ h₁
      subst he₀; subst he₁
      obtain ⟨a₀, a₁, ho₀, ha₀, ha₁⟩ := MixedEndAux.Value.EndLifetimes.ifThenElse_inv h₀
      obtain ⟨b₀, b₁, ho₁, hb₀, hb₁⟩ := MixedEndAux.Value.EndLifetimes.ifThenElse_inv h₁
      rw [ho₀, ho₁]
      have hr := Value.WellFormedL.ifThenElse_iff.mp hw
      exact .ifThenElse rfl rfl (ih₀ hr.2.1 (by wfr_close) (by lcv_close) (by lcv_close) hctx hleaf hq ha₀ hb₀)
        (ih₁ hr.2.2 (by wfr_close) (by lcv_close) (by lcv_close) hctx hleaf hq ha₁ hb₁)
  case resLoan =>
      pn_pol_intros; rename_i he₀ he₁ hα hβ hp hc hf ihp ihc ihf hw hwT hlS hlT Ξ Γ' G' _ _ hctx hleaf hq h₀ h₁
      subst he₀; subst he₁
      obtain ⟨ap, ac, af, ho₀, hep₀, hec₀, hef₀⟩ := MixedEndAux.Value.EndLifetimes.resLoan_inv h₀
      obtain ⟨bp, bc, bf, ho₁, hep₁, hec₁, hef₁⟩ := MixedEndAux.Value.EndLifetimes.resLoan_inv h₁
      rw [ho₀, ho₁]
      have hr := Value.WellFormedL.resLoan_iff.mp hw
      have hsp := ihp ((hp.wellFormedL_iff_pol hD).mpr hr.2.2.1) (by wfr_close) (by lcv_close)
        (by lcv_close) hctx hleaf hq hep₁ hep₀
      have hsc := ihc hr.2.2.2.1 (by wfr_close) (by lcv_close) (by lcv_close) hctx hleaf hq hec₀ hec₁
      rw [Finset.image_empty] at hsp
      exact .resLoan rfl rfl (hctx.lftLe hα) (hctx.lftLe hβ) hsp
        (hsc.change_alpha_pol hctx.filterLe)
        (ihf hr.2.2.2.2 (by wfr_close) (by lcv_close) (by lcv_close) hctx hleaf hq hef₀ hef₁)
  case resBorrow =>
      pn_pol_intros; rename_i he₀ he₁ hα hβ hp hf ihp ihf hw hwT hlS hlT Ξ Γ' G' _ _ hctx hleaf hq h₀ h₁
      subst he₀; subst he₁
      obtain ⟨ap, af, ho₀, hep₀, hef₀⟩ := MixedEndAux.Value.EndLifetimes.resBorrow_inv h₀
      obtain ⟨bp, bf, ho₁, hep₁, hef₁⟩ := MixedEndAux.Value.EndLifetimes.resBorrow_inv h₁
      rw [ho₀, ho₁]
      have hr := Value.WellFormedL.resBorrow_iff.mp hw
      have hsp := ihp hr.2.1 (by wfr_close) (by lcv_close) (by lcv_close) hctx hleaf hq hep₀ hep₁
      have hsf := ihf ((hf.wellFormedL_iff_pol hD).mpr hr.2.2) (by wfr_close) (by lcv_close) (by lcv_close) hctx hleaf hq hef₁ hef₀
      rw [Finset.image_empty] at hsf
      exact .resBorrow rfl rfl (hctx.lftLe hα) (hctx.lftLe hβ)
        (hsp.change_alpha_pol hctx.filterLe) hsf
  case resLoanActivate =>
      pn_pol_intros; rename_i he₀ he₁ hd hcf _ ihg hw hwT hlS hlT Ξ Γ' G' _ _ hctx hleaf hq h₀ h₁
      subst he₀; subst he₁
      obtain ⟨ap, ac, af, ho₀, hep₀, hec₀, hef₀⟩ := MixedEndAux.Value.EndLifetimes.resLoan_inv h₀
      obtain ⟨bf, ho₁, hef₁⟩ := h₁.mutLoan_inv
      rw [ho₀, ho₁]
      have hr := Value.WellFormedL.resLoan_iff.mp hw
      have hfg := ihg (Value.WellFormedL.mutBorrow_iff.mpr ⟨hr.1, hr.2.2.1, hr.2.2.2.1⟩)
        (by lcv_close) hctx hleaf hq
        (MixedEndAux.Value.EndLifetimes.mutBorrow_normalize hep₀ hec₀)
      rw [Finset.image_empty] at hfg
      exact .transRule (.resLoanActivate rfl rfl (hctx.lftDead hd)
        (hcf.endLifetimesRec hD hr.2.2.2.1 hec₀ hef₀) hfg)
        (.mutLoan rfl rfl (.refl rfl) (LLBCA.SubtypeMixed.of_bc_le_any (BC.Value.EndLifetimes.relatedRec hD hef₀ hr.2.2.2.2 (by lcv_close) hef₁).1.of_empty_alpha (BC.Ctx.Le.refl _)))
  case resBorrowActivate =>
      pn_pol_intros; rename_i he₀ he₁ hd hw hwT hlS hlT Ξ Γ' G' _ _ hctx hleaf hq h₀ h₁
      subst he₀; subst he₁
      obtain ⟨ap, af, ho₀, hep₀, hef₀⟩ := MixedEndAux.Value.EndLifetimes.resBorrow_inv h₀
      obtain ⟨bf, bp, ho₁, hef₁, hep₁⟩ := h₁.mutBorrow_inv
      rw [ho₀, ho₁]
      have hr := Value.WellFormedL.resBorrow_iff.mp hw
      exact .transRule (.resBorrowActivate rfl rfl (hctx.lftDead hd))
        (.mutBorrow rfl rfl (.refl rfl)
          (LLBCA.SubtypeMixed.of_bc_le_any (BC.Value.EndLifetimes.relatedRec hD hef₀ hr.2.2 (by lcv_close) hef₁).2.1 (BC.Ctx.Le.refl _))
          (LLBCA.SubtypeMixed.of_bc_le_any (BC.Value.EndLifetimes.relatedRec hD hep₀ hr.2.1 (by lcv_close) hep₁).1.of_empty_alpha (BC.Ctx.Le.refl _)))
  case resLoanDeadRight =>
      pn_pol_intros; rename_i he₀ he₁ hd hpc hcf hw hwT hlS hlT Ξ Γ' G' _ _ hctx hleaf hq h₀ h₁
      subst he₀; subst he₁
      obtain ⟨af, ho₀, hef₀⟩ := h₀.mutLoan_inv
      obtain ⟨bp, bc, bf, ho₁, hep₁, hec₁, hef₁⟩ := MixedEndAux.Value.EndLifetimes.resLoan_inv h₁
      rw [ho₀, ho₁]
      have hwf := Value.WellFormedL.mutLoan_iff.mp hw
      have hwc := (Compat.wellFormedL_iff hD hcf).mpr hwf
      have hwp := (Compat.wellFormedL_iff hD hpc).mpr hwc
      exact .transRule
        (.mutLoan rfl rfl (.refl rfl) (LLBCA.SubtypeMixed.of_bc_le_any (BC.Value.EndLifetimes.relatedRec hD hef₀ hwf (by lcv_close) hef₁).1.of_empty_alpha (BC.Ctx.Le.refl _)))
        (.resLoanDeadRight rfl rfl (hctx.lftDead hd)
          (hpc.endLifetimesRec hD hwp hep₁ hec₁) (hcf.endLifetimesRec hD hwc hec₁ hef₁))
  case resBorrowRight =>
      pn_pol_intros; rename_i he₀ he₁ hw hwT hlS hlT Ξ Γ' G' _ _ hctx hleaf hq h₀ h₁
      subst he₀; subst he₁
      obtain ⟨af, ap, ho₀, hef₀, hep₀⟩ := h₀.mutBorrow_inv
      obtain ⟨bp, bf, ho₁, hep₁, hef₁⟩ := MixedEndAux.Value.EndLifetimes.resBorrow_inv h₁
      rw [ho₀, ho₁]
      have hr := Value.WellFormedL.mutBorrow_iff.mp hw
      exact .transRule
        (.mutBorrow rfl rfl (.refl rfl)
          (LLBCA.SubtypeMixed.of_bc_le_any (BC.Value.EndLifetimes.relatedRec hD hef₀ hr.2.1 (by lcv_close) hef₁).2.1 (BC.Ctx.Le.refl _))
          (LLBCA.SubtypeMixed.of_bc_le_any (BC.Value.EndLifetimes.relatedRec hD hep₀ hr.2.2 (by lcv_close) hep₁).1.of_empty_alpha (BC.Ctx.Le.refl _)))
        (.resBorrowRight rfl rfl)
  case refl =>
      pn_pol_intros
      rename_i he₀ hw hwT hlS hlT Ξ _ _ _ _ _ _ _ h₀ h₁
      subst he₀
      -- `End-Bottom` is non-deterministic, so the two endings need not be
      -- equal; they are however related by subtyping
      exact (LLBCA.SubtypeMixed.of_bc_le_any (BC.Value.EndLifetimes.relatedRec hD h₀ hw (by lcv_close) h₁).1.of_empty_alpha (BC.Ctx.Le.refl _))
  case mutBorrow =>
      pn_pol_intros
      rename_i he₀ he₁ hle hp hc ihp ihc hw hwT hlS hlT Ξ Γ' G' _ _ hctx hleaf hq h₀ h₁
      subst he₀
      subst he₁
      obtain ⟨a_p, a_c, hout₀, ha_p, ha_c⟩ :=
        Value.EndLifetimes.mutBorrow_inv h₀
      obtain ⟨b_p, b_c, hout₁, hb_p, hb_c⟩ :=
        Value.EndLifetimes.mutBorrow_inv h₁
      rw [hout₀, hout₁]
      have hw' := ((LLBCA.SubtypeMixed.mutBorrow (D := D) (Δ := Δ)
        rfl rfl hle hp hc).wellFormedL_iff_pol hD).mp hw
      have hsp : _ := ihp (Value.WellFormedL.mutBorrow_iff.mp hw').2.1 (by wfr_close)
        (by lcv_close) (by lcv_close) hctx hleaf hq hb_p ha_p
      have hsc : _ := ihc (Value.WellFormedL.mutBorrow_iff.mp hw).2.2 (by wfr_close)
        (by lcv_close) (by lcv_close) hctx hleaf hq ha_c hb_c
      rw [Finset.image_empty] at hsp
      exact .mutBorrow rfl rfl (hctx.lftLe hle) hsp (hsc.change_alpha_pol hctx.filterLe)
  case mutLoan =>
      pn_pol_intros
      rename_i he₀ he₁ hle hinner ih hw hwT hlS hlT Ξ Γ' G' _ _ hctx hleaf hq h₀ h₁
      subst he₀
      subst he₁
      obtain ⟨a, hout₀, ha⟩ :=
        Value.EndLifetimes.mutLoan_inv h₀
      obtain ⟨b, hout₁, hb⟩ :=
        Value.EndLifetimes.mutLoan_inv h₁
      rw [hout₀, hout₁]
      exact .mutLoan rfl rfl (hctx.lftLe hle) (ih (Value.WellFormedL.mutLoan_iff.mp hw)
        (by wfr_close) (by lcv_close) (by lcv_close) hctx hleaf hq ha hb)
  case shrLoan =>
      pn_pol_intros
      rename_i he₀ he₁ hle hinner ih hw hwT hlS hlT Ξ Γ' G' _ _ hctx hleaf hq h₀ h₁
      subst he₀
      subst he₁
      obtain ⟨a, hout₀, ha⟩ :=
        Value.EndLifetimes.shrLoan_inv h₀
      obtain ⟨b, hout₁, hb⟩ :=
        Value.EndLifetimes.shrLoan_inv h₁
      rw [hout₀, hout₁]
      have hin : _ := ih (Value.WellFormedL.shrLoan_iff.mp hw) (by wfr_close) (by lcv_close) (by lcv_close) hctx hleaf hq ha hb
      rw [Finset.image_insert] at hin
      exact .shrLoan rfl rfl (hctx.lftLe hle) hin
  case shrLoanSubsumed =>
      /- The enclosing target-side shared loan is still recorded in the index
         after ending, so the source's shared loan is still subsumed. -/
      pn_pol_intros
      rename_i he₀ he₁ hmem hle hinner ih hw hwT hlS hlT Ξ Γ' G' _ _ hctx hleaf hq h₀ h₁
      subst he₀
      subst he₁
      obtain ⟨a, hout₀, ha⟩ :=
        Value.EndLifetimes.shrLoan_inv h₀
      rw [hout₀]
      exact .shrLoanSubsumed rfl rfl (Finset.mem_image_of_mem _ hmem)
        (hctx.lftLe hle) (ih (Value.WellFormedL.shrLoan_iff.mp hw) (by wfr_close) (by lcv_close)
          (by lcv_close) hctx hleaf hq ha h₁)
  case box =>
      pn_pol_intros
      rename_i he₀ he₁ hinner ih hw hwT hlS hlT Ξ Γ' G' _ _ hctx hleaf hq h₀ h₁
      subst he₀
      subst he₁
      obtain ⟨a, hout₀, ha⟩ :=
        Value.EndLifetimes.box_inv h₀
      obtain ⟨b, hout₁, hb⟩ :=
        Value.EndLifetimes.box_inv h₁
      rw [hout₀, hout₁]
      exact .box rfl rfl (ih (Value.WellFormedL.box_iff.mp hw) (by wfr_close) (by lcv_close)
        (by lcv_close) hctx hleaf hq ha hb)
  case tuple =>
      pn_pol_intros
      rename_i he₀ he₁ hlen hsubs ih hw hwT hlS hlT Ξ Γ' G' _ _ hctx hleaf hq h₀ h₁
      subst he₀
      subst he₁
      obtain ⟨a, hout₀, hlenA, ha⟩ :=
        Value.EndLifetimes.tuple_inv h₀
      obtain ⟨b, hout₁, hlenB, hb⟩ :=
        Value.EndLifetimes.tuple_inv h₁
      subst hout₀
      subst hout₁
      exact .tuple rfl rfl (by omega)
        (fun i hi => ih i (by omega) hpε (Value.WellFormedL.tuple_iff.mp hw _ (List.getElem_mem (by omega)))
          (by wfr_close) (by lcv_close) (by lcv_close) hctx hleaf hq
          (ha i (by omega)) (hb i (by omega)))
  case bot =>
      pn_pol_intros
      rename_i he₀ he₁ _ hc ihf hw hwT hlS hlT Ξ Γ' G' _ _ hctx hleaf hq h₀ h₁
      subst he₀
      subst he₁
      obtain ⟨b, hout₁, hcb⟩ :=
        Value.EndLifetimes.bot_inv h₁
      subst hout₁
      exact .bot rfl rfl (ihf hw (by lcv_close) hctx hleaf hq h₀)
        (Compat.trans hcb.symm
          (Compat.trans hc ((h₀.wellFormedL_compat hD (Δ := Δ.toBC)).2 hw)))
  case mutLoanDeadLeft =>
      pn_pol_intros
      rename_i he₀ he₁ hdead hinner ih hw hwT hlS hlT Ξ Γ' G' _ _ hctx hleaf hq h₀ h₁
      subst he₀
      subst he₁
      obtain ⟨a, hout₀, ha⟩ :=
        Value.EndLifetimes.mutLoan_inv h₀
      rw [hout₀]
      exact .mutLoanDeadLeft rfl rfl
        (hctx.lftDead hdead) (ih (Value.WellFormedL.mutLoan_iff.mp hw) (by wfr_close)
          (by lcv_close) (by lcv_close) hctx hleaf hq ha h₁)
  case shrLoanDeadLeft =>
      pn_pol_intros
      rename_i he₀ he₁ hdead hinner ih hw hwT hlS hlT Ξ Γ' G' _ _ hctx hleaf hq h₀ h₁
      subst he₀
      subst he₁
      obtain ⟨a, hout₀, ha⟩ :=
        Value.EndLifetimes.shrLoan_inv h₀
      rw [hout₀]
      exact .shrLoanDeadLeft rfl rfl
        (hctx.lftDead hdead) (ih (Value.WellFormedL.shrLoan_iff.mp hw) (by wfr_close)
          (by lcv_close) (by lcv_close) hctx hleaf hq ha h₁)
  case mutLoanRight =>
      pn_pol_intros; rename_i Γ G Α v₀ v₁ α τ τ' he₀ he₁ hinner hforget ih ihf hw hwT hlS hlT Ξ Γ' G' σ₀ σ₁ hctx hleaf hq
        h₀ h₁
      subst he₀
      subst he₁
      obtain ⟨b, hout₁, hb⟩ :=
        Value.EndLifetimes.mutLoan_inv h₁
      rw [hout₁]
      exact .mutLoanRight rfl rfl
        (ih (Γ' := Γ'.kill (LftCtx.endLft Ξ α)) hw (by wfr_close) (by lcv_close) (by lcv_close)
          (hctx.kill α) (hleaf.kill α) hq h₀ hb)
        (ihf hw (by lcv_close) hctx hleaf hq h₀)
  case mutLoanSame =>
      pn_pol_intros
      rename_i he₀ he₁ hinner ih hw hwT hlS hlT Ξ Γ' G' _ _ hctx hleaf hq h₀ h₁
      subst he₀
      subst he₁
      obtain ⟨b, hout₁, hb⟩ :=
        Value.EndLifetimes.mutLoan_inv h₁
      rw [hout₁]
      exact .mutLoanSame rfl rfl (ih hw (by wfr_close) (by lcv_close) (by lcv_close) hctx hleaf hq h₀ hb)
  case shrLoanRight =>
      pn_pol_intros
      rename_i he₀ he₁ hinner ih hw hwT hlS hlT Ξ Γ' G' _ _ hctx hleaf hq h₀ h₁
      subst he₀
      subst he₁
      obtain ⟨b, hout₁, hb⟩ :=
        Value.EndLifetimes.shrLoan_inv h₁
      rw [hout₁]
      have hin : _ := ih hw (by wfr_close) (by lcv_close) (by lcv_close) hctx hleaf hq h₀ hb
      rw [Finset.image_insert] at hin
      exact .shrLoanRight rfl rfl hin
  case adt =>
      pn_pol_intros
      rename_i he₀ he₁ hd hlenα hlenτ hlfts hargs hbc ih hw hwT hlS hlT Ξ Γ' G' _ _ hctx hleaf hq h₀ h₁
      subst he₀
      subst he₁
      obtain ⟨τe₀, hout₀, hlen₀, hend₀⟩ :=
        Value.EndLifetimes.adt_inv h₀
      obtain ⟨τe₁, hout₁, hlen₁, hend₁⟩ :=
        Value.EndLifetimes.adt_inv h₁
      subst hout₀
      subst hout₁
      refine .adt rfl rfl hd (by simpa [endLftArgs] using hlenα)
        (by omega) (fun i hi => ?_) (fun j hj => ?_) (fun j hj hne hg => ?_)
      rotate_left 2
      · exact SubtypeV.endLifetimesCtxRecV hD hctx
          (hbc j (by omega) (fun h => hne (by subst h; exact LLBCA.Polarity.EndRel.circ_left hpε)) hg)
          ((Value.WellFormedL.adt_iff.mp hw).2 _ (List.getElem_mem (by omega)))
          ((Value.WellFormedL.adt_iff.mp hwT).2 _ (List.getElem_mem (by omega)))
          (hend₀ j (by omega)) (hend₁ j (by omega)) (by lcv_close) (by lcv_close)
      · have hlft := hlfts i (by simpa [endLftArgs] using hi)
        simpa only [endLftArgs_eq_map, List.getElem_map] using
          hctx.lftComp hlft
      · exact ih j (by omega) hpε ((Value.WellFormedL.adt_iff.mp hw).2 _ (List.getElem_mem (by omega)))
          ((Value.WellFormedL.adt_iff.mp hwT).2 _ (List.getElem_mem (by omega)))
          (by lcv_close) (by lcv_close) hctx hleaf hq
          (hend₀ j (by omega)) (hend₁ j (by omega))
  case cons =>
      pn_pol_intros
      rename_i he₀ he₁ hlenτ hcompat hlenυ hfields ihυ hw hwT hlS hlT Ξ Γ' G' _ _ hctx hleaf hq h₀ h₁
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
      · exact ihυ k (by omega) hpε (hwc.2.2 _ (List.getElem_mem (by omega)))
          ((Value.WellFormedL.cons_iff.mp hwT).2.2 _ (List.getElem_mem (by omega)))
          (by lcv_close) (by lcv_close) hctx hleaf hq
          (hendυ₀ k (by omega)) (hendυ₁ k (by omega))
  case consAdt =>
      pn_pol_intros
      rename_i he₀ he₁ hd hlenα hlenτ hcompat hn hf hlenυ hfields ihυ hw hwT hlS hlT Ξ Γ' G' _ _ hctx hleaf hq h₀ h₁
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
          hfields).wellFormedL_iff_pol hD |>.mp hw)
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
      · exact ihυ k (by omega) hpε (hwc.2.2 _ (List.getElem_mem (by omega)))
          ((hf ▸ TypeDecl.fieldTypes_wellFormedL hD hd hwT) k (by omega))
          (by lcv_close) (fieldTypes_LC_of hD hd hlT hwT hf k (by omega)) hctx hleaf hq
          (hendυ₀ k (by omega)) (hendf k (by omega))
  case adtStruct =>
      pn_pol_intros
      rename_i he₀ he₁ hd hlenα hone hlenτ hcompat hf hlenυ hfields ihυ hw hwT hlS hlT Ξ Γ' G' _ _ hctx hleaf hq h₀ h₁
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
      · exact ihυ k (by omega) hpε (hτfwf k (by omega))
          ((Value.WellFormedL.cons_iff.mp hwT).2.2 _ (List.getElem_mem (by omega)))
          (fieldTypes_LC_of hD hd hlS hw hf k (by omega)) (by lcv_close) hctx hleaf hq
          (hendf k (by omega)) (hendυ₁ k (by omega))
  case covariant =>
      pn_pol_intros
      rename_i hsub ih hw hwT hlS hlT Ξ Γ' G' _ _ hctx hleaf hq h₀ h₁
      exact .covariant (ih hw (by wfr_close) (by lcv_close) (by lcv_close) hctx hleaf hq h₀ h₁)
  case contravariant =>
      pn_pol_intros
      rename_i hsub ih hw hwT hlS hlT Ξ Γ' G' _ _ hctx hleaf hq h₀ h₁
      exact .contravariant (ih ((hsub.wellFormedL_iff_pol hD).mpr hw) (by wfr_close) (by lcv_close)
        (by lcv_close) hctx hleaf hq h₁ h₀)
  case invariant =>
      pn_pol_intros
      rename_i hsub hsub' ih ih' hw hwT hlS hlT Ξ Γ' G' _ _ hctx hleaf hq h₀ h₁
      exact .invariant (ih hw (by wfr_close) (by lcv_close) (by lcv_close) hctx hleaf hq h₀ h₁)
        (ih' ((hsub.wellFormedL_iff_pol hD).mp hw) (by wfr_close) (by lcv_close) (by lcv_close) hctx hleaf hq h₁ h₀)
  case fVar =>
      pn_pol_intros; rename_i hv hc hw hlS Ξ Γ' G' σ hctx hleaf hq hend
      subst hv
      rw [Value.EndLifetimes.var_inv hend]
      exact .var rfl hc
  case fBox =>
      pn_pol_intros; rename_i hv _ ih hw hlS Ξ Γ' G' σ hctx hleaf hq hend
      subst hv
      obtain ⟨a, hout, ha⟩ := Value.EndLifetimes.box_inv hend
      subst hout
      exact .box rfl (ih (Value.WellFormedL.box_iff.mp hw) (by lcv_close) hctx hleaf hq ha)
  case fLit =>
      pn_pol_intros; rename_i hv hw hlS Ξ Γ' G' σ hctx hleaf hq hend
      subst hv
      rw [Value.EndLifetimes.lit_inv hend]
      exact .lit rfl
  case fShrBorrow =>
      pn_pol_intros; rename_i hv hw hlS Ξ Γ' G' σ hctx hleaf hq hend
      subst hv
      obtain ⟨out, hout, -⟩ := Value.EndLifetimes.shrBorrow_inv hend
      rw [hout]
      exact .shrBorrow rfl
  case fBot =>
      pn_pol_intros; rename_i hv hw hlS Ξ Γ' G' σ hctx hleaf hq hend
      subst hv
      obtain ⟨out, hout, -⟩ := Value.EndLifetimes.bot_inv hend
      subst hout
      exact .bot rfl
  case fFnPtr =>
      pn_pol_intros; rename_i hv hw hlS Ξ Γ' G' σ hctx hleaf hq hend
      subst hv
      obtain ⟨C₀, τe₀, τ₀, rfl, -⟩ := hend.fnPtr_inv
      exact .fnPtr rfl
  case fTuple =>
      pn_pol_intros; rename_i hv _ ih hw hlS Ξ Γ' G' σ hctx hleaf hq hend
      subst hv
      obtain ⟨a, hout, hlenA, ha⟩ := Value.EndLifetimes.tuple_inv hend
      subst hout
      exact .tuple rfl (fun i hi => ih i (by omega) hpε
        (Value.WellFormedL.tuple_iff.mp hw _ (List.getElem_mem (by omega))) (by lcv_close)
        hctx hleaf hq (ha i (by omega)))
  case fMutLoan =>
      pn_pol_intros; rename_i hv _ hallow ih hw hlS Ξ Γ' G' σ hctx hleaf hq hend
      subst hv
      obtain ⟨out, hout, houtInner⟩ := Value.EndLifetimes.mutLoan_inv hend
      rw [hout]
      exact .mutLoan rfl
        (ih (Value.WellFormedL.mutLoan_iff.mp hw) (by lcv_close) hctx hleaf hq houtInner)
        (hallow.imp_right hctx.lftDead)
  case fShrLoan =>
      pn_pol_intros; rename_i hv _ hallow ih hw hlS Ξ Γ' G' σ hctx hleaf hq hend
      subst hv
      obtain ⟨out, hout, houtInner⟩ := Value.EndLifetimes.shrLoan_inv hend
      rw [hout]
      refine .shrLoan rfl
        (ih (Value.WellFormedL.shrLoan_iff.mp hw) (by lcv_close) hctx hleaf hq houtInner) ?_
      rcases hallow with hins | hdead | ⟨γ, hγ, hle⟩
      · exact Or.inl hins
      · exact Or.inr (Or.inl (hctx.lftDead hdead))
      · exact Or.inr (Or.inr ⟨LftCtx.endLft Ξ γ, Finset.mem_image_of_mem _ hγ, hctx.lftLe hle⟩)
  case fMutBorrow =>
      pn_pol_intros; rename_i β _ _ hv _ _ ihsub ihcur hw hlS Ξ Γ' G' σ hctx hleaf hq hend
      subst hv
      obtain ⟨out_p, out_c, hout, hp, hc⟩ := Value.EndLifetimes.mutBorrow_inv hend
      rw [hout]
      have hwb := Value.WellFormedL.mutBorrow_iff.mp hw
      have hs := ihsub hwb.2.2 hwb.2.1 (by lcv_close) (by lcv_close)
        (Γ' := Γ'.kill (LftCtx.endLft Ξ β)) (hctx.kill β) (hleaf.kill β) hq hc hp
      have hcc := ihcur hwb.2.2 (by lcv_close) hctx hleaf hq hc
      rw [Finset.image_empty] at hs hcc
      exact .mutBorrow rfl hs hcc
  case fResBorrow =>
      pn_pol_intros; rename_i hv _ ih hw hlS Ξ Γ' G' σ hctx hleaf hq hend
      subst hv
      obtain ⟨p, f, ho, hp, hf⟩ := MixedEndAux.Value.EndLifetimes.resBorrow_inv hend
      rw [ho]
      have hr := Value.WellFormedL.resBorrow_iff.mp hw
      exact .resBorrow rfl
        (ih (Value.WellFormedL.mutBorrow_iff.mpr ⟨hr.1.symm, hr.2.2, hr.2.1⟩) (by lcv_close)
          hctx hleaf hq (MixedEndAux.Value.EndLifetimes.mutBorrow_normalize hf hp))
  case fResLoan =>
      pn_pol_intros; rename_i hv _ _ ihc ihf hw hlS Ξ Γ' G' σ hctx hleaf hq hend
      subst hv
      obtain ⟨p, c, f, ho, hp, hc, hf⟩ := MixedEndAux.Value.EndLifetimes.resLoan_inv hend
      rw [ho]
      have hr := Value.WellFormedL.resLoan_iff.mp hw
      exact .resLoan rfl
        (ihc (Value.WellFormedL.mutBorrow_iff.mpr ⟨hr.1, hr.2.2.1, hr.2.2.2.1⟩) (by lcv_close)
          hctx hleaf hq (MixedEndAux.Value.EndLifetimes.mutBorrow_normalize hp hc))
        (ihf (Value.WellFormedL.mutLoan_iff.mpr hr.2.2.2.2) (by lcv_close) hctx hleaf hq
          (MixedEndAux.Value.EndLifetimes.mutLoan_normalize hf))
  case fAdt =>
      pn_pol_intros; rename_i hv hd hlenα hlenτ hlft _ hbc ih hw hlS Ξ Γ' G' σ hctx hleaf hq hend
      subst hv
      obtain ⟨τe, hout, hlen, hends⟩ := Value.EndLifetimes.adt_inv hend
      subst hout
      exact .adt rfl hd (by simpa only [endLftArgs, List.length_map] using hlenα)
        (hlenτ.trans hlen) (AdtLftForgettable.endLifetimes hlft hctx)
        (fun j hj hC => by
          have h' := ih j (by omega) hC hpε
            ((Value.WellFormedL.adt_iff.mp hw).2 _ (List.getElem_mem (by omega)))
            (by lcv_close) hctx hleaf hq (hends j (by omega))
          rwa [Finset.image_empty] at h')
        (fun j hj hne hC hg => Forgettable.endLifetimesCtx hD hctx
          (hbc j (by omega) (fun h => hne (by subst h; exact LLBCA.Polarity.EndRel.circ_left hpε)) hC hg)
          (((Value.WellFormedL.adt_iff.mp hw).2 _ (List.getElem_mem (by omega))).toWF (by lcv_close))
          (hends j (by omega)))
  case fCons =>
      pn_pol_intros; rename_i hv hd hlenτd hn hlenυd _ ih hw hlS Ξ Γ' G' σ hctx hleaf hq hend
      subst hv
      obtain ⟨τe, υe, hout, hlenτ, hlenυ, hendτ, hendυ⟩ := Value.EndLifetimes.cons_inv hend
      subst hout
      exact .cons rfl hd (hlenτd.trans hlenτ) hn (by rw [← hlenυ]; exact hlenυd)
        (fun k hk => ih k (by omega) hpε
          ((Value.WellFormedL.cons_iff.mp hw).2.2 _ (List.getElem_mem (by omega)))
          (by lcv_close) hctx hleaf hq (hendυ k (by omega)))
  case fStruct =>
      pn_pol_intros; rename_i τf hv hd hlenα hlenτ hone hτf _ ih hw hlS Ξ Γ' G' σ hctx hleaf hq hend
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
        ih k (by omega) hpε (hτfwf k (by omega)) (fieldTypes_LC_of hD hd hlS hw hτf k (by omega))
          hctx hleaf hq (hendf k (by omega)))
  case fSymbolic =>
      pn_pol_intros; rename_i hv hw hlS Ξ Γ' G' σ hctx hleaf hq hend
      subst hv
      rw [MixedEndAux.Value.EndLifetimes.symbolic_inv hend]
      exact .symbolic rfl
  case fIfThenElse =>
      pn_pol_intros; rename_i hv _ _ ih₀ ih₁ hw hlS Ξ Γ' G' σ hctx hleaf hq hend
      subst hv
      obtain ⟨a₀, a₁, ho, ha₀, ha₁⟩ := MixedEndAux.Value.EndLifetimes.ifThenElse_inv hend
      rw [ho]
      have hr := Value.WellFormedL.ifThenElse_iff.mp hw
      exact .ifThenElse rfl (ih₀ hr.2.1 (by lcv_close) hctx hleaf hq ha₀)
        (ih₁ hr.2.2 (by lcv_close) hctx hleaf hq ha₁)


/-- **`⊢_G ≤` under lifetime ending, at every polarity** (`R` relates the protection contexts). -/
theorem subMixed_endTransportPol {D : DeclCtx} (hD : D.WellFormed) {Δ : LLBCA.TyVarCtx}
    {R : LLBCA.LftCtx → LLBCA.LftCtx → Prop} (hRlft : LLBCA.Polarity.EndLft R)
    {Q : LftCtx → Finset Lifetime → Finset Lifetime → Prop}
    (hRq : LLBCA.Polarity.EndQ R Q) (hRprot : LLBCA.Polarity.EndProt D Δ.toBC R Q) :
    ∀ {Γ : LLBCA.LftCtx} {G : Finset Lifetime} {ε : LLBCA.Polarity} {Α : LftSet} {v w : Value},
      LLBCA.SubtypeMixed D Δ Γ G ε Α v w → ∀ {ε' : LLBCA.Polarity},
      LLBCA.Polarity.EndRel R ε ε' → v.WellFormedL D Δ.toBC → w.WellFormedL D Δ.toBC →
      v.ClosedIn [] → w.ClosedIn [] →
      ∀ {Ξ : LftCtx} {Γ' : LLBCA.LftCtx} {G' : Finset Lifetime} {σ₀ σ₁ : Value},
        EndCtx Γ.toLftCtx Γ'.toLftCtx Ξ →
        EndLeaf Γ.toLftCtx Γ'.toLftCtx Ξ G G' →
        Q Ξ G G' →
        v.EndLifetimes D Ξ σ₀ → w.EndLifetimes D Ξ σ₁ →
        LLBCA.SubtypeMixed D Δ Γ' G' ε' (Α.image (LftCtx.endLft Ξ)) σ₀ σ₁ :=
  (endBlockPol hD hRlft hRq hRprot).1

/-- **`⊢_G^inside ≤ ⊥` under lifetime ending, at every polarity.** -/
theorem forgetMixed_endTransportPol {D : DeclCtx} (hD : D.WellFormed) {Δ : LLBCA.TyVarCtx}
    {R : LLBCA.LftCtx → LLBCA.LftCtx → Prop} (hRlft : LLBCA.Polarity.EndLft R)
    {Q : LftCtx → Finset Lifetime → Finset Lifetime → Prop}
    (hRq : LLBCA.Polarity.EndQ R Q) (hRprot : LLBCA.Polarity.EndProt D Δ.toBC R Q) :
    ∀ {Γ : LLBCA.LftCtx} {G : Finset Lifetime} {ε : LLBCA.Polarity} {Α : LftSet} {inside : Bool}
      {v : Value}, LLBCA.ForgettableMixed D Δ Γ G ε Α inside v → ∀ {ε' : LLBCA.Polarity},
      LLBCA.Polarity.EndRel R ε ε' → v.WellFormedL D Δ.toBC → v.ClosedIn [] →
      ∀ {Ξ : LftCtx} {Γ' : LLBCA.LftCtx} {G' : Finset Lifetime} {σ : Value},
        EndCtx Γ.toLftCtx Γ'.toLftCtx Ξ →
        EndLeaf Γ.toLftCtx Γ'.toLftCtx Ξ G G' →
        Q Ξ G G' →
        v.EndLifetimes D Ξ σ →
        LLBCA.ForgettableMixed D Δ Γ' G' ε' (Α.image (LftCtx.endLft Ξ)) inside σ :=
  (endBlockPol hD hRlft hRq hRprot).2

end BorrowCheck.BC.MixedEndAux

end
