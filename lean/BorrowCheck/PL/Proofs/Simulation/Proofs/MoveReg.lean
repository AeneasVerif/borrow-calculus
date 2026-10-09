module

public import BorrowCheck.PL.Proofs.Simulation.Proofs.VState

@[expose] public section

namespace BorrowCheck.PL.Sim

/-! # The in-place region of a moveable value

The in-place region of a moved value `v` at `ρ` is the set of locations reached
from `ρ` by `InPlace` steps (fields, transparent loans, and the jumps of mutable
and cyclic mutable loans to the content of their borrows). If `v` is
`Moveable`, the region holds no mutable or reserved loan, and its shared loans
have no shared borrow. The proof follows the `InPlace` path while erasing, in an
auxiliary environment, the cyclic mutable loans it jumps through (as
`Moveable.cyclicMutLoan` does); an `InPlace` path never revisits a location,
since `InPlace` steps are `ZStep`s, which are well-founded. -/

variable {D : BC.DeclCtx} {Ω : LLBC.Env}

/-! ## In-place paths are acyclic -/

/-- `ρ'` is a zero-weight successor of `ρ`. -/
def ZSucc (Ω : LLBC.Env) (ρ ρ' : LLBC.Path) : Prop := ZStep Ω ρ' ρ

theorem InPlace.zchain {a b : LLBC.Path} {P : PathElems} (h : InPlace Ω a P b) :
    Relation.ReflTransGen (ZSucc Ω) a b := by
  induction h with
  | base _ hρ =>
      subst hρ
      exact .refl
  | field hread hf _ _ ih => exact .head (.field hread hf rfl) ih
  | transparentLoan hread ht _ ih => exact .head (.loan hread ht rfl) ih
  | mutLoan hl hb _ ih => exact .head (.mutLoan hl hb rfl) ih
  | cyclicMutLoan hl hb _ ih => exact .head (.cyclicMutLoan hl hb rfl) ih

theorem ZSucc.acyclic (henv : EnvInv D Ω) {a : LLBC.Path}
    (h : Relation.TransGen (ZSucc Ω) a a) : False := by
  have h' : Relation.TransGen (ZStep Ω) a a :=
    (Relation.transGen_swap (r := ZStep Ω)).mp h
  exact (ZStep.wf henv).transGen.irrefl.irrefl a h'

/-! ## Environments with erased cyclic mutable loans -/

/-- The erasure of a cyclic mutable loan: `⊥` on the left, the loan on the right. -/
def Jer (x₀ x : LLBC.Value) : Prop :=
  (∃ τ, x₀ = .bot τ) ∧ ∃ ℓ τ, x = .cyclicMutLoan ℓ τ

theorem Jer.childPath {u u' : LLBC.Value} (h : Jer u u') (i : Nat) :
    childPath u' i = childPath u i := by
  obtain ⟨⟨τ, rfl⟩, ℓ, τ', rfl⟩ := h
  rfl

theorem Jer.leaf {u u' : LLBC.Value} (h : Jer u u') : children u = [] ∧ children u' = [] := by
  obtain ⟨⟨τ, rfl⟩, ℓ, τ', rfl⟩ := h
  exact ⟨rfl, rfl⟩

/-- A write into the left side of an erasure, whose written value is related to
    the value read at the same path on the right side. -/
theorem Skel.writeJer {r r' w : LLBC.Value} {R : LLBC.PathElems} (hw : LLBC.Write r R w r') :
    ∀ {s y : LLBC.Value}, Skel Jer NoJump r s → LLBC.Read s R y → Skel Jer NoJump w y →
      Skel Jer NoJump r' s := by
  induction hw with
  | base hP hv' =>
      intro s y _ hr hwy
      subst hP hv'
      cases read_nil_inv hr
      exact hwy
  | derefBox hv hP hv' _ ih =>
      intro s y hs hr hwy
      subst hv hP hv'
      cases hs with
      | refl hv =>
          subst hv
          exact .box rfl rfl (ih (.refl rfl) (read_box_inv hr) hwy)
      | box hv hv' hc =>
          cases hv
          subst hv'
          exact .box rfl rfl (ih hc (read_box_inv hr) hwy)
      | jump hj => exact hj.elim
      | node hN => obtain ⟨⟨_, hb⟩, _⟩ := hN; cases hb
      | tuple hv | adt hv | mutBorrow hv | cyclicMutBorrow hv | shrLoan hv | resLoan hv
      | cyclicResLoan hv => cases hv
  | mutBorrow hv hP hv' _ ih =>
      intro s y hs hr hwy
      subst hv hP hv'
      cases hs with
      | refl hv =>
          subst hv
          exact .mutBorrow rfl rfl (ih (.refl rfl) (read_mutBorrow_inv hr) hwy)
      | mutBorrow hv hv' hc =>
          cases hv
          subst hv'
          exact .mutBorrow rfl rfl (ih hc (read_mutBorrow_inv hr) hwy)
      | jump hj => exact hj.elim
      | node hN => obtain ⟨⟨_, hb⟩, _⟩ := hN; cases hb
      | tuple hv | adt hv | box hv | cyclicMutBorrow hv | shrLoan hv | resLoan hv
      | cyclicResLoan hv => cases hv
  | shrLoan hv hP hv' _ ih =>
      intro s y hs hr hwy
      subst hv hP hv'
      cases hs with
      | refl hv =>
          subst hv
          exact .shrLoan rfl rfl (ih (.refl rfl) (read_shrLoan_inv hr) hwy)
      | shrLoan hv hv' hc =>
          cases hv
          subst hv'
          exact .shrLoan rfl rfl (ih hc (read_shrLoan_inv hr) hwy)
      | jump hj => exact hj.elim
      | node hN => obtain ⟨⟨_, hb⟩, _⟩ := hN; cases hb
      | tuple hv | adt hv | box hv | cyclicMutBorrow hv | mutBorrow hv | resLoan hv
      | cyclicResLoan hv => cases hv
  | cyclicMutBorrow hv hP hv' _ ih =>
      intro s y hs hr hwy
      subst hv hP hv'
      cases hs with
      | refl hv =>
          subst hv
          exact .cyclicMutBorrow rfl rfl (ih (.refl rfl) (read_cyclicMutBorrow_inv hr) hwy)
      | cyclicMutBorrow hv hv' hc =>
          cases hv
          subst hv'
          exact .cyclicMutBorrow rfl rfl (ih hc (read_cyclicMutBorrow_inv hr) hwy)
      | jump hj => exact hj.elim
      | node hN => obtain ⟨⟨_, hb⟩, _⟩ := hN; cases hb
      | tuple hv | adt hv | box hv | shrLoan hv | mutBorrow hv | resLoan hv
      | cyclicResLoan hv => cases hv
  | resLoan hv hP hv' _ ih =>
      intro s y hs hr hwy
      subst hv hP hv'
      cases hs with
      | refl hv =>
          subst hv
          exact .resLoan rfl rfl (ih (.refl rfl) (read_resLoan_inv hr) hwy)
      | resLoan hv hv' hc =>
          cases hv
          subst hv'
          exact .resLoan rfl rfl (ih hc (read_resLoan_inv hr) hwy)
      | jump hj => exact hj.elim
      | node hN => obtain ⟨⟨_, hb⟩, _⟩ := hN; cases hb
      | tuple hv | adt hv | box hv | shrLoan hv | mutBorrow hv | cyclicMutBorrow hv
      | cyclicResLoan hv => cases hv
  | cyclicResLoan hv hP hv' _ ih =>
      intro s y hs hr hwy
      subst hv hP hv'
      cases hs with
      | refl hv =>
          subst hv
          exact .cyclicResLoan rfl rfl (ih (.refl rfl) (read_cyclicResLoan_inv hr) hwy)
      | cyclicResLoan hv hv' hc =>
          cases hv
          subst hv'
          exact .cyclicResLoan rfl rfl (ih hc (read_cyclicResLoan_inv hr) hwy)
      | jump hj => exact hj.elim
      | node hN => obtain ⟨⟨_, hb⟩, _⟩ := hN; cases hb
      | tuple hv | adt hv | box hv | shrLoan hv | mutBorrow hv | cyclicMutBorrow hv
      | resLoan hv => cases hv
  | @fieldTuple v w v' v_f v'_f vs f P Q hv hf hP hv' _ ih =>
      intro s y hs hr hwy
      subst hv hP hv'
      have hfl := (List.getElem?_eq_some_iff.mp hf).1
      have hvf := (List.getElem?_eq_some_iff.mp hf).2
      cases hs with
      | refl hv =>
          subst hv
          obtain ⟨y_f, hyf, hr'⟩ := read_tuple_inv hr
          rw [hf] at hyf
          cases hyf
          have he := ih (.refl rfl) hr' hwy
          refine .tuple rfl rfl (List.length_set ..) fun i hi => ?_
          by_cases hif : f = i
          · subst hif
            rw [List.getElem_set_self, hvf]
            exact he
          · rw [List.getElem_set_ne hif]
            exact .refl rfl
      | @tuple _ _ vs₀ vs₁ hv hv' hlen hch =>
          cases hv
          subst hv'
          obtain ⟨y_f, hyf, hr'⟩ := read_tuple_inv hr
          have hfl₁ := (List.getElem?_eq_some_iff.mp hyf).1
          have hyf' := (List.getElem?_eq_some_iff.mp hyf).2
          have hc := hch f hfl
          rw [hvf] at hc
          have he := ih (by rw [← hyf'] at hr'; exact hc) (by rw [← hyf'] at hr'; exact hr') hwy
          refine .tuple rfl rfl (by rw [List.length_set]; exact hlen) fun i hi => ?_
          by_cases hif : f = i
          · subst hif
            rw [List.getElem_set_self]
            exact he
          · rw [List.length_set] at hi
            rw [List.getElem_set_ne hif]
            exact hch i hi
      | jump hj => exact hj.elim
      | node hN => obtain ⟨⟨_, hb⟩, _⟩ := hN; cases hb
      | adt hv | box hv | shrLoan hv | mutBorrow hv | cyclicMutBorrow hv | resLoan hv
      | cyclicResLoan hv => cases hv
  | @fieldAdt v w v' v_f v'_f T c τs vs f P Q hv hf hP hv' _ ih =>
      intro s y hs hr hwy
      subst hv hP hv'
      have hfl := (List.getElem?_eq_some_iff.mp hf).1
      have hvf := (List.getElem?_eq_some_iff.mp hf).2
      cases hs with
      | refl hv =>
          subst hv
          obtain ⟨y_f, hyf, hr'⟩ := read_adt_inv hr
          rw [hf] at hyf
          cases hyf
          have he := ih (.refl rfl) hr' hwy
          refine .adt rfl rfl (List.length_set ..) fun i hi => ?_
          by_cases hif : f = i
          · subst hif
            rw [List.getElem_set_self, hvf]
            exact he
          · rw [List.getElem_set_ne hif]
            exact .refl rfl
      | @adt _ _ _ _ _ vs₀ vs₁ hv hv' hlen hch =>
          cases hv
          subst hv'
          obtain ⟨y_f, hyf, hr'⟩ := read_adt_inv hr
          have hyf' := (List.getElem?_eq_some_iff.mp hyf).2
          have hc := hch f hfl
          rw [hvf] at hc
          have he := ih (by rw [← hyf'] at hr'; exact hc) (by rw [← hyf'] at hr'; exact hr') hwy
          refine .adt rfl rfl (by rw [List.length_set]; exact hlen) fun i hi => ?_
          by_cases hif : f = i
          · subst hif
            rw [List.getElem_set_self]
            exact he
          · rw [List.length_set] at hi
            rw [List.getElem_set_ne hif]
            exact hch i hi
      | jump hj => exact hj.elim
      | node hN => obtain ⟨⟨_, hb⟩, _⟩ := hN; cases hb
      | tuple hv | box hv | shrLoan hv | mutBorrow hv | cyclicMutBorrow hv | resLoan hv
      | cyclicResLoan hv => cases hv

theorem forall₂_modify_jer {es fs : List LLBC.EnvElem}
    (h : List.Forall₂ (ElemSkel Jer NoJump) es fs) :
    ∀ {i : Nat} {r' s : LLBC.Value}, (LLBC.Env.mk fs).lookup i = some s →
      Skel Jer NoJump r' s → List.Forall₂ (ElemSkel Jer NoJump) (es.modify i (setv r')) fs := by
  induction h with
  | nil => exact fun _ _ => by simp
  | @cons e f es fs he _ ih =>
      intro i r' s hl hs
      cases i with
      | zero =>
          simp only [List.modify_zero_cons]
          cases he with
          | frame _ hf =>
              subst hf
              simp [LLBC.Env.lookup] at hl
          | binding h1 h2 _ =>
              subst h1 h2
              simp only [LLBC.Env.lookup, List.getElem?_cons_zero, Option.bind_some,
                Option.some.injEq] at hl
              subst hl
              exact .cons (.binding rfl rfl hs) ‹_›
      | succ i =>
          simp only [List.modify_succ_cons]
          exact .cons he (ih (by simpa [LLBC.Env.lookup] using hl) hs)

/-- Writing into the left side of an erasure. -/
theorem EnvSkel.writeJer {Ωe Ωe' : LLBC.Env} (hs : EnvSkel Jer NoJump Ωe Ω) {a : LLBC.Path}
    {w y : LLBC.Value} (hw : LLBC.EnvWrite Ωe a w Ωe') (hy : LLBC.EnvRead Ω a y)
    (hwy : Skel Jer NoJump w y) : EnvSkel Jer NoJump Ωe' Ω := by
  cases hw with
  | base hl hwr he =>
      subst he
      cases hy with
      | base hl' hr =>
          obtain ⟨s, hs', hrs⟩ := elemsSkel_lookup_fwd hs hl
          rw [show (LLBC.Env.mk Ω.elems) = Ω from rfl, hl'] at hs'
          cases hs'
          unfold EnvSkel
          rw [update_elems]
          exact forall₂_modify_jer hs hl' (Skel.writeJer hwr hrs hr hwy)

theorem Jer.bot_cml (τ : BC.Value) (ℓ : LLBC.LoanId) (τ' : BC.Value) :
    Skel Jer NoJump (.bot τ) (.cyclicMutLoan ℓ τ') :=
  .node ⟨⟨τ, rfl⟩, ℓ, τ', rfl⟩ rfl (fun i hi => absurd hi (by simp [children]))

/-! ## Moveable values -/

/-- `x` is not a mutable or reserved loan, and a shared loan `x` has no shared
    borrow in `Ω`. -/
def MvOK (Ω : LLBC.Env) (x : LLBC.Value) : Prop :=
  (∀ ℓ τ, x ≠ .mutLoan ℓ τ) ∧ (∀ ℓ w τ, x ≠ .resLoan ℓ w τ) ∧
    (∀ ℓ τ w, x ≠ .cyclicResLoan ℓ τ w) ∧ (∀ ℓ w, x = .shrLoan ℓ w → Ω.NoSharedBorrowFor ℓ)

theorem _root_.BorrowCheck.LLBC.Moveable.mvOK {Ωe : LLBC.Env} {x : LLBC.Value}
    (h : LLBC.Moveable Ωe x) : MvOK Ωe x := by
  cases h with
  | lit hv | tuple hv | adt hv | mutBorrow hv | cyclicMutBorrow hv | resBorrow hv
  | cyclicResBorrow hv | shrBorrow hv | box hv | bot hv | cyclicMutLoan hv | fnPtr hv =>
      subst hv
      exact ⟨fun _ _ h => (by cases h), fun _ _ _ h => (by cases h), fun _ _ _ h => (by cases h),
        fun _ _ h => (by cases h)⟩
  | shrLoan hv hno _ =>
      subst hv
      refine ⟨fun _ _ h => (by cases h), fun _ _ _ h => (by cases h), fun _ _ _ h => (by cases h),
        fun _ _ h => ?_⟩
      cases h
      exact hno

theorem EnvSkel.noShrJer {Ωe : LLBC.Env} (hs : EnvSkel Jer NoJump Ωe Ω) {ℓ : LLBC.LoanId}
    (h : Ωe.NoSharedBorrowFor ℓ) : Ω.NoSharedBorrowFor ℓ := by
  intro p τ hp
  obtain ⟨y, hy, hk⟩ := hs.read_bwd (fun hN i => hN.childPath i) hp
  cases hk with
  | refl hv =>
      subst hv
      exact h p τ hy
  | node hN =>
      obtain ⟨_, _, _, hc⟩ := hN
      cases hc
  | jump hj => exact hj.elim
  | tuple _ hv' | adt _ hv' | mutBorrow _ hv' | cyclicMutBorrow _ hv' | shrLoan _ hv'
  | resLoan _ hv' | cyclicResLoan _ hv' | box _ hv' => cases hv'

theorem MvOK.skel {Ωe : LLBC.Env} (hs : EnvSkel Jer NoJump Ωe Ω) {u₀ x : LLBC.Value}
    (h : MvOK Ωe u₀) (hk : Skel Jer NoJump u₀ x) : MvOK Ω x := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := h
  cases hk with
  | refl hv =>
      subst hv
      exact ⟨h₁, h₂, h₃, fun ℓ w he => hs.noShrJer (h₄ ℓ w he)⟩
  | node hN =>
      obtain ⟨_, ℓ, τ, rfl⟩ := hN
      exact ⟨fun _ _ h => (by cases h), fun _ _ _ h => (by cases h), fun _ _ _ h => (by cases h),
        fun _ _ h => (by cases h)⟩
  | jump hj => exact hj.elim
  | tuple _ hv' | adt _ hv' | mutBorrow _ hv' | cyclicMutBorrow _ hv' | box _ hv' =>
      subst hv'
      exact ⟨fun _ _ h => (by cases h), fun _ _ _ h => (by cases h), fun _ _ _ h => (by cases h),
        fun _ _ h => (by cases h)⟩
  | shrLoan hv hv' _ =>
      subst hv hv'
      refine ⟨fun _ _ h => (by cases h), fun _ _ _ h => (by cases h), fun _ _ _ h => (by cases h),
        fun _ _ h => ?_⟩
      cases h
      exact hs.noShrJer (h₄ _ _ rfl)
  | resLoan hv _ _ =>
      subst hv
      exact absurd rfl (h₂ _ _ _)
  | cyclicResLoan hv _ _ =>
      subst hv
      exact absurd rfl (h₃ _ _ _)

/-- The in-place children of a moveable value are moveable. -/
theorem _root_.BorrowCheck.LLBC.Moveable.child {Ωe : LLBC.Env} {u u' : LLBC.Value}
    {e : LLBC.PathElem} (h : LLBC.Moveable Ωe u) (hr : LLBC.Read u [e] u') (he : IPElem e) :
    LLBC.Moveable Ωe u' := by
  obtain ⟨i, hi, hc, hr'⟩ := read_cons_inv hr
  cases read_nil_inv hr'
  cases h with
  | tuple hv hall =>
      subst hv
      exact hall _ (List.getElem_mem hi)
  | adt hv hall =>
      subst hv
      exact hall _ (List.getElem_mem hi)
  | shrLoan hv _ hm =>
      subst hv
      simp only [children, List.length_singleton, Nat.lt_one_iff] at hi
      subst hi
      exact hm
  | mutBorrow hv | box hv =>
      subst hv
      simp only [children, List.length_singleton, Nat.lt_one_iff] at hi
      subst hi
      cases hc
      exact he.elim
  | cyclicMutBorrow hv =>
      subst hv
      simp only [children, List.length_singleton, Nat.lt_one_iff] at hi
      subst hi
      cases hc
      exact he.elim
  | lit hv | resBorrow hv | cyclicResBorrow hv | shrBorrow hv | bot hv | cyclicMutLoan hv
  | fnPtr hv =>
      subst hv
      simp [children] at hi

/-! ## The region lemma -/

theorem Write.not_bot {u w u' : LLBC.Value} {R : LLBC.PathElems} (h : LLBC.Write u R w u')
    (hR : R ≠ []) (τ : BC.Value) : u' ≠ .bot τ := by
  cases h with
  | base hP => exact absurd hP hR
  | derefBox _ _ hv' | mutBorrow _ _ hv' | shrLoan _ _ hv' | cyclicMutBorrow _ _ hv'
  | resLoan _ _ hv' | cyclicResLoan _ _ hv' | fieldTuple _ _ _ hv' | fieldAdt _ _ _ hv' =>
      subst hv'
      exact fun h => by cases h

/-- Every location of the in-place region of a moveable value satisfies `MvOK`.
    `Ωe` is the environment of the `Moveable` derivation: `Ω` with the cyclic
    mutable loans already crossed erased; each erased location reaches the
    current one. -/
theorem InPlace.mvOK (henv : EnvInv D Ω) {a m : LLBC.Path} {P : PathElems}
    (hin : InPlace Ω a P m) :
    ∀ {Ωe : LLBC.Env} {u₀ : LLBC.Value}, EnvSkel Jer NoJump Ωe Ω → LLBC.EnvRead Ωe a u₀ →
      LLBC.Moveable Ωe u₀ →
      (∀ e τ ℓ τ', LLBC.EnvRead Ωe e (.bot τ) → LLBC.EnvRead Ω e (.cyclicMutLoan ℓ τ') →
        Relation.TransGen (ZSucc Ω) e a) →
      ∀ x, LLBC.EnvRead Ω m x → MvOK Ω x := by
  have hcp : ∀ {u u' : LLBC.Value}, Jer u u' → ∀ i, childPath u' i = childPath u i :=
    fun hN i => hN.childPath i
  induction hin with
  | base _ hρ =>
      subst hρ
      intro Ωe u₀ hs hu hm _ x hx
      obtain ⟨y, hy, hk⟩ := hs.read_bwd hcp hx
      cases LLBC.EnvRead.deterministic hy hu
      exact hm.mvOK.skel hs hk
  | @field a c Pi Pi' v i hread hf _ _ ih =>
      intro Ωe u₀ hs hu hm hE x hx
      obtain ⟨y, hy⟩ := hf.read
      obtain ⟨u₁, hu₁, _⟩ := hs.read_bwd hcp (hread.append hy)
      exact ih hs hu₁ (hm.child (EnvRead.split hu hu₁) trivial)
        (fun e τ ℓ τ' he he' => (hE e τ ℓ τ' he he').tail (.field hread hf rfl)) x hx
  | @transparentLoan a c Pi v hread ht _ ih =>
      intro Ωe u₀ hs hu hm hE x hx
      obtain ⟨y, hy⟩ := ht.read
      obtain ⟨u₁, hu₁, _⟩ := hs.read_bwd hcp (hread.append hy)
      exact ih hs hu₁ (hm.child (EnvRead.split hu hu₁) trivial)
        (fun e τ ℓ τ' he he' => (hE e τ ℓ τ' he he').tail (.loan hread ht rfl)) x hx
  | mutLoan hl _ _ _ =>
      intro Ωe u₀ hs hu hm _ _ _
      obtain ⟨y, hy, hk⟩ := hs.read_bwd hcp hl
      cases LLBC.EnvRead.deterministic hy hu
      exact absurd rfl ((hm.mvOK.skel hs hk).1 _ _)
  | @cyclicMutLoan a ρ_b c Pi ℓ τ τ_b w hl hb _ ih =>
      intro Ωe u₀ hs hu hm hE x hx
      obtain ⟨y, hy, hk⟩ := hs.read_bwd hcp hl
      cases LLBC.EnvRead.deterministic hy hu
      cases hk with
      | refl hv =>
          subst hv
          cases hm with
          | cyclicMutLoan hv hπl hwe hπb hmc =>
              cases hv
              obtain ⟨y', hy', hk'⟩ := hs.read_fwd hcp hπl
              have hy'' : y' = .cyclicMutLoan ℓ τ := by
                cases hk' with
                | refl hv => exact hv
                | node hN =>
                    obtain ⟨⟨_, hb'⟩, _⟩ := hN
                    cases hb'
                | jump hj => exact hj.elim
                | tuple hv | adt hv | mutBorrow hv | cyclicMutBorrow hv | shrLoan hv
                | resLoan hv | cyclicResLoan hv | box hv => cases hv
              subst hy''
              cases henv.loanUnique _ _ _ _ ℓ hy' hl rfl rfl
              have hs' := hs.writeJer hwe hl (Jer.bot_cml _ ℓ τ)
              obtain ⟨y₂, hy₂, hk₂⟩ := hs'.read_fwd hcp hπb
              have hex₂ : exclusive y₂ = some ℓ := by
                cases hk₂ with
                | refl hv =>
                    subst hv
                    rfl
                | node hN =>
                    obtain ⟨⟨_, hb'⟩, _⟩ := hN
                    cases hb'
                | jump hj => exact hj.elim
                | cyclicMutBorrow hv hv' =>
                    cases hv
                    subst hv'
                    rfl
                | tuple hv | adt hv | mutBorrow hv | shrLoan hv | resLoan hv | cyclicResLoan hv
                | box hv => cases hv
              cases henv.exclusiveUnique _ _ _ _ ℓ hy₂ hb hex₂ rfl
              refine ih hs' (hπb.append (.cyclicMutBorrow rfl rfl (.base rfl rfl))) hmc ?_ x hx
              intro e τ₁ ℓ₁ τ₁' he he'
              have hstep : ZSucc Ω a (ρ_b ++ [LLBC.PathElem.cycle]) := .cyclicMutLoan hl hb rfl
              rcases EnvWrite.read_new hwe he with ⟨R, hR, hRr⟩ | ⟨u₁, hu₁, hc⟩
              · cases hRr with
                | base hP => subst hP hR; rw [Sim.Path.append_nil]; exact .single hstep
                | derefBox hv | mutBorrow hv | shrLoan hv | cyclicMutBorrow hv | resLoan hv
                | cyclicResLoan hv | fieldTuple hv | fieldAdt hv => cases hv
              · rcases hc with ⟨R, _, hne, hW⟩ | ⟨hu₁e, _⟩
                · exact absurd rfl (Write.not_bot hW hne τ₁)
                · subst hu₁e
                  exact (hE e τ₁ ℓ₁ τ₁' hu₁ he').tail hstep
          | lit hv | tuple hv | adt hv | mutBorrow hv | cyclicMutBorrow hv | resBorrow hv
          | cyclicResBorrow hv | shrBorrow hv | box hv | bot hv | shrLoan hv | fnPtr hv =>
              cases hv
      | node hN =>
          obtain ⟨⟨τ₀, rfl⟩, _⟩ := hN
          exact (ZSucc.acyclic henv (hE a τ₀ ℓ τ hu hl)).elim
      | jump hj => exact hj.elim
      | tuple _ hv' | adt _ hv' | mutBorrow _ hv' | cyclicMutBorrow _ hv' | shrLoan _ hv'
      | resLoan _ hv' | cyclicResLoan _ hv' | box _ hv' => cases hv'

/-- The region lemma: the in-place region of a moveable value holds no mutable or
    reserved loan, and its shared loans have no shared borrow. -/
theorem Moveable.region (henv : EnvInv D Ω) {ρ : LLBC.Path} {v : LLBC.Value}
    (hr : LLBC.EnvRead Ω ρ v) (hmv : LLBC.Moveable Ω v) {m : LLBC.Path} {Y : PathElems}
    (hin : InPlace Ω ρ Y m) {x : LLBC.Value} (hx : LLBC.EnvRead Ω m x) : MvOK Ω x :=
  hin.mvOK henv (EnvSkel.refl Ω) hr hmv (fun _ _ _ _ he he' =>
    nomatch LLBC.EnvRead.deterministic he he') x hx

end BorrowCheck.PL.Sim

end
