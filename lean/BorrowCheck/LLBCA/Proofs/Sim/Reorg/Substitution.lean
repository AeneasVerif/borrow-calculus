module

public import BorrowCheck.LLBCA.Reorganization
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.SubstCompat
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.Fresh
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.Subtype
public import BorrowCheck.LLBCA.Proofs.Sim.Invariant
public import BorrowCheck.LLBCA.Proofs.Sim.Monotonicity
public import BorrowCheck.LLBCA.Proofs.Path
public import BorrowCheck.BC.Proofs.Path
public import BorrowCheck.BC.Proofs.SubstDecl

@[expose] public section

namespace BorrowCheck.LLBCA

private theorem latestFuture_substLifetimes
    (σ : Lifetime → Lifetime) (τ_f : BC.Value) (τs : List BC.Value) :
    latestFuture (τ_f.substLifetimes σ)
        (τs.map (BC.Value.substLifetimes σ)) =
      (latestFuture τ_f τs).substLifetimes σ := by
  induction τs generalizing τ_f with
  | nil => rfl
  | cons τ τs ih =>
      simpa [latestFuture] using ih τ

private theorem ToBC.substLifetimes
    {v : Value} {τ : BC.Value} (σ : Lifetime → Lifetime)
    (h : ToBC v τ) :
    ToBC (v.substLifetimes σ) (τ.substLifetimes σ) := by
  induction h with
  | lit hv hτ =>
      subst hv
      subst hτ
      simp only [Value.substLifetimes, BC.Value.substLifetimes,
        BC.Literal.Val.toType]
      exact .lit rfl rfl
  | var hv hτ =>
      subst_vars
      simp only [Value.substLifetimes, BC.Value.substLifetimes]
      exact .var rfl rfl
  | tuple hv hτ hlen hcomponents ih =>
      subst hv
      subst hτ
      simp only [Value.substLifetimes, BC.Value.substLifetimes]
      exact .tuple rfl rfl (by simpa) (fun i hi => by
        have hcomponent := ih i (by simpa using hi)
        simpa only [List.getElem_map] using hcomponent)
  | mutLoanVisible hv hτ =>
      rename_i ℓ α₀ α τ_f τ_seq
      subst hv
      subst hτ
      simp only [Value.substLifetimes, BC.Value.substLifetimes]
      exact .mutLoanVisible rfl (by
        simp only [Option.map_some]
        exact congrArg (BC.Value.mutLoan (some (σ α)))
          (latestFuture_substLifetimes σ _ _).symm)
  | mutLoanHidden hv hτ =>
      /- ToBc-MutLoan-Hidden: the loan vanishes, so substitution acts on its
         latest future view alone. -/
      rename_i ℓ α₀ α τ_f τ_seq
      subst hv
      subst hτ
      simp only [Value.substLifetimes]
      exact .mutLoanHidden rfl
        (latestFuture_substLifetimes σ _ _).symm
  | mutBorrow hv hinner hτ ih =>
      subst hv
      subst hτ
      simp only [Value.substLifetimes, BC.Value.substLifetimes]
      exact .mutBorrow rfl ih rfl
  | deadMutBorrow hv hτ =>
      rename_i α τ_p τ_c v_inner
      subst hv
      subst hτ
      cases v_inner with
      | none =>
          exact .deadMutBorrow
            (α := α.map σ)
            (τ_p := τ_p.substLifetimes σ)
            (τ_c := τ_c.substLifetimes σ)
            (v_inner := none)
            (by simp [Value.substLifetimes])
            (by simp [BC.Value.substLifetimes])
      | some v =>
          exact .deadMutBorrow
            (α := α.map σ)
            (τ_p := τ_p.substLifetimes σ)
            (τ_c := τ_c.substLifetimes σ)
            (v_inner := some (v.substLifetimes σ))
            (by simp [Value.substLifetimes])
            (by simp [BC.Value.substLifetimes])
  | cyclicMutLoanVisible hv hτ =>
      rename_i ℓ α τ_f τ_seq
      subst hv
      subst hτ
      simp only [Value.substLifetimes, BC.Value.substLifetimes]
      exact .cyclicMutLoanVisible rfl
        (congrArg (BC.Value.mutLoan (α.map σ))
          (latestFuture_substLifetimes σ _ _).symm)
  | cyclicMutLoanHidden hv hτ =>
      rename_i ℓ α τ_f τ_seq
      subst hv
      subst hτ
      simp only [Value.substLifetimes]
      exact .cyclicMutLoanHidden rfl
        (latestFuture_substLifetimes σ _ _).symm
  | cyclicMutBorrow hv hτ =>
      rename_i ℓ β τ_p τ_c v_c
      subst hv
      subst hτ
      simp only [Value.substLifetimes, BC.Value.substLifetimes]
      exact .cyclicMutBorrow rfl rfl
  | virtualMutLoan hv hτ =>
      rename_i α₀ α inner τ_f τ_seq
      subst hv
      subst hτ
      simp only [Value.substLifetimes, BC.Value.substLifetimes]
      exact .virtualMutLoan rfl
        (by
          simp only [Option.map_some]
          exact congrArg (BC.Value.mutLoan (some (σ α)))
            (latestFuture_substLifetimes σ _ _).symm)
  | fakeMutLoan hv hinner hτ ih =>
      subst hv
      subst hτ
      simp only [Value.substLifetimes, BC.Value.substLifetimes]
      exact .fakeMutLoan rfl ih rfl
  | shrLoanVisible hv hinner hτ ih =>
      subst hv
      subst hτ
      simp only [Value.substLifetimes, BC.Value.substLifetimes]
      exact .shrLoanVisible rfl ih rfl
  | shrLoanHidden hv hinner hτ ih =>
      /- ToBc-SharedLoan-Hidden: BC sees no wrapper, so substitution acts on the
         inner value alone. -/
      subst hv
      subst hτ
      simp only [Value.substLifetimes]
      exact .shrLoanHidden rfl ih rfl
  | shrBorrow hv hτ =>
      subst hv
      subst hτ
      simp only [Value.substLifetimes, BC.Value.substLifetimes]
      exact .shrBorrow rfl rfl
  | deadShrBorrow hv hτ =>
      rename_i α τ_b v_inner
      subst hv
      subst hτ
      cases v_inner with
      | none =>
          exact .deadShrBorrow
            (α := α.map σ) (τ_b := τ_b.substLifetimes σ)
            (v_inner := none)
            (by simp [Value.substLifetimes])
            (by simp [BC.Value.substLifetimes])
      | some v =>
          exact .deadShrBorrow
            (α := α.map σ) (τ_b := τ_b.substLifetimes σ)
            (v_inner := some (v.substLifetimes σ))
            (by simp [Value.substLifetimes])
            (by simp [BC.Value.substLifetimes])
  | box hv hinner hτ ih =>
      subst hv
      subst hτ
      simp only [Value.substLifetimes, BC.Value.substLifetimes]
      exact .box rfl ih rfl
  | bot hv hτ =>
      rename_i v_inner τ_inner
      subst hv
      subst hτ
      cases v_inner with
      | none =>
          exact .bot (v_inner := none)
            (τ_inner := τ_inner.substLifetimes σ)
            (by simp [Value.substLifetimes])
            (by simp [BC.Value.substLifetimes])
      | some v =>
          exact .bot (v_inner := some (v.substLifetimes σ))
            (τ_inner := τ_inner.substLifetimes σ)
            (by simp [Value.substLifetimes])
            (by simp [BC.Value.substLifetimes])
  | adt hv hτ =>
      subst hv
      subst hτ
      simp only [Value.substLifetimes, BC.Value.substLifetimes]
      exact .adt rfl rfl
  | cons hv hlen htos hτ ih =>
      subst hv
      subst hτ
      simp only [Value.substLifetimes, BC.Value.substLifetimes]
      exact .cons rfl (by simpa) (fun k hk => by
        have hto := ih k (by simpa using hk)
        simpa only [List.getElem_map] using hto) rfl

private theorem Value.toBC_substLifetimes
    (σ : Lifetime → Lifetime) (v : Value) (hv : v.ConsIndexed) :
    (v.substLifetimes σ).toBC = v.toBC.substLifetimes σ :=
  (ToBC.total (v := v) hv |>.substLifetimes σ).toBC_eq

private theorem bindingsToBC_substLifetimes
    (σ : Lifetime → Lifetime) (bindings : List (TypedBinder × Value))
    (hbindings : ∀ p ∈ bindings, p.2.ConsIndexed) :
    bindingsToBC
        (bindings.map (fun (b, v) =>
          (substTypedBinderLifetimes σ b, v.substLifetimes σ))) =
      (bindingsToBC bindings).map
        (fun (x, τ) => (x, τ.substLifetimes σ)) := by
  induction bindings with
  | nil => rfl
  | cons p bindings ih =>
      obtain ⟨b, v⟩ := p
      have hhead : v.ConsIndexed := hbindings _ (List.mem_cons_self ..)
      have htail : ∀ q ∈ bindings, q.2.ConsIndexed :=
        fun q hq => hbindings q (List.mem_cons_of_mem _ hq)
      have ihTail := ih htail
      obtain ⟨binder, ty⟩ := b
      cases binder with
      | anon =>
          simpa [bindingsToBC, substTypedBinderLifetimes,
            Value.toBC_substLifetimes σ v hhead] using ihTail
      | named x =>
          simpa [bindingsToBC, substTypedBinderLifetimes,
            Value.toBC_substLifetimes σ v hhead] using
            congrArg (List.cons (x,
              BC.Value.substLifetimes σ v.toBC)) ihTail

theorem Env.toBC_substLifetimes
    (σ : Lifetime → Lifetime) (Ω : Env)
    (hΩ : ∀ p ∈ Ω.bindings, p.2.ConsIndexed) :
    (Ω.substLifetimes σ).toBC =
      Ω.toBC.substLifetimes σ := by
  cases Ω with
  | mk bindings =>
      apply congrArg BC.Env.mk
      exact bindingsToBC_substLifetimes σ bindings hΩ

/-- **The reverse direction, for a lifetime in the image of `σ`.** A lifetime
    `σ` produces is dead in the substituted context only if its preimages were
    dead already. This is what transports the strict mode's "no dead shared
    loan" condition, which — unlike everything else in `Value.WellFormed` —
    reads deadness *negatively*.

    The `LftLe` motive has to record that the *right* endpoint is in the image
    as well, or fall back on the left one being dead: `Lft-Trans` may route
    through a lifetime outside the image, and `Lft-Dead-Le` may leave the image
    outright.

    `Lft-Assum` is the one place that used to consume injectivity to conclude
    `x = c.shorter`; `LftSubstCompat.lftLe` gives `Γ ⊢ x ≤ c.shorter` instead,
    which composes with the stored constraint just as well. -/
private theorem BC.LftDead.substLifetimesTight_inv
    {σ : Lifetime → Lifetime} {Γ : BC.LftCtx}
    (hcompat : LftSubstCompat σ Γ)
    {α : Option Lifetime}
    (h : BC.LftDead (BC.LftCtx.substLifetimesTight σ Γ) (α.map σ)) :
    BC.LftDead Γ α := by
  have key := BC.LftDead.rec
    (motive_1 := fun a b
        (_ : BC.LftLe (BC.LftCtx.substLifetimesTight σ Γ) a b) =>
      ∀ x : Option Lifetime, a = x.map σ →
        (∃ y : Option Lifetime, b = y.map σ ∧ BC.LftLe Γ x y) ∨ BC.LftDead Γ x)
    (motive_2 := fun a
        (_ : BC.LftDead (BC.LftCtx.substLifetimesTight σ Γ) a) =>
      ∀ x : Option Lifetime, a = x.map σ → BC.LftDead Γ x)
    (fun heq x hx => Or.inl ⟨x, heq ▸ hx, .refl rfl⟩)
    (fun {a b} hmem x hx => by
      obtain ⟨c, hc, hceq⟩ := hmem
      have ha : a = σ c.shorter := by
        simpa [BC.LftConstraint.substLifetimes] using
          congrArg BC.LftConstraint.shorter hceq.symm
      have hb : b = σ c.longer := by
        simpa [BC.LftConstraint.substLifetimes] using
          congrArg BC.LftConstraint.longer hceq.symm
      cases x with
      | none => simp at hx
      | some x =>
          have hxσ : σ x = σ c.shorter := by
            simpa [ha] using hx.symm
          exact Or.inl ⟨some c.longer, by simp [hb],
            .trans (hcompat.lftLe x c.shorter hxσ) (.assum hc)⟩)
    (fun _ _ ih₀ ih₁ x hx => by
      rcases ih₀ x hx with ⟨y, hy, hxy⟩ | hdead
      · rcases ih₁ y hy with ⟨z, hz, hyz⟩ | hdeadY
        · exact Or.inl ⟨z, hz, .trans hxy hyz⟩
        · exact Or.inr (.leDead hdeadY hxy)
      · exact Or.inr hdead)
    (fun _ ih x hx => Or.inr (ih x hx))
    (fun {a} hnot x hx => by
      cases x with
      | none => simp at hx
      | some x =>
          have hax : a = σ x := by simpa using hx
          subst hax
          exact .mem (fun hlive =>
            hnot (BC.LftLive.substLifetimesTight hcompat hlive)))
    (fun x hx => by
      cases x with
      | none => exact .empty
      | some x => simp at hx)
    (fun _ _ ihdead ihle x hx => by
      rcases ihle x hx with ⟨y, hy, hxy⟩ | hdead
      · exact .leDead (ihdead y hy) hxy
      · exact hdead)
    h
  exact key α rfl

private theorem LftCtxWellFormed.substLifetimesTight
    {σ : Lifetime → Lifetime} {Γ : BC.LftCtx}
    (h : LftCtxWellFormed Γ) (hcompat : LftSubstCompat σ Γ) :
    LftCtxWellFormed (BC.LftCtx.substLifetimesTight σ Γ) := by
  constructor
  · exact fun _ hx => hx.2
  · intro α β hα hle
    obtain ⟨⟨α₀, hα₀, hσα₀⟩, _⟩ := hα
    subst α
    let Alive : Option Lifetime → Prop
      | none => False
      | some γ =>
          ∃ γ₀, BC.LftLive Γ γ₀ ∧ σ γ₀ = γ
    let PLe := fun a b
        (_ : BC.LftLe (BC.LftCtx.substLifetimesTight σ Γ) a b) =>
      Alive a → Alive b
    let PDead := fun a
        (_ : BC.LftDead (BC.LftCtx.substLifetimesTight σ Γ) a) =>
      Alive a → False
    have hmain : PLe (some (σ α₀)) (some β) hle :=
      @BC.LftLe.rec (BC.LftCtx.substLifetimesTight σ Γ) PLe PDead
      (fun heq ha => by simpa [heq] using ha)
      (fun hmem ha => by
        obtain ⟨c, hc, hconstraint⟩ := hmem
        obtain ⟨δ, ε⟩ := c
        simp only [BC.LftConstraint.substLifetimes,
          BC.LftConstraint.mk.injEq] at hconstraint
        obtain ⟨haδ, hbε⟩ := hconstraint
        simp only [Alive] at ha ⊢
        obtain ⟨γ, hγ, hσγ⟩ := ha
        have hδlive : BC.LftLive Γ δ :=
          h.2 γ δ hγ (hcompat.lftLe γ δ (hσγ.trans haδ.symm))
        exact ⟨ε, h.2 δ ε hδlive (.assum hc), hbε⟩)
      (fun _ _ ih₀ ih₁ ha => ih₁ (ih₀ ha))
      (fun _ ihdead ha => (ihdead ha).elim)
      (fun hnot ha => by
        obtain ⟨γ₀, hγ₀, hσγ₀⟩ := ha
        exact hnot (hσγ₀ ▸
          BC.LftLive.substLifetimesTight hcompat hγ₀))
      (fun ha => ha)
      (fun _ _ ihdead ihle ha => ihdead (ihle ha))
      (some (σ α₀)) (some β) hle
    obtain ⟨β₀, hβ₀, hσβ₀⟩ := hmain ⟨α₀, hα₀, rfl⟩
    exact hσβ₀ ▸ BC.LftLive.substLifetimesTight hcompat hβ₀

private theorem BC.Compat.substLifetimes
    (σ : Lifetime → Lifetime) {τ τ' : BC.Value}
    (h : BC.Compat D τ τ') :
    BC.Compat D (τ.substLifetimes σ) (τ'.substLifetimes σ) := by
  induction h with
  | refl h => subst h; exact .refl rfl
  | symm _ ih => exact .symm ih
  | trans _ _ ih₀ ih₁ => exact .trans ih₀ ih₁
  | tuple h₀ h₁ hlen hcomponents ih =>
      subst_vars
      simp only [BC.Value.substLifetimes]
      exact .tuple rfl rfl (by simpa) (fun i hi => by
        have hcomponent := ih i (by simpa using hi)
        simpa only [List.getElem_map] using hcomponent)
  | mutBorrow h₀ h₁ _ _ ih₀ ih₁ =>
      subst_vars
      simp only [BC.Value.substLifetimes]
      exact .mutBorrow rfl rfl ih₀ ih₁
  | shrBorrow h₀ h₁ _ ih =>
      subst_vars
      simp only [BC.Value.substLifetimes]
      exact .shrBorrow rfl rfl ih
  | box h₀ h₁ _ ih =>
      subst_vars
      simp only [BC.Value.substLifetimes]
      exact .box rfl rfl ih
  | mutLoan h₀ _ ih =>
      subst_vars
      simp only [BC.Value.substLifetimes]
      exact .mutLoan rfl ih
  | shrLoan h₀ _ ih =>
      subst_vars
      simp only [BC.Value.substLifetimes]
      exact .shrLoan rfl ih
  | bot h₀ _ ih =>
      subst_vars
      simp only [BC.Value.substLifetimes]
      exact .bot rfl ih
  | adt h₀ h₁ hlenα hlen hargs ih =>
      subst_vars
      simp only [BC.Value.substLifetimes]
      exact .adt rfl rfl (by simpa) (by simpa) (fun j hj => by
        have harg := ih j (by simpa using hj)
        simpa only [List.getElem_map] using harg)
  | consAdt h₀ h₁ hadt hn hτf hlenυ hfields ihadt ihfields =>
      subst_vars
      simp only [BC.Value.substLifetimes] at ihadt ⊢
      exact .consAdt rfl rfl ihadt hn
        (BC.TypeDecl.fieldTypes_substLifetimes (σ := σ) rfl)
        (by simpa) (fun k hk => by
          have hfield := ihfields k (by simpa using hk)
          simpa only [List.getElem_map] using hfield)

/-- Renaming lifetimes preserves BC well-formedness: the predicate only
    constrains type variables, declared arities and the compatibility of the
    types a value stores, none of which a lifetime renaming can disturb. -/
private theorem BC.Value.WellFormed.substLifetimes {Δ : BC.TyVarCtx}
    (σ : Lifetime → Lifetime) {τ : BC.Value}
    (h : BC.Value.WellFormed D Δ τ) :
    BC.Value.WellFormed D Δ (τ.substLifetimes σ) := by
  have key : ∀ n, ∀ {τ : BC.Value}, BC.Value.WellFormed D Δ τ →
      sizeOf τ < n → BC.Value.WellFormed D Δ (τ.substLifetimes σ) := by
    intro n
    induction n with
    | zero => intro τ _ hsize; omega
    | succ n ih =>
        intro τ h hsize
        have listKey : ∀ (τs : List BC.Value),
            (∀ υ ∈ τs, BC.Value.WellFormed D Δ υ) →
            sizeOf τs < n + 1 →
            ∀ υ ∈ τs.map (BC.Value.substLifetimes σ),
              BC.Value.WellFormed D Δ υ := by
          intro τs hall hsz υ hυ
          obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hυ
          have hmem := List.sizeOf_lt_of_mem hw
          exact ih (hall w hw) (by omega)
        cases τ with
        | lit l => simp only [BC.Value.substLifetimes]; trivial
        | var name =>
            simpa only [BC.Value.substLifetimes,
              BC.Value.WellFormed.var_iff] using h
        | tuple τs =>
            simp only [BC.Value.substLifetimes,
              BC.Value.WellFormed.tuple_iff] at h ⊢
            exact listKey τs h (by
              simp only [BC.Value.tuple.sizeOf_spec] at hsize; omega)
        | mutBorrow α τ_p τ_c =>
            simp only [BC.Value.substLifetimes,
              BC.Value.WellFormed.mutBorrow_iff] at h ⊢
            exact ⟨BC.Compat.substLifetimes σ h.1,
              ih h.2.1 (by
                simp only [BC.Value.mutBorrow.sizeOf_spec] at hsize; omega),
              ih h.2.2 (by
                simp only [BC.Value.mutBorrow.sizeOf_spec] at hsize; omega)⟩
        | shrBorrow α τ_b =>
            simp only [BC.Value.substLifetimes,
              BC.Value.WellFormed.shrBorrow_iff] at h ⊢
            exact ih h (by
              simp only [BC.Value.shrBorrow.sizeOf_spec] at hsize; omega)
        | mutLoan α τ_i =>
            simp only [BC.Value.substLifetimes,
              BC.Value.WellFormed.mutLoan_iff] at h ⊢
            exact ih h (by
              simp only [BC.Value.mutLoan.sizeOf_spec] at hsize; omega)
        | shrLoan α τ_i =>
            simp only [BC.Value.substLifetimes,
              BC.Value.WellFormed.shrLoan_iff] at h ⊢
            exact ih h (by
              simp only [BC.Value.shrLoan.sizeOf_spec] at hsize; omega)
        | box τ_i =>
            simp only [BC.Value.substLifetimes,
              BC.Value.WellFormed.box_iff] at h ⊢
            exact ih h (by
              simp only [BC.Value.box.sizeOf_spec] at hsize; omega)
        | bot τ_i =>
            simp only [BC.Value.substLifetimes,
              BC.Value.WellFormed.bot_iff] at h ⊢
            exact ih h (by
              simp only [BC.Value.bot.sizeOf_spec] at hsize; omega)
        | adt T αs τs =>
            obtain ⟨⟨hmem, hlenα, hlenτ⟩, hargs⟩ :=
              BC.Value.WellFormed.adt_iff.mp h
            simp only [BC.Value.substLifetimes]
            refine BC.Value.WellFormed.adt_iff.mpr
              ⟨⟨hmem, by simpa using hlenα, by simpa using hlenτ⟩, ?_⟩
            exact listKey τs hargs (by
              simp only [BC.Value.adt.sizeOf_spec] at hsize; omega)
        | cons T m αs τs υs =>
            obtain ⟨hadt, ⟨hm, hlenf, hcompat⟩, hυs⟩ :=
              BC.Value.WellFormed.cons_iff.mp h
            obtain ⟨⟨hmem, hlenα, hlenτ⟩, hargs⟩ :=
              BC.Value.WellFormed.adt_iff.mp hadt
            have hfields :
                (D.lookup T).fieldTypes m
                    (αs.map (fun α => α.map σ))
                    (τs.map (BC.Value.substLifetimes σ)) =
                  ((D.lookup T).fieldTypes m αs τs).map
                    (BC.Value.substLifetimes σ) :=
              BC.TypeDecl.fieldTypes_substLifetimes (σ := σ) rfl
            simp only [BC.Value.substLifetimes]
            refine BC.Value.WellFormed.cons_iff.mpr
              ⟨BC.Value.WellFormed.adt_iff.mpr
                  ⟨⟨hmem, by simpa using hlenα, by simpa using hlenτ⟩,
                    listKey τs hargs (by
                      simp only [BC.Value.cons.sizeOf_spec] at hsize
                      omega)⟩,
                ⟨hm, ?_, ?_⟩, ?_⟩
            · rw [hfields]; simpa using hlenf
            · intro k hk hk'
              have hkk : k < ((D.lookup T).fieldTypes m αs τs).length := by
                have := hfields ▸ hk
                simpa using this
              have hkυ : k < υs.length := by simpa using hk'
              rw [List.getElem_of_eq hfields hk]
              simp only [List.getElem_map]
              exact BC.Compat.substLifetimes σ (hcompat k hkk hkυ)
            · exact listKey υs hυs (by
                simp only [BC.Value.cons.sizeOf_spec] at hsize; omega)
  exact key (sizeOf τ + 1) h (Nat.lt_succ_self _)

private theorem BC.SharedSubtype.substLifetimes {Δ : TyVarCtx}
    (σ : Lifetime → Lifetime)
    {Γ : BC.LftCtx} {τ τ' : BC.Value}
    (h : BC.SharedSubtype D Δ.toBC Γ τ τ') :
    BC.SharedSubtype D Δ.toBC (BC.LftCtx.substLifetimesTight σ Γ)
      (τ.substLifetimes σ) (τ'.substLifetimes σ) := by
  induction h using BC.SharedSubtype.rec
    (motive_2 := fun Γ p τ τ' _ =>
      BC.SharedSubtypeV D Δ.toBC (BC.LftCtx.substLifetimesTight σ Γ) p
        (τ.substLifetimes σ) (τ'.substLifetimes σ)) with
  | refl heq =>
      subst_vars
      exact .refl rfl
  | mutBorrow h₀ h₁ hle hc _ ih =>
      subst_vars
      simp only [BC.Value.substLifetimes]
      exact .mutBorrow rfl rfl
        (BC.LftLe.substLifetimesTight σ hle)
        (BC.Compat.substLifetimes σ hc) ih
  | shrBorrow h₀ h₁ hle _ ih =>
      subst_vars
      simp only [BC.Value.substLifetimes]
      exact .shrBorrow rfl rfl
        (BC.LftLe.substLifetimesTight σ hle) ih
  | mutLoan h₀ h₁ hle _ ih =>
      subst_vars
      simp only [BC.Value.substLifetimes]
      exact .mutLoan rfl rfl
        (BC.LftLe.substLifetimesTight σ hle) ih
  | shrLoan h₀ h₁ _ ih =>
      subst_vars
      simp only [BC.Value.substLifetimes]
      exact .shrLoan rfl rfl ih
  | box h₀ h₁ _ ih =>
      subst_vars
      simp only [BC.Value.substLifetimes]
      exact .box rfl rfl ih
  | tuple h₀ h₁ hlen hcomponents ih =>
      subst_vars
      simp only [BC.Value.substLifetimes]
      exact .tuple rfl rfl (by simpa) (fun i hi => by
        have hcomponent := ih i (by simpa using hi)
        simpa only [List.getElem_map] using hcomponent)
  | bot h₀ h₁ hc =>
      subst_vars
      simp only [BC.Value.substLifetimes]
      exact .bot rfl rfl (BC.Compat.substLifetimes σ hc)
  | mutBorrowDeadRight h₁ hdead hc =>
      subst_vars
      have hc' := BC.Compat.substLifetimes σ hc
      simp only [BC.Value.substLifetimes] at hc'
      simp only [BC.Value.substLifetimes]
      exact .mutBorrowDeadRight rfl
        (BC.LftDead.substLifetimesTight σ hdead)
        hc'
  | shrBorrowDeadRight h₁ hdead hc =>
      subst_vars
      have hc' := BC.Compat.substLifetimes σ hc
      simp only [BC.Value.substLifetimes] at hc'
      simp only [BC.Value.substLifetimes]
      exact .shrBorrowDeadRight rfl
        (BC.LftDead.substLifetimesTight σ hdead)
        hc'
  | mutLoanDeadLeft h₀ h₁ hdead _ ih =>
      subst_vars
      simp only [BC.Value.substLifetimes]
      exact .mutLoanDeadLeft rfl rfl
        (BC.LftDead.substLifetimesTight σ hdead) ih
  | shrLoanLeft h₀ h₁ _ ih =>
      subst_vars
      simp only [BC.Value.substLifetimes]
      exact .shrLoanLeft rfl rfl ih
  | mutLoanRight h₀ h₁ _ ih =>
      subst_vars
      rw [BC.LftCtx.substLifetimesTight_kill σ] at ih
      simp only [BC.Value.substLifetimes]
      exact .mutLoanRight rfl rfl ih
  | shrLoanRight h₀ h₁ _ ih =>
      subst_vars
      simp only [BC.Value.substLifetimes]
      exact .shrLoanRight rfl rfl ih
  | adt h₀ h₁ hlenα hlfts hlenτ _ ih =>
      subst_vars
      simp only [BC.Value.substLifetimes]
      refine .adt rfl rfl (by simpa)
        (fun i hi => ?_) (by simpa) (fun j hj => ?_)
      · have hlft := hlfts i (by simpa using hi)
        simpa only [List.getElem_map] using
          BC.LftComp.substLifetimesTight σ hlft
      · have harg := ih j (by simpa using hj)
        simpa only [List.getElem_map] using harg
  | cons h₀ h₁ _ hlenυ _ ihadt ihυ =>
      subst_vars
      simp only [BC.Value.substLifetimes]
      refine .cons rfl rfl ?_ (by simpa) (fun k hk => ?_)
      · simpa only [BC.Value.substLifetimes] using ihadt
      · have hfield := ihυ k (by simpa using hk)
        simpa only [List.getElem_map] using hfield
  | consAdt h₀ h₁ _ hn hfields hlenυ hsubs ihadt ihυ =>
      subst h₀; subst h₁
      simp only [BC.Value.substLifetimes]
      refine .consAdt rfl rfl ?_ hn
        (BC.TypeDecl.fieldTypes_substLifetimes (σ := σ) hfields)
        (by simpa) (fun k hk => ?_)
      · simpa only [BC.Value.substLifetimes] using ihadt
      · have hfield := ihυ k (by simpa using hk)
        simpa only [List.getElem_map] using hfield
  | adtStruct h₀ h₁ hone _ hfields hlenυ hsubs ihadt ihυ =>
      subst h₀; subst h₁
      simp only [BC.Value.substLifetimes]
      refine .adtStruct rfl rfl hone ?_
        (BC.TypeDecl.fieldTypes_substLifetimes (σ := σ) hfields)
        (by simpa) (fun k hk => ?_)
      · simpa only [BC.Value.substLifetimes] using ihadt
      · have hfield := ihυ k (by simpa using hk)
        simpa only [List.getElem_map] using hfield
  | covariant _ ih => exact .covariant ih
  | contravariant _ ih => exact .contravariant ih
  | invariant _ _ ih ih' => exact .invariant ih ih'

/-- `Subtype`, `SubtypeV` and `Forgettable` are mutually inductive, so this is a
    *structural* induction on the derivation. A `sizeOf`-based measure would not
    do: `Subtype-Cons-Adt` and `Subtype-Adt-Struct` compare the field values
    against the instantiated declared field types, whose size comes from `𝒟` and
    is unrelated to either compared value.

    The recursor is applied positionally (rather than through `induction … with`)
    because `Subtype` and `Forgettable` share constructor names, which `with`
    rejects as duplicate alternatives. -/
private theorem BC.AdtLftForgettable.substLifetimes
    (σ : Lifetime → Lifetime)
    {Γ : BC.LftCtx} {T : String} {αs : List (Option Lifetime)}
    (h : BC.AdtLftForgettable D Γ T αs) :
    BC.AdtLftForgettable D (BC.LftCtx.substLifetimesTight σ Γ) T
      (αs.map (fun α => α.map σ)) := by
  obtain ⟨αs', hlen, hcomp, hcons⟩ := h
  refine ⟨αs'.map (fun α => α.map σ), by simpa only [List.length_map],
    fun i hi => ?_, fun c hc => ?_⟩
  · simp only [List.length_map] at hi
    simpa only [List.getElem_map] using
      BC.LftComp.substLifetimesTight σ (hcomp i hi)
  · simpa only [← BC.TypeDecl.lftArg_map (f := fun α => α.map σ) rfl] using
      BC.LftLe.substLifetimesTight σ (hcons c hc)

private theorem BC.substLifetimesBoth {Δ : TyVarCtx}
    (σ : Lifetime → Lifetime)
    {Γ : BC.LftCtx} {Α : BC.LftSet} {τ τ' : BC.Value}
    (h : BC.Subtype D Δ.toBC Γ Α τ τ') :
    BC.Subtype D Δ.toBC (BC.LftCtx.substLifetimesTight σ Γ)
      (Α.image (Option.map σ))
      (τ.substLifetimes σ) (τ'.substLifetimes σ) := by
  refine BC.Subtype.rec
    (motive_1 := fun Γ Α τ τ' _ =>
      BC.Subtype D Δ.toBC (BC.LftCtx.substLifetimesTight σ Γ)
        (Α.image (Option.map σ))
        (τ.substLifetimes σ) (τ'.substLifetimes σ))
    (motive_2 := fun Γ p τ τ' _ =>
      BC.SubtypeV D Δ.toBC (BC.LftCtx.substLifetimesTight σ Γ) p
        (τ.substLifetimes σ) (τ'.substLifetimes σ))
    (motive_3 := fun Γ Α inside τ _ =>
      BC.Forgettable D Δ.toBC (BC.LftCtx.substLifetimesTight σ Γ)
        (Α.image (Option.map σ)) inside (τ.substLifetimes σ))
    ?refl ?transRule ?mutBorrow ?shrBorrow ?mutLoan ?shrLoan ?shrLoanSubsumed
    ?box ?tuple ?bot
    ?mutBorrowDeadRight ?shrBorrowDeadRight ?mutLoanDeadLeft ?shrLoanDeadLeft
    ?mutLoanRight ?mutLoanSame ?shrLoanRight ?adt ?cons ?consAdt ?adtStruct
    ?covariant ?contravariant ?invariant
    ?fvar ?fbox ?ftuple ?flit ?fmutBorrow ?fshrBorrow
    ?fmutLoan ?fshrLoan ?fadt ?fcons ?fstruct ?fbot h
  case refl =>
      intros
      rename_i h₀
      subst h₀
      exact .refl rfl
  case transRule =>
      intros
      rename_i ih₀ ih₁
      exact .transRule ih₀ ih₁
  case mutBorrow =>
      intros
      rename_i h₀ h₁ hle _ _ ihp ihc
      subst h₀
      subst h₁
      simp only [Finset.image_empty] at ihp ihc
      simp only [BC.Value.substLifetimes]
      exact .mutBorrow rfl rfl
        (BC.LftLe.substLifetimesTight σ hle) ihp ihc
  case shrBorrow =>
      intros
      rename_i h₀ h₁ hle hshared
      subst h₀
      subst h₁
      simp only [BC.Value.substLifetimes]
      exact .shrBorrow rfl rfl
        (BC.LftLe.substLifetimesTight σ hle)
        (BC.SharedSubtype.substLifetimes σ hshared)
  case mutLoan =>
      intros
      rename_i h₀ h₁ hle _ ih
      subst h₀
      subst h₁
      simp only [BC.Value.substLifetimes]
      exact .mutLoan rfl rfl
        (BC.LftLe.substLifetimesTight σ hle) ih
  case shrLoan =>
      intros
      rename_i h₀ h₁ hle _ ih
      subst h₀
      subst h₁
      simp only [Finset.image_insert] at ih
      simp only [BC.Value.substLifetimes]
      exact .shrLoan rfl rfl
        (BC.LftLe.substLifetimesTight σ hle) ih
  case shrLoanSubsumed =>
      /- Subtype-SharedLoan-Subsumed: the witness `β ∈ Α` travels into the
         renamed index by `Finset.mem_image_of_mem`. -/
      intros
      rename_i h₀ h₁ hmem hle _ ih
      subst h₀
      subst h₁
      simp only [BC.Value.substLifetimes]
      exact .shrLoanSubsumed rfl rfl
        (Finset.mem_image_of_mem (Option.map σ) hmem)
        (BC.LftLe.substLifetimesTight σ hle) ih
  case box =>
      intros
      rename_i h₀ h₁ _ ih
      subst h₀
      subst h₁
      simp only [BC.Value.substLifetimes]
      exact .box rfl rfl ih
  case tuple =>
      intros
      rename_i τs τs' h₀ h₁ hlen _ ih
      subst h₀
      subst h₁
      simp only [BC.Value.substLifetimes]
      exact .tuple rfl rfl (by simpa) (fun i hi => by
        have hcomponent := ih i (by simpa using hi)
        simpa only [List.getElem_map] using hcomponent)
  case bot =>
      intros
      rename_i h₀ h₁ _ hc ih
      subst h₀
      subst h₁
      simp only [BC.Value.substLifetimes]
      exact .bot rfl rfl ih (BC.Compat.substLifetimes σ hc)
  case mutBorrowDeadRight =>
      intros
      rename_i h₁ hdead _ hp hc ih
      subst h₁
      have hp' := BC.Compat.substLifetimes σ hp
      have hc' := BC.Compat.substLifetimes σ hc
      simp only [BC.Value.substLifetimes] at hp' hc'
      simp only [BC.Value.substLifetimes]
      exact .mutBorrowDeadRight rfl
        (BC.LftDead.substLifetimesTight σ hdead) ih hp' hc'
  case shrBorrowDeadRight =>
      intros
      rename_i h₁ hdead _ hc ih
      subst h₁
      have hc' := BC.Compat.substLifetimes σ hc
      simp only [BC.Value.substLifetimes] at hc'
      simp only [BC.Value.substLifetimes]
      exact .shrBorrowDeadRight rfl
        (BC.LftDead.substLifetimesTight σ hdead) ih hc'
  case mutLoanDeadLeft =>
      intros
      rename_i h₀ h₁ hdead _ ih
      subst h₀
      subst h₁
      simp only [BC.Value.substLifetimes]
      exact .mutLoanDeadLeft rfl rfl
        (BC.LftDead.substLifetimesTight σ hdead) ih
  case shrLoanDeadLeft =>
      intros
      rename_i h₀ h₁ hdead _ ih
      subst h₀
      subst h₁
      simp only [BC.Value.substLifetimes]
      exact .shrLoanDeadLeft rfl rfl
        (BC.LftDead.substLifetimesTight σ hdead) ih
  case mutLoanRight =>
      intros
      rename_i h₀ h₁ _ _ ihinner ihforget
      subst h₀
      subst h₁
      rw [BC.LftCtx.substLifetimesTight_kill σ] at ihinner
      simp only [BC.Value.substLifetimes]
      exact .mutLoanRight rfl rfl ihinner ihforget
  case mutLoanSame =>
      intros
      rename_i h₀ h₁ _ ih
      subst h₀
      subst h₁
      simp only [BC.Value.substLifetimes]
      exact .mutLoanSame rfl rfl ih
  case shrLoanRight =>
      intros
      rename_i h₀ h₁ _ ih
      subst h₀
      subst h₁
      simp only [Finset.image_insert] at ih
      simp only [BC.Value.substLifetimes]
      exact .shrLoanRight rfl rfl ih
  case adt =>
      intros
      rename_i h₀ h₁ hlenα hlfts hlenτ _ ih
      subst h₀
      subst h₁
      simp only [BC.Value.substLifetimes]
      refine .adt rfl rfl (by simpa)
        (fun i hi => ?_) (by simpa) (fun j hj => ?_)
      · have hlft := hlfts i (by simpa using hi)
        simpa only [List.getElem_map] using
          BC.LftComp.substLifetimesTight σ hlft
      · have harg := ih j (by simpa using hj)
        simpa only [List.getElem_map] using harg
  case cons =>
      intros
      rename_i h₀ h₁ _ hlenυ _ ihadt ihυ
      subst h₀
      subst h₁
      simp only [BC.Value.substLifetimes]
      refine .cons rfl rfl ?_ (by simpa) (fun k hk => ?_)
      · simpa only [BC.Value.substLifetimes] using ihadt
      · have hfield := ihυ k (by simpa using hk)
        simpa only [List.getElem_map] using hfield
  case consAdt =>
      intros
      rename_i h₀ h₁ _ hn hfields hlenυ _ ihadt ihυ
      subst h₀
      subst h₁
      simp only [BC.Value.substLifetimes]
      refine .consAdt rfl rfl ?_ hn
        (BC.TypeDecl.fieldTypes_substLifetimes (σ := σ) hfields)
        (by simpa) (fun k hk => ?_)
      · simpa only [BC.Value.substLifetimes] using ihadt
      · have hfield := ihυ k (by simpa using hk)
        simpa only [List.getElem_map] using hfield
  case adtStruct =>
      intros
      rename_i h₀ h₁ hone _ hfields hlenυ _ ihadt ihυ
      subst h₀
      subst h₁
      simp only [BC.Value.substLifetimes]
      refine .adtStruct rfl rfl hone ?_
        (BC.TypeDecl.fieldTypes_substLifetimes (σ := σ) hfields)
        (by simpa) (fun k hk => ?_)
      · simpa only [BC.Value.substLifetimes] using ihadt
      · have hfield := ihυ k (by simpa using hk)
        simpa only [List.getElem_map] using hfield
  case covariant =>
      intros
      rename_i ih
      exact .covariant ih
  case contravariant =>
      intros
      rename_i ih
      exact .contravariant ih
  case invariant =>
      intros
      rename_i ih ih'
      exact .invariant ih ih'
  case fvar =>
      intros
      rename_i hτ hconstraint hmono
      subst hτ
      simp only [BC.Value.substLifetimes]
      exact .var rfl hconstraint hmono
  case fbox =>
      intros
      rename_i hτ _ ih
      subst hτ
      simp only [BC.Value.substLifetimes]
      exact .box rfl ih
  case ftuple =>
      intros
      rename_i hτ _ ih
      subst hτ
      simp only [BC.Value.substLifetimes]
      exact .tuple rfl (fun i hi => by
        have hcomponent := ih i (by simpa using hi)
        simpa only [List.getElem_map] using hcomponent)
  case flit =>
      intros
      rename_i hτ
      subst hτ
      simp only [BC.Value.substLifetimes]
      exact .lit rfl
  case fmutBorrow =>
      intros
      rename_i hτ _ _ ihsub ihinner
      subst hτ
      rw [BC.LftCtx.substLifetimesTight_kill σ] at ihsub
      simp only [Finset.image_empty] at ihsub ihinner
      simp only [BC.Value.substLifetimes]
      exact .mutBorrow rfl ihsub ihinner
  case fshrBorrow =>
      intros
      rename_i hτ
      subst hτ
      simp only [BC.Value.substLifetimes]
      exact .shrBorrow rfl
  case fmutLoan =>
      intros
      rename_i hτ _ hallow ih
      subst hτ
      simp only [BC.Value.substLifetimes]
      exact .mutLoan rfl ih
        (hallow.imp_right (BC.LftDead.substLifetimesTight σ))
  case fshrLoan =>
      /- Forgettable-SharedLoan's third disjunct travels with the index: the
         subsuming lifetime `γ ∈ Α` becomes `γ.map σ ∈ Α.image (Option.map σ)`. -/
      intros
      rename_i hτ _ hallow ih
      subst hτ
      simp only [BC.Value.substLifetimes]
      refine .shrLoan rfl ih ?_
      rcases hallow with hin | hdead | ⟨γ, hγ, hle⟩
      · exact Or.inl hin
      · exact Or.inr (Or.inl (BC.LftDead.substLifetimesTight σ hdead))
      · exact Or.inr (Or.inr
          ⟨γ.map σ, Finset.mem_image_of_mem (Option.map σ) hγ,
            BC.LftLe.substLifetimesTight σ hle⟩)
  case fadt =>
      intros
      rename_i hτ hlenα hlenτ hforget hCinside hlft _ ih
      subst hτ
      simp only [BC.Value.substLifetimes]
      refine .adt rfl (by simpa only [List.length_map] using hlenα)
        (by simpa only [List.length_map] using hlenτ) hforget hCinside
        (BC.AdtLftForgettable.substLifetimes σ hlft)
        (fun j hj inside_j hC => ?_)
      have harg := ih j (by simpa using hj) inside_j hC
      simp only [Finset.image_empty] at harg
      simpa only [List.getElem_map] using harg
  case fstruct =>
      intros
      rename_i hτ hlenα hlenτ hone hτf _ ih
      subst hτ
      simp only [BC.Value.substLifetimes]
      refine .struct rfl (by simpa only [List.length_map] using hlenα)
        (by simpa only [List.length_map] using hlenτ) hone
        (BC.TypeDecl.fieldTypes_substLifetimes (σ := σ) hτf) (fun k hk => ?_)
      have hfield := ih k (by simpa using hk)
      simpa only [List.getElem_map] using hfield
  case fcons =>
      intros
      rename_i hτ hlenα hlenτ hn hlenυ _ ih
      subst hτ
      simp only [BC.Value.substLifetimes]
      refine .cons rfl (by simpa only [List.length_map] using hlenα)
        (by simpa only [List.length_map] using hlenτ) hn
        (by simpa only [List.length_map] using hlenυ) (fun k hk => ?_)
      have hfield := ih k (by simpa using hk)
      simpa only [List.getElem_map] using hfield
  case fbot =>
      intros
      rename_i hτ
      subst hτ
      simp only [BC.Value.substLifetimes]
      exact .bot rfl

private theorem BC.Subtype.substLifetimes {Δ : TyVarCtx}
    (σ : Lifetime → Lifetime)
    {Γ : BC.LftCtx} {Α : BC.LftSet} {τ τ' : BC.Value}
    (h : BC.Subtype D Δ.toBC Γ Α τ τ') :
    BC.Subtype D Δ.toBC (BC.LftCtx.substLifetimesTight σ Γ)
      (Α.image (Option.map σ))
      (τ.substLifetimes σ) (τ'.substLifetimes σ) :=
  BC.substLifetimesBoth σ h

private theorem BC.Forgettable.substLifetimes {Δ : TyVarCtx}
    (σ : Lifetime → Lifetime)
    {Γ : BC.LftCtx} {Α : BC.LftSet} {inside : Bool}
    {τ : BC.Value} (h : BC.Forgettable D Δ.toBC Γ Α inside τ) :
    BC.Forgettable D Δ.toBC (BC.LftCtx.substLifetimesTight σ Γ)
      (Α.image (Option.map σ)) inside (τ.substLifetimes σ) := by
  refine BC.Forgettable.rec
    (motive_1 := fun _ _ _ _ _ => True)
    (motive_2 := fun _ _ _ _ _ => True)
    (motive_3 := fun Γ Α inside τ _ =>
      BC.Forgettable D Δ.toBC (BC.LftCtx.substLifetimesTight σ Γ)
        (Α.image (Option.map σ)) inside (τ.substLifetimes σ))
    ?refl ?transRule ?mutBorrow ?shrBorrow ?mutLoan ?shrLoan ?shrLoanSubsumed
    ?box ?tuple ?bot
    ?mutBorrowDeadRight ?shrBorrowDeadRight ?mutLoanDeadLeft ?shrLoanDeadLeft
    ?mutLoanRight ?mutLoanSame ?shrLoanRight ?adt ?cons ?consAdt ?adtStruct
    ?covariant ?contravariant ?invariant
    ?fvar ?fbox ?ftuple ?flit ?fmutBorrow ?fshrBorrow
    ?fmutLoan ?fshrLoan ?fadt ?fcons ?fstruct ?fbot h
  case refl | transRule | mutBorrow | shrBorrow | mutLoan | shrLoan
  | shrLoanSubsumed
  | box | tuple | bot
  | mutBorrowDeadRight | shrBorrowDeadRight | mutLoanDeadLeft
  | shrLoanDeadLeft | mutLoanRight | mutLoanSame | shrLoanRight
  | adt | cons | consAdt | adtStruct
  | covariant | contravariant | invariant => intros; trivial
  case fvar =>
      intros
      rename_i hτ hconstraint hmono
      subst hτ
      simp only [BC.Value.substLifetimes]
      exact .var rfl hconstraint hmono
  case fbox =>
      intros
      rename_i hτ _ ih
      subst hτ
      simp only [BC.Value.substLifetimes]
      exact .box rfl ih
  case ftuple =>
      intros
      rename_i hτ _ ih
      subst hτ
      simp only [BC.Value.substLifetimes]
      exact .tuple rfl (fun i hi => by
        have hcomponent := ih i (by simpa using hi)
        simpa only [List.getElem_map] using hcomponent)
  case flit =>
      intros
      rename_i hτ
      subst hτ
      simp only [BC.Value.substLifetimes]
      exact .lit rfl
  case fmutBorrow =>
      intros
      rename_i hτ hsub _ _ ihinner
      subst hτ
      have hsub' := BC.Subtype.substLifetimes σ hsub
      rw [BC.LftCtx.substLifetimesTight_kill σ] at hsub'
      simp only [Finset.image_empty] at hsub' ihinner
      simp only [BC.Value.substLifetimes]
      exact .mutBorrow rfl hsub' ihinner
  case fshrBorrow =>
      intros
      rename_i hτ
      subst hτ
      simp only [BC.Value.substLifetimes]
      exact .shrBorrow rfl
  case fmutLoan =>
      intros
      rename_i hτ _ hallow ih
      subst hτ
      simp only [BC.Value.substLifetimes]
      exact .mutLoan rfl ih
        (hallow.imp_right (BC.LftDead.substLifetimesTight σ))
  case fshrLoan =>
      /- Forgettable-SharedLoan's third disjunct travels with the index: the
         subsuming lifetime `γ ∈ Α` becomes `γ.map σ ∈ Α.image (Option.map σ)`. -/
      intros
      rename_i hτ _ hallow ih
      subst hτ
      simp only [BC.Value.substLifetimes]
      refine .shrLoan rfl ih ?_
      rcases hallow with hin | hdead | ⟨γ, hγ, hle⟩
      · exact Or.inl hin
      · exact Or.inr (Or.inl (BC.LftDead.substLifetimesTight σ hdead))
      · exact Or.inr (Or.inr
          ⟨γ.map σ, Finset.mem_image_of_mem (Option.map σ) hγ,
            BC.LftLe.substLifetimesTight σ hle⟩)
  case fadt =>
      intros
      rename_i hτ hlenα hlenτ hforget hCinside hlft _ ih
      subst hτ
      simp only [BC.Value.substLifetimes]
      refine .adt rfl (by simpa only [List.length_map] using hlenα)
        (by simpa only [List.length_map] using hlenτ) hforget hCinside
        (BC.AdtLftForgettable.substLifetimes σ hlft)
        (fun j hj inside_j hC => ?_)
      have harg := ih j (by simpa using hj) inside_j hC
      simp only [Finset.image_empty] at harg
      simpa only [List.getElem_map] using harg
  case fstruct =>
      intros
      rename_i hτ hlenα hlenτ hone hτf _ ih
      subst hτ
      simp only [BC.Value.substLifetimes]
      refine .struct rfl (by simpa only [List.length_map] using hlenα)
        (by simpa only [List.length_map] using hlenτ) hone
        (BC.TypeDecl.fieldTypes_substLifetimes (σ := σ) hτf) (fun k hk => ?_)
      have hfield := ih k (by simpa using hk)
      simpa only [List.getElem_map] using hfield
  case fcons =>
      intros
      rename_i hτ hlenα hlenτ hn hlenυ _ ih
      subst hτ
      simp only [BC.Value.substLifetimes]
      refine .cons rfl (by simpa only [List.length_map] using hlenα)
        (by simpa only [List.length_map] using hlenτ) hn
        (by simpa only [List.length_map] using hlenυ) (fun k hk => ?_)
      have hfield := ih k (by simpa using hk)
      simpa only [List.getElem_map] using hfield
  case fbot =>
      intros
      rename_i hτ
      subst hτ
      simp only [BC.Value.substLifetimes]
      exact .bot rfl


private theorem subtypeSequence.substLifetimes {Δ : TyVarCtx}
    (σ : Lifetime → Lifetime)
    {Γ : BC.LftCtx} {Α : BC.LftSet} {τ_f : BC.Value} {τs : List BC.Value}
    (h : subtypeSequence D Δ Γ Α τ_f τs) :
    subtypeSequence D Δ (BC.LftCtx.substLifetimesTight σ Γ)
      (Α.image (Option.map σ))
      (τ_f.substLifetimes σ)
      (τs.map (BC.Value.substLifetimes σ)) := by
  induction τs generalizing τ_f with
  | nil => trivial
  | cons τ τs ih =>
      exact ⟨BC.Subtype.substLifetimes σ h.1,
        ih h.2⟩

private theorem CompatType.substLifetimes
    (σ : Lifetime → Lifetime) {v : Value} {τ : BC.Value}
    (h : CompatType D v τ) :
    CompatType D (v.substLifetimes σ) (τ.substLifetimes σ) := by
  obtain ⟨τ_v, hto, hc⟩ := h
  exact ⟨τ_v.substLifetimes σ, hto.substLifetimes σ,
    BC.Compat.substLifetimes σ hc⟩

private theorem HasType.substLifetimes {Δ : TyVarCtx}
    (σ : Lifetime → Lifetime)
    {Γ : BC.LftCtx} {Α : BC.LftSet} {v : Value} {τ : BC.Value}
    (h : HasType D Δ Γ Α v τ) :
    HasType D Δ (BC.LftCtx.substLifetimesTight σ Γ) (Α.image (Option.map σ))
      (v.substLifetimes σ) (τ.substLifetimes σ) := by
  obtain ⟨τ_v, hto, hsub⟩ := h
  exact ⟨τ_v.substLifetimes σ, hto.substLifetimes σ,
    BC.Subtype.substLifetimes σ hsub⟩

private theorem Forgettable.substLifetimes {Δ : TyVarCtx}
    (σ : Lifetime → Lifetime)
    {Γ : BC.LftCtx} {Α : BC.LftSet} {inside : Bool}
    {v : Value} (h : Forgettable D Δ Γ Α inside v) :
    Forgettable D Δ (BC.LftCtx.substLifetimesTight σ Γ) (Α.image (Option.map σ))
      inside (v.substLifetimes σ) := by
  apply Forgettable.rec (t := h)
    (motive_1 := fun _ _ _ _ _ => True)
    (motive_2 := fun Α inside v _ =>
      Forgettable D Δ (BC.LftCtx.substLifetimesTight σ Γ) (Α.image (Option.map σ))
        inside (v.substLifetimes σ))
  case refl => intros; trivial
  case transRule => intros; trivial
  case adt => intros; trivial
  case mutBorrow => intros; trivial
  case deadMutBorrow => intros; trivial
  case shrBorrow => intros; trivial
  case deadShrBorrow => intros; trivial
  case mutLoan => intros; trivial
  case virtualMutLoan => intros; trivial
  case fakeMutLoan => intros; trivial
  case virtualMutLoanDeadLeft => intros; trivial
  case fakeMutLoanDeadLeft => intros; trivial
  case shrLoan => intros; trivial
  case shrLoanDeadLeft => intros; trivial
  case box => intros; trivial
  case tuple => intros; trivial
  case bot => intros; trivial
  case botBotEmpty => intros; trivial
  case botBotValue => intros; trivial
  case mutBorrowDeadRight => intros; trivial
  case shrBorrowDeadRight => intros; trivial
  case virtualMutLoanRight => intros; trivial
  case fakeMutLoanRight => intros; trivial
  case shrLoanRight => intros; trivial
  case cyclicMutBorrow => intros; trivial
  case cyclicMutLoan => intros; trivial
  case lit =>
    intro Α inside v lv hv
    subst hv
    simp only [Value.substLifetimes]
    exact .lit rfl
  case var =>
    intro Α inside inside' v v_inner name hv hconstraint hmono
    subst hv
    simp only [Value.substLifetimes]
    exact .var rfl hconstraint hmono
  case tuple =>
    intro Α inside v vs hv hcomponents ih
    subst hv
    simp only [Value.substLifetimes]
    exact .tuple rfl (fun i hi => by
      have hcomponent := ih i (by simpa using hi)
      simpa only [List.getElem_map] using hcomponent)
  case mutBorrow =>
    intro Α inside v v_c ℓ β₀ β τ_p τ_c hv hto hsub
      _ ih
    subst hv
    have hsub' := BC.Subtype.substLifetimes σ hsub
    rw [BC.LftCtx.substLifetimesTight_kill σ] at hsub'
    simp only [Finset.image_empty] at hsub' ih
    simp only [Value.substLifetimes]
    exact .mutBorrow rfl (hto.substLifetimes σ) hsub' ih
  case deadMutBorrow =>
    intro Α inside v β τ_p τ_c v_inner hv hforget
    subst hv
    have hforget' := BC.Forgettable.substLifetimes σ hforget
    simp only [BC.Value.substLifetimes] at hforget'
    cases v_inner with
    | none =>
        simp only [Value.substLifetimes]
        exact .deadMutBorrow rfl
          hforget'
    | some w =>
        simp only [Value.substLifetimes]
        exact .deadMutBorrow rfl
          hforget'
  case mutLoan =>
    intro Α inside v vis ℓ β₀ β τ_f τs hv hforget
    subst hv
    simp only [Value.substLifetimes]
    exact .mutLoan rfl (by
      simpa [BC.Value.substLifetimes,
        latestFuture_substLifetimes] using
        BC.Forgettable.substLifetimes σ hforget)
  case cyclicMutLoan =>
    intro Α inside v vis ℓ β τ_f τs hv hforget
    subst hv
    simp only [Value.substLifetimes]
    exact .cyclicMutLoan rfl (by
      simpa [BC.Value.substLifetimes,
        latestFuture_substLifetimes] using
        BC.Forgettable.substLifetimes σ hforget)
  case cyclicMutBorrow =>
    intro Α inside v v_c ℓ β τ_p τ_c hv hsub hforgetC
    subst hv
    have hsub' := BC.Subtype.substLifetimes σ hsub
    simp only [Finset.image_empty] at hsub'
    simp only [Value.substLifetimes]
    exact .cyclicMutBorrow rfl hsub'
      (BC.Forgettable.substLifetimes σ hforgetC)
  case virtualMutLoan =>
    intro Α inside v v_inner β₀ β τ_f τs hv hforget _ ih
    subst hv
    simp only [Value.substLifetimes]
    exact .virtualMutLoan rfl (by
      simpa [BC.Value.substLifetimes,
        latestFuture_substLifetimes] using
        BC.Forgettable.substLifetimes σ hforget) ih
  case fakeMutLoan =>
    intro Α inside v v_inner β hv hallow _ ih
    subst hv
    simp only [Value.substLifetimes]
    exact .fakeMutLoan rfl
      (hallow.imp_right
        (BC.LftDead.substLifetimesTight σ)) ih
  case shrLoan =>
    /- Forgettable-SharedLoan: the subsumption disjunct travels with the index,
       as in the BC-side case. -/
    intro Α inside v v_inner vis ℓ β hv hallow _ ih
    subst hv
    simp only [Value.substLifetimes]
    refine .shrLoan rfl (fun hvis => ?_) ih
    rcases hallow hvis with hin | hdead | ⟨γ, hγ, hle⟩
    · exact Or.inl hin
    · exact Or.inr (Or.inl (BC.LftDead.substLifetimesTight σ hdead))
    · exact Or.inr (Or.inr
        ⟨γ.map σ, Finset.mem_image_of_mem (Option.map σ) hγ,
          BC.LftLe.substLifetimesTight σ hle⟩)
  case shrBorrow =>
    intro Α inside v ℓ P β₀ τ₀ β τ hv
    subst hv
    simp only [Value.substLifetimes]
    exact .shrBorrow rfl
  case deadShrBorrow =>
    intro Α inside v β τ v_inner hv
    subst hv
    cases v_inner with
    | none =>
        simp only [Value.substLifetimes]
        exact .deadShrBorrow rfl
    | some w =>
        simp only [Value.substLifetimes]
        exact .deadShrBorrow rfl
  case box =>
    intro Α inside v v_inner hv _ ih
    subst hv
    simp only [Value.substLifetimes]
    exact .box rfl ih
  case adt =>
    intro Α inside v T n? m cns αs τs vs
      hv hlenα hlenτ hidx hm hlenvs hclause hfields ih
    subst hv
    simp only [Value.substLifetimes]
    refine .adt rfl (by simpa using hlenα) (by simpa using hlenτ) hidx hm
      (by simpa using hlenvs)
      (fun hc => ?_) (fun k hk => by
      have hs := ih k (by simpa using hk)
      simpa only [List.getElem_map] using hs)
    simpa only [BC.Value.substLifetimes] using
      BC.Forgettable.substLifetimes σ (hclause hc)
  case bot =>
    intro Α inside v v_inner τ hv
    subst hv
    cases v_inner with
    | none =>
        simp only [Value.substLifetimes]
        exact .bot rfl
    | some w =>
        simp only [Value.substLifetimes]
        exact .bot rfl

/-- Substituting lifetimes preserves deep frozenness: a frozen lifetime is
    fixed by `σ`, and bottom annotations are layout-only witnesses that
    `BCValueAllFrozenDeep` ignores. -/
private theorem BCValueAllFrozenDeep.substLifetimes
    {Γ : BC.LftCtx} {σ : Lifetime → Lifetime} {τ : BC.Value}
    (hfixes : ∀ α ∈ Γ.frozen, σ α = α)
    (hfrozen : BCValueAllFrozenDeep Γ τ) :
    BCValueAllFrozenDeep Γ (τ.substLifetimes σ) := by
  have hopt : ∀ {α : Option Lifetime},
        BC.LftFrozenOpt Γ α → BC.LftFrozenOpt Γ (α.map σ) := by
    intro α hα
    cases α with
    | none => exact hα.elim
    | some α => simpa [hfixes α hα] using hα
  induction τ using BC.Value.induct with
  | lit => simp only [BC.Value.substLifetimes, BCValueAllFrozenDeep]
  | var => simp only [BC.Value.substLifetimes, BCValueAllFrozenDeep]
  | tuple τs ihs =>
        simp only [BCValueAllFrozenDeep] at hfrozen
        simp only [BC.Value.substLifetimes, BCValueAllFrozenDeep]
        intro ρ hmem
        obtain ⟨τ, hτ, rfl⟩ := List.mem_map.mp hmem
        exact ihs τ hτ (hfrozen τ hτ)
  | mutBorrow α τ_p τ_c ihp ihc =>
        simp only [BCValueAllFrozenDeep] at hfrozen
        simp only [BC.Value.substLifetimes, BCValueAllFrozenDeep]
        exact ⟨hopt hfrozen.1, ihp hfrozen.2.1, ihc hfrozen.2.2⟩
  | shrBorrow α τ ih
  | mutLoan α τ ih
  | shrLoan α τ ih =>
        simp only [BCValueAllFrozenDeep] at hfrozen
        simp only [BC.Value.substLifetimes, BCValueAllFrozenDeep]
        exact ⟨hopt hfrozen.1, ih hfrozen.2⟩
  | box τ ih =>
        simp only [BCValueAllFrozenDeep] at hfrozen
        simp only [BC.Value.substLifetimes, BCValueAllFrozenDeep]
        exact ih hfrozen
  | bot τ ih =>
        simp only [BC.Value.substLifetimes, BCValueAllFrozenDeep]
  | adt T αs τs ihs =>
        simp only [BCValueAllFrozenDeep] at hfrozen
        simp only [BC.Value.substLifetimes, BCValueAllFrozenDeep]
        refine ⟨?_, ?_⟩
        · intro α hmem
          obtain ⟨β, hβ, rfl⟩ := List.mem_map.mp hmem
          exact hopt (hfrozen.1 β hβ)
        · intro ρ hmem
          obtain ⟨τ, hτ, rfl⟩ := List.mem_map.mp hmem
          exact ihs τ hτ (hfrozen.2 τ hτ)
  | cons T n αs τs υs ihτ ihυ =>
        simp only [BCValueAllFrozenDeep] at hfrozen
        simp only [BC.Value.substLifetimes, BCValueAllFrozenDeep]
        refine ⟨?_, ?_, ?_⟩
        · intro α hmem
          obtain ⟨β, hβ, rfl⟩ := List.mem_map.mp hmem
          exact hopt (hfrozen.1 β hβ)
        · intro ρ hmem
          obtain ⟨τ, hτ, rfl⟩ := List.mem_map.mp hmem
          exact ihτ τ hτ (hfrozen.2.1 τ hτ)
        · intro ρ hmem
          obtain ⟨υ, hυ, rfl⟩ := List.mem_map.mp hmem
          exact ihυ υ hυ (hfrozen.2.2 υ hυ)

/-- The LLBCα counterpart of `BCValueAllFrozenDeep.substLifetimes`. It is stated
    as a `Frozen`-preservation rather than a syntactic equality because
    `frozen_value` puts no constraint on bottom annotations, which `subst` does
    rewrite. -/
private theorem Value.Frozen.substLifetimes
    {Γ : BC.LftCtx} {σ : Lifetime → Lifetime} {v : Value}
    (hfixes : ∀ α ∈ Γ.frozen, σ α = α)
    (hfrozen : v.Frozen Γ) :
    (v.substLifetimes σ).Frozen Γ := by
  have hopt : ∀ {α : Option Lifetime},
        BC.LftFrozenOpt Γ α → BC.LftFrozenOpt Γ (α.map σ) := by
    intro α hα
    cases α with
    | none => exact hα.elim
    | some α => simpa [hfixes α hα] using hα
  have hbc : ∀ {τs : List BC.Value},
        (∀ τ ∈ τs, BCValueAllFrozenDeep Γ τ) →
        ∀ ρ ∈ τs.map (BC.Value.substLifetimes σ),
          BCValueAllFrozenDeep Γ ρ := by
    intro τs hall ρ hmem
    obtain ⟨τ, hτ, rfl⟩ := List.mem_map.mp hmem
    exact BCValueAllFrozenDeep.substLifetimes hfixes (hall τ hτ)
  have hlft : ∀ {γs : List (Option Lifetime)},
        (∀ γ ∈ γs, BC.LftFrozenOpt Γ γ) →
        ∀ δ ∈ γs.map (fun γ => γ.map σ), BC.LftFrozenOpt Γ δ := by
    intro γs hall δ hmem
    obtain ⟨γ, hγ, rfl⟩ := List.mem_map.mp hmem
    exact hopt (hall γ hγ)
  have key : ∀ n, ∀ {v : Value}, sizeOf v < n →
        v.Frozen Γ → (v.substLifetimes σ).Frozen Γ := by
    intro n
    induction n with
    | zero =>
          intro v hsize
          omega
    | succ n ih =>
          have hvals : ∀ vs : List Value, Values.Frozen Γ vs →
              sizeOf vs < n →
              Values.Frozen Γ (vs.map (Value.substLifetimes σ)) := by
            intro vs
            induction vs with
            | nil => intro _ _; trivial
            | cons w ws ihTail =>
                intro hall hsizeList
                exact ⟨ih (by simp at hsizeList; omega) hall.1,
                  ihTail hall.2 (by simp at hsizeList ⊢; omega)⟩
          intro v hsize hfrozen
          cases v with
          | lit _ => simp only [Value.substLifetimes, Value.Frozen]
          | var name inner =>
              change inner.Frozen Γ at hfrozen
              simp only [Value.substLifetimes]
              change (inner.substLifetimes σ).Frozen Γ
              apply ih ?_ hfrozen
              have hbound :
                  sizeOf inner + 1 ≤ sizeOf (Value.var name inner) := by
                simp only [Value.var.sizeOf_spec]
                omega
              omega
          | tuple vs =>
              simp only [Value.substLifetimes, Value.Frozen] at hfrozen ⊢
              exact hvals vs hfrozen (by simp at hsize ⊢; omega)
          | mutLoan _ _ α₀ α τ_f τs =>
              simp only [Value.Frozen] at hfrozen
              simp only [Value.substLifetimes, Value.Frozen]
              refine ⟨by simpa [hfixes α₀ hfrozen.1] using hfrozen.1,
                by simpa [hfixes α hfrozen.2.1] using hfrozen.2.1,
                BCValueAllFrozenDeep.substLifetimes hfixes hfrozen.2.2.1,
                hbc hfrozen.2.2.2⟩
          | mutBorrow _ α₀ α τ_p inner =>
              simp only [Value.Frozen] at hfrozen
              simp only [Value.substLifetimes, Value.Frozen]
              exact ⟨by simpa [hfixes α₀ hfrozen.1] using hfrozen.1,
                hopt hfrozen.2.1,
                BCValueAllFrozenDeep.substLifetimes hfixes hfrozen.2.2.1,
                ih (by simp_all; omega) hfrozen.2.2.2⟩
          | deadMutBorrow α τ_p τ_c inner =>
              cases inner with
              | none =>
                  simp only [Value.Frozen] at hfrozen
                  simp only [Value.substLifetimes, Value.Frozen]
                  exact ⟨hopt hfrozen.1,
                    BCValueAllFrozenDeep.substLifetimes hfixes hfrozen.2.1,
                    BCValueAllFrozenDeep.substLifetimes hfixes hfrozen.2.2⟩
              | some inner =>
                  simp only [Value.Frozen] at hfrozen
                  simp only [Value.substLifetimes, Value.Frozen]
                  exact ⟨hopt hfrozen.1,
                    BCValueAllFrozenDeep.substLifetimes hfixes hfrozen.2.1,
                    BCValueAllFrozenDeep.substLifetimes hfixes hfrozen.2.2.1,
                    ih (by simp_all; omega) hfrozen.2.2.2⟩
          | cyclicMutLoan _ _ α τ_f τs =>
              -- `Value.Frozen` of a cyclic mutable loan is `False`.
              simp only [Value.Frozen] at hfrozen
          | cyclicMutBorrow _ β τ_p τ_c inner =>
              simp only [Value.Frozen] at hfrozen
              simp only [Value.substLifetimes, Value.Frozen]
              exact ⟨hopt hfrozen.1,
                BCValueAllFrozenDeep.substLifetimes hfixes hfrozen.2.1,
                BCValueAllFrozenDeep.substLifetimes hfixes hfrozen.2.2.1,
                ih (by simp_all; omega) hfrozen.2.2.2⟩
          | virtualMutLoan α₀ α inner τ_f τs =>
              simp only [Value.Frozen] at hfrozen
              simp only [Value.substLifetimes, Value.Frozen]
              exact ⟨by simpa [hfixes α₀ hfrozen.1] using hfrozen.1,
                by simpa [hfixes α hfrozen.2.1] using hfrozen.2.1,
                ih (by simp_all; omega) hfrozen.2.2.1,
                BCValueAllFrozenDeep.substLifetimes hfixes hfrozen.2.2.2.1,
                hbc hfrozen.2.2.2.2⟩
          | fakeMutLoan α inner =>
              simp only [Value.Frozen] at hfrozen
              simp only [Value.substLifetimes, Value.Frozen]
              exact ⟨hopt hfrozen.1, ih (by simp_all; omega) hfrozen.2⟩
          | shrLoan _ _ α inner =>
              simp only [Value.Frozen] at hfrozen
              simp only [Value.substLifetimes, Value.Frozen]
              exact ⟨hopt hfrozen.1, ih (by simp_all; omega) hfrozen.2⟩
          | shrBorrow _ _ α₀ τ₀ α τ =>
              simp only [Value.Frozen] at hfrozen
              simp only [Value.substLifetimes, Value.Frozen]
              exact ⟨by simpa [hfixes α₀ hfrozen.1] using hfrozen.1,
                BCValueAllFrozenDeep.substLifetimes hfixes hfrozen.2.1,
                hopt hfrozen.2.2.1,
                BCValueAllFrozenDeep.substLifetimes hfixes hfrozen.2.2.2⟩
          | deadShrBorrow α τ inner =>
              cases inner with
              | none =>
                  simp only [Value.Frozen] at hfrozen
                  simp only [Value.substLifetimes, Value.Frozen]
                  exact ⟨hopt hfrozen.1,
                    BCValueAllFrozenDeep.substLifetimes hfixes hfrozen.2⟩
              | some inner =>
                  simp only [Value.Frozen] at hfrozen
                  simp only [Value.substLifetimes, Value.Frozen]
                  exact ⟨hopt hfrozen.1,
                    BCValueAllFrozenDeep.substLifetimes hfixes hfrozen.2.1,
                    ih (by simp_all; omega) hfrozen.2.2⟩
          | box inner =>
              change inner.Frozen Γ at hfrozen
              simp only [Value.substLifetimes]
              change (inner.substLifetimes σ).Frozen Γ
              exact ih (by simp_all; omega) hfrozen
          | bot inner τ =>
              cases inner with
              | none =>
                  simp only [Value.substLifetimes, Value.Frozen]
              | some inner =>
                  simp only [Value.Frozen] at hfrozen
                  simp only [Value.substLifetimes, Value.Frozen]
                  exact ih (by simp_all; omega) hfrozen
          | adt T n? cns αs τs vs =>
              simp only [Value.Frozen] at hfrozen
              simp only [Value.substLifetimes, Value.Frozen]
              exact ⟨hlft hfrozen.1, hbc hfrozen.2.1,
                hvals vs hfrozen.2.2 (by simp at hsize ⊢; omega)⟩
  exact key (sizeOf v + 1) (Nat.lt_succ_self _) hfrozen

private theorem BC.Value.AllFrozen.substCtx_fixed
    {Γ : BC.LftCtx} {σ : Lifetime → Lifetime} {τ : BC.Value}
    (hcompat : LftSubstCompat σ Γ)
    (hfixes : ∀ α ∈ Γ.frozen, σ α = α)
    (hfrozenLive : Γ.frozen ⊆ Γ.live)
    (hfrozen : τ.AllFrozen Γ) :
    τ.AllFrozen (BC.LftCtx.substLifetimesTight σ Γ) := by
  have hopt : ∀ {α : Option Lifetime},
      BC.LftFrozenOpt Γ α →
      BC.LftFrozenOpt (BC.LftCtx.substLifetimesTight σ Γ) α := by
    intro α hfrozen
    cases α with
    | none => exact hfrozen.elim
    | some α =>
        exact hcompat.mem_frozen hfixes hfrozenLive hfrozen
  induction τ using BC.Value.induct with
  | lit => simp only [BC.Value.AllFrozen]
  | var => simp only [BC.Value.AllFrozen]
  | tuple τs ihs =>
      simp only [BC.Value.AllFrozen] at hfrozen ⊢
      intro τ hmem
      exact ihs τ hmem (hfrozen τ hmem)
  | mutBorrow α τ_p τ_c ihp ihc =>
      simp only [BC.Value.AllFrozen] at hfrozen ⊢
      exact ⟨hopt hfrozen.1, ihp hfrozen.2.1, ihc hfrozen.2.2⟩
  | shrBorrow α τ ih
  | mutLoan α τ ih
  | shrLoan α τ ih =>
      simp only [BC.Value.AllFrozen] at hfrozen ⊢
      exact ⟨hopt hfrozen.1, ih hfrozen.2⟩
  | box τ ih =>
      simp only [BC.Value.AllFrozen] at hfrozen ⊢
      exact ih hfrozen
  | bot => simp only [BC.Value.AllFrozen]
  | adt T αs τs ihs =>
      simp only [BC.Value.AllFrozen] at hfrozen ⊢
      exact ⟨fun α hα => hopt (hfrozen.1 α hα),
        fun τ hτ => ihs τ hτ (hfrozen.2 τ hτ)⟩
  | cons T n αs τs υs ihτ ihυ =>
      simp only [BC.Value.AllFrozen] at hfrozen ⊢
      exact ⟨fun α hα => hopt (hfrozen.1 α hα),
        fun τ hτ => ihτ τ hτ (hfrozen.2.1 τ hτ),
        fun υ hυ => ihυ υ hυ (hfrozen.2.2 υ hυ)⟩

private theorem BC.Value.shape_substLifetimes
    (σ : Lifetime → Lifetime) (τ : BC.Value) :
    (τ.substLifetimes σ).shape = τ.shape := by
  induction τ using BC.Value.induct with
  | lit => simp only [BC.Value.substLifetimes, BC.Value.shape]
  | var => simp only [BC.Value.substLifetimes, BC.Value.shape]
  | tuple τs ihs =>
      simp only [BC.Value.substLifetimes, BC.Value.shape,
        BC.Shape.tuple.injEq]
      apply List.ext_getElem
      · simp
      · intro i hiMap hiSource
        have hi : i < τs.length := by simpa using hiSource
        simpa only [List.getElem_map] using
          ihs τs[i] (List.getElem_mem hi)
  | mutBorrow α τ_p τ_c ihp ihc =>
      simp only [BC.Value.substLifetimes, BC.Value.shape]
      rw [ihp, ihc]
  | shrBorrow α τ ih
  | box τ ih =>
      simp only [BC.Value.substLifetimes, BC.Value.shape]
      rw [ih]
  | mutLoan α τ ih
  | shrLoan α τ ih
  | bot τ ih =>
      simp only [BC.Value.substLifetimes, BC.Value.shape]
      exact ih
  | adt T αs τs ihs =>
      simp only [BC.Value.substLifetimes, BC.Value.shape,
        BC.Shape.adt.injEq]
      refine ⟨trivial, ?_⟩
      apply List.ext_getElem
      · simp
      · intro j hjMap hjSource
        have hj : j < τs.length := by simpa using hjSource
        simpa only [List.getElem_map] using ihs τs[j] (List.getElem_mem hj)
  | cons T n αs τs υs ihτ ihυ =>
      simp only [BC.Value.substLifetimes, BC.Value.shape,
        BC.Shape.adt.injEq]
      refine ⟨trivial, ?_⟩
      apply List.ext_getElem
      · simp
      · intro j hjMap hjSource
        have hj : j < τs.length := by simpa using hjSource
        simpa only [List.getElem_map] using ihτ τs[j] (List.getElem_mem hj)

private theorem BC.Value.AllFrozen.substEquiv {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {σ : Lifetime → Lifetime} {τ : BC.Value}
    (hD : D.WellFormed)
    (hfixes : ∀ α ∈ Γ.frozen, σ α = α)
    (hfrozen : τ.AllFrozen Γ)
    (hwf : BC.Value.WellFormed D Δ.toBC τ) :
    let Γ' := BC.LftCtx.substLifetimesTight σ Γ
    BC.Subtype D Δ.toBC Γ' ∅ (τ.substLifetimes σ) τ ∧
    BC.Subtype D Δ.toBC Γ' ∅ τ (τ.substLifetimes σ) ∧
    BC.SharedSubtype D Δ.toBC Γ' (τ.substLifetimes σ) τ ∧
    BC.SharedSubtype D Δ.toBC Γ' τ (τ.substLifetimes σ) := by
  have hopt : ∀ {α : Option Lifetime},
      BC.LftFrozenOpt Γ α → α.map σ = α := by
    intro α hfrozen
    cases α with
    | none => exact hfrozen.elim
    | some α => simp [hfixes α hfrozen]
  induction τ using BC.Value.induct with
  | lit =>
      simp only [BC.Value.substLifetimes]
      exact ⟨.refl rfl, .refl rfl, .refl rfl, .refl rfl⟩
  | var =>
      simp only [BC.Value.substLifetimes]
      exact ⟨.refl rfl, .refl rfl, .refl rfl, .refl rfl⟩
  | tuple τs ihs =>
      simp only [BC.Value.AllFrozen] at hfrozen
      simp only [BC.Value.substLifetimes]
      have hlen : (τs.map (BC.Value.substLifetimes σ)).length =
          τs.length := by simp
      refine ⟨.tuple rfl rfl hlen (fun i hi => ?_),
        .tuple rfl rfl hlen.symm (fun i hi => ?_),
        .tuple rfl rfl hlen (fun i hi => ?_),
        .tuple rfl rfl hlen.symm (fun i hi => ?_)⟩
      · simpa only [List.getElem_map] using
          (ihs τs[i] (List.getElem_mem (by simpa using hi))
            (hfrozen τs[i]
              (List.getElem_mem (by simpa using hi)))
            (BC.Value.WellFormed.tuple_iff.mp hwf τs[i]
              (List.getElem_mem (by simpa using hi)))).1
      · simpa only [List.getElem_map] using
          (ihs τs[i] (List.getElem_mem hi)
            (hfrozen τs[i] (List.getElem_mem hi))
            (BC.Value.WellFormed.tuple_iff.mp hwf τs[i]
              (List.getElem_mem hi))).2.1
      · simpa only [List.getElem_map] using
          (ihs τs[i] (List.getElem_mem (by simpa using hi))
            (hfrozen τs[i]
              (List.getElem_mem (by simpa using hi)))
            (BC.Value.WellFormed.tuple_iff.mp hwf τs[i]
              (List.getElem_mem (by simpa using hi)))).2.2.1
      · simpa only [List.getElem_map] using
          (ihs τs[i] (List.getElem_mem hi)
            (hfrozen τs[i] (List.getElem_mem hi))
            (BC.Value.WellFormed.tuple_iff.mp hwf τs[i]
              (List.getElem_mem hi))).2.2.2
  | mutBorrow α τ_p τ_c ihp ihc =>
      simp only [BC.Value.AllFrozen] at hfrozen
      simp only [BC.Value.substLifetimes]
      rw [show α.map σ = α from hopt hfrozen.1]
      have hwfP := (BC.Value.WellFormed.mutBorrow_iff.mp hwf).2.1
      have hwfC := (BC.Value.WellFormed.mutBorrow_iff.mp hwf).2.2
      have hp := ihp hfrozen.2.1 hwfP
      have hc := ihc hfrozen.2.2 hwfC
      exact ⟨.mutBorrow rfl rfl (.refl rfl) hp.2.1 hc.1,
        .mutBorrow rfl rfl (.refl rfl) hp.1 hc.2.1,
        .mutBorrow rfl rfl (.refl rfl)
          (hp.1.toCompat hD
            (BC.Value.WellFormed.substLifetimes σ hwfP)) hc.2.2.1,
        .mutBorrow rfl rfl (.refl rfl)
          (hp.2.1.toCompat hD hwfP) hc.2.2.2⟩
  | shrBorrow α τ ih =>
      simp only [BC.Value.AllFrozen] at hfrozen
      simp only [BC.Value.substLifetimes]
      rw [show α.map σ = α from hopt hfrozen.1]
      have hi := ih hfrozen.2 (BC.Value.WellFormed.shrBorrow_iff.mp hwf)
      exact ⟨.shrBorrow rfl rfl (.refl rfl) hi.2.2.1,
        .shrBorrow rfl rfl (.refl rfl) hi.2.2.2,
        .shrBorrow rfl rfl (.refl rfl) hi.2.2.1,
        .shrBorrow rfl rfl (.refl rfl) hi.2.2.2⟩
  | mutLoan α τ ih =>
      simp only [BC.Value.AllFrozen] at hfrozen
      simp only [BC.Value.substLifetimes]
      rw [show α.map σ = α from hopt hfrozen.1]
      have hi := ih hfrozen.2 (BC.Value.WellFormed.mutLoan_iff.mp hwf)
      exact ⟨.mutLoan rfl rfl (.refl rfl) hi.1,
        .mutLoan rfl rfl (.refl rfl) hi.2.1,
        .mutLoan rfl rfl (.refl rfl) hi.2.2.1,
        .mutLoan rfl rfl (.refl rfl) hi.2.2.2⟩
  | shrLoan α τ ih =>
      simp only [BC.Value.AllFrozen] at hfrozen
      simp only [BC.Value.substLifetimes]
      rw [show α.map σ = α from hopt hfrozen.1]
      have hi := ih hfrozen.2 (BC.Value.WellFormed.shrLoan_iff.mp hwf)
      exact ⟨.shrLoan rfl rfl (.refl rfl) hi.1.of_empty_alpha,
        .shrLoan rfl rfl (.refl rfl) hi.2.1.of_empty_alpha,
        .shrLoan rfl rfl hi.2.2.1,
        .shrLoan rfl rfl hi.2.2.2⟩
  | box τ ih =>
      simp only [BC.Value.AllFrozen] at hfrozen
      simp only [BC.Value.substLifetimes]
      have hi := ih hfrozen (BC.Value.WellFormed.box_iff.mp hwf)
      exact ⟨.box rfl rfl hi.1, .box rfl rfl hi.2.1,
        .box rfl rfl hi.2.2.1, .box rfl rfl hi.2.2.2⟩
  | bot τ =>
      simp only [BC.Value.substLifetimes]
      have hwfInner := BC.Value.WellFormed.bot_iff.mp hwf
      have hc :
          BC.Compat D (τ.substLifetimes σ) τ :=
        BC.Compat.ofShape
          (BC.Value.WellFormed.substLifetimes σ hwfInner) hwfInner
          (BC.Value.shape_substLifetimes σ τ)
      exact ⟨.bot rfl rfl (.bot rfl)
          (BC.Compat.symm (.bot rfl hc)),
        .bot rfl rfl (.bot rfl)
          (BC.Compat.symm (.bot rfl hc.symm)),
        .bot rfl rfl (.bot rfl hc),
        .bot rfl rfl (.bot rfl hc.symm)⟩
  | adt T αs τs ihs =>
      -- `Subtype-Adt` does not carry the declared arities (`𝒟[T]` is a
      -- total lookup), so the frozen lifetime arguments — which `σ` fixes —
      -- and the induction hypotheses on the type arguments are enough.
      simp only [BC.Value.AllFrozen] at hfrozen
      simp only [BC.Value.substLifetimes]
      have hαs : αs.map (fun α => α.map σ) = αs := by
        apply List.ext_getElem
        · simp
        · intro i _ hi
          simp only [List.getElem_map]
          exact hopt (hfrozen.1 αs[i] (List.getElem_mem hi))
      rw [hαs]
      have hlen : (τs.map (BC.Value.substLifetimes σ)).length = τs.length := by
        simp
      have harg : ∀ j (hj : j < τs.length),
          BC.Subtype D Δ.toBC (BC.LftCtx.substLifetimesTight σ Γ) ∅
              (τs[j].substLifetimes σ) τs[j] ∧
            BC.Subtype D Δ.toBC (BC.LftCtx.substLifetimesTight σ Γ) ∅
              τs[j] (τs[j].substLifetimes σ) ∧
            BC.SharedSubtype D Δ.toBC (BC.LftCtx.substLifetimesTight σ Γ)
              (τs[j].substLifetimes σ) τs[j] ∧
            BC.SharedSubtype D Δ.toBC (BC.LftCtx.substLifetimesTight σ Γ)
              τs[j] (τs[j].substLifetimes σ) :=
        fun j hj =>
          ihs τs[j] (List.getElem_mem hj)
            (hfrozen.2 τs[j] (List.getElem_mem hj))
            ((BC.Value.WellFormed.adt_iff.mp hwf).2 τs[j]
              (List.getElem_mem hj))
      refine ⟨.adt rfl rfl rfl (fun i _ => BC.LftComp.refl_self)
          hlen (fun j hj => ?_),
        .adt rfl rfl rfl (fun i _ => BC.LftComp.refl_self)
          hlen.symm (fun j hj => ?_),
        .adt rfl rfl rfl (fun i _ => BC.LftComp.refl_self)
          hlen (fun j hj => ?_),
        .adt rfl rfl rfl (fun i _ => BC.LftComp.refl_self)
          hlen.symm (fun j hj => ?_)⟩
      · have hj' : j < τs.length := by simpa using hj
        simpa only [List.getElem_map] using
          BC.SubtypeV.of_both (harg j hj').1 (harg j hj').2.1
      · simpa only [List.getElem_map] using
          BC.SubtypeV.of_both (harg j hj).2.1 (harg j hj).1
      · have hj' : j < τs.length := by simpa using hj
        simpa only [List.getElem_map] using
          BC.SharedSubtypeV.of_both (harg j hj').2.2.1 (harg j hj').2.2.2
      · simpa only [List.getElem_map] using
          BC.SharedSubtypeV.of_both (harg j hj).2.2.2 (harg j hj).2.2.1
  | cons T n αs τs υs ihτ ihυ =>
      -- `Subtype-Cons` goes through `Subtype-Adt` on the type arguments and
      -- compares the fields pointwise; the induction hypotheses supply both.
      simp only [BC.Value.AllFrozen] at hfrozen
      simp only [BC.Value.substLifetimes]
      have hαs : αs.map (fun α => α.map σ) = αs := by
        apply List.ext_getElem
        · simp
        · intro i _ hi
          simp only [List.getElem_map]
          exact hopt (hfrozen.1 αs[i] (List.getElem_mem hi))
      rw [hαs]
      have hlenτ : (τs.map (BC.Value.substLifetimes σ)).length = τs.length := by
        simp
      have hlenυ : (υs.map (BC.Value.substLifetimes σ)).length = υs.length := by
        simp
      have hargτ := fun j (hj : j < τs.length) =>
        ihτ τs[j] (List.getElem_mem hj)
          (hfrozen.2.1 τs[j] (List.getElem_mem hj))
          ((BC.Value.WellFormed.adt_iff.mp
            (BC.Value.WellFormed.cons_iff.mp hwf).1).2 τs[j]
              (List.getElem_mem hj))
      have hargυ := fun k (hk : k < υs.length) =>
        ihυ υs[k] (List.getElem_mem hk)
          (hfrozen.2.2 υs[k] (List.getElem_mem hk))
          ((BC.Value.WellFormed.cons_iff.mp hwf).2.2 υs[k]
            (List.getElem_mem hk))
      have hadtFwd : BC.Subtype D Δ.toBC (BC.LftCtx.substLifetimesTight σ Γ) ∅
          (.adt T αs (τs.map (BC.Value.substLifetimes σ))) (.adt T αs τs) :=
        .adt rfl rfl rfl (fun i _ => BC.LftComp.refl_self) hlenτ
          (fun j hj => by
            have hj' : j < τs.length := by simpa using hj
            simpa only [List.getElem_map] using
              BC.SubtypeV.of_both (hargτ j hj').1 (hargτ j hj').2.1)
      have hadtBwd : BC.Subtype D Δ.toBC (BC.LftCtx.substLifetimesTight σ Γ) ∅
          (.adt T αs τs) (.adt T αs (τs.map (BC.Value.substLifetimes σ))) :=
        .adt rfl rfl rfl (fun i _ => BC.LftComp.refl_self) hlenτ.symm
          (fun j hj => by
            simpa only [List.getElem_map] using
              BC.SubtypeV.of_both (hargτ j hj).2.1 (hargτ j hj).1)
      have hsadtFwd : BC.SharedSubtype D Δ.toBC (BC.LftCtx.substLifetimesTight σ Γ)
          (.adt T αs (τs.map (BC.Value.substLifetimes σ))) (.adt T αs τs) :=
        .adt rfl rfl rfl (fun i _ => BC.LftComp.refl_self) hlenτ
          (fun j hj => by
            have hj' : j < τs.length := by simpa using hj
            simpa only [List.getElem_map] using
              BC.SharedSubtypeV.of_both (hargτ j hj').2.2.1 (hargτ j hj').2.2.2)
      have hsadtBwd : BC.SharedSubtype D Δ.toBC (BC.LftCtx.substLifetimesTight σ Γ)
          (.adt T αs τs) (.adt T αs (τs.map (BC.Value.substLifetimes σ))) :=
        .adt rfl rfl rfl (fun i _ => BC.LftComp.refl_self) hlenτ.symm
          (fun j hj => by
            simpa only [List.getElem_map] using
              BC.SharedSubtypeV.of_both (hargτ j hj).2.2.2 (hargτ j hj).2.2.1)
      refine ⟨.cons rfl rfl hadtFwd hlenυ (fun k hk => ?_),
        .cons rfl rfl hadtBwd hlenυ.symm (fun k hk => ?_),
        .cons rfl rfl hsadtFwd hlenυ (fun k hk => ?_),
        .cons rfl rfl hsadtBwd hlenυ.symm (fun k hk => ?_)⟩
      · have hk' : k < υs.length := by simpa using hk
        simpa only [List.getElem_map] using (hargυ k hk').1
      · simpa only [List.getElem_map] using (hargυ k hk).2.1
      · have hk' : k < υs.length := by simpa using hk
        simpa only [List.getElem_map] using (hargυ k hk').2.2.1
      · simpa only [List.getElem_map] using (hargυ k hk).2.2.2

private theorem BC.Ctx.Le.frozenOnly_subst_fixed
    {Γ : BC.LftCtx} {σ : Lifetime → Lifetime}
    (hcompat : LftSubstCompat σ Γ)
    (hfixes : ∀ α ∈ Γ.frozen, σ α = α)
    (hfrozenLive : Γ.frozen ⊆ Γ.live) :
    BC.Ctx.Le Γ.frozenOnly
      (BC.LftCtx.substLifetimesTight σ Γ).frozenOnly := by
  constructor
  · intro c hc
    refine ⟨?_, ?_, ?_⟩
    · exact hcompat.mem_frozen hfixes hfrozenLive hc.1
    · exact hcompat.mem_frozen hfixes hfrozenLive hc.2.1
    · simpa [hfixes c.shorter hc.1,
        hfixes c.longer hc.2.1] using
        BC.LftLe.substLifetimesTight σ hc.2.2
  · intro α hnot
    exact BC.LftDead.mem (fun hlive =>
      hnot (BC.LftCtx.mem_frozen_of_substLifetimesTight hfixes hlive))

private theorem Value.WellFormed.substLifetimes (hD : D.WellFormed) {Δ : TyVarCtx}
    (σ : Lifetime → Lifetime)
    {Γ : BC.LftCtx}
    (hcompat : LftSubstCompat σ Γ)
    (hfixes : ∀ α ∈ Γ.frozen, σ α = α)
    (hfrozenLive : Γ.frozen ⊆ Γ.live)
    (htyFrozen : ∀ {name : String} {τ : BC.Value},
      Δ.types name = some τ → τ.AllFrozen Γ)
    {Α : BC.LftSet} {allowDead : Bool}
    {v : Value} (h : v.WellFormed D Δ Γ Α allowDead) :
    (v.substLifetimes σ).WellFormed D Δ
      (BC.LftCtx.substLifetimesTight σ Γ) (Α.image (Option.map σ)) allowDead := by
  have key : ∀ n (v : Value) (Α : BC.LftSet) (allowDead : Bool), sizeOf v < n →
      Value.WellFormed D Δ Γ Α v allowDead →
      Value.WellFormed D Δ (BC.LftCtx.substLifetimesTight σ Γ)
        (Α.image (Option.map σ)) (v.substLifetimes σ) allowDead
        := by
    intro n
    induction n with
    | zero =>
        intro v Α allowDead hsize
        omega
    | succ n ih =>
        intro v Α allowDead hsize h
        cases v with
        | lit =>
            simp only [Value.substLifetimes, Value.WellFormed]
        | var name inner =>
            obtain ⟨τ, hlookup, hwfInner, htype, hfrozen, hwfτ, hforget⟩ := h
            have hfrozenSub :=
              Value.Frozen.substLifetimes hfixes hfrozen
            simp only [Value.substLifetimes]
            have hwfInner' :=
              ih inner Α _ (by
                have hbound :
                    sizeOf inner + 1 ≤
                      sizeOf (Value.var name inner) := by
                  simp only [Value.var.sizeOf_spec]
                  omega
                omega) hwfInner
            have htypeSub :=
              HasType.substLifetimes σ htype
            obtain ⟨τ_v, hto_v, hsub_v⟩ := htypeSub
            have htype' :
                HasType D Δ (BC.LftCtx.substLifetimesTight σ Γ)
                  (Α.image (Option.map σ)) (inner.substLifetimes σ) τ :=
              ⟨τ_v, hto_v, BC.Subtype.trans hsub_v
                (BC.Value.AllFrozen.substEquiv hD hfixes
                  (htyFrozen hlookup) hwfτ).1.of_empty_alpha⟩
            have hfrozen' :
                (inner.substLifetimes σ).Frozen
                  (BC.LftCtx.substLifetimesTight σ Γ) :=
              hfrozenSub.mono (fun _ hα =>
                hcompat.mem_frozen hfixes hfrozenLive hα)
            refine ⟨τ, hlookup, hwfInner', htype', hfrozen', hwfτ,
              fun inside hinside => ?_⟩
            have hf :=
              Forgettable.substLifetimes σ (hforget inside hinside)
            simpa only [Finset.image_empty] using hf
        | tuple vs =>
            simp only [Value.substLifetimes, Value.WellFormed] at h ⊢
            have listKey : ∀ vs : List Value,
                Values.WellFormed D Δ Γ Α vs allowDead →
                sizeOf (Value.tuple vs) < n + 1 →
                Values.WellFormed D Δ (BC.LftCtx.substLifetimesTight σ Γ)
                  (Α.image (Option.map σ))
                  (vs.map (Value.substLifetimes σ)) allowDead := by
              intro vs
              induction vs with
              | nil =>
                  intro hwf hsize
                  trivial
              | cons v vs ihTail =>
                  intro hwf hsize
                  exact ⟨ih v Α _ (by simp at hsize; omega) hwf.1,
                    ihTail hwf.2 (by simp at hsize ⊢; omega)⟩
            exact listKey vs h hsize
        | mutLoan vis ℓ α₀ α τ_f τs =>
            simp only [Value.substLifetimes, Value.WellFormed] at h ⊢
            refine ⟨BC.LftLe.substLifetimesTight σ h.1,
              fun hhidden =>
                BC.LftDead.substLifetimesTight σ (h.2.1 hhidden),
              subtypeSequence.substLifetimes σ h.2.2.1,
              BC.Value.WellFormed.substLifetimes σ h.2.2.2.1, ?_⟩
            intro υ hυ
            obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hυ
            exact BC.Value.WellFormed.substLifetimes σ (h.2.2.2.2 w hw)
        | mutBorrow ℓ α₀ α τ_p v =>
            simp only [Value.substLifetimes, Value.WellFormed] at h ⊢
            have hinner := ih v ∅ _ (by simp_all; omega) h.2.2.1
            simp only [Finset.image_empty] at hinner
            exact ⟨BC.LftLe.substLifetimesTight σ h.1,
              CompatType.substLifetimes σ h.2.1,
              hinner,
              BC.Value.WellFormed.substLifetimes σ h.2.2.2⟩
        | deadMutBorrow α τ_p τ_c inner =>
            cases inner with
            | none =>
                simp only [Value.substLifetimes, Value.WellFormed] at h ⊢
                exact ⟨BC.Compat.substLifetimes σ h.1,
                  BC.LftDead.substLifetimesTight σ h.2.1,
                  BC.Value.WellFormed.substLifetimes σ h.2.2.1,
                  BC.Value.WellFormed.substLifetimes σ h.2.2.2⟩
            | some v =>
                simp only [Value.substLifetimes, Value.WellFormed] at h ⊢
                have htype :=
                  HasType.substLifetimes σ h.2.2.1
                simp only [BC.Value.substLifetimes] at htype
                exact ⟨BC.Compat.substLifetimes σ h.1,
                  BC.LftDead.substLifetimesTight σ h.2.1,
                  htype,
                  Forgettable.substLifetimes σ h.2.2.2.1,
                  ih v Α _ (by simp_all; omega) h.2.2.2.2.1,
                  BC.Value.WellFormed.substLifetimes σ h.2.2.2.2.2.1,
                  BC.Value.WellFormed.substLifetimes σ h.2.2.2.2.2.2⟩
        | cyclicMutLoan vis ℓ α τ_f τs =>
            simp only [Value.substLifetimes, Value.WellFormed] at h ⊢
            refine ⟨fun hhidden =>
                BC.LftDead.substLifetimesTight σ (h.1 hhidden),
              subtypeSequence.substLifetimes σ h.2.1,
              BC.Value.WellFormed.substLifetimes σ h.2.2.1, ?_⟩
            intro υ hυ
            obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hυ
            exact BC.Value.WellFormed.substLifetimes σ (h.2.2.2 w hw)
        | cyclicMutBorrow ℓ β τ_p τ_c v =>
            simp only [Value.substLifetimes, Value.WellFormed] at h ⊢
            have hty := HasType.substLifetimes σ h.2.2.1
            have hinner := ih v ∅ _ (by simp_all; omega) h.2.2.2.1
            simp only [Finset.image_empty] at hty hinner
            exact ⟨BC.Compat.substLifetimes σ h.1,
              BC.LftDead.substLifetimesTight σ h.2.1,
              hty,
              hinner,
              BC.Value.WellFormed.substLifetimes σ h.2.2.2.2.1,
              BC.Value.WellFormed.substLifetimes σ h.2.2.2.2.2⟩
        | virtualMutLoan α₀ α v τ_f τs =>
            simp only [Value.substLifetimes, Value.WellFormed] at h ⊢
            have hty :=
              HasType.substLifetimes σ h.2.2.1
            rw [BC.LftCtx.substLifetimesTight_kill σ] at hty
            have hforgetInner :=
              Forgettable.substLifetimes σ h.2.2.2.2.1
            simp only [Finset.image_empty] at hforgetInner
            refine ⟨ih v Α _ (by simp_all; omega) h.1,
              BC.LftLe.substLifetimesTight σ h.2.1,
              hty,
              subtypeSequence.substLifetimes σ
                h.2.2.2.1,
              hforgetInner,
              BC.Value.WellFormed.substLifetimes σ h.2.2.2.2.2.1, ?_⟩
            intro υ hυ
            obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hυ
            exact BC.Value.WellFormed.substLifetimes σ
              (h.2.2.2.2.2.2 w hw)
        | fakeMutLoan α v =>
            simp only [Value.substLifetimes]
            exact ih v Α _ (by simp_all; omega) h
        | shrLoan vis ℓ α v =>
            /- The hidden-loan justification travels with the index; the payload
               index grows by the loan's lifetime exactly when it is visible. -/
            simp only [Value.substLifetimes, Value.WellFormed] at h ⊢
            have hinner := ih v (if vis then insert α Α else Α) allowDead
              (by simp_all; omega) h.2
            refine ⟨fun hhidden => ?_, ?_⟩
            · rcases h.1 hhidden with ⟨had, hdead⟩ | ⟨γ, hγ, hle, hnd⟩
              · exact Or.inl ⟨had, BC.LftDead.substLifetimesTight σ hdead⟩
              · exact Or.inr ⟨γ.map σ,
                  Finset.mem_image_of_mem (Option.map σ) hγ,
                  BC.LftLe.substLifetimesTight σ hle,
                  fun hd =>
                    hnd (BC.LftDead.substLifetimesTight_inv hcompat hd)⟩
            · cases vis with
              | false => simpa using hinner
              | true => simpa [Finset.image_insert] using hinner
        | shrBorrow ℓ P α₀ τ₀ α τ =>
            simp only [Value.substLifetimes, Value.WellFormed] at h ⊢
            exact ⟨BC.LftLe.substLifetimesTight σ h.1,
              BC.SharedSubtype.substLifetimes σ h.2.1,
              BC.Value.WellFormed.substLifetimes σ h.2.2.1,
              BC.Value.WellFormed.substLifetimes σ h.2.2.2⟩
        | deadShrBorrow α τ inner =>
            cases inner with
            | none =>
                simp only [Value.substLifetimes, Value.WellFormed] at h ⊢
                exact ⟨BC.LftDead.substLifetimesTight σ h.1,
                  BC.Value.WellFormed.substLifetimes σ h.2⟩
            | some v =>
                simp only [Value.substLifetimes, Value.WellFormed] at h ⊢
                have hcompat :=
                  CompatType.substLifetimes σ h.2.1
                simp only [BC.Value.substLifetimes] at hcompat
                exact ⟨BC.LftDead.substLifetimesTight σ h.1,
                  hcompat,
                  Forgettable.substLifetimes σ h.2.2.1,
                  ih v Α _ (by simp_all; omega) h.2.2.2.1,
                  BC.Value.WellFormed.substLifetimes σ h.2.2.2.2⟩
        | box v =>
            simp only [Value.substLifetimes]
            exact ih v Α _ (by simp_all; omega) h
        | bot inner τ =>
            cases inner with
            | none =>
                simp only [Value.substLifetimes, Value.WellFormed] at h ⊢
                exact BC.Value.WellFormed.substLifetimes σ h
            | some v =>
                simp only [Value.substLifetimes, Value.WellFormed] at h ⊢
                exact ⟨Forgettable.substLifetimes σ h.1,
                  CompatType.substLifetimes σ h.2.1,
                  ih v Α _ (by simp_all; omega) h.2.2.1,
                  BC.Value.WellFormed.substLifetimes σ h.2.2.2⟩
        | adt T n? cns αs τs vs =>
            simp only [Value.substLifetimes, Value.WellFormed] at h ⊢
            obtain ⟨⟨hlookup, hlenα, hlenτ, nn, hnn, hnlt, hf⟩,
              hvals⟩ := h
            have hvalues : ∀ vs : List Value,
                Values.WellFormed D Δ Γ Α vs allowDead → sizeOf vs < n →
                Values.WellFormed D Δ (BC.LftCtx.substLifetimesTight σ Γ)
                  (Α.image (Option.map σ))
                  (vs.map (Value.substLifetimes σ)) allowDead := by
              intro vs
              induction vs with
              | nil => intro _ _; trivial
              | cons w ws ihTail =>
                  intro hall hsizeList
                  exact ⟨ih w Α _ (by simp at hsizeList; omega) hall.1,
                    ihTail hall.2 (by simp at hsizeList ⊢; omega)⟩
            refine ⟨⟨hlookup, by simpa using hlenα,
              by simpa using hlenτ, nn, hnn, hnlt, ?_⟩,
              hvalues vs hvals.1 (by simp at hsize ⊢; omega),
              by
                simpa only [BC.Value.substLifetimes] using
                  BC.Value.WellFormed.substLifetimes σ hvals.2⟩
            · intro τf₂ hτf₂
              have hcomm := BC.TypeDecl.fieldTypes_substLifetimes
                (T_d := D.lookup T) (n := nn) (αs := αs) (τs := τs)
                (σ := σ) rfl
              obtain ⟨hlenvs, hcompat, htyped⟩ :=
                hf ((D.lookup T).fieldTypes nn αs τs) rfl
              subst hτf₂
              rw [hcomm]
              refine ⟨by simpa using hlenvs, ?_, ?_⟩
              · intro k hk hk'
                have hck := CompatType.substLifetimes σ
                  (hcompat k (by simpa using hk) (by simpa using hk'))
                simpa only [List.getElem_map] using hck
              · intro hcns k hk hk'
                have htk := HasType.substLifetimes σ
                  (htyped hcns k (by simpa using hk) (by simpa using hk'))
                simpa only [List.getElem_map] using htk
  exact key (sizeOf v + 1) v Α allowDead (Nat.lt_succ_self _) h

private theorem SharedSubtypeVT.substLifetimes {Δ : TyVarCtx}
    (σ : Lifetime → Lifetime)
    {Γ : BC.LftCtx} {v : Value} {τ : BC.Value}
    (h : SharedSubtypeVT D Δ Γ v τ) :
    SharedSubtypeVT D Δ (BC.LftCtx.substLifetimesTight σ Γ)
      (v.substLifetimes σ) (τ.substLifetimes σ) := by
  induction h with
  | lit hv hτ =>
      subst_vars
      simp only [Value.substLifetimes, BC.Literal.Val.toType,
        BC.Value.substLifetimes]
      exact .lit rfl rfl
  | var hv hτ hcontains =>
      subst_vars
      simp only [Value.substLifetimes, BC.Value.substLifetimes]
      exact .var rfl rfl hcontains
  | tuple hv hτ hlen hcomponents ih =>
      subst_vars
      simp only [Value.substLifetimes, BC.Value.substLifetimes]
      exact .tuple rfl rfl (by simpa) (fun i hi => by
        have hcomponent := ih i (by simpa using hi)
        simpa only [List.getElem_map] using hcomponent)
  | mutBorrow hv hτ hle hc _ ih =>
      subst_vars
      simp only [Value.substLifetimes, BC.Value.substLifetimes]
      exact .mutBorrow rfl rfl
        (BC.LftLe.substLifetimesTight σ hle)
        (BC.Compat.substLifetimes σ hc) ih
  | deadMutBorrow hv hτ hle hc hshared =>
      subst_vars
      rename_i α β τ_p τ'_p τ_c τ'_c v_inner
      cases v_inner with
      | none =>
          simp only [Value.substLifetimes, BC.Value.substLifetimes]
          exact .deadMutBorrow rfl rfl
            (BC.LftLe.substLifetimesTight σ hle)
            (BC.Compat.substLifetimes σ hc)
            (BC.SharedSubtype.substLifetimes σ hshared)
      | some w =>
          simp only [Value.substLifetimes, BC.Value.substLifetimes]
          exact .deadMutBorrow rfl rfl
            (BC.LftLe.substLifetimesTight σ hle)
            (BC.Compat.substLifetimes σ hc)
            (BC.SharedSubtype.substLifetimes σ hshared)
  | deadMutBorrowSkip hv _ ih =>
      subst_vars
      simp only [Value.substLifetimes]
      exact .deadMutBorrowSkip rfl ih
  | shrBorrow hv hτ hle hshared =>
      subst_vars
      simp only [Value.substLifetimes, BC.Value.substLifetimes]
      exact .shrBorrow rfl rfl
        (BC.LftLe.substLifetimesTight σ hle)
        (BC.SharedSubtype.substLifetimes σ hshared)
  | deadShrBorrow hv hτ hle hshared =>
      subst_vars
      rename_i α β τ_b τ' v_inner
      cases v_inner with
      | none =>
          simp only [Value.substLifetimes, BC.Value.substLifetimes]
          exact .deadShrBorrow rfl rfl
            (BC.LftLe.substLifetimesTight σ hle)
            (BC.SharedSubtype.substLifetimes σ hshared)
      | some w =>
          simp only [Value.substLifetimes, BC.Value.substLifetimes]
          exact .deadShrBorrow rfl rfl
            (BC.LftLe.substLifetimesTight σ hle)
            (BC.SharedSubtype.substLifetimes σ hshared)
  | deadShrBorrowSkip hv _ ih =>
      subst_vars
      simp only [Value.substLifetimes]
      exact .deadShrBorrowSkip rfl ih
  | mutLoan hv hle hmem hshared =>
      subst_vars
      have hshared' :=
        BC.SharedSubtype.substLifetimes σ hshared
      simp only [BC.Value.substLifetimes] at hshared'
      simp only [Value.substLifetimes]
      exact .mutLoan rfl
        (BC.LftLe.substLifetimesTight σ hle)
        (List.mem_map.mpr ⟨_, hmem, rfl⟩)
        hshared'
  | virtualMutLoan hv hle hmem hshared =>
      subst_vars
      have hshared' :=
        BC.SharedSubtype.substLifetimes σ hshared
      simp only [BC.Value.substLifetimes] at hshared'
      simp only [Value.substLifetimes]
      exact .virtualMutLoan rfl
        (BC.LftLe.substLifetimesTight σ hle)
        (List.mem_map.mpr ⟨_, hmem, rfl⟩)
        hshared'
  | cyclicMutLoan hv hmem hshared =>
      subst_vars
      have hshared' :=
        BC.SharedSubtype.substLifetimes σ hshared
      simp only [BC.Value.substLifetimes] at hshared'
      simp only [Value.substLifetimes]
      exact .cyclicMutLoan rfl
        (List.mem_map.mpr ⟨_, hmem, rfl⟩)
        hshared'
  | cyclicMutBorrow hv hτ hge hc hshared =>
      subst_vars
      simp only [Value.substLifetimes, BC.Value.substLifetimes]
      exact .cyclicMutBorrow rfl rfl
        (BC.LftLe.substLifetimesTight σ hge)
        (BC.Compat.substLifetimes σ hc)
        (BC.SharedSubtype.substLifetimes σ hshared)
  | fakeMutLoan hv hτ hle _ ih =>
      subst_vars
      simp only [Value.substLifetimes, BC.Value.substLifetimes]
      exact .fakeMutLoan rfl rfl
        (BC.LftLe.substLifetimesTight σ hle) ih
  | virtualMutLoanSkip hv _ ih =>
      subst_vars
      simp only [Value.substLifetimes]
      exact .virtualMutLoanSkip rfl ih
  | fakeMutLoanSkip hv _ ih =>
      subst_vars
      simp only [Value.substLifetimes]
      exact .fakeMutLoanSkip rfl ih
  | shrLoan hv hτ _ ih =>
      subst_vars
      simp only [Value.substLifetimes, BC.Value.substLifetimes]
      exact .shrLoan rfl rfl ih
  | box hv hτ _ ih =>
      subst_vars
      simp only [Value.substLifetimes, BC.Value.substLifetimes]
      exact .box rfl rfl ih
  | botBot hv hτ hc =>
      subst_vars
      rename_i v_inner τ₀ τ_b
      cases v_inner with
      | none =>
          simp only [Value.substLifetimes, BC.Value.substLifetimes]
          exact .botBot rfl rfl (BC.Compat.substLifetimes σ hc)
      | some w =>
          simp only [Value.substLifetimes, BC.Value.substLifetimes]
          exact .botBot rfl rfl (BC.Compat.substLifetimes σ hc)
  | botEnter hv _ ih =>
      subst_vars
      simp only [Value.substLifetimes]
      exact .botEnter rfl ih
  | bot hτ hc =>
      subst_vars
      simp only [BC.Value.substLifetimes]
      exact .bot rfl (CompatType.substLifetimes σ hc)
  | shrLoanLeft hv _ ih =>
      subst_vars
      simp only [Value.substLifetimes]
      exact .shrLoanLeft rfl ih
  | mutLoanRight hτ _ ih =>
      subst_vars
      rw [BC.LftCtx.substLifetimesTight_kill σ] at ih
      simp only [BC.Value.substLifetimes]
      exact .mutLoanRight rfl ih
  | shrLoanRight hτ _ ih =>
      subst_vars
      simp only [BC.Value.substLifetimes]
      exact .shrLoanRight rfl ih
  | mutBorrowDeadRight hτ hdead hc =>
      subst_vars
      have hc' := CompatType.substLifetimes σ hc
      simp only [BC.Value.substLifetimes] at hc'
      simp only [BC.Value.substLifetimes]
      exact .mutBorrowDeadRight rfl
        (BC.LftDead.substLifetimesTight σ hdead)
        hc'
  | shrBorrowDeadRight hτ hdead hc =>
      subst_vars
      have hc' := CompatType.substLifetimes σ hc
      simp only [BC.Value.substLifetimes] at hc'
      simp only [BC.Value.substLifetimes]
      exact .shrBorrowDeadRight rfl
        (BC.LftDead.substLifetimesTight σ hdead)
        hc'
  | adt hv hτ hcompat hidx hm hfield hlen _ ih =>
      subst hv
      subst hτ
      subst hfield
      have hcompat' := BC.Compat.substLifetimes σ hcompat
      simp only [BC.Value.substLifetimes] at hcompat'
      simp only [Value.substLifetimes, BC.Value.substLifetimes]
      /- `SharedSubtype-Adt`'s header premise is a context-free `BC.Compat`,
         and substituting the lifetimes of the target arguments substitutes them
         in the declared field types (`fieldTypes_substLifetimes`). -/
      refine .adt rfl rfl hcompat' hidx hm
        (BC.TypeDecl.fieldTypes_substLifetimes (σ := σ) rfl)
        (by simpa using hlen) (fun k hk hk' => ?_)
      have hf := ih k (by simpa using hk) (by simpa using hk')
      simpa only [List.getElem_map] using hf
  | cons hv hτ hcompat hlen _ ih =>
      subst_vars
      have hcompat' := BC.Compat.substLifetimes σ hcompat
      simp only [BC.Value.substLifetimes] at hcompat'
      simp only [Value.substLifetimes, BC.Value.substLifetimes]
      exact .cons rfl rfl hcompat' (by simpa) (fun k hk => by
        have hf := ih k (by simpa using hk)
        simpa only [List.getElem_map] using hf)

private theorem Read.substLifetimes
    (σ : Lifetime → Lifetime) {v v' : Value}
    {P : PathElems} (h : Read v P v') :
    Read (v.substLifetimes σ) P (v'.substLifetimes σ) := by
  induction h with
  | base hP hv =>
      subst_vars
      exact .base rfl rfl
  | var hv hP _ ih =>
      subst_vars
      simp only [Value.substLifetimes]
      exact .var rfl rfl ih
  | derefBox hv hP _ ih =>
      subst_vars
      simp only [Value.substLifetimes]
      exact .derefBox rfl rfl ih
  | derefMutBorrow hv hP _ ih =>
      subst_vars
      simp only [Value.substLifetimes]
      exact .derefMutBorrow rfl rfl ih
  | cyclicMutBorrow hv hP _ ih =>
      subst_vars
      simp only [Value.substLifetimes]
      exact .cyclicMutBorrow rfl rfl ih
  | deadMutBorrow hv hP _ ih =>
      subst_vars
      simp only [Value.substLifetimes]
      exact .deadMutBorrow rfl rfl ih
  | deadShrBorrow hv hP _ ih =>
      subst_vars
      simp only [Value.substLifetimes]
      exact .deadShrBorrow rfl rfl ih
  | virtualMutLoan hv hP _ ih =>
      subst_vars
      simp only [Value.substLifetimes]
      exact .virtualMutLoan rfl rfl ih
  | fakeMutLoan hv hP _ ih =>
      subst_vars
      simp only [Value.substLifetimes]
      exact .fakeMutLoan rfl rfl ih
  | bot hv hP _ ih =>
      subst_vars
      simp only [Value.substLifetimes]
      exact .bot rfl rfl ih
  | shrLoan hv hP _ ih =>
      subst_vars
      simp only [Value.substLifetimes]
      exact .shrLoan rfl rfl ih
  | fieldTuple hv hlookup hP _ ih =>
      subst_vars
      simp only [Value.substLifetimes]
      exact .fieldTuple rfl (by
        simp [List.getElem?_map, hlookup]) rfl ih
  | fieldAdt hv hlookup hP _ ih =>
      subst_vars
      simp only [Value.substLifetimes]
      exact .fieldAdt rfl (by
        simp [List.getElem?_map, hlookup]) rfl ih

private theorem Env.lookup_substLifetimes
    (σ : Lifetime → Lifetime) (Ω : Env) (i : Nat) :
    (Ω.substLifetimes σ).lookup i =
      (Ω.lookup i).map (Value.substLifetimes σ) := by
  cases Ω with
  | mk bindings =>
      simp [Env.substLifetimes, Env.lookup, Function.comp_def]

private theorem EnvRead.substLifetimes
    (σ : Lifetime → Lifetime) {Ω : Env}
    {π : Path} {v : Value} (h : EnvRead Ω π v) :
    EnvRead (Ω.substLifetimes σ) π (v.substLifetimes σ) := by
  cases h with
  | base hlook hread =>
      exact .base (by
        rw [Env.lookup_substLifetimes, hlook]
        rfl) (Read.substLifetimes σ hread)

/-! ### Inverting a read along a lifetime substitution

`Reorg-SubstLifetimes` used to invert a read by applying the inverse renaming to
the whole environment. A *collapsing* `σ` has no inverse, so the inversion is
done structurally instead: substitution never changes a value's constructor, so
it commutes with the single projection step `Read` performs at a time, and a
read in `Ω.substLifetimes σ` is exactly the `σ`-image of a read in `Ω`. -/

/-- One projection step of `Read`, as a function. `Read` is a chain of these. -/
private def stepValue (v : Value) (p : PathElem) : Option Value :=
  match v with
  | .lit _ => none
  | .var _ inner => match p with | .var => some inner | _ => none
  | .tuple vs => match p with | .field i => vs[i]? | _ => none
  | .mutLoan _ _ _ _ _ _ => none
  | .mutBorrow _ _ _ _ v_c => match p with | .deref => some v_c | _ => none
  | .deadMutBorrow _ _ _ none => none
  | .deadMutBorrow _ _ _ (some v_i) =>
      match p with | .bot => some v_i | _ => none
  | .cyclicMutLoan _ _ _ _ _ => none
  | .cyclicMutBorrow _ _ _ _ v_c =>
      match p with | .cycle => some v_c | _ => none
  | .virtualMutLoan _ _ v_i _ _ =>
      match p with | .loan => some v_i | _ => none
  | .fakeMutLoan _ v_i => match p with | .loan => some v_i | _ => none
  | .shrLoan _ _ _ v_i => match p with | .loan => some v_i | _ => none
  | .shrBorrow _ _ _ _ _ _ => none
  | .deadShrBorrow _ _ none => none
  | .deadShrBorrow _ _ (some v_i) =>
      match p with | .bot => some v_i | _ => none
  | .box v₀ => match p with | .deref => some v₀ | _ => none
  | .adt _ _ _ _ _ υs => match p with | .field f => υs[f]? | _ => none
  | .bot none _ => none
  | .bot (some v_i) _ => match p with | .bot => some v_i | _ => none

private theorem stepValue_substLifetimes (σ : Lifetime → Lifetime)
    (v : Value) (p : PathElem) :
    stepValue (v.substLifetimes σ) p =
      (stepValue v p).map (Value.substLifetimes σ) := by
  cases v with
  | lit => simp [Value.substLifetimes, stepValue]
  | var name inner =>
      cases p with
      | deref => simp [Value.substLifetimes, stepValue]
      | loan => simp [Value.substLifetimes, stepValue]
      | bot => simp [Value.substLifetimes, stepValue]
      | var => simp [Value.substLifetimes, stepValue]
      | cycle => simp [Value.substLifetimes, stepValue]
      | field => simp [Value.substLifetimes, stepValue]
  | tuple vs =>
      cases p with
      | deref => simp [Value.substLifetimes, stepValue]
      | loan => simp [Value.substLifetimes, stepValue]
      | bot => simp [Value.substLifetimes, stepValue]
      | var => simp [Value.substLifetimes, stepValue]
      | cycle => simp [Value.substLifetimes, stepValue]
      | field i =>
          simp [Value.substLifetimes, stepValue, List.getElem?_map]
  | mutLoan => simp [Value.substLifetimes, stepValue]
  | mutBorrow ℓ α₀ α τ_p v_c =>
      cases p with
      | deref => simp [Value.substLifetimes, stepValue]
      | loan => simp [Value.substLifetimes, stepValue]
      | bot => simp [Value.substLifetimes, stepValue]
      | var => simp [Value.substLifetimes, stepValue]
      | cycle => simp [Value.substLifetimes, stepValue]
      | field => simp [Value.substLifetimes, stepValue]
  | deadMutBorrow α τ_p τ_c inner =>
      cases inner with
      | none => simp [Value.substLifetimes, stepValue]
      | some v_i =>
          cases p with
          | deref => simp [Value.substLifetimes, stepValue]
          | loan => simp [Value.substLifetimes, stepValue]
          | bot => simp [Value.substLifetimes, stepValue]
          | var => simp [Value.substLifetimes, stepValue]
          | cycle => simp [Value.substLifetimes, stepValue]
          | field => simp [Value.substLifetimes, stepValue]
  | cyclicMutLoan => simp [Value.substLifetimes, stepValue]
  | cyclicMutBorrow ℓ β τ_p τ_c v_c =>
      cases p with
      | deref => simp [Value.substLifetimes, stepValue]
      | loan => simp [Value.substLifetimes, stepValue]
      | bot => simp [Value.substLifetimes, stepValue]
      | var => simp [Value.substLifetimes, stepValue]
      | cycle => simp [Value.substLifetimes, stepValue]
      | field => simp [Value.substLifetimes, stepValue]
  | virtualMutLoan α₀ α v_i τ_f τs =>
      cases p with
      | deref => simp [Value.substLifetimes, stepValue]
      | loan => simp [Value.substLifetimes, stepValue]
      | bot => simp [Value.substLifetimes, stepValue]
      | var => simp [Value.substLifetimes, stepValue]
      | cycle => simp [Value.substLifetimes, stepValue]
      | field => simp [Value.substLifetimes, stepValue]
  | fakeMutLoan α v_i =>
      cases p with
      | deref => simp [Value.substLifetimes, stepValue]
      | loan => simp [Value.substLifetimes, stepValue]
      | bot => simp [Value.substLifetimes, stepValue]
      | var => simp [Value.substLifetimes, stepValue]
      | cycle => simp [Value.substLifetimes, stepValue]
      | field => simp [Value.substLifetimes, stepValue]
  | shrLoan vis ℓ α v_i =>
      cases p with
      | deref => simp [Value.substLifetimes, stepValue]
      | loan => simp [Value.substLifetimes, stepValue]
      | bot => simp [Value.substLifetimes, stepValue]
      | var => simp [Value.substLifetimes, stepValue]
      | cycle => simp [Value.substLifetimes, stepValue]
      | field => simp [Value.substLifetimes, stepValue]
  | shrBorrow => simp [Value.substLifetimes, stepValue]
  | deadShrBorrow α τ inner =>
      cases inner with
      | none => simp [Value.substLifetimes, stepValue]
      | some v_i =>
          cases p with
          | deref => simp [Value.substLifetimes, stepValue]
          | loan => simp [Value.substLifetimes, stepValue]
          | bot => simp [Value.substLifetimes, stepValue]
          | var => simp [Value.substLifetimes, stepValue]
          | cycle => simp [Value.substLifetimes, stepValue]
          | field => simp [Value.substLifetimes, stepValue]
  | box v₀ =>
      cases p with
      | deref => simp [Value.substLifetimes, stepValue]
      | loan => simp [Value.substLifetimes, stepValue]
      | bot => simp [Value.substLifetimes, stepValue]
      | var => simp [Value.substLifetimes, stepValue]
      | cycle => simp [Value.substLifetimes, stepValue]
      | field => simp [Value.substLifetimes, stepValue]
  | adt T n? cns αs τs υs =>
      cases p with
      | deref => simp [Value.substLifetimes, stepValue]
      | loan => simp [Value.substLifetimes, stepValue]
      | bot => simp [Value.substLifetimes, stepValue]
      | var => simp [Value.substLifetimes, stepValue]
      | cycle => simp [Value.substLifetimes, stepValue]
      | field f =>
          simp [Value.substLifetimes, stepValue, List.getElem?_map]
  | bot inner τ =>
      cases inner with
      | none => simp [Value.substLifetimes, stepValue]
      | some v_i =>
          cases p with
          | deref => simp [Value.substLifetimes, stepValue]
          | loan => simp [Value.substLifetimes, stepValue]
          | bot => simp [Value.substLifetimes, stepValue]
          | var => simp [Value.substLifetimes, stepValue]
          | cycle => simp [Value.substLifetimes, stepValue]
          | field => simp [Value.substLifetimes, stepValue]

/-- Reading along the empty path returns the value itself. -/
private theorem Read.eq_of_nil {v w : Value} (h : Read v [] w) : w = v := by
  cases h with
  | base _ hv => exact hv
  | var _ hP _ => simp at hP
  | derefBox _ hP _ => simp at hP
  | derefMutBorrow _ hP _ => simp at hP
  | deadMutBorrow _ hP _ => simp at hP
  | deadShrBorrow _ hP _ => simp at hP
  | cyclicMutBorrow _ hP _ => simp at hP
  | virtualMutLoan _ hP _ => simp at hP
  | fakeMutLoan _ hP _ => simp at hP
  | bot _ hP _ => simp at hP
  | shrLoan _ hP _ => simp at hP
  | fieldTuple _ _ hP _ => simp at hP
  | fieldAdt _ _ hP _ => simp at hP

/-- Every read along a non-empty path takes a `stepValue` step first. -/
private theorem Read.step_of_cons {v w : Value} {p : PathElem}
    {Pi : PathElems} (h : Read v (p :: Pi) w) :
    ∃ u, stepValue v p = some u ∧ Read u Pi w := by
  cases h with
  | base hP _ => simp at hP
  | var hv hP hread =>
      subst hv
      injection hP with hp hPi
      subst hp
      subst hPi
      exact ⟨_, rfl, hread⟩
  | derefBox hv hP hread =>
      subst hv
      injection hP with hp hPi
      subst hp
      subst hPi
      exact ⟨_, rfl, hread⟩
  | derefMutBorrow hv hP hread =>
      subst hv
      injection hP with hp hPi
      subst hp
      subst hPi
      exact ⟨_, rfl, hread⟩
  | deadMutBorrow hv hP hread =>
      subst hv
      injection hP with hp hPi
      subst hp
      subst hPi
      exact ⟨_, rfl, hread⟩
  | deadShrBorrow hv hP hread =>
      subst hv
      injection hP with hp hPi
      subst hp
      subst hPi
      exact ⟨_, rfl, hread⟩
  | cyclicMutBorrow hv hP hread =>
      subst hv
      injection hP with hp hPi
      subst hp
      subst hPi
      exact ⟨_, rfl, hread⟩
  | virtualMutLoan hv hP hread =>
      subst hv
      injection hP with hp hPi
      subst hp
      subst hPi
      exact ⟨_, rfl, hread⟩
  | fakeMutLoan hv hP hread =>
      subst hv
      injection hP with hp hPi
      subst hp
      subst hPi
      exact ⟨_, rfl, hread⟩
  | bot hv hP hread =>
      subst hv
      injection hP with hp hPi
      subst hp
      subst hPi
      exact ⟨_, rfl, hread⟩
  | shrLoan hv hP hread =>
      subst hv
      injection hP with hp hPi
      subst hp
      subst hPi
      exact ⟨_, rfl, hread⟩
  | fieldTuple hv hlookup hP hread =>
      subst hv
      injection hP with hp hPi
      subst hp
      subst hPi
      exact ⟨_, hlookup, hread⟩
  | fieldAdt hv hlookup hP hread =>
      subst hv
      injection hP with hp hPi
      subst hp
      subst hPi
      exact ⟨_, hlookup, hread⟩

/-- The converse of `Read.step_of_cons`: a `stepValue` step prefixes a read. -/
private theorem Read.cons_of_step {v u w : Value} {p : PathElem}
    {Pi : PathElems} (hstep : stepValue v p = some u) (h : Read u Pi w) :
    Read v (p :: Pi) w := by
  cases v with
  | lit => simp [stepValue] at hstep
  | var name inner =>
      cases p with
      | deref => simp [stepValue] at hstep
      | loan => simp [stepValue] at hstep
      | bot => simp [stepValue] at hstep
      | cycle => simp [stepValue] at hstep
      | field => simp [stepValue] at hstep
      | var =>
          simp only [stepValue, Option.some.injEq] at hstep
          subst hstep
          exact .var rfl rfl h
  | tuple vs =>
      cases p with
      | deref => simp [stepValue] at hstep
      | loan => simp [stepValue] at hstep
      | bot => simp [stepValue] at hstep
      | cycle => simp [stepValue] at hstep
      | var => simp [stepValue] at hstep
      | field i => exact .fieldTuple rfl (by simpa [stepValue] using hstep) rfl h
  | mutLoan => simp [stepValue] at hstep
  | mutBorrow ℓ α₀ α τ_p v_c =>
      cases p with
      | loan => simp [stepValue] at hstep
      | bot => simp [stepValue] at hstep
      | cycle => simp [stepValue] at hstep
      | var => simp [stepValue] at hstep
      | field => simp [stepValue] at hstep
      | deref =>
          simp only [stepValue, Option.some.injEq] at hstep
          subst hstep
          exact .derefMutBorrow rfl rfl h
  | deadMutBorrow α τ_p τ_c inner =>
      cases inner with
      | none => simp [stepValue] at hstep
      | some v_i =>
          cases p with
          | deref => simp [stepValue] at hstep
          | loan => simp [stepValue] at hstep
          | cycle => simp [stepValue] at hstep
          | var => simp [stepValue] at hstep
          | field => simp [stepValue] at hstep
          | bot =>
              simp only [stepValue, Option.some.injEq] at hstep
              subst hstep
              exact .deadMutBorrow rfl rfl h
  | cyclicMutLoan => simp [stepValue] at hstep
  | cyclicMutBorrow ℓ β τ_p τ_c v_c =>
      cases p with
      | deref => simp [stepValue] at hstep
      | loan => simp [stepValue] at hstep
      | bot => simp [stepValue] at hstep
      | var => simp [stepValue] at hstep
      | field => simp [stepValue] at hstep
      | cycle =>
          simp only [stepValue, Option.some.injEq] at hstep
          subst hstep
          exact .cyclicMutBorrow rfl rfl h
  | virtualMutLoan α₀ α v_i τ_f τs =>
      cases p with
      | deref => simp [stepValue] at hstep
      | bot => simp [stepValue] at hstep
      | cycle => simp [stepValue] at hstep
      | var => simp [stepValue] at hstep
      | field => simp [stepValue] at hstep
      | loan =>
          simp only [stepValue, Option.some.injEq] at hstep
          subst hstep
          exact .virtualMutLoan rfl rfl h
  | fakeMutLoan α v_i =>
      cases p with
      | deref => simp [stepValue] at hstep
      | bot => simp [stepValue] at hstep
      | cycle => simp [stepValue] at hstep
      | var => simp [stepValue] at hstep
      | field => simp [stepValue] at hstep
      | loan =>
          simp only [stepValue, Option.some.injEq] at hstep
          subst hstep
          exact .fakeMutLoan rfl rfl h
  | shrLoan vis ℓ α v_i =>
      cases p with
      | deref => simp [stepValue] at hstep
      | bot => simp [stepValue] at hstep
      | cycle => simp [stepValue] at hstep
      | var => simp [stepValue] at hstep
      | field => simp [stepValue] at hstep
      | loan =>
          simp only [stepValue, Option.some.injEq] at hstep
          subst hstep
          exact .shrLoan rfl rfl h
  | shrBorrow => simp [stepValue] at hstep
  | deadShrBorrow α τ inner =>
      cases inner with
      | none => simp [stepValue] at hstep
      | some v_i =>
          cases p with
          | deref => simp [stepValue] at hstep
          | loan => simp [stepValue] at hstep
          | cycle => simp [stepValue] at hstep
          | var => simp [stepValue] at hstep
          | field => simp [stepValue] at hstep
          | bot =>
              simp only [stepValue, Option.some.injEq] at hstep
              subst hstep
              exact .deadShrBorrow rfl rfl h
  | box v₀ =>
      cases p with
      | loan => simp [stepValue] at hstep
      | bot => simp [stepValue] at hstep
      | cycle => simp [stepValue] at hstep
      | var => simp [stepValue] at hstep
      | field => simp [stepValue] at hstep
      | deref =>
          simp only [stepValue, Option.some.injEq] at hstep
          subst hstep
          exact .derefBox rfl rfl h
  | adt T n? cns αs τs υs =>
      cases p with
      | deref => simp [stepValue] at hstep
      | loan => simp [stepValue] at hstep
      | bot => simp [stepValue] at hstep
      | cycle => simp [stepValue] at hstep
      | var => simp [stepValue] at hstep
      | field f => exact .fieldAdt rfl (by simpa [stepValue] using hstep) rfl h
  | bot inner τ =>
      cases inner with
      | none => simp [stepValue] at hstep
      | some v_i =>
          cases p with
          | deref => simp [stepValue] at hstep
          | loan => simp [stepValue] at hstep
          | cycle => simp [stepValue] at hstep
          | var => simp [stepValue] at hstep
          | field => simp [stepValue] at hstep
          | bot =>
              simp only [stepValue, Option.some.injEq] at hstep
              subst hstep
              exact .bot rfl rfl h

private theorem Read.substLifetimes_inv (σ : Lifetime → Lifetime) :
    ∀ (P : PathElems) {v₀ w : Value},
      Read (v₀.substLifetimes σ) P w →
      ∃ w₀, Read v₀ P w₀ ∧ w₀.substLifetimes σ = w := by
  intro P
  induction P with
  | nil =>
      intro v₀ w h
      exact ⟨v₀, .base rfl rfl, (Read.eq_of_nil h).symm⟩
  | cons p Pi ih =>
      intro v₀ w h
      obtain ⟨u, hstep, hread⟩ := Read.step_of_cons h
      rw [stepValue_substLifetimes] at hstep
      obtain ⟨u₀, hstep₀, rfl⟩ := Option.map_eq_some_iff.mp hstep
      obtain ⟨w₀, hread₀, hw⟩ := ih hread
      exact ⟨w₀, Read.cons_of_step hstep₀ hread₀, hw⟩

private theorem EnvRead.substLifetimes_inv (σ : Lifetime → Lifetime)
    {Ω : Env} {π : Path} {v : Value}
    (h : EnvRead (Ω.substLifetimes σ) π v) :
    ∃ v₀, EnvRead Ω π v₀ ∧ v₀.substLifetimes σ = v := by
  cases h with
  | base hlook hread =>
      rw [Env.lookup_substLifetimes] at hlook
      obtain ⟨u₀, hlook₀, rfl⟩ := Option.map_eq_some_iff.mp hlook
      obtain ⟨w₀, hread₀, hw⟩ := Read.substLifetimes_inv σ _ hread
      exact ⟨w₀, .base hlook₀ hread₀, hw⟩

/-! #### Inverting the value shapes the environment invariant reads -/

private theorem Value.substLifetimes_eq_mutLoan {σ : Lifetime → Lifetime}
    {v : Value} {vis : Bool} {ℓ : LoanId} {α₀ α : Lifetime}
    {τ_f : BC.Value} {τs : List BC.Value}
    (h : v.substLifetimes σ = .mutLoan vis ℓ α₀ α τ_f τs) :
    ∃ α₀' α' τ_f' τs', v = .mutLoan vis ℓ α₀' α' τ_f' τs' ∧
      σ α₀' = α₀ ∧ σ α' = α ∧ τ_f'.substLifetimes σ = τ_f ∧
      τs'.map (BC.Value.substLifetimes σ) = τs := by
  cases v with
  | lit => simp [Value.substLifetimes] at h
  | var => simp [Value.substLifetimes] at h
  | tuple => simp [Value.substLifetimes] at h
  | mutBorrow => simp [Value.substLifetimes] at h
  | deadMutBorrow _ _ _ inner =>
      cases inner with
      | none => simp [Value.substLifetimes] at h
      | some => simp [Value.substLifetimes] at h
  | cyclicMutLoan => simp [Value.substLifetimes] at h
  | cyclicMutBorrow => simp [Value.substLifetimes] at h
  | virtualMutLoan => simp [Value.substLifetimes] at h
  | fakeMutLoan => simp [Value.substLifetimes] at h
  | shrLoan => simp [Value.substLifetimes] at h
  | shrBorrow => simp [Value.substLifetimes] at h
  | deadShrBorrow _ _ inner =>
      cases inner with
      | none => simp [Value.substLifetimes] at h
      | some => simp [Value.substLifetimes] at h
  | box => simp [Value.substLifetimes] at h
  | adt => simp [Value.substLifetimes] at h
  | bot inner =>
      cases inner with
      | none => simp [Value.substLifetimes] at h
      | some => simp [Value.substLifetimes] at h
  | mutLoan vis' ℓ' α₀' α' τ_f' τs' =>
      simp only [Value.substLifetimes, Value.mutLoan.injEq] at h
      obtain ⟨hvis, hℓ, hα₀, hα, hτ_f, hτs⟩ := h
      subst hvis
      subst hℓ
      exact ⟨α₀', α', τ_f', τs', rfl, hα₀, hα, hτ_f, hτs⟩

private theorem Value.substLifetimes_eq_mutBorrow {σ : Lifetime → Lifetime}
    {v : Value} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
    {τ_p : BC.Value} {v_c : Value}
    (h : v.substLifetimes σ = .mutBorrow ℓ α₀ α τ_p v_c) :
    ∃ α₀' α' τ_p' v_c', v = .mutBorrow ℓ α₀' α' τ_p' v_c' ∧
      σ α₀' = α₀ ∧ α'.map σ = α ∧ τ_p'.substLifetimes σ = τ_p ∧
      v_c'.substLifetimes σ = v_c := by
  cases v with
  | lit => simp [Value.substLifetimes] at h
  | var => simp [Value.substLifetimes] at h
  | tuple => simp [Value.substLifetimes] at h
  | mutLoan => simp [Value.substLifetimes] at h
  | deadMutBorrow _ _ _ inner =>
      cases inner with
      | none => simp [Value.substLifetimes] at h
      | some => simp [Value.substLifetimes] at h
  | cyclicMutLoan => simp [Value.substLifetimes] at h
  | cyclicMutBorrow => simp [Value.substLifetimes] at h
  | virtualMutLoan => simp [Value.substLifetimes] at h
  | fakeMutLoan => simp [Value.substLifetimes] at h
  | shrLoan => simp [Value.substLifetimes] at h
  | shrBorrow => simp [Value.substLifetimes] at h
  | deadShrBorrow _ _ inner =>
      cases inner with
      | none => simp [Value.substLifetimes] at h
      | some => simp [Value.substLifetimes] at h
  | box => simp [Value.substLifetimes] at h
  | adt => simp [Value.substLifetimes] at h
  | bot inner =>
      cases inner with
      | none => simp [Value.substLifetimes] at h
      | some => simp [Value.substLifetimes] at h
  | mutBorrow ℓ' α₀' α' τ_p' v_c' =>
      simp only [Value.substLifetimes, Value.mutBorrow.injEq] at h
      obtain ⟨hℓ, hα₀, hα, hτ_p, hv_c⟩ := h
      subst hℓ
      exact ⟨α₀', α', τ_p', v_c', rfl, hα₀, hα, hτ_p, hv_c⟩

private theorem Value.substLifetimes_eq_cyclicMutLoan
    {σ : Lifetime → Lifetime} {v : Value} {vis : Bool} {ℓ : LoanId}
    {α : Option Lifetime} {τ_f : BC.Value} {τs : List BC.Value}
    (h : v.substLifetimes σ = .cyclicMutLoan vis ℓ α τ_f τs) :
    ∃ α' τ_f' τs', v = .cyclicMutLoan vis ℓ α' τ_f' τs' ∧
      α'.map σ = α ∧ τ_f'.substLifetimes σ = τ_f ∧
      τs'.map (BC.Value.substLifetimes σ) = τs := by
  cases v with
  | lit => simp [Value.substLifetimes] at h
  | var => simp [Value.substLifetimes] at h
  | tuple => simp [Value.substLifetimes] at h
  | mutLoan => simp [Value.substLifetimes] at h
  | mutBorrow => simp [Value.substLifetimes] at h
  | deadMutBorrow _ _ _ inner =>
      cases inner with
      | none => simp [Value.substLifetimes] at h
      | some => simp [Value.substLifetimes] at h
  | cyclicMutBorrow => simp [Value.substLifetimes] at h
  | virtualMutLoan => simp [Value.substLifetimes] at h
  | fakeMutLoan => simp [Value.substLifetimes] at h
  | shrLoan => simp [Value.substLifetimes] at h
  | shrBorrow => simp [Value.substLifetimes] at h
  | deadShrBorrow _ _ inner =>
      cases inner with
      | none => simp [Value.substLifetimes] at h
      | some => simp [Value.substLifetimes] at h
  | box => simp [Value.substLifetimes] at h
  | adt => simp [Value.substLifetimes] at h
  | bot inner =>
      cases inner with
      | none => simp [Value.substLifetimes] at h
      | some => simp [Value.substLifetimes] at h
  | cyclicMutLoan vis' ℓ' α' τ_f' τs' =>
      simp only [Value.substLifetimes, Value.cyclicMutLoan.injEq] at h
      obtain ⟨hvis, hℓ, hα, hτ_f, hτs⟩ := h
      subst hvis
      subst hℓ
      exact ⟨α', τ_f', τs', rfl, hα, hτ_f, hτs⟩

private theorem Value.substLifetimes_eq_cyclicMutBorrow
    {σ : Lifetime → Lifetime} {v : Value} {ℓ : LoanId}
    {β : Option Lifetime} {τ_p τ_c : BC.Value} {v_c : Value}
    (h : v.substLifetimes σ = .cyclicMutBorrow ℓ β τ_p τ_c v_c) :
    ∃ β' τ_p' τ_c' v_c', v = .cyclicMutBorrow ℓ β' τ_p' τ_c' v_c' ∧
      β'.map σ = β ∧ τ_p'.substLifetimes σ = τ_p ∧
      τ_c'.substLifetimes σ = τ_c ∧ v_c'.substLifetimes σ = v_c := by
  cases v with
  | lit => simp [Value.substLifetimes] at h
  | var => simp [Value.substLifetimes] at h
  | tuple => simp [Value.substLifetimes] at h
  | mutLoan => simp [Value.substLifetimes] at h
  | mutBorrow => simp [Value.substLifetimes] at h
  | deadMutBorrow _ _ _ inner =>
      cases inner with
      | none => simp [Value.substLifetimes] at h
      | some => simp [Value.substLifetimes] at h
  | cyclicMutLoan => simp [Value.substLifetimes] at h
  | virtualMutLoan => simp [Value.substLifetimes] at h
  | fakeMutLoan => simp [Value.substLifetimes] at h
  | shrLoan => simp [Value.substLifetimes] at h
  | shrBorrow => simp [Value.substLifetimes] at h
  | deadShrBorrow _ _ inner =>
      cases inner with
      | none => simp [Value.substLifetimes] at h
      | some => simp [Value.substLifetimes] at h
  | box => simp [Value.substLifetimes] at h
  | adt => simp [Value.substLifetimes] at h
  | bot inner =>
      cases inner with
      | none => simp [Value.substLifetimes] at h
      | some => simp [Value.substLifetimes] at h
  | cyclicMutBorrow ℓ' β' τ_p' τ_c' v_c' =>
      simp only [Value.substLifetimes, Value.cyclicMutBorrow.injEq] at h
      obtain ⟨hℓ, hβ, hτ_p, hτ_c, hv_c⟩ := h
      subst hℓ
      exact ⟨β', τ_p', τ_c', v_c', rfl, hβ, hτ_p, hτ_c, hv_c⟩

private theorem Value.substLifetimes_eq_shrBorrow {σ : Lifetime → Lifetime}
    {v : Value} {ℓ : LoanId} {P : BC.Projs} {α₀ : Lifetime} {τ₀ : BC.Value}
    {α : Option Lifetime} {τ : BC.Value}
    (h : v.substLifetimes σ = .shrBorrow ℓ P α₀ τ₀ α τ) :
    ∃ α₀' τ₀' α' τ', v = .shrBorrow ℓ P α₀' τ₀' α' τ' ∧
      σ α₀' = α₀ ∧ τ₀'.substLifetimes σ = τ₀ ∧ α'.map σ = α ∧
      τ'.substLifetimes σ = τ := by
  cases v with
  | lit => simp [Value.substLifetimes] at h
  | var => simp [Value.substLifetimes] at h
  | tuple => simp [Value.substLifetimes] at h
  | mutLoan => simp [Value.substLifetimes] at h
  | mutBorrow => simp [Value.substLifetimes] at h
  | deadMutBorrow _ _ _ inner =>
      cases inner with
      | none => simp [Value.substLifetimes] at h
      | some => simp [Value.substLifetimes] at h
  | cyclicMutLoan => simp [Value.substLifetimes] at h
  | cyclicMutBorrow => simp [Value.substLifetimes] at h
  | virtualMutLoan => simp [Value.substLifetimes] at h
  | fakeMutLoan => simp [Value.substLifetimes] at h
  | shrLoan => simp [Value.substLifetimes] at h
  | deadShrBorrow _ _ inner =>
      cases inner with
      | none => simp [Value.substLifetimes] at h
      | some => simp [Value.substLifetimes] at h
  | box => simp [Value.substLifetimes] at h
  | adt => simp [Value.substLifetimes] at h
  | bot inner =>
      cases inner with
      | none => simp [Value.substLifetimes] at h
      | some => simp [Value.substLifetimes] at h
  | shrBorrow ℓ' P' α₀' τ₀' α' τ' =>
      simp only [Value.substLifetimes, Value.shrBorrow.injEq] at h
      obtain ⟨hℓ, hP, hα₀, hτ₀, hα, hτ⟩ := h
      subst hℓ
      subst hP
      exact ⟨α₀', τ₀', α', τ', rfl, hα₀, hτ₀, hα, hτ⟩

private theorem BC.Value.AllValidLifetimes.substLifetimes
    {σ : Lifetime → Lifetime} {Γ : BC.LftCtx}
    (hcompat : LftSubstCompat σ Γ) :
    ∀ {τ : BC.Value}, BC.Value.AllValidLifetimes Γ τ →
      BC.Value.AllValidLifetimes (BC.LftCtx.substLifetimesTight σ Γ)
        (τ.substLifetimes σ) := by
  intro τ h
  have key : ∀ n (τ : BC.Value), sizeOf τ < n →
      BC.Value.AllValidLifetimes Γ τ →
      BC.Value.AllValidLifetimes (BC.LftCtx.substLifetimesTight σ Γ)
        (τ.substLifetimes σ) := by
    intro n
    induction n with
    | zero =>
        intro τ hsize
        omega
    | succ n ih =>
        intro τ hsize h
        cases τ with
        | lit =>
            simp only [BC.Value.substLifetimes, BC.Value.AllValidLifetimes]
        | var =>
            simp only [BC.Value.substLifetimes, BC.Value.AllValidLifetimes]
        | tuple τs =>
            simp only [BC.Value.substLifetimes, BC.Value.AllValidLifetimes] at h ⊢
            have listKey : ∀ τs : List BC.Value,
                BC.Values.AllValidLifetimes Γ τs →
                sizeOf (BC.Value.tuple τs) < n + 1 →
                BC.Values.AllValidLifetimes (BC.LftCtx.substLifetimesTight σ Γ)
                  (τs.map (BC.Value.substLifetimes σ)) := by
              intro τs
              induction τs with
              | nil =>
                  intro hall hsize
                  trivial
              | cons τ τs ihTail =>
                  intro hall hsize
                  exact ⟨ih τ (by simp at hsize; omega) hall.1,
                    ihTail hall.2 (by simp at hsize ⊢; omega)⟩
            exact listKey τs h hsize
        | mutBorrow α τ_p τ_c =>
            simp only [BC.Value.substLifetimes, BC.Value.AllValidLifetimes] at h ⊢
            refine ⟨?_, ih τ_p (by simp_all; omega) h.2.1,
              ih τ_c (by simp_all; omega) h.2.2⟩
            cases α with
            | none => trivial
            | some α => exact BC.LftLive.substLifetimesTight hcompat h.1
        | shrBorrow α τ =>
            simp only [BC.Value.substLifetimes, BC.Value.AllValidLifetimes] at h ⊢
            refine ⟨?_, ih τ (by simp_all; omega) h.2⟩
            cases α with
            | none => trivial
            | some α => exact BC.LftLive.substLifetimesTight hcompat h.1
        | mutLoan α τ =>
            simp only [BC.Value.substLifetimes, BC.Value.AllValidLifetimes] at h ⊢
            refine ⟨?_, ih τ (by simp_all; omega) h.2⟩
            cases α with
            | none => trivial
            | some α => exact BC.LftLive.substLifetimesTight hcompat h.1
        | shrLoan α τ =>
            simp only [BC.Value.substLifetimes, BC.Value.AllValidLifetimes] at h ⊢
            refine ⟨?_, ih τ (by simp_all; omega) h.2⟩
            cases α with
            | none => trivial
            | some α => exact BC.LftLive.substLifetimesTight hcompat h.1
        | box τ =>
            simp only [BC.Value.substLifetimes, BC.Value.AllValidLifetimes] at h ⊢
            exact ih τ (by simp_all; omega) h
        | bot τ =>
            simp only [BC.Value.substLifetimes, BC.Value.AllValidLifetimes]
        | adt T αs τs =>
            simp only [BC.Value.substLifetimes, BC.Value.AllValidLifetimes] at h ⊢
            have listKey : ∀ τs : List BC.Value,
                BC.Values.AllValidLifetimes Γ τs →
                sizeOf τs < n →
                BC.Values.AllValidLifetimes (BC.LftCtx.substLifetimesTight σ Γ)
                  (τs.map (BC.Value.substLifetimes σ)) := by
              intro τs
              induction τs with
              | nil =>
                  intro hall hsize
                  trivial
              | cons τ τs ihTail =>
                  intro hall hsize
                  exact ⟨ih τ (by simp at hsize; omega) hall.1,
                    ihTail hall.2 (by simp at hsize ⊢; omega)⟩
            refine ⟨?_, listKey τs h.2 (by simp at hsize ⊢; omega)⟩
            intro α hα
            obtain ⟨β, hβ, rfl⟩ := List.mem_map.mp hα
            cases β with
            | none => trivial
            | some β => exact BC.LftLive.substLifetimesTight hcompat (h.1 (some β) hβ)
        | cons T m αs τs υs =>
            simp only [BC.Value.substLifetimes, BC.Value.AllValidLifetimes] at h ⊢
            have listKey : ∀ τs : List BC.Value,
                BC.Values.AllValidLifetimes Γ τs →
                sizeOf τs < n →
                BC.Values.AllValidLifetimes (BC.LftCtx.substLifetimesTight σ Γ)
                  (τs.map (BC.Value.substLifetimes σ)) := by
              intro τs
              induction τs with
              | nil =>
                  intro hall hsize
                  trivial
              | cons τ τs ihTail =>
                  intro hall hsize
                  exact ⟨ih τ (by simp at hsize; omega) hall.1,
                    ihTail hall.2 (by simp at hsize ⊢; omega)⟩
            refine ⟨?_, listKey τs h.2.1 (by simp at hsize ⊢; omega),
              listKey υs h.2.2 (by simp at hsize ⊢; omega)⟩
            intro α hα
            obtain ⟨β, hβ, rfl⟩ := List.mem_map.mp hα
            cases β with
            | none => trivial
            | some β => exact BC.LftLive.substLifetimesTight hcompat (h.1 (some β) hβ)
  exact key (sizeOf τ + 1) τ (Nat.lt_succ_self _) h

private theorem Value.AllValidLifetimes.substLifetimes
    {σ : Lifetime → Lifetime} {Γ : BC.LftCtx} {v : Value}
    (hcompat : LftSubstCompat σ Γ)
    (h : Value.AllValidLifetimes Γ v) :
    Value.AllValidLifetimes (BC.LftCtx.substLifetimesTight σ Γ)
      (v.substLifetimes σ) := by
  have key : ∀ n (v : Value), sizeOf v < n →
      Value.AllValidLifetimes Γ v →
      Value.AllValidLifetimes (BC.LftCtx.substLifetimesTight σ Γ)
        (v.substLifetimes σ) := by
    intro n
    induction n with
    | zero =>
        intro v hsize
        omega
    | succ n ih =>
        intro v hsize h
        cases v with
        | lit =>
            simp only [Value.substLifetimes, Value.AllValidLifetimes]
        | var name v =>
            simp only [Value.substLifetimes, Value.AllValidLifetimes]
            exact ih v (by
              simp only [Value.var.sizeOf_spec] at hsize
              omega) h
        | tuple vs =>
            simp only [Value.substLifetimes, Value.AllValidLifetimes] at h ⊢
            have listKey : ∀ vs : List Value,
                Values.AllValidLifetimes Γ vs →
                sizeOf (Value.tuple vs) < n + 1 →
                Values.AllValidLifetimes
                  (BC.LftCtx.substLifetimesTight σ Γ)
                  (vs.map (Value.substLifetimes σ)) := by
              intro vs
              induction vs with
              | nil =>
                  intro hall hsize
                  trivial
              | cons v vs ihTail =>
                  intro hall hsize
                  exact ⟨ih v (by simp at hsize; omega) hall.1,
                    ihTail hall.2 (by simp at hsize ⊢; omega)⟩
            exact listKey vs h hsize
        | mutLoan ℓ α₀ α τ_f τs =>
            simp only [Value.substLifetimes, Value.AllValidLifetimes] at h ⊢
            exact ⟨BC.LftLive.substLifetimesTight hcompat h.1,
              BC.LftLive.substLifetimesTight hcompat h.2.1,
              BC.Value.AllValidLifetimes.substLifetimes hcompat h.2.2.1,
              fun τ hτ => by
                obtain ⟨τ₀, hτ₀, rfl⟩ := List.mem_map.mp hτ
                exact BC.Value.AllValidLifetimes.substLifetimes hcompat
                  (h.2.2.2 τ₀ hτ₀)⟩
        | mutBorrow ℓ α₀ α τ_p v =>
            simp only [Value.substLifetimes, Value.AllValidLifetimes] at h ⊢
            refine ⟨            BC.LftLive.substLifetimesTight hcompat h.1, ?_,
            BC.Value.AllValidLifetimes.substLifetimes hcompat h.2.2.1,
              ih v (by simp_all; omega) h.2.2.2⟩
            cases α with
            | none => trivial
            | some α => exact BC.LftLive.substLifetimesTight hcompat h.2.1
        | deadMutBorrow α τ_p τ_c inner =>
            cases inner with
            | none =>
                simp only [Value.substLifetimes,
                  Value.AllValidLifetimes] at h ⊢
                refine ⟨?_,
                  BC.Value.AllValidLifetimes.substLifetimes hcompat h.2.1,
                  BC.Value.AllValidLifetimes.substLifetimes hcompat h.2.2⟩
                cases α with
                | none => trivial
                | some α =>
                    exact BC.LftLive.substLifetimesTight hcompat h.1
            | some v =>
                simp only [Value.substLifetimes,
                  Value.AllValidLifetimes] at h ⊢
                refine ⟨?_,
                  BC.Value.AllValidLifetimes.substLifetimes hcompat h.2.1,
                  BC.Value.AllValidLifetimes.substLifetimes hcompat h.2.2.1,
                  ih v (by simp_all; omega) h.2.2.2⟩
                cases α with
                | none => trivial
                | some α =>
                    exact BC.LftLive.substLifetimesTight hcompat h.1
        | cyclicMutLoan vis ℓ α τ_f τs =>
            simp only [Value.substLifetimes, Value.AllValidLifetimes] at h ⊢
            refine ⟨?_,
              BC.Value.AllValidLifetimes.substLifetimes hcompat h.2.1,
              fun τ hτ => by
                obtain ⟨τ₀, hτ₀, rfl⟩ := List.mem_map.mp hτ
                exact BC.Value.AllValidLifetimes.substLifetimes hcompat (h.2.2 τ₀ hτ₀)⟩
            cases α with
            | none => trivial
            | some α => exact BC.LftLive.substLifetimesTight hcompat h.1
        | cyclicMutBorrow ℓ β τ_p τ_c v =>
            simp only [Value.substLifetimes, Value.AllValidLifetimes] at h ⊢
            refine ⟨?_,
              BC.Value.AllValidLifetimes.substLifetimes hcompat h.2.1,
              BC.Value.AllValidLifetimes.substLifetimes hcompat h.2.2.1,
              ih v (by simp_all; omega) h.2.2.2⟩
            cases β with
            | none => trivial
            | some β => exact BC.LftLive.substLifetimesTight hcompat h.1
        | virtualMutLoan α₀ α v τ_f τs =>
            simp only [Value.substLifetimes, Value.AllValidLifetimes] at h ⊢
            exact ⟨BC.LftLive.substLifetimesTight hcompat h.1,
              BC.LftLive.substLifetimesTight hcompat h.2.1,
              ih v (by simp_all; omega) h.2.2.1,
              BC.Value.AllValidLifetimes.substLifetimes hcompat h.2.2.2.1,
              fun τ hτ => by
                obtain ⟨τ₀, hτ₀, rfl⟩ := List.mem_map.mp hτ
                exact BC.Value.AllValidLifetimes.substLifetimes hcompat
                  (h.2.2.2.2 τ₀ hτ₀)⟩
        | fakeMutLoan α v =>
            simp only [Value.substLifetimes, Value.AllValidLifetimes] at h ⊢
            refine ⟨?_, ih v (by simp_all; omega) h.2⟩
            cases α with
            | none => trivial
            | some α => exact BC.LftLive.substLifetimesTight hcompat h.1
        | shrLoan vis ℓ α v =>
            simp only [Value.substLifetimes, Value.AllValidLifetimes] at h ⊢
            refine ⟨?_, ih v (by simp_all; omega) h.2⟩
            cases α with
            | none => trivial
            | some α => exact BC.LftLive.substLifetimesTight hcompat h.1
        | shrBorrow ℓ P α₀ τ₀ α τ =>
            simp only [Value.substLifetimes, Value.AllValidLifetimes] at h ⊢
            refine ⟨BC.LftLive.substLifetimesTight hcompat h.1,
              BC.Value.AllValidLifetimes.substLifetimes hcompat h.2.1,
              ?_, BC.Value.AllValidLifetimes.substLifetimes hcompat h.2.2.2⟩
            cases α with
            | none => trivial
            | some α =>
                exact BC.LftLive.substLifetimesTight hcompat h.2.2.1
        | deadShrBorrow α τ inner =>
            cases inner with
            | none =>
                simp only [Value.substLifetimes,
                  Value.AllValidLifetimes] at h ⊢
                refine ⟨?_,
                  BC.Value.AllValidLifetimes.substLifetimes hcompat h.2⟩
                cases α with
                | none => trivial
                | some α =>
                    exact BC.LftLive.substLifetimesTight hcompat h.1
            | some v =>
                simp only [Value.substLifetimes,
                  Value.AllValidLifetimes] at h ⊢
                refine ⟨?_,
                  BC.Value.AllValidLifetimes.substLifetimes hcompat h.2.1,
                  ih v (by simp_all; omega) h.2.2⟩
                cases α with
                | none => trivial
                | some α =>
                    exact BC.LftLive.substLifetimesTight hcompat h.1
        | box v =>
            simp only [Value.substLifetimes]
            exact ih v (by simp_all; omega) h
        | bot inner τ =>
            cases inner with
            | none =>
                simp only [Value.substLifetimes,
                  Value.AllValidLifetimes]
            | some v =>
                simp only [Value.substLifetimes,
                  Value.AllValidLifetimes] at h ⊢
                exact ih v (by simp_all; omega) h
        | adt T n? cns αs τs vs =>
            simp only [Value.substLifetimes,
              Value.AllValidLifetimes] at h ⊢
            have hlft : ∀ γs : List (Option Lifetime),
                (∀ α ∈ γs, BC.LftLiveOpt Γ α) →
                ∀ α ∈ γs.map (fun α => α.map σ),
                  BC.LftLiveOpt (BC.LftCtx.substLifetimesTight σ Γ) α := by
              intro γs hall α hα
              obtain ⟨β, hβ, rfl⟩ := List.mem_map.mp hα
              cases β with
              | none => trivial
              | some β => exact BC.LftLive.substLifetimesTight hcompat (hall (some β) hβ)
            have hvals : ∀ vs : List Value,
                Values.AllValidLifetimes Γ vs →
                sizeOf vs < n →
                Values.AllValidLifetimes (BC.LftCtx.substLifetimesTight σ Γ)
                  (vs.map (Value.substLifetimes σ)) := by
              intro vs
              induction vs with
              | nil => intro _ _; trivial
              | cons w ws ihTail =>
                  intro hall hsizeList
                  exact ⟨ih w (by simp at hsizeList; omega) hall.1,
                    ihTail hall.2 (by simp at hsizeList ⊢; omega)⟩
            refine ⟨hlft αs h.1, ?_,
              hvals vs h.2.2 (by simp at hsize ⊢; omega)⟩
            intro τ hτ
            obtain ⟨τ₀, hτ₀, rfl⟩ := List.mem_map.mp hτ
            exact BC.Value.AllValidLifetimes.substLifetimes hcompat (h.2.1 τ₀ hτ₀)
  exact key (sizeOf v + 1) v (Nat.lt_succ_self _) h

private theorem Value.loans_substLifetimes
    (σ : Lifetime → Lifetime) :
    ∀ v : Value, (v.substLifetimes σ).loans = v.loans := by
  intro v
  have key : ∀ n (v : Value), sizeOf v < n →
      (v.substLifetimes σ).loans = v.loans := by
    intro n
    induction n with
    | zero =>
        intro v hsize
        omega
    | succ n ih =>
        intro v hsize
        cases v with
        | lit =>
            simp [Value.substLifetimes, Value.loans]
        | var name v =>
            simp only [Value.substLifetimes, Value.loans]
            exact ih v (by
              simp only [Value.var.sizeOf_spec] at hsize
              omega)
        | tuple vs =>
            have hvs : ∀ vs : List Value,
                sizeOf (Value.tuple vs) < n + 1 →
                Values.loans (vs.map (Value.substLifetimes σ)) =
                  Values.loans vs := by
              intro vs
              induction vs with
              | nil =>
                  intro hsize
                  rfl
              | cons v vs ihTail =>
                  intro hsize
                  simp [Values.loans,
                    ih v (by simp at hsize; omega),
                    ihTail (by simp at hsize ⊢; omega)]
            simp only [Value.substLifetimes, Value.loans]
            exact hvs vs hsize
        | mutLoan =>
            simp [Value.substLifetimes, Value.loans]
        | mutBorrow ℓ α₀ α τ_p v =>
            simp [Value.substLifetimes, Value.loans,
              ih v (by simp_all; omega)]
        | cyclicMutLoan =>
            simp [Value.substLifetimes, Value.loans]
        | cyclicMutBorrow ℓ β τ_p τ_c v =>
            simp [Value.substLifetimes, Value.loans,
              ih v (by simp_all; omega)]
        | deadMutBorrow α τ_p τ_c inner =>
            cases inner with
            | none =>
                simp [Value.substLifetimes, Value.loans]
            | some v =>
                simp [Value.substLifetimes, Value.loans,
                  ih v (by simp_all; omega)]
        | virtualMutLoan α₀ α v τ_f τs =>
            simp [Value.substLifetimes, Value.loans,
              ih v (by simp_all; omega)]
        | fakeMutLoan α v =>
            simp [Value.substLifetimes, Value.loans,
              ih v (by simp_all; omega)]
        | shrLoan vis ℓ α v =>
            simp [Value.substLifetimes, Value.loans,
              ih v (by simp_all; omega)]
        | shrBorrow =>
            simp [Value.substLifetimes, Value.loans]
        | deadShrBorrow α τ inner =>
            cases inner with
            | none =>
                simp [Value.substLifetimes, Value.loans]
            | some v =>
                simp [Value.substLifetimes, Value.loans,
                  ih v (by simp_all; omega)]
        | box v =>
            simp [Value.substLifetimes, Value.loans,
              ih v (by simp_all; omega)]
        | bot inner τ =>
            cases inner with
            | none =>
                simp [Value.substLifetimes, Value.loans]
            | some v =>
                simp [Value.substLifetimes, Value.loans,
                  ih v (by simp_all; omega)]
        | adt T n? cns αs τs vs =>
            have hvals : ∀ vs : List Value, sizeOf vs < n →
                Values.loans (vs.map (Value.substLifetimes σ))
                  = Values.loans vs := by
              intro vs
              induction vs with
              | nil => intro _; rfl
              | cons w ws ihTail =>
                  intro hsizeList
                  simp only [List.map_cons, Values.loans]
                  rw [ih w (by simp at hsizeList; omega),
                    ihTail (by simp at hsizeList ⊢; omega)]
            simp only [Value.substLifetimes, Value.loans]
            exact hvals vs (by simp at hsize ⊢; omega)
  exact key (sizeOf v + 1) v (Nat.lt_succ_self _)

private theorem Env.loanSet_substLifetimes
    (σ : Lifetime → Lifetime) (Ω : Env) :
    (Ω.substLifetimes σ).loanSet = Ω.loanSet := by
  cases Ω with
  | mk bindings =>
      unfold Env.loanSet Env.loans Env.substLifetimes
      congr 1
      induction bindings with
      | nil => rfl
      | cons p bindings ih =>
          obtain ⟨b, v⟩ := p
          simp [Value.loans_substLifetimes, ih]

private theorem Value.loanId_substLifetimes (σ : Lifetime → Lifetime) (v : Value) :
    (v.substLifetimes σ).loanId = v.loanId := by
  cases v with
  | deadMutBorrow _ _ _ inner =>
      cases inner <;> simp [Value.substLifetimes, Value.loanId]
  | deadShrBorrow _ _ inner =>
      cases inner <;> simp [Value.substLifetimes, Value.loanId]
  | bot inner _ =>
      cases inner <;> simp [Value.substLifetimes, Value.loanId]
  | _ => simp [Value.substLifetimes, Value.loanId]

private theorem Value.mutBorrowId_substLifetimes (σ : Lifetime → Lifetime) (v : Value) :
    (v.substLifetimes σ).mutBorrowId = v.mutBorrowId := by
  cases v with
  | deadMutBorrow _ _ _ inner =>
      cases inner <;> simp [Value.substLifetimes, Value.mutBorrowId]
  | deadShrBorrow _ _ inner =>
      cases inner <;> simp [Value.substLifetimes, Value.mutBorrowId]
  | bot inner _ =>
      cases inner <;> simp [Value.substLifetimes, Value.mutBorrowId]
  | _ => simp [Value.substLifetimes, Value.mutBorrowId]

private theorem relatedMutb.substLifetimes {Δ : TyVarCtx}
    (σ : Lifetime → Lifetime)
    {Γ : BC.LftCtx} {α_l₀ α_b₀ : Lifetime}
    {τ_f τ_p : BC.Value}
    (h : relatedMutb D Δ Γ α_l₀ α_b₀ τ_f τ_p) :
    relatedMutb D Δ (BC.LftCtx.substLifetimesTight σ Γ)
      (σ α_l₀) (σ α_b₀)
      (τ_f.substLifetimes σ) (τ_p.substLifetimes σ) :=
  ⟨congrArg σ h.1,
    BC.Subtype.substLifetimes σ h.2⟩

def Capa.substLifetimes (σ : Lifetime → Lifetime) : Capa → Capa
  | .mut => .mut
  | .immut => .immut
  | .noShrDeref => .noShrDeref
  | .deref α => .deref (σ α)

private theorem Capa.substLifetimes_ne_mut
    (σ : Lifetime → Lifetime) {k : Capa} (h : k ≠ .mut) :
    k.substLifetimes σ ≠ .mut := by
  cases k with
  | «mut» => exact (h rfl).elim
  | immut => simp [Capa.substLifetimes]
  | noShrDeref => simp [Capa.substLifetimes]
  | deref α => simp [Capa.substLifetimes]

private theorem PlaceEval.substLifetimes
    (σ : Lifetime → Lifetime)
    {Γ : BC.LftCtx} {Ω : Env} {π π' : Path}
    {v v' : Value} {P : Projs} {k : Capa}
    (h : PlaceEval Γ Ω π v P k v' π') :
    PlaceEval (BC.LftCtx.substLifetimesTight σ Γ)
      (Ω.substLifetimes σ) π (v.substLifetimes σ) P
      (k.substLifetimes σ) (v'.substLifetimes σ) π' := by
  induction h with
  | base hP hv =>
      subst_vars
      exact .base rfl rfl
  | derefBox hv hP _ ih =>
      subst_vars
      simp only [Value.substLifetimes]
      exact .derefBox rfl rfl ih
  | derefMutBorrow hv hP hallow _ ih =>
      subst_vars
      simp only [Value.substLifetimes]
      exact .derefMutBorrow rfl rfl (by
        rcases hallow with h | h | h
        · exact Or.inl (congrArg (Capa.substLifetimes σ) h)
        · exact Or.inr (Or.inl
            (congrArg (Capa.substLifetimes σ) h))
        · exact Or.inr (Or.inr
            (congrArg (Capa.substLifetimes σ) h))) ih
  | derefMutBorrowDerefCapa hv hP hk hle _ ih =>
      subst_vars
      simp only [Value.substLifetimes]
      exact .derefMutBorrowDerefCapa rfl rfl
        rfl
        (BC.LftLe.substLifetimesTight σ hle) ih
  | derefShrBorrow hv hread hPk hallow _ ih =>
      subst_vars
      have hread' := EnvRead.substLifetimes σ hread
      simp only [Value.substLifetimes] at hread'
      simp only [Value.substLifetimes]
      exact .derefShrBorrow rfl hread' rfl
        (by
          rcases hallow with h | ⟨γ, hk, hle⟩
          · exact Or.inl (congrArg (Capa.substLifetimes σ) h)
          · exact Or.inr ⟨σ γ,
              congrArg (Capa.substLifetimes σ) hk,
              BC.LftLe.substLifetimesTight σ hle⟩) ih
  | enterDeadMutBorrow hv hallow _ ih =>
      subst_vars
      simp only [Value.substLifetimes]
      exact .enterDeadMutBorrow rfl (by
        rcases hallow with h | ⟨β, h⟩
        · exact Or.inl (congrArg (Capa.substLifetimes σ) h)
        · exact Or.inr ⟨σ β,
            congrArg (Capa.substLifetimes σ) h⟩) ih
  | enterDeadShrBorrow hv hallow _ ih =>
      subst_vars
      simp only [Value.substLifetimes]
      exact .enterDeadShrBorrow rfl (by
        rcases hallow with h | ⟨β, h⟩
        · exact Or.inl (congrArg (Capa.substLifetimes σ) h)
        · exact Or.inr ⟨σ β,
            congrArg (Capa.substLifetimes σ) h⟩) ih
  | enterSharedLoan hv hk _ ih =>
      subst_vars
      simp only [Value.substLifetimes]
      exact .enterSharedLoan rfl
        (Capa.substLifetimes_ne_mut σ hk) ih
  | enterVirtualMutLoan hv hallow _ ih =>
      subst_vars
      simp only [Value.substLifetimes]
      exact .enterVirtualMutLoan rfl (by
        rcases hallow with h | ⟨β, h⟩
        · exact Or.inl (congrArg (Capa.substLifetimes σ) h)
        · exact Or.inr ⟨σ β,
            congrArg (Capa.substLifetimes σ) h⟩) ih
  | enterFakeMutLoan hv _ ih =>
      subst_vars
      simp only [Value.substLifetimes]
      exact .enterFakeMutLoan rfl ih
  | cyclicMutLoan hv hborrow _ ih =>
      subst_vars
      have hborrow' := EnvRead.substLifetimes σ hborrow
      simp only [Value.substLifetimes] at hborrow'
      simp only [Value.substLifetimes]
      exact .cyclicMutLoan rfl hborrow' ih
  | enterVirtualBottom hv _ ih =>
      subst_vars
      simp only [Value.substLifetimes]
      exact .enterVirtualBottom rfl ih
  | fieldTuple hv hlookup hP _ ih =>
      subst_vars
      simp only [Value.substLifetimes]
      exact .fieldTuple rfl (by
        simp [List.getElem?_map, hlookup]) rfl ih
  | fieldAdt hv hlookup hP _ ih =>
      subst_vars
      simp only [Value.substLifetimes]
      exact .fieldAdt rfl (by
        simp [List.getElem?_map, hlookup]) rfl ih

private theorem Env.WellFormedAndLive.substLifetimes {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω : Env} (σ : Lifetime → Lifetime)
    (hcompat : LftSubstCompat σ Γ)
    (hfixes : ∀ α ∈ Γ.frozen, σ α = α)
    (h : Env.WellFormedAndLive D Δ Γ Ω) :
    Env.WellFormedAndLive D Δ (BC.LftCtx.substLifetimesTight σ Γ)
      (Ω.substLifetimes σ) := by
  refine
    { lftWf := LftCtxWellFormed.substLifetimesTight h.lftWf hcompat
      declsWf := h.declsWf
      tyVarsConcrete := h.tyVarsConcrete
      tyVarsFrozen := by
        intro name τ hlookup
        exact BC.Value.AllFrozen.substCtx_fixed hcompat hfixes h.lftWf.1
          (h.tyVarsFrozen hlookup)
      tyVarsCopy := h.tyVarsCopy
      tyVarsMove := h.tyVarsMove
      tyVarsForget := by
        intro name inside hconstraint
        obtain ⟨τ, hlookup, hforget⟩ :=
          h.tyVarsForget hconstraint
        exact ⟨τ, hlookup, hforget.mono
          (BC.Ctx.Le.frozenOnly_subst_fixed hcompat hfixes h.lftWf.1)⟩
      bindingsWf := ?_
      mlToMb := ?_
      mbToMl := ?_
      cmlToCmb := ?_
      cmbToCml := ?_
      loanUnique := ?_
      borrowUnique := ?_
      sbToSl := ?_
      allLive := ?_ }
  · intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    obtain ⟨b, v⟩ := q
    exact Value.WellFormed.substLifetimes h.declsWf σ hcompat hfixes
      h.lftWf.1 h.tyVarsFrozen
      (h.bindingsWf (b, v) hq)
  · intro π_l vis ℓ α_l₀ α_l τ_f τs hread
    obtain ⟨v₀, hread₀, hv₀⟩ := EnvRead.substLifetimes_inv σ hread
    obtain ⟨α_l₀', α_l', τ_f', τs', rfl, hα_l₀, hα_l, hτ_f, hτs⟩ :=
      Value.substLifetimes_eq_mutLoan hv₀
    obtain ⟨π_b, α_b₀, α_b, τ_p, v_cur,
      hborrow, hrel⟩ := h.mlToMb hread₀
    have hborrow' := EnvRead.substLifetimes σ hborrow
    simp only [Value.substLifetimes] at hborrow'
    refine ⟨π_b, σ α_b₀, α_b.map σ,
      τ_p.substLifetimes σ, v_cur.substLifetimes σ,
      hborrow', ?_⟩
    simpa only [hα_l₀, hτ_f] using
      relatedMutb.substLifetimes σ hrel
  · intro π_b ℓ α_b₀ α_b τ_p v_cur hread
    obtain ⟨v₀, hread₀, hv₀⟩ := EnvRead.substLifetimes_inv σ hread
    obtain ⟨α_b₀', α_b', τ_p', v_cur', rfl, hα_b₀, hα_b, hτ_p, hv_cur⟩ :=
      Value.substLifetimes_eq_mutBorrow hv₀
    obtain ⟨π_l, vis, α_l₀, α_l, τ_f, τs,
      hloan, hrel⟩ := h.mbToMl hread₀
    have hloan' := EnvRead.substLifetimes σ hloan
    simp only [Value.substLifetimes] at hloan'
    refine ⟨π_l, vis, σ α_l₀, σ α_l,
      τ_f.substLifetimes σ,
      τs.map (BC.Value.substLifetimes σ),
      hloan', ?_⟩
    simpa only [hα_b₀, hτ_p] using
      relatedMutb.substLifetimes σ hrel
  · intro π_l vis ℓ α τ_f τs hread
    obtain ⟨v₀, hread₀, hv₀⟩ := EnvRead.substLifetimes_inv σ hread
    obtain ⟨α', τ_f', τs', rfl, hα, hτ_f, hτs⟩ :=
      Value.substLifetimes_eq_cyclicMutLoan hv₀
    obtain ⟨π_b, β, τ_p, τ_c, v_c, hborrow, htype⟩ := h.cmlToCmb hread₀
    have hborrow' := EnvRead.substLifetimes σ hborrow
    simp only [Value.substLifetimes] at hborrow'
    refine ⟨π_b, β.map σ, τ_p.substLifetimes σ, τ_c.substLifetimes σ,
      v_c.substLifetimes σ, hborrow', ?_⟩
    simpa only [hτ_f, Finset.image_empty] using
      HasType.substLifetimes σ htype
  · intro π_b ℓ β τ_p τ_c v_c hread
    obtain ⟨v₀, hread₀, hv₀⟩ := EnvRead.substLifetimes_inv σ hread
    obtain ⟨β', τ_p', τ_c', v_c', rfl, hβ, hτ_p, hτ_c, hv_c⟩ :=
      Value.substLifetimes_eq_cyclicMutBorrow hv₀
    obtain ⟨π_l, vis, α, τ_f, τs, hloan, htype⟩ := h.cmbToCml hread₀
    have hloan' := EnvRead.substLifetimes σ hloan
    simp only [Value.substLifetimes] at hloan'
    refine ⟨π_l, vis, α.map σ,
      τ_f.substLifetimes σ,
      τs.map (BC.Value.substLifetimes σ),
      hloan', ?_⟩
    simpa only [hv_c, Finset.image_empty] using
      HasType.substLifetimes σ htype
  · intro π π' ℓ v v' hread hread' hid hid'
    obtain ⟨v₀, hread₀, rfl⟩ := EnvRead.substLifetimes_inv σ hread
    obtain ⟨v₀', hread₀', rfl⟩ := EnvRead.substLifetimes_inv σ hread'
    rw [Value.loanId_substLifetimes] at hid hid'
    exact h.loanUnique hread₀ hread₀' hid hid'
  · intro π π' ℓ v v' hread hread' hid hid'
    obtain ⟨v₀, hread₀, rfl⟩ := EnvRead.substLifetimes_inv σ hread
    obtain ⟨v₀', hread₀', rfl⟩ := EnvRead.substLifetimes_inv σ hread'
    rw [Value.mutBorrowId_substLifetimes] at hid hid'
    exact h.borrowUnique hread₀ hread₀' hid hid'
  · intro π_b ℓ P α₀ τ₀ α τ hread
    obtain ⟨v₀, hread₀, hv₀⟩ := EnvRead.substLifetimes_inv σ hread
    obtain ⟨α₀', τ₀', α', τ', rfl, hα₀, hτ₀, hα, hτ⟩ :=
      Value.substLifetimes_eq_shrBorrow hv₀
    obtain ⟨π_l, π'', vis, β, v_l, v', hloan,
      hle, hpe, hsub⟩ := h.sbToSl hread₀
    have hloan' := EnvRead.substLifetimes σ hloan
    simp only [Value.substLifetimes] at hloan'
    refine ⟨π_l, π'', vis, β.map σ,
      v_l.substLifetimes σ, v'.substLifetimes σ,
      hloan', ?_, ?_, ?_⟩
    ·     simpa only [Option.map_some, hα₀] using
        BC.LftLe.substLifetimesTight σ hle
    · simpa only [hα₀, Capa.substLifetimes] using
        PlaceEval.substLifetimes σ hpe
    · simpa only [hτ₀] using
        SharedSubtypeVT.substLifetimes σ hsub
  · intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    obtain ⟨b, v⟩ := q
    exact Value.AllValidLifetimes.substLifetimes hcompat
      (h.allLive (b, v) hq)

private theorem Env.AnonDroppable.substLifetimes {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω : Env} (σ : Lifetime → Lifetime)
    (h : Env.AnonDroppable D Δ Γ Ω) :
    Env.AnonDroppable D Δ (BC.LftCtx.substLifetimesTight σ Γ)
      (Ω.substLifetimes σ) := by
  intro b v hmem hb
  obtain ⟨q, hq, heq⟩ := List.mem_map.mp hmem
  obtain ⟨b₀, v₀⟩ := q
  simp only [Prod.mk.injEq] at heq
  obtain ⟨hbinder, hv⟩ := heq
  subst b
  subst v
  simpa using (Forgettable.substLifetimes σ
    (inside := false) (h hq (by
      simpa [substTypedBinderLifetimes] using hb)))

private theorem BC.Value.AllValidLifetimes.monoLive {Γ Γ' : BC.LftCtx}
    (hlive : ∀ α, BC.LftLive Γ α → BC.LftLive Γ' α) :
    ∀ {τ : BC.Value}, BC.Value.AllValidLifetimes Γ τ →
      BC.Value.AllValidLifetimes Γ' τ := by
  intro τ h
  have key : ∀ n (τ : BC.Value), sizeOf τ < n →
      BC.Value.AllValidLifetimes Γ τ → BC.Value.AllValidLifetimes Γ' τ := by
    intro n
    induction n with
    | zero =>
        intro τ hsize
        omega
    | succ n ih =>
        intro τ hsize h
        cases τ with
        | lit => trivial
        | var => trivial
        | tuple τs =>
            have listKey : ∀ τs : List BC.Value,
                BC.Values.AllValidLifetimes Γ τs →
                sizeOf (BC.Value.tuple τs) < n + 1 →
                BC.Values.AllValidLifetimes Γ' τs := by
              intro τs
              induction τs with
              | nil =>
                  intro hall hsize
                  trivial
              | cons τ τs ihTail =>
                  intro hall hsize
                  exact ⟨ih τ (by simp at hsize; omega) hall.1,
                    ihTail hall.2 (by simp at hsize ⊢; omega)⟩
            exact listKey τs h hsize
        | mutBorrow α τ_p τ_c =>
            cases α with
            | none =>
                exact ⟨trivial,
                  ih τ_p (by simp_all; omega) h.2.1,
                  ih τ_c (by simp_all; omega) h.2.2⟩
            | some α =>
                exact ⟨hlive α h.1,
                  ih τ_p (by simp_all; omega) h.2.1,
                  ih τ_c (by simp_all; omega) h.2.2⟩
        | shrBorrow α τ =>
            cases α with
            | none =>
                exact ⟨trivial, ih τ (by simp_all; omega) h.2⟩
            | some α =>
                exact ⟨hlive α h.1,
                  ih τ (by simp_all; omega) h.2⟩
        | mutLoan α τ =>
            cases α with
            | none =>
                exact ⟨trivial, ih τ (by simp_all; omega) h.2⟩
            | some α =>
                exact ⟨hlive α h.1,
                  ih τ (by simp_all; omega) h.2⟩
        | shrLoan α τ =>
            cases α with
            | none =>
                exact ⟨trivial, ih τ (by simp_all; omega) h.2⟩
            | some α =>
                exact ⟨hlive α h.1,
                  ih τ (by simp_all; omega) h.2⟩
        | box τ =>
            exact ih τ (by simp_all; omega) h
        | bot => trivial
        | adt T αs τs =>
            have hvals : ∀ τs : List BC.Value,
                BC.Values.AllValidLifetimes Γ τs → sizeOf τs < n →
                BC.Values.AllValidLifetimes Γ' τs := by
              intro τs
              induction τs with
              | nil => intro _ _; trivial
              | cons τ τs ihTail =>
                  intro hall hsizeList
                  exact ⟨ih τ (by simp at hsizeList; omega) hall.1,
                    ihTail hall.2 (by simp at hsizeList ⊢; omega)⟩
            refine ⟨fun α hα => ?_, hvals τs h.2 (by simp at hsize ⊢; omega)⟩
            cases α with
            | none => trivial
            | some α => exact hlive α (h.1 (some α) hα)
        | cons T m αs τs υs =>
            have hvals : ∀ τs : List BC.Value,
                BC.Values.AllValidLifetimes Γ τs → sizeOf τs < n →
                BC.Values.AllValidLifetimes Γ' τs := by
              intro τs
              induction τs with
              | nil => intro _ _; trivial
              | cons τ τs ihTail =>
                  intro hall hsizeList
                  exact ⟨ih τ (by simp at hsizeList; omega) hall.1,
                    ihTail hall.2 (by simp at hsizeList ⊢; omega)⟩
            refine ⟨fun α hα => ?_,
              hvals τs h.2.1 (by simp at hsize ⊢; omega),
              hvals υs h.2.2 (by simp at hsize ⊢; omega)⟩
            cases α with
            | none => trivial
            | some α => exact hlive α (h.1 (some α) hα)
  exact key (sizeOf τ + 1) τ (Nat.lt_succ_self _) h
private theorem Value.AllValidLifetimes.monoLive {Γ Γ' : BC.LftCtx}
    (hlive : ∀ α, BC.LftLive Γ α → BC.LftLive Γ' α)
    {v : Value} (h : Value.AllValidLifetimes Γ v) :
    Value.AllValidLifetimes Γ' v := by
  have key : ∀ n v, sizeOf v < n →
      Value.AllValidLifetimes Γ v →
      Value.AllValidLifetimes Γ' v := by
    intro n
    induction n with
    | zero =>
        intro v hsize
        omega
    | succ n ih =>
        intro v hsize h
        cases v with
        | lit => trivial
        | var name v =>
            exact ih v (by
              simp only [Value.var.sizeOf_spec] at hsize
              omega) h
        | tuple vs =>
            have listKey : ∀ vs : List Value,
                Values.AllValidLifetimes Γ vs →
                sizeOf (Value.tuple vs) < n + 1 →
                Values.AllValidLifetimes Γ' vs := by
              intro vs
              induction vs with
              | nil =>
                  intro hall hsize
                  trivial
              | cons v vs ihTail =>
                  intro hall hsize
                  exact ⟨ih v (by simp at hsize; omega) hall.1,
                    ihTail hall.2 (by simp at hsize ⊢; omega)⟩
            exact listKey vs h hsize
        | mutLoan vis ℓ α₀ α τ_f τs =>
            exact ⟨hlive α₀ h.1, hlive α h.2.1,
              BC.Value.AllValidLifetimes.monoLive hlive h.2.2.1,
              fun τ hτ => BC.Value.AllValidLifetimes.monoLive hlive
                (h.2.2.2 τ hτ)⟩
        | mutBorrow ℓ α₀ α τ_p v =>
            refine ⟨hlive α₀ h.1, ?_,
              BC.Value.AllValidLifetimes.monoLive hlive h.2.2.1,
              ih v (by
                simp [Value.mutBorrow.sizeOf_spec] at hsize ⊢
                omega) h.2.2.2⟩
            cases α with
            | none => trivial
            | some α => exact hlive α h.2.1
        | deadMutBorrow α τ_p τ_c inner =>
            cases inner with
            | none =>
                refine ⟨?_,
                  BC.Value.AllValidLifetimes.monoLive hlive h.2.1,
                  BC.Value.AllValidLifetimes.monoLive hlive h.2.2⟩
                cases α with
                | none => trivial
                | some α => exact hlive α h.1
            | some v =>
                refine ⟨?_,
                  BC.Value.AllValidLifetimes.monoLive hlive h.2.1,
                  BC.Value.AllValidLifetimes.monoLive hlive h.2.2.1,
                  ih v (by
                    simp [Value.deadMutBorrow.sizeOf_spec] at hsize ⊢
                    omega) h.2.2.2⟩
                cases α with
                | none => trivial
                | some α => exact hlive α h.1
        | cyclicMutLoan vis ℓ α τ_f τs =>
            refine ⟨?_,
              BC.Value.AllValidLifetimes.monoLive hlive h.2.1,
              fun τ hτ => BC.Value.AllValidLifetimes.monoLive hlive
                (h.2.2 τ hτ)⟩
            cases α with
            | none => trivial
            | some α => exact hlive α h.1
        | cyclicMutBorrow ℓ β τ_p τ_c v =>
            refine ⟨?_,
              BC.Value.AllValidLifetimes.monoLive hlive h.2.1,
              BC.Value.AllValidLifetimes.monoLive hlive h.2.2.1,
              ih v (by
                simp [Value.cyclicMutBorrow.sizeOf_spec] at hsize ⊢
                omega) h.2.2.2⟩
            cases β with
            | none => trivial
            | some β => exact hlive β h.1
        | virtualMutLoan α₀ α v τ_f τs =>
            exact ⟨hlive α₀ h.1, hlive α h.2.1,
              ih v (by
                simp [Value.virtualMutLoan.sizeOf_spec] at hsize ⊢
                omega) h.2.2.1,
              BC.Value.AllValidLifetimes.monoLive hlive h.2.2.2.1,
              fun τ hτ => BC.Value.AllValidLifetimes.monoLive hlive
                (h.2.2.2.2 τ hτ)⟩
        | fakeMutLoan α v =>
            refine ⟨?_, ih v (by
              simp [Value.fakeMutLoan.sizeOf_spec] at hsize ⊢
              omega) h.2⟩
            cases α with
            | none => trivial
            | some α => exact hlive α h.1
        | shrLoan vis ℓ α v =>
            refine ⟨?_, ih v (by
              simp [Value.shrLoan.sizeOf_spec] at hsize ⊢
              omega) h.2⟩
            cases α with
            | none => trivial
            | some α => exact hlive α h.1
        | shrBorrow ℓ P α₀ τ₀ α τ =>
            refine ⟨hlive α₀ h.1,
              BC.Value.AllValidLifetimes.monoLive hlive h.2.1, ?_,
              BC.Value.AllValidLifetimes.monoLive hlive h.2.2.2⟩
            cases α with
            | none => trivial
            | some α => exact hlive α h.2.2.1
        | deadShrBorrow α τ inner =>
            cases inner with
            | none =>
                refine ⟨?_, BC.Value.AllValidLifetimes.monoLive hlive h.2⟩
                cases α with
                | none => trivial
                | some α => exact hlive α h.1
            | some v =>
                refine ⟨?_, BC.Value.AllValidLifetimes.monoLive hlive h.2.1,
                  ih v (by
                    simp [Value.deadShrBorrow.sizeOf_spec] at hsize ⊢
                    omega) h.2.2⟩
                cases α with
                | none => trivial
                | some α => exact hlive α h.1
        | box v =>
            exact ih v (by
              simp [Value.box.sizeOf_spec] at hsize ⊢
              omega) h
        | bot inner τ =>
            cases inner with
            | none => trivial
            | some v =>
                exact ih v (by
                  simp [Value.bot.sizeOf_spec] at hsize ⊢
                  omega) h
        | adt T n? cns αs τs vs =>
            have hlft : ∀ γs : List (Option Lifetime),
                (∀ α ∈ γs, BC.LftLiveOpt Γ α) →
                ∀ α ∈ γs, BC.LftLiveOpt Γ' α := by
              intro γs hall α hα
              cases α with
              | none => trivial
              | some α => exact hlive α (hall (some α) hα)
            have hvals : ∀ vs : List Value,
                Values.AllValidLifetimes Γ vs → sizeOf vs < n →
                Values.AllValidLifetimes Γ' vs := by
              intro vs
              induction vs with
              | nil => intro _ _; trivial
              | cons w ws ihTail =>
                  intro hall hsizeList
                  exact ⟨ih w (by simp at hsizeList; omega) hall.1,
                    ihTail hall.2 (by simp at hsizeList ⊢; omega)⟩
            exact ⟨hlft αs h.1,
              fun τ hτ => BC.Value.AllValidLifetimes.monoLive hlive (h.2.1 τ hτ),
              hvals vs h.2.2 (by simp at hsize ⊢; omega)⟩
  exact key (sizeOf v + 1) v (Nat.lt_succ_self _) h
private theorem Env.WellFormedAndLive.mono {Δ : TyVarCtx} {Γ Γ' : BC.LftCtx} {Ω : Env}
    (hΓΓ' : BC.Ctx.Le Γ Γ')
    (hfrozen : Γ.frozen ⊆ Γ'.frozen)
    (hDeadBack : ∀ α : Option Lifetime, BC.LftDead Γ' α → BC.LftDead Γ α)
    (hlive : ∀ α, BC.LftLive Γ α → BC.LftLive Γ' α)
    (hlftWf : LftCtxWellFormed Γ')
    (htyVarsFrozen : ∀ {name : String} {τ : BC.Value},
      Δ.types name = some τ → τ.AllFrozen Γ')
    (htyVarsForget : ∀ {name : String} {inside : Bool},
      TyVarForget Δ name inside →
      ∃ τ, Δ.types name = some τ ∧
        BC.Forgettable D BC.TyVarCtx.empty Γ'.frozenOnly ∅ inside τ)
    (h : Env.WellFormedAndLive D Δ Γ Ω) :
    Env.WellFormedAndLive D Δ Γ' Ω := by
  refine
    { lftWf := hlftWf
      declsWf := h.declsWf
      tyVarsConcrete := h.tyVarsConcrete
      tyVarsFrozen := htyVarsFrozen
      tyVarsCopy := h.tyVarsCopy
      tyVarsMove := h.tyVarsMove
      tyVarsForget := htyVarsForget
      bindingsWf := ?_
      mlToMb := ?_
      mbToMl := ?_
      cmlToCmb := ?_
      cmbToCml := ?_
      loanUnique := h.loanUnique
      borrowUnique := h.borrowUnique
      sbToSl := ?_
      allLive := ?_ }
  · intro p hp
    exact (h.bindingsWf p hp).mono hΓΓ' hfrozen (fun _ => hDeadBack)
  · intro π_l vis ℓ α_l₀ α_l τ_f τs hread
    obtain ⟨π_b, α_b₀, α_b, τ_p, v_cur,
      hborrow, hrel⟩ := h.mlToMb hread
    exact ⟨π_b, α_b₀, α_b, τ_p, v_cur,
      hborrow, hrel.mono hΓΓ'⟩
  · intro π_b ℓ α_b₀ α_b τ_p v_cur hread
    obtain ⟨π_l, vis, α_l₀, α_l, τ_f, τs,
      hloan, hrel⟩ := h.mbToMl hread
    exact ⟨π_l, vis, α_l₀, α_l, τ_f, τs,
      hloan, hrel.mono hΓΓ'⟩
  · intro π_l vis ℓ α τ_f τs hread
    obtain ⟨π_b, β, τ_p, τ_c, v_c, hborrow, htype⟩ := h.cmlToCmb hread
    exact ⟨π_b, β, τ_p, τ_c, v_c, hborrow, htype.mono hΓΓ'⟩
  · intro π_b ℓ β τ_p τ_c v_c hread
    obtain ⟨π_l, vis, α, τ_f, τs, hloan, htype⟩ := h.cmbToCml hread
    exact ⟨π_l, vis, α, τ_f, τs, hloan, htype.mono hΓΓ'⟩
  · intro π_b ℓ P α₀ τ₀ α τ hread
    obtain ⟨π_l, π', vis, β, v_l, v', hloan,
      hle, hpe, hsub⟩ := h.sbToSl hread
    exact ⟨π_l, π', vis, β, v_l, v', hloan,
      hΓΓ'.lftLe hle, hpe.mono hΓΓ', hsub.mono hΓΓ'⟩
  · intro p hp
    exact Value.AllValidLifetimes.monoLive hlive
      (h.allLive p hp)
theorem Env.SimInvariant.mono {Δ : TyVarCtx} {Γ Γ' : BC.LftCtx} {Ω : Env}
    (hΓΓ' : BC.Ctx.Le Γ Γ')
    (hfrozen : Γ.frozen ⊆ Γ'.frozen)
    (hDeadBack : ∀ α : Option Lifetime, BC.LftDead Γ' α → BC.LftDead Γ α)
    (hlive : ∀ α, BC.LftLive Γ α → BC.LftLive Γ' α)
    (hlftWf : LftCtxWellFormed Γ')
    (htyVarsFrozen : ∀ {name : String} {τ : BC.Value},
      Δ.types name = some τ → τ.AllFrozen Γ')
    (htyVarsForget : ∀ {name : String} {inside : Bool},
      TyVarForget Δ name inside →
      ∃ τ, Δ.types name = some τ ∧
        BC.Forgettable D BC.TyVarCtx.empty Γ'.frozenOnly ∅ inside τ)
    (h : Env.SimInvariant D Δ Γ [] Ω) :
    Env.SimInvariant D Δ Γ' [] Ω := by
  exact ⟨⟨h.1.1.mono hΓΓ' hfrozen hDeadBack hlive hlftWf
      htyVarsFrozen htyVarsForget,
    Env.AnonDroppable.mono hΓΓ' h.1.2⟩, h.2⟩
theorem BC.Ctx.Le.addConstraint {Γ : BC.LftCtx}
    (c : BC.LftConstraint) :
    BC.Ctx.Le Γ (Γ.addConstraint c) := by
  exact ⟨fun _ hd => Set.mem_insert_iff.mpr (Or.inr hd),
    fun _ hdead => BC.LftDead.mem hdead⟩

theorem LftCtxWellFormed.addConstraint {Γ : BC.LftCtx}
    (hwf : LftCtxWellFormed Γ) {α β : Lifetime}
    (hβ : BC.LftLive Γ β) :
    LftCtxWellFormed (Γ.addConstraint ⟨α, β⟩) := by
  constructor
  · exact hwf.1
  · intro x y hx hxy
    let Alive : Option Lifetime → Prop
      | none => False
      | some γ => BC.LftLive Γ γ
    let PLe := fun a b
        (_ : BC.LftLe (Γ.addConstraint ⟨α, β⟩) a b) =>
      Alive a → Alive b
    let PDead := fun a
        (_ : BC.LftDead (Γ.addConstraint ⟨α, β⟩) a) =>
      Alive a → False
    have hmain : PLe (some x) (some y) hxy :=
      @BC.LftLe.rec (Γ.addConstraint ⟨α, β⟩) PLe PDead
      (fun heq ha => by simpa [heq] using ha)
      (fun hmem ha => by
        rcases Set.mem_insert_iff.mp hmem with hnew | hold
        · injection hnew with _ hyβ
          subst hyβ
          exact hβ
        · exact hwf.2 _ _ ha (.assum hold))
      (fun _ _ ih₀ ih₁ ha => ih₁ (ih₀ ha))
      (fun _ ihdead ha => (ihdead ha).elim)
      (fun hnot ha => hnot ha)
      (fun ha => ha)
      (fun _ _ ihdead ihle ha => ihdead (ihle ha))
      (some x) (some y) hxy
    exact hmain hx

private theorem Env.ClosedCycles.substLifetimes
    (σ : Lifetime → Lifetime)
    {Ω : Env} (h : Env.ClosedCycles Ω) :
    Env.ClosedCycles (Ω.substLifetimes σ) := by
  intro π_l vis ℓ α τ_f τs hread
  obtain ⟨v₀, hread₀, hv₀⟩ := EnvRead.substLifetimes_inv σ hread
  obtain ⟨α', τ_f', τs', rfl, hα, hτ_f, hτs⟩ :=
    Value.substLifetimes_eq_cyclicMutLoan hv₀
  obtain ⟨π_b, β, τ_p, τ_c, v_c, hborrow, hcontain⟩ := h hread₀
  have hborrow' := EnvRead.substLifetimes σ hborrow
  simp only [Value.substLifetimes] at hborrow'
  exact ⟨π_b, β.map σ, τ_p.substLifetimes σ, τ_c.substLifetimes σ,
    v_c.substLifetimes σ, hborrow', hcontain⟩

/-- The simulation invariant is preserved by a lifetime substitution. Both
    `Reorg-SubstLifetimes` and `Reorg-CollapseLifetimes` go through this: the
    only thing they need of `σ` is `LftSubstCompat`, and the tight image of `Γ`
    agrees with `LftCtx.substLifetimes σ Γ` under exactly that hypothesis. -/
theorem Env.SimInvariant.substLifetimes {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω : Env} (σ : Lifetime → Lifetime)
    (hcompat : LftSubstCompat σ Γ)
    (hfixes : ∀ α ∈ Γ.frozen, σ α = α)
    (hinv : Env.SimInvariant D Δ Γ [] Ω) :
    Env.SimInvariant D Δ (BC.LftCtx.substLifetimes σ Γ) []
      (Ω.substLifetimes σ) := by
  rw [← BC.LftCtx.substLifetimesTight_eq hcompat hinv.1.1.lftWf.1]
  exact ⟨⟨Env.WellFormedAndLive.substLifetimes
      σ hcompat hfixes hinv.1.1,
    Env.AnonDroppable.substLifetimes σ hinv.1.2⟩,
    Env.ClosedCycles.substLifetimes σ hinv.2⟩


end BorrowCheck.LLBCA

end
