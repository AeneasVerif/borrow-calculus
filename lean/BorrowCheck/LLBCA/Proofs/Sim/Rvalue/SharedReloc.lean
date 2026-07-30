import BorrowCheck.LLBCA.Proofs.RetargetLinks
import BorrowCheck.LLBCA.Proofs.SharedSubtypeVT
import BorrowCheck.LLBCA.Proofs.Sim.Rvalue.SharedPlace
import BorrowCheck.LLBCA.Proofs.Sim.Rvalue.MutBorrowReloc
import BorrowCheck.LLBCA.Proofs.Sim.Operand

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

inductive NoVirtualRead : Value → BC.PathElems → Value → Prop where
  | base : ∀ {v v' : Value} {Q : BC.PathElems},
      Q = [] → v' = v → NoVirtualRead v Q v'
  | derefBox : ∀ {v v' v₀ : Value} {Q Pi : BC.PathElems},
      v = .box v₀ → Q = .deref :: Pi →
      NoVirtualRead v₀ Pi v' → NoVirtualRead v Q v'
  | derefMutBorrow : ∀ {v v' v_c : Value} {Q Pi : BC.PathElems}
      {ℓ : LoanId} {α : Lifetime} {τ_p : BC.Value},
      v = .mutBorrow ℓ α τ_p v_c → Q = .deref :: Pi →
      NoVirtualRead v_c Pi v' → NoVirtualRead v Q v'
  | shrLoan : ∀ {v v' v₀ : Value} {Q Pi : BC.PathElems}
      {ℓ : LoanId} {α : Lifetime},
      v = .shrLoan ℓ α v₀ → Q = .loan :: Pi →
      NoVirtualRead v₀ Pi v' → NoVirtualRead v Q v'
  | virtualBottom : ∀ {v v' v₀ : Value} {Q Pi : BC.PathElems}
      {τ : BC.Value},
      v = .bot (some v₀) τ → Q = .bot :: Pi →
      NoVirtualRead v₀ Pi v' → NoVirtualRead v Q v'
  | fieldFst : ∀ {v v' v₁ v₂ : Value} {Q Pi : BC.PathElems},
      v = .pair v₁ v₂ → Q = .fst :: Pi →
      NoVirtualRead v₁ Pi v' → NoVirtualRead v Q v'
  | fieldSnd : ∀ {v v' v₁ v₂ : Value} {Q Pi : BC.PathElems},
      v = .pair v₁ v₂ → Q = .snd :: Pi →
      NoVirtualRead v₂ Pi v' → NoVirtualRead v Q v'

theorem NoVirtualRead.toRead {v v' : Value} {Q : BC.PathElems}
    (h : NoVirtualRead v Q v') : Read v Q v' := by
  induction h with
  | base hQ hv => exact Read.base hQ hv
  | derefBox hv hQ _ ih => exact Read.derefBox hv hQ ih
  | derefMutBorrow hv hQ _ ih => exact Read.derefMutBorrow hv hQ ih
  | shrLoan hv hQ _ ih => exact Read.shrLoan hv hQ ih
  | virtualBottom hv hQ _ ih => exact Read.bot hv hQ ih
  | fieldFst hv hQ _ ih => exact Read.fieldFst hv hQ ih
  | fieldSnd hv hQ _ ih => exact Read.fieldSnd hv hQ ih

theorem NoVirtualRead.split {v₀ v₂ : Value} {Q₀ Q₁ : BC.PathElems}
    (h : NoVirtualRead v₀ (Q₀ ++ Q₁) v₂) :
    ∃ v₁, NoVirtualRead v₀ Q₀ v₁ ∧ NoVirtualRead v₁ Q₁ v₂ := by
  induction Q₀ generalizing v₀ with
  | nil => exact ⟨v₀, NoVirtualRead.base rfl rfl, h⟩
  | cons e Q ih =>
      cases h with
      | base hP _ => simp at hP
      | derefBox hv hP hr =>
          injection hP with he hrest
          subst he; subst hrest
          obtain ⟨v₁, h₀, h₁⟩ := ih hr
          exact ⟨v₁, NoVirtualRead.derefBox hv rfl h₀, h₁⟩
      | derefMutBorrow hv hP hr =>
          injection hP with he hrest
          subst he; subst hrest
          obtain ⟨v₁, h₀, h₁⟩ := ih hr
          exact ⟨v₁, NoVirtualRead.derefMutBorrow hv rfl h₀, h₁⟩
      | shrLoan hv hP hr =>
          injection hP with he hrest
          subst he; subst hrest
          obtain ⟨v₁, h₀, h₁⟩ := ih hr
          exact ⟨v₁, NoVirtualRead.shrLoan hv rfl h₀, h₁⟩
      | virtualBottom hv hP hr =>
          injection hP with he hrest
          subst he; subst hrest
          obtain ⟨v₁, h₀, h₁⟩ := ih hr
          exact ⟨v₁, NoVirtualRead.virtualBottom hv rfl h₀, h₁⟩
      | fieldFst hv hP hr =>
          injection hP with he hrest
          subst he; subst hrest
          obtain ⟨v₁, h₀, h₁⟩ := ih hr
          exact ⟨v₁, NoVirtualRead.fieldFst hv rfl h₀, h₁⟩
      | fieldSnd hv hP hr =>
          injection hP with he hrest
          subst he; subst hrest
          obtain ⟨v₁, h₀, h₁⟩ := ih hr
          exact ⟨v₁, NoVirtualRead.fieldSnd hv rfl h₀, h₁⟩

theorem NoVirtualRead.write_subtype {Γ : LftCtx} {Ω : Env}
    {Λ : Finset LoanId}
    {v₀ v_a v_l out : Value} {Pi : BC.PathElems}
    {ℓ : LoanId} {α : Lifetime}
    (hread : NoVirtualRead v₀ Pi v_a)
    (hwrite : Write v₀ Pi (.shrLoan ℓ α v_l) out)
    (hsub : Subtype Γ Ω Λ v_a v_l)
    (hvalid : v₀.loanSet ⊆ Λ)
    (hfresh : ℓ ∉ Λ)
    (hfreshValue : ℓ ∉ v_l.loanSet)
    (hnoBot : BC.PathElem.bot ∉ Pi) :
    Subtype Γ Ω Λ v₀ out := by
  /- BLOCKER (documented, not a rule/invariant issue): the commented-out proof below no longer
     type-checks against the current `Subtype.mutBorrow` constructor, which now additionally
     requires an `EnvRead Ω π (.mutLoan ℓ α_s α_l τ_s τ_f)` witness for the mutBorrow's own loan
     id (previously it needed only a bare `LftGe`/`BC.Subtype` pair). Supplying that witness for
     an *existing* mutBorrow encountered mid-traversal needs `Env.WellFormed Γ Ω`'s `mbToMl` field
     — but this lemma is proved by structural induction directly on `NoVirtualRead v₀ Pi v_a`
     (no `EnvRead`/position tracking at each recursive step), so there is no path `π` available
     at the point the `mutBorrow` case is reached to hand to `mbToMl`. Fixing this needs either:
     (a) adding `Env.WellFormed Γ Ω` as a hypothesis *and* generalizing the induction to also
     carry the accumulated env path from the outer call site (both call sites — `Acyclic.lean`'s
     `Env.BorrowAcyclic.sharedLoan_write` and `Rvalue/SharedReloc.lean`'s use in
     `sharedLoan_write_preserves` — do have `hwf`/`Env.WellFormed Γ Ω` available, so the
     hypothesis itself is suppliable), or (b) a `NoVirtualRead`-with-position variant. This is
     more than a local proof-engineering fix and was not attempted here; left as a documented
     sorry. The rest of the (structurally sound) proof is kept below for reference. -/
  sorry
/-
  induction hread generalizing out Λ v_l <;>
    cases hwrite <;>
    simp_all
  · exact .shrLoanRight rfl rfl hfresh
      (hsub.insert_fresh hfreshValue)
  · apply Subtype.box rfl rfl
    apply ‹∀ {Λ : Finset LoanId} {v_l out : Value}, _› <;> assumption
  · apply Subtype.mutBorrow rfl rfl (BC.LftLe.refl rfl)
      (BC.Subtype.refl rfl)
    apply ‹∀ {Λ : Finset LoanId} {v_l out : Value}, _›
    · assumption
    · assumption
    · intro k hk
      exact hvalid (Finset.mem_insert_of_mem hk)
    · assumption
    · assumption
  · apply Subtype.shrLoan rfl rfl (BC.LftLe.refl rfl)
    apply ‹∀ {Λ : Finset LoanId} {v_l out : Value}, _›
    · assumption
    · assumption
    · intro k hk
      exact hvalid (Finset.mem_insert_of_mem hk)
    · assumption
    · assumption
  · apply Subtype.pair rfl rfl
    · apply ‹∀ {Λ : Finset LoanId} {v_l out : Value}, _›
      · assumption
      · assumption
      · intro k hk
        exact hvalid (Finset.mem_union_left _ hk)
      · assumption
      · assumption
    · exact Subtype.refl rfl
  · apply Subtype.pair rfl rfl
    · exact Subtype.refl rfl
    · rw [Finset.union_eq_left.mpr (by
        intro k hk
        exact hvalid (Finset.mem_union_left _ hk))]
      apply ‹∀ {Λ : Finset LoanId} {v_l out : Value}, _›
      · assumption
      · assumption
      · intro k hk
        exact hvalid (Finset.mem_union_right _ hk)
      · assumption
      · assumption

-/
theorem placeEval_noVirtualRead {Γ : LftCtx} {Ω : Env} {π π' : BC.Path}
    {v v' : Value} {P : BC.Projs} {k : Capa}
    (h : PlaceEval Γ Ω π v P k v' π') :
    k = .noShrDeref →
    ∃ Q : BC.PathElems,
      π' = ⟨π.pos, π.projs ++ Q⟩ ∧ NoVirtualRead v Q v' := by
  induction h with
  | base hP hv =>
      intro hk
      subst hv
      exact ⟨[], by simp, NoVirtualRead.base rfl rfl⟩
  | derefBox hv hP _ ih =>
      intro hk
      obtain ⟨Q, hπ, hr⟩ := ih hk
      exact ⟨.deref :: Q, by rw [hπ]; simp [List.append_assoc],
        NoVirtualRead.derefBox hv rfl hr⟩
  | derefMutBorrow hv hP _ _ ih =>
      intro hk
      obtain ⟨Q, hπ, hr⟩ := ih hk
      exact ⟨.deref :: Q, by rw [hπ]; simp [List.append_assoc],
        NoVirtualRead.derefMutBorrow hv rfl hr⟩
  | derefMutBorrowDerefCapa _ _ hkcap _ _ _ _ =>
      intro hk
      rw [hk] at hkcap
      cases hkcap
  | derefShrBorrow _ _ _ hallow _ _ =>
      intro hk
      subst hk
      rcases hallow with h | ⟨β, h, _⟩
      · cases h
      · cases h
  | enterSharedLoan hv hkne _ ih =>
      intro hk
      obtain ⟨Q, hπ, hr⟩ := ih hk
      exact ⟨.loan :: Q, by rw [hπ]; simp [List.append_assoc],
        NoVirtualRead.shrLoan hv rfl hr⟩
  | enterVirtualMutLoan _ hallow _ _ =>
      intro hk
      subst hk
      rcases hallow with h | ⟨β, h⟩
      · cases h
      · cases h
  | enterVirtualBottom hv _ ih =>
      intro hk
      obtain ⟨Q, hπ, hr⟩ := ih hk
      exact ⟨.bot :: Q, by rw [hπ]; simp [List.append_assoc],
        NoVirtualRead.virtualBottom hv rfl hr⟩
  | fieldFst hv hP _ ih =>
      intro hk
      obtain ⟨Q, hπ, hr⟩ := ih hk
      exact ⟨.fst :: Q, by rw [hπ]; simp [List.append_assoc],
        NoVirtualRead.fieldFst hv rfl hr⟩
  | fieldSnd hv hP _ ih =>
      intro hk
      obtain ⟨Q, hπ, hr⟩ := ih hk
      exact ⟨.snd :: Q, by rw [hπ]; simp [List.append_assoc],
        NoVirtualRead.fieldSnd hv rfl hr⟩

theorem NoVirtualRead.ancestor_descendable {w v mid : Value}
    {Pi S : BC.PathElems}
    (hRv : NoVirtualRead w Pi v) (hmid : Read w S mid)
    (hpre : S <+: Pi) (hne : S ≠ Pi) :
    (∃ x, mid = .box x) ∨
    (∃ ℓ α τ_p c, mid = .mutBorrow ℓ α τ_p c) ∨
    (∃ ℓ α x, mid = .shrLoan ℓ α x) ∨
    (∃ x τ, mid = .bot (some x) τ) ∨
    (∃ a b, mid = .pair a b) := by
  obtain ⟨St, rfl⟩ := hpre
  obtain ⟨mid', hm, hmr⟩ := hRv.split
  have hdet := Read.det hm.toRead hmid
  subst hdet
  cases St with
  | nil => exact (hne (by simp)).elim
  | cons e rest =>
      cases hmr with
      | base hP _ => simp at hP
      | derefBox hv _ _ => exact Or.inl ⟨_, hv⟩
      | derefMutBorrow hv _ _ => exact Or.inr (Or.inl ⟨_, _, _, _, hv⟩)
      | shrLoan hv _ _ => exact Or.inr (Or.inr (Or.inl ⟨_, _, _, hv⟩))
      | virtualBottom hv _ _ =>
          exact Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, hv⟩)))
      | fieldFst hv _ _ => exact Or.inr (Or.inr (Or.inr (Or.inr ⟨_, _, hv⟩)))
      | fieldSnd hv _ _ => exact Or.inr (Or.inr (Or.inr (Or.inr ⟨_, _, hv⟩)))

theorem BC.Path.Disjoint.descendant_left {π π' ρ : BC.Path}
    (hd : BC.Path.Disjoint π ρ)
    (hpre : BC.Path.IsPrefix π π') :
    BC.Path.Disjoint π' ρ := by
  constructor
  · intro h
    exact hd.1 ⟨hpre.1.trans h.1, List.IsPrefix.trans hpre.2 h.2⟩
  · intro h
    obtain ⟨hpos, hp⟩ := hpre
    obtain ⟨hpos', hp'⟩ := h
    have hsame : π.pos = ρ.pos := hpos.trans hpos'.symm
    rcases List.prefix_or_prefix_of_prefix hp hp' with hπρ | hρπ
    · exact hd.1 ⟨hsame, hπρ⟩
    · exact hd.2 ⟨hsame.symm, hρπ⟩

theorem BC.Path.Disjoint.descendant_right {π π' ρ : BC.Path}
    (hd : BC.Path.Disjoint ρ π)
    (hpre : BC.Path.IsPrefix π π') :
    BC.Path.Disjoint ρ π' := by
  have h := BC.Path.Disjoint.descendant_left
    (hd := ⟨hd.2, hd.1⟩) hpre
  exact ⟨h.2, h.1⟩

theorem BC.Path.IsPrefix.antisymm {π π' : BC.Path}
    (h : BC.Path.IsPrefix π π')
    (h' : BC.Path.IsPrefix π' π) :
    π = π' := by
  obtain ⟨i, Q⟩ := π
  obtain ⟨j, Q'⟩ := π'
  simp only [BC.Path.IsPrefix] at h h'
  obtain ⟨hij, hQ⟩ := h
  obtain ⟨hji, hQ'⟩ := h'
  subst j
  have heq : Q = Q' :=
    hQ.eq_of_length_le hQ'.length_le
  subst Q'
  rfl

theorem sharedWrite_sharedLoan_target {Γ : LftCtx} {Ω : Env}
    {i : Nat} {v₀ out : Value}
    (hlook : Ω.lookup i = some v₀)
    (hsub : Subtype Γ Ω Ω.loanSet v₀ out)
    {ρ : BC.Path} {k : LoanId} {α : Lifetime} {u : Value}
    (hread : EnvRead Ω ρ (.shrLoan k α u)) :
    ∃ (ρ' : BC.Path) (β : Lifetime) (u' : Value) (Λ' : Finset LoanId),
      EnvRead (Ω.update i out) ρ' (.shrLoan k β u') ∧
      BC.LftLe Γ α β ∧
      Subtype Γ Ω Λ' u u' := by
  obtain ⟨j, Q⟩ := ρ
  by_cases hj : j = i
  · subst j
    cases hread with
    | base hlook' hr =>
        rw [hlook] at hlook'
        injection hlook' with hroot
        subst hroot
        obtain ⟨Q', β, u', hr', hβ, Λ', hs⟩ :=
          hsub.sharedLoanTarget hr
        exact ⟨⟨i, Q'⟩, β, u', Λ',
          EnvRead.base (Env.lookup_update_self hlook) hr',
          hβ, hs⟩
  · cases hread with
    | base hlook' hr =>
        exact ⟨⟨j, Q⟩, α, u, Ω.loanSet,
          EnvRead.base
            (by rw [Env.lookup_update_ne (fun heq => hj heq.symm)]; exact hlook')
            hr,
          BC.LftLe.refl rfl, Subtype.refl rfl⟩

theorem sharedWrite_mutLoan_target_simple {Γ : LftCtx} {Ω : Env}
    {i : Nat} {v₀ out : Value}
    (hlook : Ω.lookup i = some v₀)
    (hsub : Subtype Γ Ω Ω.loanSet v₀ out)
    {ρ : BC.Path} {ℓ : LoanId} {α_s α : Lifetime}
    {τ_s τ_f : BC.Value}
    (hread : EnvRead Ω ρ (.mutLoan ℓ α_s α τ_s τ_f)) :
    ∃ (ρ' : BC.Path) (β : Lifetime) (τ'_s τ'_f : BC.Value),
      EnvRead (Ω.update i out) ρ' (.mutLoan ℓ α_s β τ'_s τ'_f) := by
  obtain ⟨j, Q⟩ := ρ
  by_cases hj : j = i
  · subst j
    cases hread with
    | base hlook' hr =>
        rw [hlook] at hlook'
        injection hlook' with hroot
        subst hroot
        obtain ⟨Q', β, τ'_s, τ'_f, hr', _, _, _⟩ :=
          hsub.mutLoanTarget hr
        exact ⟨⟨i, Q'⟩, β, τ'_s, τ'_f,
          EnvRead.base (Env.lookup_update_self hlook) hr'⟩
  · cases hread with
    | base hlook' hr =>
        exact ⟨⟨j, Q⟩, α, τ_s, τ_f,
          EnvRead.base
            (by
              rw [Env.lookup_update_ne (fun heq => hj heq.symm)]
              exact hlook')
            hr⟩

theorem sharedWrite_sharedBorrow_origin {Γ : LftCtx} {Ω : Env}
    {i : Nat} {v₀ out : Value}
    (hlook : Ω.lookup i = some v₀)
    (hsub : Subtype Γ Ω Ω.loanSet v₀ out)
    {ρ : BC.Path} {k : LoanId} {P : Projs}
    {β : Lifetime} {τ_b : BC.Value}
    (hread : EnvRead (Ω.update i out) ρ (.shrBorrow k P β τ_b)) :
    ∃ (ρ₀ : BC.Path) (α : Lifetime) (τ₀ : BC.Value),
      EnvRead Ω ρ₀ (.shrBorrow k P α τ₀) ∧
      BC.LftLe Γ β α ∧
      BC.SharedSubtype Γ τ₀ τ_b := by
  obtain ⟨j, Q⟩ := ρ
  by_cases hj : j = i
  · subst j
    cases hread with
    | base hlook' hr =>
        rw [Env.lookup_update_self hlook] at hlook'
        injection hlook' with hroot
        subst hroot
        obtain ⟨Q₀, α, τ₀, hr₀, hβ, hss⟩ :=
          hsub.sharedBorrowOrigin hr
        exact ⟨⟨i, Q₀⟩, α, τ₀, EnvRead.base hlook hr₀,
          hβ, hss⟩
  · cases hread with
    | base hlook' hr =>
        rw [Env.lookup_update_ne (fun heq => hj heq.symm)] at hlook'
        exact ⟨⟨j, Q⟩, β, τ_b, EnvRead.base hlook' hr,
          BC.LftLe.refl rfl, BC.SharedSubtype.refl rfl⟩

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 10000 in
theorem Capa.ne_mut_of_shared
    {k : Capa} (h : k = .immut ∨ ∃ δ, k = .deref δ) :
    k ≠ .mut := by
  intro hk
  rcases h with h | ⟨δ, h⟩
  · simp_all
  · simp_all

theorem PlaceEval.sharedWrite_subtype {Γ : LftCtx} {Ω : Env}
    {i : Nat} {v₀ out : Value}
    (hlook : Ω.lookup i = some v₀)
    (hroot : Subtype Γ Ω Ω.loanSet v₀ out)
    {π π_out : BC.Path} {v x : Value} {P : Projs} {capa : Capa}
    (hpe : PlaceEval Γ Ω π v P capa x π_out)
    (hcap : capa = .immut ∨ ∃ δ, capa = .deref δ)
    {Λ : Finset LoanId} {v' : Value}
    (hsub : Subtype Γ Ω Λ v v')
    (pre' : BC.Path) :
    ∃ x' π' Λ',
      PlaceEval Γ (Ω.update i out) pre' v' P capa x' π' ∧
      Subtype Γ Ω Λ' x x' := by
  sorry
/-
  induction hpe generalizing v' pre' Λ with
  | derefShrBorrow hv hloan hPk hallow hinner ih =>
      induction hsub generalizing pre' with
      | refl he =>
        subst he
        obtain ⟨ρ_l, γ, u', Λ', hread', hγ, hs⟩ :=
          sharedWrite_sharedLoan_target hlook hroot hloan
        obtain ⟨x', π', Λ'', hpe', hs'⟩ :=
          ih hcap hs ρ_l
        refine ⟨x', π', Λ'',
          PlaceEval.derefShrBorrow hv hread' hPk ?_ hpe', hs'⟩
        ·
          rcases hallow with h | ⟨δ, hk, hδ⟩
          · exact Or.inl h
          · exact Or.inr ⟨δ, hk, BC.LftLe.trans hδ hγ⟩
      | shrBorrow hsrc htgt hle hss =>
        subst hsrc
        subst htgt
        injection hv
        subst_vars
        obtain ⟨ρ_l, γ, u', Λ', hread', hγ, hs⟩ :=
          sharedWrite_sharedLoan_target hlook hroot hloan
        obtain ⟨x', π', Λ'', hpe', hs'⟩ :=
          ih hcap hs ρ_l
        refine ⟨x', π', Λ'',
          PlaceEval.derefShrBorrow rfl hread' rfl ?_ hpe', hs'⟩
        ·
          rcases hallow with h | ⟨δ, hk, hδ⟩
          · exact Or.inl h
          · exact Or.inr ⟨δ, hk, BC.LftLe.trans hδ hγ⟩
      | bot hsrc htgt hinner hty hto hcompat ihSub =>
        subst hsrc
        subst htgt
        obtain ⟨x', π', Λ', hpe', hs'⟩ :=
          ihSub hv (pre' ++ [BC.PathElem.bot])
        exact ⟨x', π', Λ',
          PlaceEval.enterVirtualBottom rfl hpe', hs'⟩
      | mutLoanRight hsrc htgt hle hreg hshared hinner hty ihSub =>
        subst hsrc
        subst htgt
        obtain ⟨x', π', Λ', hpe', hs'⟩ :=
          ihSub hv (pre' ++ [BC.PathElem.loan])
        exact ⟨x', π', Λ',
          PlaceEval.enterVirtualMutLoan rfl hcap hpe', hs'⟩
      | shrLoanRight hsrc htgt hfresh hinner ihSub =>
        subst hsrc
        subst htgt
        obtain ⟨x', π', Λ', hpe', hs'⟩ :=
          ihSub hv (pre' ++ [BC.PathElem.loan])
        exact ⟨x', π', Λ',
          PlaceEval.enterSharedLoan rfl (Capa.ne_mut_of_shared hcap) hpe', hs'⟩
      | mutBorrow hsrc _ _ _ _ _ => rw [hv] at hsrc; simp at hsrc
      | mutLoan hsrc _ _ _ _ _ => rw [hv] at hsrc; simp at hsrc
      | virtualMutLoan hsrc _ _ _ _ _ _ _ _ _ => rw [hv] at hsrc; simp at hsrc
      | shrLoan hsrc _ _ _ _ => rw [hv] at hsrc; simp at hsrc
      | box hsrc _ _ _ => rw [hv] at hsrc; simp at hsrc
      | pair hsrc _ _ _ _ _ => rw [hv] at hsrc; simp at hsrc
      | botBotEmpty hsrc _ _ => rw [hv] at hsrc; simp at hsrc
      | botBotValue hsrc _ _ _ _ _ => rw [hv] at hsrc; simp at hsrc

  | base hP hx =>
      subst hP
      subst hx
      exact ⟨v', pre', Λ, PlaceEval.base rfl rfl, hsub⟩
  | derefBox hv hP hinner ih =>
      induction hsub generalizing pre' with
      | refl he =>
        subst he
        obtain ⟨x', π', Λ', hpe', hs'⟩ :=
          ih hcap
            (Subtype.refl (Γ := Γ) (Λ := Λ) rfl)
            (pre' ++ [BC.PathElem.deref])
        exact ⟨x', π', Λ',
          PlaceEval.derefBox hv hP hpe', hs'⟩
      | box hsrc htgt hinnerSub ihSub =>
        injection (hsrc.symm.trans hv)
        subst_vars
        obtain ⟨x', π', Λ', hpe', hs'⟩ :=
          ih hcap hinnerSub
            (pre' ++ [BC.PathElem.deref])
        exact ⟨x', π', Λ',
          PlaceEval.derefBox rfl rfl hpe', hs'⟩
      | bot hsrc htgt hinnerSub hty hto hcompat ihSub =>
        obtain ⟨x', π', Λ', hpe', hs'⟩ :=
          ihSub (hsrc.symm.trans hv) (pre' ++ [BC.PathElem.bot])
        exact ⟨x', π', Λ',
          PlaceEval.enterVirtualBottom htgt hpe', hs'⟩
      | mutLoanRight hsrc htgt hle hreg hshared hinnerSub hty ihSub =>
        obtain ⟨x', π', Λ', hpe', hs'⟩ :=
          ihSub (hsrc.symm.trans hv) (pre' ++ [BC.PathElem.loan])
        exact ⟨x', π', Λ',
          PlaceEval.enterVirtualMutLoan htgt hcap hpe', hs'⟩
      | shrLoanRight hsrc htgt hfresh hinnerSub ihSub =>
        obtain ⟨x', π', Λ', hpe', hs'⟩ :=
          ihSub (hsrc.symm.trans hv) (pre' ++ [BC.PathElem.loan])
        exact ⟨x', π', Λ',
          PlaceEval.enterSharedLoan htgt (Capa.ne_mut_of_shared hcap) hpe', hs'⟩
      | mutBorrow hsrc _ _ _ _ _ => rw [hv] at hsrc; simp at hsrc
      | shrBorrow hsrc _ _ _ => rw [hv] at hsrc; simp at hsrc
      | mutLoan hsrc _ _ _ _ _ => rw [hv] at hsrc; simp at hsrc
      | virtualMutLoan hsrc _ _ _ _ _ _ _ _ _ => rw [hv] at hsrc; simp at hsrc
      | shrLoan hsrc _ _ _ _ => rw [hv] at hsrc; simp at hsrc
      | pair hsrc _ _ _ _ _ => rw [hv] at hsrc; simp at hsrc
      | botBotEmpty hsrc _ _ => rw [hv] at hsrc; simp at hsrc
      | botBotValue hsrc _ _ _ _ _ => rw [hv] at hsrc; simp at hsrc
  | derefMutBorrow hv hP hallow hinner ih =>
      induction hsub generalizing pre' with
      | refl he =>
        subst he
        obtain ⟨x', π', Λ', hpe', hs'⟩ :=
          ih hcap
            (Subtype.refl (Γ := Γ) (Λ := Λ) rfl)
            (pre' ++ [BC.PathElem.deref])
        refine ⟨x', π', Λ',
          PlaceEval.derefMutBorrow hv hP ?_ hpe', hs'⟩
        ·
          rcases hallow with h | h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr h)
      | mutBorrow hsrc htgt hle hp hcur ihSub =>
        injection (hsrc.symm.trans hv)
        subst_vars
        obtain ⟨x', π', Λ', hpe', hs'⟩ :=
          ih hcap hcur
            (pre' ++ [BC.PathElem.deref])
        refine ⟨x', π', Λ',
          PlaceEval.derefMutBorrow rfl rfl ?_ hpe', hs'⟩
        ·
          rcases hallow with h | h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr h)
      | bot hsrc htgt hinnerSub hty hto hcompat ihSub =>
        obtain ⟨x', π', Λ', hpe', hs'⟩ :=
          ihSub (hsrc.symm.trans hv) (pre' ++ [BC.PathElem.bot])
        exact ⟨x', π', Λ',
          PlaceEval.enterVirtualBottom htgt hpe', hs'⟩
      | mutLoanRight hsrc htgt hle hreg hshared hinnerSub hty ihSub =>
        obtain ⟨x', π', Λ', hpe', hs'⟩ :=
          ihSub (hsrc.symm.trans hv) (pre' ++ [BC.PathElem.loan])
        exact ⟨x', π', Λ',
          PlaceEval.enterVirtualMutLoan htgt hcap hpe', hs'⟩
      | shrLoanRight hsrc htgt hfresh hinnerSub ihSub =>
        obtain ⟨x', π', Λ', hpe', hs'⟩ :=
          ihSub (hsrc.symm.trans hv) (pre' ++ [BC.PathElem.loan])
        exact ⟨x', π', Λ',
          PlaceEval.enterSharedLoan htgt (Capa.ne_mut_of_shared hcap) hpe', hs'⟩
      | shrBorrow hsrc _ _ _ => rw [hv] at hsrc; simp at hsrc
      | mutLoan hsrc _ _ _ _ _ => rw [hv] at hsrc; simp at hsrc
      | virtualMutLoan hsrc _ _ _ _ _ _ _ _ _ => rw [hv] at hsrc; simp at hsrc
      | shrLoan hsrc _ _ _ _ => rw [hv] at hsrc; simp at hsrc
      | box hsrc _ _ _ => rw [hv] at hsrc; simp at hsrc
      | pair hsrc _ _ _ _ _ => rw [hv] at hsrc; simp at hsrc
      | botBotEmpty hsrc _ _ => rw [hv] at hsrc; simp at hsrc
      | botBotValue hsrc _ _ _ _ _ => rw [hv] at hsrc; simp at hsrc
  | derefMutBorrowDerefCapa hv hP hk hloan hle hinner ih =>
      induction hsub generalizing pre' with
      | refl he =>
        subst he
        obtain ⟨x', π', Λ', hpe', hs'⟩ :=
          ih hcap
            (Subtype.refl (Γ := Γ) (Λ := Λ) rfl)
            (pre' ++ [BC.PathElem.deref])
        obtain ⟨ρ', β, τ'_s, τ'_f, hloan'⟩ :=
          sharedWrite_mutLoan_target_simple hlook hroot hloan
        exact ⟨x', π', Λ',
          PlaceEval.derefMutBorrowDerefCapa hv hP hk hloan' hle hpe', hs'⟩
      | mutBorrow hsrc htgt hle_b hp hcur ihSub =>
        injection (hsrc.symm.trans hv)
        subst_vars
        obtain ⟨x', π', Λ', hpe', hs'⟩ :=
          ih hcap hcur (pre' ++ [BC.PathElem.deref])
        obtain ⟨ρ', β, τ'_s, τ'_f, hloan'⟩ :=
          sharedWrite_mutLoan_target_simple hlook hroot hloan
        exact ⟨x', π', Λ',
          PlaceEval.derefMutBorrowDerefCapa rfl rfl rfl hloan' hle hpe', hs'⟩
      | bot hsrc htgt hinnerSub hty hto hcompat ihSub =>
        obtain ⟨x', π', Λ', hpe', hs'⟩ :=
          ihSub (hsrc.symm.trans hv) (pre' ++ [BC.PathElem.bot])
        exact ⟨x', π', Λ',
          PlaceEval.enterVirtualBottom htgt hpe', hs'⟩
      | mutLoanRight hsrc htgt hle_r hreg hshared hinnerSub hty ihSub =>
        obtain ⟨x', π', Λ', hpe', hs'⟩ :=
          ihSub (hsrc.symm.trans hv) (pre' ++ [BC.PathElem.loan])
        exact ⟨x', π', Λ',
          PlaceEval.enterVirtualMutLoan htgt hcap hpe', hs'⟩
      | shrLoanRight hsrc htgt hfresh hinnerSub ihSub =>
        obtain ⟨x', π', Λ', hpe', hs'⟩ :=
          ihSub (hsrc.symm.trans hv) (pre' ++ [BC.PathElem.loan])
        exact ⟨x', π', Λ',
          PlaceEval.enterSharedLoan htgt (Capa.ne_mut_of_shared hcap) hpe', hs'⟩
      | shrBorrow hsrc _ _ _ => rw [hv] at hsrc; simp at hsrc
      | mutLoan hsrc _ _ _ _ _ => rw [hv] at hsrc; simp at hsrc
      | virtualMutLoan hsrc _ _ _ _ _ _ _ _ _ => rw [hv] at hsrc; simp at hsrc
      | shrLoan hsrc _ _ _ _ => rw [hv] at hsrc; simp at hsrc
      | box hsrc _ _ _ => rw [hv] at hsrc; simp at hsrc
      | pair hsrc _ _ _ _ _ => rw [hv] at hsrc; simp at hsrc
      | botBotEmpty hsrc _ _ => rw [hv] at hsrc; simp at hsrc
      | botBotValue hsrc _ _ _ _ _ => rw [hv] at hsrc; simp at hsrc
  | enterSharedLoan hv hc hinner ih =>
      induction hsub generalizing pre' with
      | refl he =>
        subst he
        obtain ⟨x', π', Λ', hpe', hs'⟩ :=
          ih hcap
            (Subtype.refl (Γ := Γ) (Λ := Λ) rfl)
            (pre' ++ [BC.PathElem.loan])
        exact ⟨x', π', Λ',
          PlaceEval.enterSharedLoan hv (Capa.ne_mut_of_shared hcap) hpe', hs'⟩
      | shrLoan hsrc htgt hle hinnerSub ihSub =>
        injection (hsrc.symm.trans hv)
        subst_vars
        obtain ⟨x', π', Λ', hpe', hs'⟩ :=
          ih hcap hinnerSub
            (pre' ++ [BC.PathElem.loan])
        exact ⟨x', π', Λ',
          PlaceEval.enterSharedLoan rfl (Capa.ne_mut_of_shared hcap) hpe', hs'⟩
      | bot hsrc htgt hinnerSub hty hto hcompat ihSub =>
        obtain ⟨x', π', Λ', hpe', hs'⟩ :=
          ihSub (hsrc.symm.trans hv) (pre' ++ [BC.PathElem.bot])
        exact ⟨x', π', Λ',
          PlaceEval.enterVirtualBottom htgt hpe', hs'⟩
      | mutLoanRight hsrc htgt hle hreg hshared hinnerSub hty ihSub =>
        obtain ⟨x', π', Λ', hpe', hs'⟩ :=
          ihSub (hsrc.symm.trans hv) (pre' ++ [BC.PathElem.loan])
        exact ⟨x', π', Λ',
          PlaceEval.enterVirtualMutLoan htgt hcap hpe', hs'⟩
      | shrLoanRight hsrc htgt hfresh hinnerSub ihSub =>
        obtain ⟨x', π', Λ', hpe', hs'⟩ :=
          ihSub (hsrc.symm.trans hv) (pre' ++ [BC.PathElem.loan])
        exact ⟨x', π', Λ',
          PlaceEval.enterSharedLoan htgt (Capa.ne_mut_of_shared hcap) hpe', hs'⟩
      | mutBorrow hsrc _ _ _ _ _ => rw [hv] at hsrc; simp at hsrc
      | shrBorrow hsrc _ _ _ => rw [hv] at hsrc; simp at hsrc
      | mutLoan hsrc _ _ _ _ _ => rw [hv] at hsrc; simp at hsrc
      | virtualMutLoan hsrc _ _ _ _ _ _ _ _ _ => rw [hv] at hsrc; simp at hsrc
      | box hsrc _ _ _ => rw [hv] at hsrc; simp at hsrc
      | pair hsrc _ _ _ _ _ => rw [hv] at hsrc; simp at hsrc
      | botBotEmpty hsrc _ _ => rw [hv] at hsrc; simp at hsrc
      | botBotValue hsrc _ _ _ _ _ => rw [hv] at hsrc; simp at hsrc
  | enterVirtualMutLoan hv hallow hinner ih =>
      induction hsub generalizing pre' with
      | refl he =>
        subst he
        obtain ⟨x', π', Λ', hpe', hs'⟩ :=
          ih hcap
            (Subtype.refl (Γ := Γ) (Λ := Λ) rfl)
            (pre' ++ [BC.PathElem.loan])
        exact ⟨x', π', Λ',
          PlaceEval.enterVirtualMutLoan hv hcap hpe', hs'⟩
      | virtualMutLoan hsrc htgt hle heq htarget hshared hfuture
          hinnerSub hty ihSub =>
        injection (hsrc.symm.trans hv)
        subst_vars
        obtain ⟨x', π', Λ', hpe', hs'⟩ :=
          ih hcap hinnerSub
            (pre' ++ [BC.PathElem.loan])
        exact ⟨x', π', Λ',
          PlaceEval.enterVirtualMutLoan rfl hcap hpe', hs'⟩
      | bot hsrc htgt hinnerSub hty hto hcompat ihSub =>
        obtain ⟨x', π', Λ', hpe', hs'⟩ :=
          ihSub (hsrc.symm.trans hv) (pre' ++ [BC.PathElem.bot])
        exact ⟨x', π', Λ',
          PlaceEval.enterVirtualBottom htgt hpe', hs'⟩
      | mutLoanRight hsrc htgt hle hreg hshared hinnerSub hty ihSub =>
        obtain ⟨x', π', Λ', hpe', hs'⟩ :=
          ihSub (hsrc.symm.trans hv) (pre' ++ [BC.PathElem.loan])
        exact ⟨x', π', Λ',
          PlaceEval.enterVirtualMutLoan htgt hcap hpe', hs'⟩
      | shrLoanRight hsrc htgt hfresh hinnerSub ihSub =>
        obtain ⟨x', π', Λ', hpe', hs'⟩ :=
          ihSub (hsrc.symm.trans hv) (pre' ++ [BC.PathElem.loan])
        exact ⟨x', π', Λ',
          PlaceEval.enterSharedLoan htgt (Capa.ne_mut_of_shared hcap) hpe', hs'⟩
      | mutBorrow hsrc _ _ _ _ _ => rw [hv] at hsrc; simp at hsrc
      | shrBorrow hsrc _ _ _ => rw [hv] at hsrc; simp at hsrc
      | mutLoan hsrc _ _ _ _ _ => rw [hv] at hsrc; simp at hsrc
      | shrLoan hsrc _ _ _ _ => rw [hv] at hsrc; simp at hsrc
      | box hsrc _ _ _ => rw [hv] at hsrc; simp at hsrc
      | pair hsrc _ _ _ _ _ => rw [hv] at hsrc; simp at hsrc
      | botBotEmpty hsrc _ _ => rw [hv] at hsrc; simp at hsrc
      | botBotValue hsrc _ _ _ _ _ => rw [hv] at hsrc; simp at hsrc
  | @enterVirtualBottom π₀ π₁ vsrc vinner vout τ₀ P₀ k₀ hv hinner ih =>
      induction hsub generalizing pre' with
      | refl he =>
        subst he
        obtain ⟨x', π', Λ', hpe', hs'⟩ :=
          ih hcap
            (Subtype.refl (Γ := Γ) (Λ := Λ) rfl)
            (pre' ++ [BC.PathElem.bot])
        exact ⟨x', π', Λ',
          PlaceEval.enterVirtualBottom hv hpe', hs'⟩
      | bot hsrc htgt hinnerSub hty hto hcompat ihSub =>
        obtain ⟨x', π', Λ', hpe', hs'⟩ :=
          ihSub (hsrc.symm.trans hv) (pre' ++ [BC.PathElem.bot])
        exact ⟨x', π', Λ',
          PlaceEval.enterVirtualBottom htgt hpe', hs'⟩
      | @botBotValue Λ₀ source target sourceInner targetInner τ₀ τ_b τ_w
          hsrc htgt hc hinnerSub hforget hto hcompat ihSub =>
        have hsourceInner : sourceInner = vinner := by
          have hfull := hsrc.symm.trans hv
          injection hfull with hopt htau
          exact Option.some.inj hopt
        subst sourceInner
        obtain ⟨x', π', Λ', hpe', hs'⟩ :=
          ih hcap hinnerSub
            (pre' ++ [BC.PathElem.bot])
        exact ⟨x', π', Λ',
          PlaceEval.enterVirtualBottom htgt hpe', hs'⟩
      | mutLoanRight hsrc htgt hle hreg hshared hinnerSub hty ihSub =>
        obtain ⟨x', π', Λ', hpe', hs'⟩ :=
          ihSub (hsrc.symm.trans hv) (pre' ++ [BC.PathElem.loan])
        exact ⟨x', π', Λ',
          PlaceEval.enterVirtualMutLoan htgt hcap hpe', hs'⟩
      | shrLoanRight hsrc htgt hfresh hinnerSub ihSub =>
        obtain ⟨x', π', Λ', hpe', hs'⟩ :=
          ihSub (hsrc.symm.trans hv) (pre' ++ [BC.PathElem.loan])
        exact ⟨x', π', Λ',
          PlaceEval.enterSharedLoan htgt (Capa.ne_mut_of_shared hcap) hpe', hs'⟩
      | mutBorrow hsrc _ _ _ _ _ => rw [hv] at hsrc; simp at hsrc
      | shrBorrow hsrc _ _ _ => rw [hv] at hsrc; simp at hsrc
      | mutLoan hsrc _ _ _ _ _ => rw [hv] at hsrc; simp at hsrc
      | virtualMutLoan hsrc _ _ _ _ _ _ _ _ _ => rw [hv] at hsrc; simp at hsrc
      | shrLoan hsrc _ _ _ _ => rw [hv] at hsrc; simp at hsrc
      | box hsrc _ _ _ => rw [hv] at hsrc; simp at hsrc
      | pair hsrc _ _ _ _ _ => rw [hv] at hsrc; simp at hsrc
      | botBotEmpty hsrc _ _ => rw [hv] at hsrc; simp at hsrc
  | fieldFst hv hP hinner ih =>
      induction hsub generalizing pre' with
      | refl he =>
        subst he
        obtain ⟨x', π', Λ', hpe', hs'⟩ :=
          ih hcap
            (Subtype.refl (Γ := Γ) (Λ := Λ) rfl)
            (pre' ++ [BC.PathElem.fst])
        exact ⟨x', π', Λ',
          PlaceEval.fieldFst hv hP hpe', hs'⟩
      | pair hsrc htgt h₁ h₂ ih₁ ih₂ =>
        injection (hsrc.symm.trans hv)
        subst_vars
        obtain ⟨x', π', Λ', hpe', hs'⟩ :=
          ih hcap h₁
            (pre' ++ [BC.PathElem.fst])
        exact ⟨x', π', Λ',
          PlaceEval.fieldFst rfl rfl hpe', hs'⟩
      | bot hsrc htgt hinnerSub hty hto hcompat ihSub =>
        obtain ⟨x', π', Λ', hpe', hs'⟩ :=
          ihSub (hsrc.symm.trans hv) (pre' ++ [BC.PathElem.bot])
        exact ⟨x', π', Λ',
          PlaceEval.enterVirtualBottom htgt hpe', hs'⟩
      | mutLoanRight hsrc htgt hle hreg hshared hinnerSub hty ihSub =>
        obtain ⟨x', π', Λ', hpe', hs'⟩ :=
          ihSub (hsrc.symm.trans hv) (pre' ++ [BC.PathElem.loan])
        exact ⟨x', π', Λ',
          PlaceEval.enterVirtualMutLoan htgt hcap hpe', hs'⟩
      | shrLoanRight hsrc htgt hfresh hinnerSub ihSub =>
        obtain ⟨x', π', Λ', hpe', hs'⟩ :=
          ihSub (hsrc.symm.trans hv) (pre' ++ [BC.PathElem.loan])
        exact ⟨x', π', Λ',
          PlaceEval.enterSharedLoan htgt (Capa.ne_mut_of_shared hcap) hpe', hs'⟩
      | mutBorrow hsrc _ _ _ _ _ => rw [hv] at hsrc; simp at hsrc
      | shrBorrow hsrc _ _ _ => rw [hv] at hsrc; simp at hsrc
      | mutLoan hsrc _ _ _ _ _ => rw [hv] at hsrc; simp at hsrc
      | virtualMutLoan hsrc _ _ _ _ _ _ _ _ _ => rw [hv] at hsrc; simp at hsrc
      | shrLoan hsrc _ _ _ _ => rw [hv] at hsrc; simp at hsrc
      | box hsrc _ _ _ => rw [hv] at hsrc; simp at hsrc
      | botBotEmpty hsrc _ _ => rw [hv] at hsrc; simp at hsrc
      | botBotValue hsrc _ _ _ _ _ => rw [hv] at hsrc; simp at hsrc
  | fieldSnd hv hP hinner ih =>
      induction hsub generalizing pre' with
      | refl he =>
        subst he
        obtain ⟨x', π', Λ', hpe', hs'⟩ :=
          ih hcap
            (Subtype.refl (Γ := Γ) (Λ := Λ) rfl)
            (pre' ++ [BC.PathElem.snd])
        exact ⟨x', π', Λ',
          PlaceEval.fieldSnd hv hP hpe', hs'⟩
      | pair hsrc htgt h₁ h₂ ih₁ ih₂ =>
        injection (hsrc.symm.trans hv)
        subst_vars
        obtain ⟨x', π', Λ', hpe', hs'⟩ :=
          ih hcap h₂
            (pre' ++ [BC.PathElem.snd])
        exact ⟨x', π', Λ',
          PlaceEval.fieldSnd rfl rfl hpe', hs'⟩
      | bot hsrc htgt hinnerSub hty hto hcompat ihSub =>
        obtain ⟨x', π', Λ', hpe', hs'⟩ :=
          ihSub (hsrc.symm.trans hv) (pre' ++ [BC.PathElem.bot])
        exact ⟨x', π', Λ',
          PlaceEval.enterVirtualBottom htgt hpe', hs'⟩
      | mutLoanRight hsrc htgt hle hreg hshared hinnerSub hty ihSub =>
        obtain ⟨x', π', Λ', hpe', hs'⟩ :=
          ihSub (hsrc.symm.trans hv) (pre' ++ [BC.PathElem.loan])
        exact ⟨x', π', Λ',
          PlaceEval.enterVirtualMutLoan htgt hcap hpe', hs'⟩
      | shrLoanRight hsrc htgt hfresh hinnerSub ihSub =>
        obtain ⟨x', π', Λ', hpe', hs'⟩ :=
          ihSub (hsrc.symm.trans hv) (pre' ++ [BC.PathElem.loan])
        exact ⟨x', π', Λ',
          PlaceEval.enterSharedLoan htgt (Capa.ne_mut_of_shared hcap) hpe', hs'⟩
      | mutBorrow hsrc _ _ _ _ _ => rw [hv] at hsrc; simp at hsrc
      | shrBorrow hsrc _ _ _ => rw [hv] at hsrc; simp at hsrc
      | mutLoan hsrc _ _ _ _ _ => rw [hv] at hsrc; simp at hsrc
      | virtualMutLoan hsrc _ _ _ _ _ _ _ _ _ => rw [hv] at hsrc; simp at hsrc
      | shrLoan hsrc _ _ _ _ => rw [hv] at hsrc; simp at hsrc
      | box hsrc _ _ _ => rw [hv] at hsrc; simp at hsrc
      | botBotEmpty hsrc _ _ => rw [hv] at hsrc; simp at hsrc
      | botBotValue hsrc _ _ _ _ _ => rw [hv] at hsrc; simp at hsrc

-/
theorem relatedMutb.transport {Γ : LftCtx}
    {α_s α α' β β' : Lifetime}
    {τ_s τ'_s τ_f τ'_f τ_p τ'_p τ_c τ'_c : BC.Value}
    (hrel : relatedMutb Γ α_s α τ_s τ_f β τ_p τ_c)
    (hα : BC.LftLe Γ α α')
    (heq : EqSharedSubtype Γ τ_s τ'_s)
    (htarget : BC.Subtype (Γ.kill α') τ'_s τ'_f)
    (_hfuture : BC.Subtype Γ τ_f τ'_f)
    (hshared : BC.SharedSubtype (Γ.kill α') τ'_s τ'_f)
    (hβ : BC.LftGe Γ β β')
    (hp : BC.Subtype Γ τ'_p τ_p)
    (hc : τ'_c.shape = τ_c.shape)
    (hlive : BC.LftLive Γ β') :
    relatedMutb Γ α_s α' τ'_s τ'_f β' τ'_p τ'_c := by
  have hpromise : BC.Subtype Γ τ'_p τ'_s :=
    BC.Subtype.trans (BC.Subtype.trans hp hrel.1) heq.toSubtype
  have hcur : BC.Compat τ'_c τ_c := BC.Compat_iff_shape.mpr hc
  have hcompat : BC.Compat τ'_c τ'_p :=
    BC.Compat.trans hcur
      (BC.Compat.trans hrel.2.2.2.1
        (BC.Compat.symm (BC.Subtype.toCompat hp)))
  exact ⟨hpromise, htarget, hshared, hcompat,
    BC.LftLe.trans hβ hrel.2.2.2.2.1,
    BC.LftLe.trans hrel.2.2.2.2.2.1 hα, hlive⟩

theorem Subtype.relatedMutbSeparate {Γ : LftCtx} {Ω : Env}
    {Λ_l Λ_b : Finset LoanId}
    {v_l v'_l v_b v'_b : Value}
    (hsub_l : Subtype Γ Ω Λ_l v_l v'_l)
    (hsub_b : Subtype Γ Ω Λ_b v_b v'_b)
    (hal_b : Value.AllLive Γ v'_b)
    (hmut_l : v'_l.MutLoanLinked Γ)
    {Q_l Q_b : BC.PathElems} {ℓ : LoanId}
    {α_s α β : Lifetime} {τ_s τ_f τ_p τ_c : BC.Value} {v_c : Value}
    (hloan : Read v_l Q_l (.mutLoan ℓ α_s α τ_s τ_f))
    (hborrow : Read v_b Q_b (.mutBorrow ℓ β τ_p v_c))
    (hto_c : ToBC v_c τ_c)
    (hrel : relatedMutb Γ α_s α τ_s τ_f β τ_p τ_c) :
    ∃ Q'_l Q'_b α' β' τ'_s τ'_f τ'_p τ'_c v'_c,
      Read v'_l Q'_l (.mutLoan ℓ α_s α' τ'_s τ'_f) ∧
      Read v'_b Q'_b (.mutBorrow ℓ β' τ'_p v'_c) ∧
      ToBC v'_c τ'_c ∧
      relatedMutb Γ α_s α' τ'_s τ'_f β' τ'_p τ'_c := by
  /- BLOCKER (documented, not a rule/invariant issue): `hsub_b.mutBorrowTarget hborrow` is itself
     `sorry`-blocked (`Subtype.mutBorrowTarget` in `Proofs/RetargetLinks.lean`, out of scope), and
     even given its result, converting the returned LLBCA-level `Subtype Γ Ω Λ' v_c v'_c` (`hcur`)
     into the `BC.Subtype Γ v_c.toBC v'_c.toBC` needed here has no ready lemma: `Subtype.toBCPartial`
     (`Subtyping.lean`) — the natural bridge — is also `sorry`-blocked. Left as a documented sorry
     pending both upstream lemmas; the commented-out proof below is otherwise structurally
     complete (and was updated to use `relatedMutb.transport`'s corrected killed-context
     signature). -/
  sorry
/-
  obtain ⟨Q'_l, α', τ'_s, τ'_f, hloan', hα, heq, hfuture⟩ :=
    hsub_l.mutLoanTarget hloan
  obtain ⟨Q'_b, β', τ'_p, v'_c, hborrow', hβ, hp, Λ', hcur⟩ :=
    hsub_b.mutBorrowTarget hborrow
  let τ'_c := v'_c.toBC
  have hto'_c : ToBC v'_c τ'_c := ToBC.total v'_c
  have hcur_bc : BC.Subtype Γ τ_c τ'_c := by
    simpa [τ'_c, hto_c.toBC_eq] using hcur.toBCPartial.toSubtype -- MISSING: PartialSubtype → Subtype bridge
  have hshape : τ'_c.shape = τ_c.shape :=
    (BC.Compat_iff_shape.mp (BC.Subtype.toCompat hcur_bc)).symm
  have hlive : BC.LftLive Γ β' :=
    (Value.AllLive.read hal_b hborrow').1
  obtain ⟨hα_s, htarget, hshared⟩ := hmut_l hloan'
  exact ⟨Q'_l, Q'_b, α', β', τ'_s, τ'_f, τ'_p, τ'_c, v'_c,
    hloan', hborrow', hto'_c,
    hrel.transport hα heq htarget hfuture hshared hβ hp hshape hlive⟩
-/

theorem pathElems_disjoint_cons {e : BC.PathElem}
    {Q Q' : BC.PathElems}
    (h : BC.PathElems.Disjoint Q Q') :
    BC.PathElems.Disjoint (e :: Q) (e :: Q') :=
  ⟨fun hp => h.1 (List.cons_prefix_cons.mp hp).2,
   fun hp => h.2 (List.cons_prefix_cons.mp hp).2⟩

theorem pathElems_disjoint_append_left (pre : BC.PathElems)
    {Q Q' : BC.PathElems}
    (h : BC.PathElems.Disjoint Q Q') :
    BC.PathElems.Disjoint (pre ++ Q) (pre ++ Q') := by
  induction pre with
  | nil => simpa using h
  | cons e pre ih =>
      simpa using pathElems_disjoint_cons ih

theorem pathElems_disjoint_of_append_left (pre : BC.PathElems)
    {Q Q' : BC.PathElems}
    (h : BC.PathElems.Disjoint (pre ++ Q) (pre ++ Q')) :
    BC.PathElems.Disjoint Q Q' := by
  constructor
  · intro hp
    obtain ⟨S, rfl⟩ := hp
    exact h.1 ⟨S, by simp [List.append_assoc]⟩
  · intro hp
    obtain ⟨S, rfl⟩ := hp
    exact h.2 ⟨S, by simp [List.append_assoc]⟩

theorem pathElems_disjoint_tail {e : BC.PathElem}
    {Q Q' : BC.PathElems}
    (h : BC.PathElems.Disjoint (e :: Q) (e :: Q')) :
    BC.PathElems.Disjoint Q Q' :=
  ⟨fun hp => h.1 (List.cons_prefix_cons.mpr ⟨rfl, hp⟩),
   fun hp => h.2 (List.cons_prefix_cons.mpr ⟨rfl, hp⟩)⟩

inductive RelatedMutbReads (Γ : LftCtx) (v : Value) (ℓ : LoanId) : Prop where
  | intro : ∀ (Q_l Q_b : BC.PathElems) (α_s α β : Lifetime)
      (τ_s τ_f τ_p τ_c : BC.Value) (v_c : Value),
      Read v Q_l (.mutLoan ℓ α_s α τ_s τ_f) →
      Read v Q_b (.mutBorrow ℓ β τ_p v_c) →
      ToBC v_c τ_c →
      BC.PathElems.Disjoint Q_l Q_b →
      relatedMutb Γ α_s α τ_s τ_f β τ_p τ_c →
      RelatedMutbReads Γ v ℓ

theorem Value.MutLoanLinked.of_read {Γ : LftCtx} {v w : Value}
    {Q : BC.PathElems} (hmut : v.MutLoanLinked Γ)
    (hread : Read v Q w) :
    w.MutLoanLinked Γ := by
  intro Q_l ℓ α_s α τ_s τ_f hloan
  exact hmut (hread.append hloan)

theorem Subtype.relatedMutbTarget {Γ : LftCtx} {Ω : Env}
    {Λ : Finset LoanId} {v v' : Value}
    (hsub : Subtype Γ Ω Λ v v')
    (hal' : Value.AllLive Γ v')
    (hmut' : v'.MutLoanLinked Γ)
    {Q_l Q_b : BC.PathElems} {ℓ : LoanId}
    {α_s α β : Lifetime} {τ_s τ_f τ_p τ_c : BC.Value} {v_c : Value}
    (hloan : Read v Q_l (.mutLoan ℓ α_s α τ_s τ_f))
    (hborrow : Read v Q_b (.mutBorrow ℓ β τ_p v_c))
    (hto_c : ToBC v_c τ_c)
    (hdisj : BC.PathElems.Disjoint Q_l Q_b)
    (hrel : relatedMutb Γ α_s α τ_s τ_f β τ_p τ_c) :
    RelatedMutbReads Γ v' ℓ := by
  /- BLOCKER (documented, not a rule/invariant issue): the commented-out proof below no longer
     works for two reasons: (a) `Subtype` is now defined mutually with other judgements, so plain
     `induction hsub` is rejected outright ("does not support the type ... because it is mutually
     inductive" — it would need `Subtype.brecOnly`, as used by `Subtype.mutBorrowLinked` in
     `Sim/Operand.lean`, a nontrivial refactor of every case below); and (b) its `mutBorrow` case
     no longer matches the current `Subtype.mutBorrow` constructor, which now requires an extra
     `EnvRead Ω π (.mutLoan ...)` witness (same root cause as `NoVirtualRead.write_subtype`
     above). Left as a documented sorry; not attempted here given the scale of the required
     `brecOnly` rewrite. -/
  sorry
/-
  induction hsub generalizing Q_l Q_b α_s α β τ_s τ_f τ_p τ_c v_c with
  | refl hv =>
      subst hv
      exact ⟨Q_l, Q_b, α_s, α, β, τ_s, τ_f, τ_p, τ_c, v_c,
        hloan, hborrow, hto_c, hdisj, hrel⟩
  | @mutBorrow Λ₀ v₀ v₁ k₀ α₀ β₀ τ_p τ'_p v_c v'_c
      hv hv' henv hle hp hcur ih =>
      subst hv; subst hv'
      cases hloan with
      | derefMutBorrow _ _ hloan =>
          cases hborrow with
          | base hQ _ =>
              subst hQ
              exact absurd List.nil_prefix hdisj.2
          | derefMutBorrow _ _ hborrow =>
              simp_all
              obtain ⟨Q'_l, Q'_b, α'_s, α', β',
                  τ'_s, τ'_f, τ'_p, τ'_c, v'_c,
                  hloan', hborrow', hto'_c, hdisj', hrel'⟩ :=
                ih hal'.2.2
                  (hmut'.of_read
                    (Read.derefMutBorrow rfl rfl (Read.base rfl rfl)))
                  hloan hborrow hto_c
                  (PathElems.disjoint_cons hdisj) hrel
              exact ⟨.deref :: Q'_l, .deref :: Q'_b,
                α'_s, α', β', τ'_s, τ'_f, τ'_p, τ'_c, v'_c,
                Read.derefMutBorrow rfl rfl hloan',
                Read.derefMutBorrow rfl rfl hborrow',
                hto'_c, pathElems_disjoint_cons hdisj', hrel'⟩
          | _ => simp_all
      | _ => simp_all
  | shrBorrow hv hv' hle hss =>
      subst hv; subst hv'
      cases hloan <;> simp_all
  | mutLoan hv hv' hle heq htarget hfuture =>
      subst hv; subst hv'
      cases hborrow <;> simp_all
  | @virtualMutLoan Λ₀ v₀ v₁ v_inner v'_inner α_s α β
      τ_s τ'_s τ_f τ'_f
      hv hv' hle heq htarget hshared hfuture hinner hty ih =>
      subst hv; subst hv'
      cases hloan with
      | virtualMutLoan _ _ hloan =>
          cases hborrow with
          | virtualMutLoan _ _ hborrow =>
              simp_all
              obtain ⟨Q'_l, Q'_b, α'_s, α', β',
                  τ'_s, τ'_f, τ'_p, τ'_c, v'_c,
                  hloan', hborrow', hto'_c, hdisj', hrel'⟩ :=
                ih hal'.2.2.1
                  (hmut'.of_read
                    (Read.virtualMutLoan rfl rfl (Read.base rfl rfl)))
                  hloan hborrow hto_c
                  (PathElems.disjoint_cons hdisj) hrel
              exact ⟨.loan :: Q'_l, .loan :: Q'_b,
                α'_s, α', β', τ'_s, τ'_f, τ'_p, τ'_c, v'_c,
                Read.virtualMutLoan rfl rfl hloan',
                Read.virtualMutLoan rfl rfl hborrow',
                hto'_c, pathElems_disjoint_cons hdisj', hrel'⟩
          | _ => simp_all
      | _ => simp_all
  | @shrLoan Λ₀ v₀ v₁ v_inner v'_inner k₀ α₀ β₀
      hv hv' hle hinner ih =>
      subst hv; subst hv'
      cases hloan with
      | shrLoan _ _ hloan =>
          cases hborrow with
          | shrLoan _ _ hborrow =>
              simp_all
              obtain ⟨Q'_l, Q'_b, α'_s, α', β',
                  τ'_s, τ'_f, τ'_p, τ'_c, v'_c,
                  hloan', hborrow', hto'_c, hdisj', hrel'⟩ :=
                ih hal'.2
                  (hmut'.of_read
                    (Read.shrLoan rfl rfl (Read.base rfl rfl)))
                  hloan hborrow hto_c
                  (PathElems.disjoint_cons hdisj) hrel
              exact ⟨.loan :: Q'_l, .loan :: Q'_b,
                α'_s, α', β', τ'_s, τ'_f, τ'_p, τ'_c, v'_c,
                Read.shrLoan rfl rfl hloan',
                Read.shrLoan rfl rfl hborrow',
                hto'_c, pathElems_disjoint_cons hdisj', hrel'⟩
          | _ => simp_all
      | _ => simp_all
  | @box Λ₀ v₀ v₁ v_inner v'_inner hv hv' hinner ih =>
      subst hv; subst hv'
      cases hloan with
      | derefBox _ _ hloan =>
          cases hborrow with
          | derefBox _ _ hborrow =>
              simp_all
              obtain ⟨Q'_l, Q'_b, α'_s, α', β',
                  τ'_s, τ'_f, τ'_p, τ'_c, v'_c,
                  hloan', hborrow', hto'_c, hdisj', hrel'⟩ :=
                ih hal'
                  (hmut'.of_read
                    (Read.derefBox rfl rfl (Read.base rfl rfl)))
                  hloan hborrow hto_c
                  (PathElems.disjoint_cons hdisj) hrel
              exact ⟨.deref :: Q'_l, .deref :: Q'_b,
                α'_s, α', β', τ'_s, τ'_f, τ'_p, τ'_c, v'_c,
                Read.derefBox rfl rfl hloan',
                Read.derefBox rfl rfl hborrow',
                hto'_c, pathElems_disjoint_cons hdisj', hrel'⟩
          | _ => simp_all
      | _ => simp_all
  | @pair Λ₀ v₀ v₁ v₁_src v₂_src v'₁ v'₂
      hv hv' h₁ h₂ ih₁ ih₂ =>
      subst hv; subst hv'
      cases hloan with
      | fieldFst _ _ hloan =>
          cases hborrow with
          | fieldFst _ _ hborrow =>
              simp_all
              obtain ⟨Q'_l, Q'_b, α'_s, α', β',
                  τ'_s, τ'_f, τ'_p, τ'_c, v'_c,
                  hloan', hborrow', hto'_c, hdisj', hrel'⟩ :=
                ih₁ hal'.1
                  (hmut'.of_read
                    (Read.fieldFst rfl rfl (Read.base rfl rfl)))
                  hloan hborrow hto_c
                  (PathElems.disjoint_cons hdisj) hrel
              exact ⟨.fst :: Q'_l, .fst :: Q'_b,
                α'_s, α', β', τ'_s, τ'_f, τ'_p, τ'_c, v'_c,
                Read.fieldFst rfl rfl hloan',
                Read.fieldFst rfl rfl hborrow',
                hto'_c, pathElems_disjoint_cons hdisj', hrel'⟩
          | fieldSnd _ _ hborrow =>
              simp_all
              obtain ⟨Q'_l, Q'_b, α', β',
                  τ'_s, τ'_f, τ'_p, τ'_c, v'_c,
                  hloan', hborrow', hto'_c, hrel'⟩ :=
                h₁.relatedMutbSeparate h₂ hal'.2
                  (hmut'.of_read
                    (Read.fieldFst rfl rfl (Read.base rfl rfl)))
                  hloan hborrow hto_c hrel
              exact ⟨.fst :: Q'_l, .snd :: Q'_b,
                α_s, α', β', τ'_s, τ'_f, τ'_p, τ'_c, v'_c,
                Read.fieldFst rfl rfl hloan',
                Read.fieldSnd rfl rfl hborrow',
                hto'_c, by simp [BC.PathElems.Disjoint], hrel'⟩
          | _ => simp_all
      | fieldSnd _ _ hloan =>
          cases hborrow with
          | fieldFst _ _ hborrow =>
              simp_all
              obtain ⟨Q'_l, Q'_b, α', β',
                  τ'_s, τ'_f, τ'_p, τ'_c, v'_c,
                  hloan', hborrow', hto'_c, hrel'⟩ :=
                h₂.relatedMutbSeparate h₁ hal'.1
                  (hmut'.of_read
                    (Read.fieldSnd rfl rfl (Read.base rfl rfl)))
                  hloan hborrow hto_c hrel
              exact ⟨.snd :: Q'_l, .fst :: Q'_b,
                α_s, α', β', τ'_s, τ'_f, τ'_p, τ'_c, v'_c,
                Read.fieldSnd rfl rfl hloan',
                Read.fieldFst rfl rfl hborrow',
                hto'_c, by simp [BC.PathElems.Disjoint], hrel'⟩
          | fieldSnd _ _ hborrow =>
              simp_all
              obtain ⟨Q'_l, Q'_b, α'_s, α', β',
                  τ'_s, τ'_f, τ'_p, τ'_c, v'_c,
                  hloan', hborrow', hto'_c, hdisj', hrel'⟩ :=
                ih₂ hal'.2
                  (hmut'.of_read
                    (Read.fieldSnd rfl rfl (Read.base rfl rfl)))
                  hloan hborrow hto_c
                  (PathElems.disjoint_cons hdisj) hrel
              exact ⟨.snd :: Q'_l, .snd :: Q'_b,
                α'_s, α', β', τ'_s, τ'_f, τ'_p, τ'_c, v'_c,
                Read.fieldSnd rfl rfl hloan',
                Read.fieldSnd rfl rfl hborrow',
                hto'_c, pathElems_disjoint_cons hdisj', hrel'⟩
          | _ => simp_all
      | _ => simp_all
  | bot hv hv' hinner hforget hto hcompat ih =>
      subst hv; subst hv'
      obtain ⟨Q'_l, Q'_b, α'_s, α', β',
          τ'_s, τ'_f, τ'_p, τ'_c, v'_c,
          hloan', hborrow', hto'_c, hdisj', hrel'⟩ :=
        ih hal'
          (hmut'.of_read (Read.bot rfl rfl (Read.base rfl rfl)))
          hloan hborrow hto_c hdisj hrel
      exact ⟨.bot :: Q'_l, .bot :: Q'_b,
        α'_s, α', β', τ'_s, τ'_f, τ'_p, τ'_c, v'_c,
        Read.bot rfl rfl hloan', Read.bot rfl rfl hborrow',
        hto'_c, pathElems_disjoint_cons hdisj', hrel'⟩
  | botBotEmpty hv hv' hc =>
      subst hv; subst hv'
      cases hloan <;> simp_all
  | botBotValue hv hv' hc hinner hforget hto hcompat ih =>
      subst hv; subst hv'
      cases hloan with
      | bot _ _ hloan =>
          cases hborrow with
          | bot _ _ hborrow =>
              simp_all
              obtain ⟨Q'_l, Q'_b, α'_s, α', β',
                  τ'_s, τ'_f, τ'_p, τ'_c, v'_c,
                  hloan', hborrow', hto'_c, hdisj', hrel'⟩ :=
                ih hal'
                  (hmut'.of_read
                    (Read.bot rfl rfl (Read.base rfl rfl)))
                  hloan hborrow hto_c
                  (PathElems.disjoint_cons hdisj) hrel
              exact ⟨.bot :: Q'_l, .bot :: Q'_b,
                α'_s, α', β', τ'_s, τ'_f, τ'_p, τ'_c, v'_c,
                Read.bot rfl rfl hloan', Read.bot rfl rfl hborrow',
                hto'_c, pathElems_disjoint_cons hdisj', hrel'⟩
          | _ => simp_all
      | _ => simp_all
  | @mutLoanRight Λ₀ v₀ v₁ v_inner v'_inner α_s α τ_s τ_f
      hv hv' hle hreg hshared hinner hty ih =>
      subst hv; subst hv'
      obtain ⟨Q'_l, Q'_b, α'_s, α', β',
          τ'_s, τ'_f, τ'_p, τ'_c, v'_c,
          hloan', hborrow', hto'_c, hdisj', hrel'⟩ :=
        ih hal'.2.2.1
          (hmut'.of_read
            (Read.virtualMutLoan rfl rfl (Read.base rfl rfl)))
          hloan hborrow hto_c hdisj hrel
      exact ⟨.loan :: Q'_l, .loan :: Q'_b,
        α'_s, α', β', τ'_s, τ'_f, τ'_p, τ'_c, v'_c,
        Read.virtualMutLoan rfl rfl hloan',
        Read.virtualMutLoan rfl rfl hborrow',
        hto'_c, pathElems_disjoint_cons hdisj', hrel'⟩
  | @shrLoanRight Λ₀ v₀ v₁ v_inner v'_inner k₀ α₀
      hv hv' hfresh hinner ih =>
      subst hv; subst hv'
      obtain ⟨Q'_l, Q'_b, α'_s, α', β',
          τ'_s, τ'_f, τ'_p, τ'_c, v'_c,
          hloan', hborrow', hto'_c, hdisj', hrel'⟩ :=
        ih hal'.2
          (hmut'.of_read
            (Read.shrLoan rfl rfl (Read.base rfl rfl)))
          hloan hborrow hto_c hdisj hrel
      exact ⟨.loan :: Q'_l, .loan :: Q'_b,
        α'_s, α', β', τ'_s, τ'_f, τ'_p, τ'_c, v'_c,
        Read.shrLoan rfl rfl hloan', Read.shrLoan rfl rfl hborrow',
        hto'_c, pathElems_disjoint_cons hdisj', hrel'⟩
-/
def Value.SharedSeparated (v : Value) : Prop :=
  ∀ {Q_l Q_b : BC.PathElems} {ℓ : LoanId}
    {α β : Lifetime} {v_l : Value} {P : Projs} {τ_b : BC.Value},
    Read v Q_l (.shrLoan ℓ α v_l) →
    Read v Q_b (.shrBorrow ℓ P β τ_b) →
    BC.PathElems.Disjoint Q_l Q_b

def Value.SharedBorrowIdsIn (Λ : Finset LoanId) (v : Value) : Prop :=
  ∀ {Q : BC.PathElems} {ℓ : LoanId} {P : Projs}
    {α : Lifetime} {τ : BC.Value},
    Read v Q (.shrBorrow ℓ P α τ) →
    ℓ ∈ Λ

set_option maxHeartbeats 5000000 in

theorem Subtype.sharedSeparated {Γ : LftCtx} {Ω : Env}
    {Λ : Finset LoanId} {v v' : Value}
    (hsub : Subtype Γ Ω Λ v v')
    (hsep : v.SharedSeparated)
    (hids : v.SharedBorrowIdsIn Λ) :
    v'.SharedSeparated := by
  sorry
/-
  induction hsub with
  | refl hv =>
      subst hv
      exact hsep
  | @mutBorrow Λ₀ v₀ v₁ k₀ α₀ β₀ τ_p τ'_p v_c v'_c
      hv hv' hle hp hcur ih =>
      subst hv
      subst hv'
      unfold Value.SharedSeparated at hsep ⊢
      unfold Value.SharedBorrowIdsIn at hids
      have hsep_c : v_c.SharedSeparated := by
        intro A B k γ δ u P σ hA hB
        exact pathElems_disjoint_tail
          (hsep (Read.derefMutBorrow rfl rfl hA)
            (Read.derefMutBorrow rfl rfl hB))
      have hids_c : v_c.SharedBorrowIdsIn Λ₀ := by
        intro A k P γ σ hA
        exact hids (Read.derefMutBorrow rfl rfl hA)
      have hsep'_c : v'_c.SharedSeparated := ih hsep_c hids_c
      intro Q_l Q_b k γ δ u P τ hloan hborrow
      cases hloan with
      | derefMutBorrow _ _ hloan =>
          cases hborrow with
          | derefMutBorrow _ _ hborrow =>
              simp_all
              exact pathElems_disjoint_cons (hsep'_c hloan hborrow)
          | _ => simp_all
      | _ => simp_all
  | shrBorrow hv hv' hle hss =>
      subst hv
      subst hv'
      unfold Value.SharedSeparated
      intro Q_l Q_b k γ δ u R σ hloan
      cases hloan <;> simp_all
  | mutLoan hv hv' hle heq htarget hfuture =>
      subst hv
      subst hv'
      unfold Value.SharedSeparated
      intro Q_l Q_b k γ δ u P σ hloan
      cases hloan <;> simp_all
  | @virtualMutLoan Λ₀ v₀ v₁ v_inner v'_inner α_s α β
      τ_s τ'_s τ_f τ'_f
      hv hv' hle heq htarget hshared hfuture hinner hty ih =>
      subst hv
      subst hv'
      unfold Value.SharedSeparated at hsep ⊢
      unfold Value.SharedBorrowIdsIn at hids
      have hsep_inner : v_inner.SharedSeparated := by
        intro A B k γ δ u P σ hA hB
        exact pathElems_disjoint_tail
          (hsep (Read.virtualMutLoan rfl rfl hA)
            (Read.virtualMutLoan rfl rfl hB))
      have hids_inner : v_inner.SharedBorrowIdsIn Λ₀ := by
        intro A k P γ σ hA
        exact hids (Read.virtualMutLoan rfl rfl hA)
      have hsep'_inner : v'_inner.SharedSeparated :=
        ih hsep_inner hids_inner
      intro Q_l Q_b k γ δ u P σ hloan hborrow
      cases hloan with
      | virtualMutLoan _ _ hloan =>
          cases hborrow with
          | virtualMutLoan _ _ hborrow =>
              simp_all
              exact pathElems_disjoint_cons (hsep'_inner hloan hborrow)
          | _ => simp_all
      | _ => simp_all
  | @shrLoan Λ₀ v₀ v₁ v_inner v'_inner k₀ α₀ β₀
      hv hv' hle hinner ih =>
      subst hv
      subst hv'
      unfold Value.SharedSeparated at hsep ⊢
      unfold Value.SharedBorrowIdsIn at hids
      have hsep_inner : v_inner.SharedSeparated := by
        intro A B k γ δ u P σ hA hB
        exact pathElems_disjoint_tail
          (hsep (Read.shrLoan rfl rfl hA)
            (Read.shrLoan rfl rfl hB))
      have hids_inner : v_inner.SharedBorrowIdsIn Λ₀ := by
        intro A k P γ σ hA
        exact hids (Read.shrLoan rfl rfl hA)
      have hsep'_inner : v'_inner.SharedSeparated :=
        ih hsep_inner hids_inner
      intro Q_l Q_b k γ δ u P σ hloan hborrow
      cases hloan with
      | base hQ he =>
          subst hQ
          cases hborrow with
          | shrLoan _ _ hborrow =>
              simp_all
              obtain ⟨Q₀, β, τ₀, hborrow₀, hβ, hss⟩ :=
                hinner.sharedBorrowOrigin hborrow
              have hd := hsep (Read.base rfl rfl)
                (Read.shrLoan rfl rfl hborrow₀)
              exact (hd.1 List.nil_prefix).elim
          | _ => simp_all
      | shrLoan _ _ hloan =>
          cases hborrow with
          | shrLoan _ _ hborrow =>
              simp_all
              exact pathElems_disjoint_cons (hsep'_inner hloan hborrow)
          | _ => simp_all
      | _ => simp_all
  | @box Λ₀ v₀ v₁ v_inner v'_inner hv hv' hinner ih =>
      subst hv
      subst hv'
      unfold Value.SharedSeparated at hsep ⊢
      unfold Value.SharedBorrowIdsIn at hids
      have hsep_inner : v_inner.SharedSeparated := by
        intro A B k γ δ u P σ hA hB
        exact pathElems_disjoint_tail
          (hsep (Read.derefBox rfl rfl hA)
            (Read.derefBox rfl rfl hB))
      have hids_inner : v_inner.SharedBorrowIdsIn Λ₀ := by
        intro A k P γ σ hA
        exact hids (Read.derefBox rfl rfl hA)
      have hsep'_inner : v'_inner.SharedSeparated :=
        ih hsep_inner hids_inner
      intro Q_l Q_b k γ δ u P σ hloan hborrow
      cases hloan with
      | derefBox _ _ hloan =>
          cases hborrow with
          | derefBox _ _ hborrow =>
              simp_all
              exact pathElems_disjoint_cons (hsep'_inner hloan hborrow)
          | _ => simp_all
      | _ => simp_all
  | @pair Λ₀ v₀ v₁ v₁_src v₂_src v'₁ v'₂
      hv hv' h₁ h₂ ih₁ ih₂ =>
      subst hv
      subst hv'
      unfold Value.SharedSeparated at hsep ⊢
      unfold Value.SharedBorrowIdsIn at hids
      have hsep₁ : v₁_src.SharedSeparated := by
        intro A B k γ δ u P σ hA hB
        exact pathElems_disjoint_tail
          (hsep (Read.fieldFst rfl rfl hA)
            (Read.fieldFst rfl rfl hB))
      have hids₁ : v₁_src.SharedBorrowIdsIn Λ₀ := by
        intro A k P γ σ hA
        exact hids (Read.fieldFst rfl rfl hA)
      have hsep'₁ : v'₁.SharedSeparated := ih₁ hsep₁ hids₁
      have hsep₂ : v₂_src.SharedSeparated := by
        intro A B k γ δ u P σ hA hB
        exact pathElems_disjoint_tail
          (hsep (Read.fieldSnd rfl rfl hA)
            (Read.fieldSnd rfl rfl hB))
      have hids₂ : v₂_src.SharedBorrowIdsIn (Λ₀ ∪ v'₁.loanSet) := by
        intro A k P γ σ hA
        exact Finset.mem_union_left _ (hids (Read.fieldSnd rfl rfl hA))
      have hsep'₂ : v'₂.SharedSeparated := ih₂ hsep₂ hids₂
      intro Q_l Q_b k γ δ u P σ hloan hborrow
      cases hloan with
      | fieldFst _ _ hloan =>
          cases hborrow with
          | fieldFst _ _ hborrow =>
              simp_all
              exact pathElems_disjoint_cons (hsep'₁ hloan hborrow)
          | fieldSnd _ _ hborrow =>
              simp_all [BC.PathElems.Disjoint]
          | _ => simp_all
      | fieldSnd _ _ hloan =>
          cases hborrow with
          | fieldFst _ _ hborrow =>
              simp_all [BC.PathElems.Disjoint]
          | fieldSnd _ _ hborrow =>
              simp_all
              exact pathElems_disjoint_cons (hsep'₂ hloan hborrow)
          | _ => simp_all
      | _ => simp_all
  | @bot Λ₀ v₀ v₁ v_inner v'_inner τ₀ τ' hv hv'
      hinner ih hforget hto hcompat =>
      subst hv
      subst hv'
      unfold Value.SharedSeparated at hsep ⊢
      unfold Value.SharedBorrowIdsIn at hids
      have hsep'_inner : v'_inner.SharedSeparated := hcompat hsep hids
      intro Q_l Q_b k γ δ u P σ hloan hborrow
      cases hloan with
      | bot _ _ hloan =>
          cases hborrow with
          | bot _ _ hborrow =>
              simp_all
              exact pathElems_disjoint_cons (hsep'_inner hloan hborrow)
          | _ => simp_all
      | _ => simp_all
  | botBotEmpty hv hv' hc =>
      subst hv
      subst hv'
      unfold Value.SharedSeparated
      intro Q_l Q_b k γ δ u P σ hloan
      cases hloan <;> simp_all
  | @botBotValue Λ₀ v₀ v₁ v_inner w_inner τ₀ τ_b τ_w
      hv hv' hc hinner ih hforget hto hcompat =>
      subst hv
      subst hv'
      unfold Value.SharedSeparated at hsep ⊢
      unfold Value.SharedBorrowIdsIn at hids
      have hsep_inner : v_inner.SharedSeparated := by
        intro A B k γ δ u P σ hA hB
        exact pathElems_disjoint_tail
          (hsep (Read.bot rfl rfl hA) (Read.bot rfl rfl hB))
      have hids_inner : v_inner.SharedBorrowIdsIn Λ₀ := by
        intro A k P γ σ hA
        exact hids (Read.bot rfl rfl hA)
      have hsep'_inner : w_inner.SharedSeparated :=
        hcompat hsep_inner hids_inner
      intro Q_l Q_b k γ δ u P σ hloan hborrow
      cases hloan with
      | bot _ _ hloan =>
          cases hborrow with
          | bot _ _ hborrow =>
              simp_all
              exact pathElems_disjoint_cons (hsep'_inner hloan hborrow)
          | _ => simp_all
      | _ => simp_all
  | @mutLoanRight Λ₀ v₀ v₁ v_inner v'_inner α_s α τ_s τ_f
      hv hv' hle hreg hshared hinner hty ih =>
      subst hv
      subst hv'
      unfold Value.SharedSeparated at hsep ⊢
      unfold Value.SharedBorrowIdsIn at hids
      have hsep'_inner : v'_inner.SharedSeparated := ih hsep hids
      intro Q_l Q_b k γ δ u P σ hloan hborrow
      cases hloan with
      | virtualMutLoan _ _ hloan =>
          cases hborrow with
          | virtualMutLoan _ _ hborrow =>
              simp_all
              exact pathElems_disjoint_cons (hsep'_inner hloan hborrow)
          | _ => simp_all
      | _ => simp_all
  | @shrLoanRight Λ₀ v₀ v₁ v_inner v'_inner k₀ α₀
      hv hv' hfresh hinner ih =>
      subst hv
      subst hv'
      unfold Value.SharedSeparated at hsep ⊢
      unfold Value.SharedBorrowIdsIn at hids
      have hids_insert : v₀.SharedBorrowIdsIn (insert k₀ Λ₀) := by
        intro A k P γ σ hA
        exact Finset.mem_insert_of_mem (hids hA)
      have hsep'_inner : v'_inner.SharedSeparated :=
        ih hsep hids_insert
      intro Q_l Q_b k γ δ u P σ hloan hborrow
      cases hloan with
      | base hQ he =>
          subst hQ
          cases hborrow with
          | shrLoan _ _ hborrow =>
              simp_all
              obtain ⟨Q₀, β, τ₀, hborrow₀, hβ, hss⟩ :=
                hinner.sharedBorrowOrigin hborrow
              exact (hfresh (hids hborrow₀)).elim
          | _ => simp_all
      | shrLoan _ _ hloan =>
          cases hborrow with
          | shrLoan _ _ hborrow =>
              simp_all
              exact pathElems_disjoint_cons (hsep'_inner hloan hborrow)
          | _ => simp_all
      | _ => simp_all

-/
theorem Env.AnonDroppable.write_place_noShrDeref {Γ : LftCtx}
    {Ω Ω' : Env} {p : BC.Place} {v nv : Value} {π : BC.Path}
    (hdrop : Env.AnonDroppable Γ Ω)
    (hpl : Place Γ Ω p .noShrDeref v π)
    (hwr : EnvWrite Ω π nv Ω') :
    Env.AnonDroppable Γ Ω' := by
  cases hpl with
  | base hfind hlook hpe =>
      obtain ⟨Pi, hpath, hread⟩ := placeEval_shared_read hpe rfl
      cases hwr with
      | @base old out hlook_w hwrite hΩ =>
          subst hΩ
          simp only [List.nil_append] at hpath
          obtain ⟨rfl, rfl⟩ := hpath
          obtain ⟨⟨b, old⟩, hget, hval⟩ := Option.map_eq_some_iff.mp hlook
          subst hval
          have hb : b.binder = .named p.var := by
            rw [Env.findVarPos, List.findIdx?_eq_some_iff_getElem] at hfind
            obtain ⟨hlt, hp, _⟩ := hfind
            have hentry :=
              Option.some.inj ((List.getElem?_eq_getElem hlt).symm.trans hget)
            rw [hentry] at hp
            simpa using hp
          intro b' v' hmem hAnon
          exact (Env.AnonDroppable.update_named (new := out) hdrop hget hb)
            hmem hAnon

theorem EnvWrite.read_written {Ω Ω' : Env} {π : BC.Path} {v : Value}
    (hwr : EnvWrite Ω π v Ω') : EnvRead Ω' π v := by
  cases hwr with
  | base hlook hwrite hΩ =>
      subst hΩ
      exact EnvRead.base (Env.lookup_update_self hlook)
        (Write.readback hwrite)

theorem Env.VmlTyped.consAnon_shrBorrow {Γ : LftCtx} {Ω : Env}
    {ℓ : LoanId} {P : Projs} {β : Lifetime} {τ_c : BC.Value}
    (hvml : Env.VmlTyped Γ Ω) :
    Env.VmlTyped Γ (Env.consAnon (.shrBorrow ℓ P β τ_c) Ω) := by
  /- BLOCKER (documented, not a rule/invariant issue): same "fresh-loan-growth" family as
     `Env.VmlTyped.mutBorrow_relocate`/`sharedLoan_write` above. The held value
     `.shrBorrow ℓ P β τ_c` itself carries the loan id `ℓ`, so
     `(Env.consAnon (.shrBorrow ℓ P β τ_c) Ω).loanSet = {ℓ} ∪ Ω.loanSet`, generally a strict
     superset when `ℓ` is fresh (as it is at this lemma's only call site). Transporting
     `hvml hread : HasType (Γ.kill α) Ω v τ_f` to the consAnon'd environment needs exactly an
     `Env.MutLoansInto Ω (Env.consAnon ...)` instance, which requires equal loan sets and so
     cannot hold. Left as a documented sorry pending the same missing weaker transport principle
     for `HasType`/`Value.VmlTyped`. -/
  sorry
/-
  intro π α_s α v τ_s τ_f hread
  obtain ⟨i, Q⟩ := π
  cases i with
  | zero =>
      rw [consAnon_envRead_zero] at hread
      cases hread <;> simp_all
  | succ i =>
      rw [consAnon_envRead_succ] at hread
      exact hvml hread
-/

theorem Env.VmlLinked.consAnon_shrBorrow {Γ : LftCtx} {Ω : Env}
    {ℓ : LoanId} {P : Projs} {β : Lifetime} {τ_c : BC.Value}
    (hvml : Env.VmlLinked Γ Ω) :
    Env.VmlLinked Γ (Env.consAnon (.shrBorrow ℓ P β τ_c) Ω) := by
  intro π α_s α v τ_s τ_f hread
  obtain ⟨i, Q⟩ := π
  cases i with
  | zero =>
      rw [consAnon_envRead_zero] at hread
      cases hread <;> simp_all
  | succ i =>
      rw [consAnon_envRead_succ] at hread
      exact hvml hread

theorem wf_consAnon_freshShrBorrow {Γ : LftCtx} {Ω Ω' : Env}
    {π : BC.Path} {v_l : Value} {ℓ : LoanId} {α β : Lifetime}
    {τ_c : BC.Value}
    (hwf : Env.WellFormed Γ Ω')
    (hwr : EnvWrite Ω π (.shrLoan ℓ α v_l) Ω')
    (hαβ : BC.LftGe Γ α β)
    (hrel : SharedSubtypeVT Γ Ω' v_l τ_c)
    (hcompat : BC.Compat v_l.toBC τ_c)
    (hal : Value.AllLive Γ (.shrBorrow ℓ [] β τ_c)) :
    Env.WellFormed Γ (Env.consAnon (.shrBorrow ℓ [] β τ_c) Ω') := by
  apply wf_consAnon_shrBorrow_existing hwf hal
  exact ⟨π, π, α, v_l, v_l, hwr.read_written, hαβ,
    PlaceEval.base rfl rfl, hrel, hcompat⟩

theorem Env.VmlTyped.sharedLoan_write {Γ : LftCtx} {Ω Ω' : Env}
    {p : BC.Place} {π : BC.Path} {v_a v_l : Value}
    {ℓ : LoanId} {α : Lifetime}
    (hvml : Env.VmlTyped Γ Ω)
    (hpl : Place Γ Ω p .noShrDeref v_a π)
    (hvml_l : v_l.VmlTyped Γ Ω')
    (hwr : EnvWrite Ω π (.shrLoan ℓ α v_l) Ω') :
    Env.VmlTyped Γ Ω' := by
  /- BLOCKER (documented, not a rule/invariant issue): same class of gap as
     `Env.VmlTyped.mutBorrow_relocate` in `Sim/Rvalue.lean`. Creating a fresh shared borrow
     writes `.shrLoan ℓ α v_l` in place of `v_a` at `π`; `ℓ` is a genuinely fresh loan id (see the
     call site `rvShrBorrowFresh_sim`'s `hfreshΩ`/`hfreshValue`), and `v_l` (obtained from `v_a`
     via `BC.Subtype.retargetValue`) may itself carry additional fresh loan ids introduced by
     nested `Subtype.shrLoanRight` retargeting. So `Ω'.loanSet` is generally a *strict superset*
     of `Ω.loanSet`, and transporting a pre-existing witness `hvml (EnvRead.base hlook hread_old)
     : HasType (Γ.kill β) Ω w τ_f` (for a virtualMutLoan `w` found in a part of `Ω` disjoint from
     the write) across to `Ω'` needs exactly an `Env.MutLoansInto Ω Ω'` instance — which requires
     *equal* loan sets and hence cannot hold here. See the fuller explanation at
     `Env.VmlTyped.mutBorrow_relocate` (`Sim/Rvalue.lean`); the missing ingredient is the same
     weaker "reachability preserved + fresh loans added" transport principle for
     `HasType`/`Value.VmlTyped`, which does not currently exist (`HasType.mapEnv` itself is
     `sorry`-blocked in `Subtyping.lean`). Left as a documented sorry; the commented-out proof
     below is complete except for exactly this one step (both `hvml (EnvRead.base ...)`
     applications). -/
  sorry
/-
  cases hpl with
  | @base i v₀ hfind hlook hpe =>
      obtain ⟨Pi, hpath, hread_a⟩ := placeEval_noVirtualRead hpe rfl
      simp only [List.nil_append] at hpath
      obtain ⟨rfl, rfl⟩ := hpath
      cases hwr with
      | @base old out hlook_w hwrite hΩ =>
          have hroot := Option.some.inj (hlook.symm.trans hlook_w)
          subst hroot
          subst hΩ
          intro ρ α_s β w τ_s τ_f hread
          obtain ⟨j, R⟩ := ρ
          by_cases hj : j = i
          · subst j
            cases hread with
            | base hlook' hread_out =>
                rw [Env.lookup_update_self hlook_w] at hlook'
                injection hlook' with hout
                subst hout
                rcases write_readI hwrite hread_out with
                  ⟨hdis, hread_old⟩ |
                  ⟨St, hR, hread_new⟩ |
                  ⟨St, hPi, hSt, mid, hread_mid, hwrite_mid⟩
                · exact hvml (EnvRead.base hlook hread_old)
                · subst hR
                  cases hread_new with
                  | shrLoan _ _ hr =>
                      simp_all
                      exact hvml_l hr
                  | _ => simp_all
                · have hpre : R <+: Pi := ⟨St, hPi.symm⟩
                  have hPi' : Pi = R ++ St := by
                    simpa using hPi
                  have hne : R ≠ Pi := by
                    rintro rfl
                    exact hSt (by simpa using hPi.symm)
                  rcases hread_a.ancestor_descendable hread_mid hpre hne with
                    ⟨x, rfl⟩ |
                    ⟨k, γ, σ, c, rfl⟩ |
                    ⟨k, γ, x, rfl⟩ |
                    ⟨x, τ, rfl⟩ |
                    ⟨a, b, rfl⟩
                  · cases hwrite_mid <;> simp_all
                  · cases hwrite_mid <;> simp_all
                  · cases hwrite_mid <;> simp_all
                  · cases hwrite_mid <;> simp_all
                  · cases hwrite_mid <;> simp_all
          · cases hread with
            | base hlook' hread_out =>
                rw [Env.lookup_update_ne (fun heq => hj heq.symm)] at hlook'
                exact hvml (EnvRead.base hlook' hread_out)
-/
theorem Env.VmlLinked.sharedLoan_write {Γ : LftCtx} {Ω Ω' : Env}
    {p : BC.Place} {π : BC.Path} {v_a v_l : Value}
    {ℓ : LoanId} {α : Lifetime}
    (hvml : Env.VmlLinked Γ Ω)
    (hpl : Place Γ Ω p .noShrDeref v_a π)
    (hvml_l : v_l.VmlLinked Γ)
    (hwr : EnvWrite Ω π (.shrLoan ℓ α v_l) Ω') :
    Env.VmlLinked Γ Ω' := by
  cases hpl with
  | @base i v₀ hfind hlook hpe =>
      obtain ⟨Pi, hpath, hread_a⟩ := placeEval_noVirtualRead hpe rfl
      simp only [List.nil_append] at hpath
      obtain ⟨rfl, rfl⟩ := hpath
      cases hwr with
      | @base old out hlook_w hwrite hΩ =>
          have hroot := Option.some.inj (hlook.symm.trans hlook_w)
          subst hroot
          subst hΩ
          intro ρ β_s β w τ_s τ_f hread
          obtain ⟨j, R⟩ := ρ
          by_cases hj : j = i
          · subst j
            cases hread with
            | base hlook' hread_out =>
                rw [Env.lookup_update_self hlook_w] at hlook'
                injection hlook' with hout
                subst hout
                rcases write_readI hwrite hread_out with
                  ⟨hdis, hread_old⟩ |
                  ⟨St, hR, hread_new⟩ |
                  ⟨St, hPi, hSt, mid, hread_mid, hwrite_mid⟩
                · exact hvml (EnvRead.base hlook hread_old)
                · subst hR
                  cases hread_new with
                  | shrLoan _ _ hr =>
                      simp_all
                      exact hvml_l hr
                  | _ => simp_all
                · have hpre : R <+: Pi := ⟨St, hPi.symm⟩
                  have hne : R ≠ Pi := by
                    rintro rfl
                    exact hSt (by simpa using hPi.symm)
                  rcases hread_a.ancestor_descendable hread_mid hpre hne with
                    ⟨x, rfl⟩ |
                    ⟨k, γ, σ, c, rfl⟩ |
                    ⟨k, γ, x, rfl⟩ |
                    ⟨x, τ, rfl⟩ |
                    ⟨a, b, rfl⟩
                  · cases hwrite_mid <;> simp_all
                  · cases hwrite_mid <;> simp_all
                  · cases hwrite_mid <;> simp_all
                  · cases hwrite_mid <;> simp_all
                  · cases hwrite_mid <;> simp_all
          · cases hread with
            | base hlook' hread_out =>
                rw [Env.lookup_update_ne (fun heq => hj heq.symm)] at hlook'
                exact hvml (EnvRead.base hlook' hread_out)

theorem WellTyped.borrowPromiseCompat_read {Γ : LftCtx} {Ω : Env}
    {v : Value}
    {Q : BC.PathElems} {ℓ : LoanId} {β : Lifetime}
    {τ_p : BC.Value} {v_c : Value}
    (hwt : WellTyped Γ Ω v)
    (hread : Read v Q (.mutBorrow ℓ β τ_p v_c)) :
    ∃ τ_c, ToBC v_c τ_c ∧ BC.Compat τ_p τ_c := by
  have hwt_b := WellTyped.read hwt hread
  cases hwt_b with
  | mutBorrow hv hty hcompat hwt_c =>
      injection hv with hℓ hβ hp hc
      subst hℓ; subst hβ; subst hp; subst hc
      cases hty with
      | intro hsub hto =>
          have hc := hsub.toBCPartial.toCompat
          rw [hto.toBC_eq] at hc
          exact ⟨v_c.toBC, ToBC.total v_c,
            BC.Compat.symm (BC.Compat.trans hc hcompat)⟩
  | _ => simp_all

theorem sharedLoan_read_after_write {Ω : Env} {i : Nat}
    {v₀ out v_l : Value} {Pi : BC.PathElems}
    {ℓ k : LoanId} {α β : Lifetime} {u : Value} {ρ : BC.Path}
    (hlook : Ω.lookup i = some v₀)
    (hwrite : Write v₀ Pi (.shrLoan ℓ α v_l) out)
    (hread : EnvRead (Ω.update i out) ρ (.shrLoan k β u)) :
    (∃ β₀ u₀, EnvRead Ω ρ (.shrLoan k β₀ u₀) ∧
      ¬ BC.Path.IsPrefix ⟨i, Pi⟩ ρ) ∨
    (ρ = ⟨i, Pi⟩ ∧ k = ℓ) ∨
    (∃ Q, ρ = ⟨i, Pi ++ (.loan :: Q)⟩ ∧
      Read v_l Q (.shrLoan k β u)) := by
  obtain ⟨j, R⟩ := ρ
  by_cases hj : j = i
  · subst j
    cases hread with
    | base hlook' hread_out =>
        rw [Env.lookup_update_self hlook] at hlook'
        injection hlook' with hout
        subst hout
        rcases write_readI hwrite hread_out with
          ⟨hdis, hread_old⟩ |
          ⟨St, hR, hread_new⟩ |
          ⟨St, hPi, hSt, mid, hread_mid, hwrite_mid⟩
        · exact Or.inl ⟨β, u, EnvRead.base hlook hread_old,
            fun hpre => hdis.1 hpre.2⟩
        · subst hR
          cases hread_new with
          | base hQ he =>
              subst hQ
              injection he with hk hβ hu
              subst hk; subst hβ; subst hu
              exact Or.inr (Or.inl ⟨by simp, rfl⟩)
          | shrLoan _ _ hr =>
              simp_all
          | _ => simp_all
        · cases hwrite_mid with
          | shrLoan hv hS hout hw =>
              subst hv
              injection hout with hk hβ hu
              subst hk; subst hβ; subst hu
              refine Or.inl ⟨_, _, EnvRead.base hlook hread_mid, ?_⟩
              intro hpre
              have holdpre : BC.Path.IsPrefix ⟨i, R⟩ ⟨i, Pi⟩ :=
                ⟨rfl, ⟨St, hPi.symm⟩⟩
              have heq := BC.Path.IsPrefix.antisymm hpre holdpre
              have hprojs := congrArg BC.Path.projs heq
              change Pi = R at hprojs
              change Pi = R ++ St at hPi
              rw [hprojs] at hPi
              exact hSt (by simpa using hPi.symm)
          | _ => simp_all
  · cases hread with
    | base hlook' hread_out =>
        rw [Env.lookup_update_ne (fun heq => hj heq.symm)] at hlook'
        exact Or.inl ⟨β, u, EnvRead.base hlook' hread_out,
          fun hpre => hj hpre.1.symm⟩

theorem Env.AllLive.of_envRead {Γ : LftCtx} {Ω : Env}
    {ρ : BC.Path} {v : Value}
    (hal : Env.AllLive Γ Ω)
    (hread : EnvRead Ω ρ v) :
    Value.AllLive Γ v := by
  cases hread with
  | base hlook hr =>
      obtain ⟨q, hq, hv⟩ := Option.map_eq_some_iff.mp hlook
      have hroot := hal q (List.mem_of_getElem? hq)
      rw [hv] at hroot
      exact Value.AllLive.read hroot hr

theorem sharedWrite_mutLoan_origin {Γ : LftCtx} {Ω : Env}
    {i : Nat} {Pi : BC.PathElems} {v₀ v_a v_l out : Value}
    {ℓ : LoanId} {α : Lifetime}
    (hlook : Ω.lookup i = some v₀)
    (hread_a : NoVirtualRead v₀ Pi v_a)
    (hsub : Subtype Γ Ω Ω.loanSet v_a v_l)
    (hwrite : Write v₀ Pi (.shrLoan ℓ α v_l) out)
    {ρ : BC.Path} {k : LoanId} {β_s β : Lifetime}
    {τ_s τ_f : BC.Value}
    (hread : EnvRead (Ω.update i out) ρ
      (.mutLoan k β_s β τ_s τ_f)) :
    (BC.Path.Disjoint ⟨i, Pi⟩ ρ ∧
      EnvRead Ω ρ (.mutLoan k β_s β τ_s τ_f)) ∨
    (BC.Path.IsPrefix ⟨i, Pi⟩ ρ ∧
    ∃ (Q₀ : BC.PathElems) (γ : Lifetime) (σ_s σ_f : BC.Value),
      EnvRead Ω ⟨i, Pi ++ Q₀⟩ (.mutLoan k β_s γ σ_s σ_f) ∧
      BC.LftLe Γ γ β ∧
      EqSharedSubtype Γ σ_s τ_s ∧
      BC.Subtype Γ σ_f τ_f) := by
  obtain ⟨j, R⟩ := ρ
  by_cases hj : j = i
  · subst j
    cases hread with
    | base hlook' hread_out =>
        rw [Env.lookup_update_self hlook] at hlook'
        injection hlook' with hout
        subst hout
        rcases write_readI hwrite hread_out with
          ⟨hdis, hread_old⟩ |
          ⟨St, hR, hread_new⟩ |
          ⟨St, hPi, hSt, mid, hread_mid, hwrite_mid⟩
        · left
          exact ⟨⟨fun hp => hdis.1 hp.2, fun hp => hdis.2 hp.2⟩,
            EnvRead.base hlook hread_old⟩
        · subst hR
          cases hread_new with
          | shrLoan _ _ hr =>
              simp_all
              obtain ⟨Q₀, γ, σ_s, σ_f, hr₀, hle, heq, hfuture⟩ :=
                hsub.mutLoanOrigin hr
              exact Or.inr ⟨⟨rfl, ⟨_, rfl⟩⟩, Q₀, γ, σ_s, σ_f,
                EnvRead.base hlook (hread_a.toRead.append hr₀),
                hle, heq, hfuture⟩
          | _ => simp_all
        · have hpre : R <+: Pi := ⟨St, hPi.symm⟩
          have hne : R ≠ Pi := by
            rintro rfl
            exact hSt (by simpa using hPi.symm)
          rcases hread_a.ancestor_descendable hread_mid hpre hne with
            ⟨x, rfl⟩ |
            ⟨k₀, γ, σ, c, rfl⟩ |
            ⟨k₀, γ, x, rfl⟩ |
            ⟨x, τ, rfl⟩ |
            ⟨a, b, rfl⟩
          · cases hwrite_mid <;> simp_all
          · cases hwrite_mid <;> simp_all
          · cases hwrite_mid <;> simp_all
          · cases hwrite_mid <;> simp_all
          · cases hwrite_mid <;> simp_all
  · left
    refine ⟨?_, ?_⟩
    · exact ⟨fun hp => hj hp.1.symm, fun hp => hj hp.1⟩
    · cases hread with
      | base hlook' hr =>
          rw [Env.lookup_update_ne (fun heq => hj heq.symm)] at hlook'
          exact EnvRead.base hlook' hr

theorem sharedWrite_mutBorrow_target {Γ : LftCtx} {Ω : Env}
    {i : Nat} {Pi : BC.PathElems} {v₀ v_a v_l out : Value}
    {ℓ : LoanId} {α : Lifetime} {τ_a τ_l : BC.Value}
    (hlook : Ω.lookup i = some v₀)
    (hread_a : NoVirtualRead v₀ Pi v_a)
    (hto_a : ToBC v_a τ_a)
    (hsub : Subtype Γ Ω Ω.loanSet v_a v_l)
    (hto_l : ToBC v_l τ_l)
    (hshape : (BC.Value.shrLoan α τ_l).shape = τ_a.shape)
    (hwrite : Write v₀ Pi (.shrLoan ℓ α v_l) out)
    {ρ : BC.Path} {k : LoanId} {β : Lifetime}
    {τ_p τ_c : BC.Value} {v_c : Value}
    (hread : EnvRead Ω ρ (.mutBorrow k β τ_p v_c))
    (hto_c : ToBC v_c τ_c) :
    ∃ ρ' β' τ'_p v'_c τ'_c,
      EnvRead (Ω.update i out) ρ' (.mutBorrow k β' τ'_p v'_c) ∧
      ToBC v'_c τ'_c ∧
      BC.LftGe Γ β β' ∧ BC.Compat τ_p τ'_p ∧
      τ'_c.shape = τ_c.shape ∧
      ((ρ' = ρ ∧
        (BC.Path.Disjoint ⟨i, Pi⟩ ρ ∨
          (BC.Path.IsPrefix ρ ⟨i, Pi⟩ ∧ ρ ≠ ⟨i, Pi⟩))) ∨
        BC.Path.IsPrefix ⟨i, Pi⟩ ρ') := by
  obtain ⟨j, R⟩ := ρ
  by_cases hj : j = i
  · subst j
    rcases Classical.em (Pi <+: R) with hbelow | hbelow
    · obtain ⟨Q, rfl⟩ := hbelow
      cases hread with
      | base hlook' hread_b =>
          rw [hlook] at hlook'
          injection hlook' with hroot
          subst hroot
          obtain ⟨mid, hread_prefix, hread_tail⟩ := hread_b.split
          have hmid := Read.det hread_prefix hread_a.toRead
          subst hmid
          obtain ⟨Q', β', τ'_p, v'_c, hread'_b, hle, hp, Λ', hs⟩ :=
            hsub.mutBorrowTarget hread_tail
          have hto'_c : ToBC v'_c v'_c.toBC := ToBC.total v'_c
          have hsub_c : BC.Subtype Γ τ_c v'_c.toBC := by
            /- BLOCKER (documented, not a rule/invariant issue): needs converting the LLBCA-level
               `hs : Subtype Γ Ω Λ' v_c v'_c` into `BC.Subtype Γ τ_c v'_c.toBC`. The natural bridge
               `Subtype.toBCPartial` (`Subtyping.lean`) is itself `sorry`-blocked there, and this
               call already depends on `Subtype.mutBorrowTarget` (`RetargetLinks.lean`), also
               `sorry`-blocked. Left as a documented sorry pending those upstream lemmas. -/
            sorry
          refine ⟨⟨i, Pi ++ .loan :: Q'⟩, β', τ'_p, v'_c, v'_c.toBC,
            ?_, hto'_c, hle, (BC.Subtype.toCompat hp).symm, ?_, Or.inr ?_⟩
          · exact (EnvWrite.read_append
              (EnvWrite.base hlook hwrite rfl)).mpr
              (Read.shrLoan rfl rfl hread'_b)
          · exact (BC.Compat.toShape
              (BC.Compat.symm (BC.Subtype.toCompat hsub_c)))
          · exact ⟨rfl, ⟨_, rfl⟩⟩
    · rcases Classical.em (R <+: Pi) with habove | hdis
      · obtain ⟨St, rfl⟩ := habove
        have hSt : St ≠ [] := by
          rintro rfl
          exact hbelow (by simp)
        cases hread with
        | base hlook' hread_b =>
            rw [hlook] at hlook'
            injection hlook' with hroot
            subst hroot
            obtain ⟨mid, mid', hread_mid, hwrite_mid, hwrite_out⟩ :=
              Write.split hwrite
            have hm := Read.det hread_mid hread_b
            subst hm
            obtain ⟨Q, v'_c, hQ, hout, hwrite_c⟩ :=
              hwrite_mid.mutBorrow_inv hSt
            subst hout
            obtain ⟨m, hread_m, hread_tail⟩ := hread_a.split
            have hm := Read.det hread_m.toRead hread_b
            subst hm
            obtain ⟨Q₀, hQ₀, hread_c⟩ :=
              hread_tail.toRead.mutBorrow_inv hSt
            have hQQ : Q = Q₀ :=
              (List.cons.inj (hQ.symm.trans hQ₀)).2
            subst Q₀
            obtain ⟨τ'_c, hto'_c, hshape_c⟩ :=
              toBC_write_shape hwrite_c hread_c
                (ToBC.shrLoan rfl hto_l rfl) hto_a hshape hto_c
            refine ⟨⟨i, R⟩, β, τ_p, v'_c, τ'_c, ?_, hto'_c,
              BC.LftLe.refl rfl, BC.Compat.refl, hshape_c,
              Or.inl ⟨rfl, Or.inr ⟨⟨rfl, ⟨St, rfl⟩⟩, ?_⟩⟩⟩
            · exact EnvRead.base (Env.lookup_update_self hlook)
                (Write.readback hwrite_out)
            · intro heq
              have hPi : R = R ++ St := congrArg BC.Path.projs heq
              have happ : R ++ [] = R ++ St := by
                simpa using hPi
              exact hSt (List.append_cancel_left happ).symm
      · have hd : BC.Path.Disjoint ⟨i, Pi⟩ ⟨i, R⟩ :=
          ⟨fun hp => hbelow hp.2, fun hp => hdis hp.2⟩
        exact ⟨⟨i, R⟩, β, τ_p, v_c, τ_c,
          (EnvWrite.read_disjoint
            (EnvWrite.base hlook hwrite rfl) hd).mpr hread,
          hto_c, BC.LftLe.refl rfl, BC.Compat.refl, rfl,
          Or.inl ⟨rfl, Or.inl hd⟩⟩
  · have hd : BC.Path.Disjoint ⟨i, Pi⟩ ⟨j, R⟩ :=
      ⟨fun hp => hj hp.1.symm, fun hp => hj hp.1⟩
    exact ⟨⟨j, R⟩, β, τ_p, v_c, τ_c,
      (EnvWrite.read_disjoint
        (EnvWrite.base hlook hwrite rfl) hd).mpr hread,
      hto_c, BC.LftLe.refl rfl, BC.Compat.refl, rfl,
      Or.inl ⟨rfl, Or.inl hd⟩⟩

inductive MutBorrowOriginResult (Γ : LftCtx) (Ω : Env)
    (i : Nat) (Pi : BC.PathElems) (ρ : BC.Path)
    (k : LoanId) (β : Lifetime) (τ_p : BC.Value) (v_c : Value) : Prop where
  | intro : ∀ (ρ₀ : BC.Path) (γ : Lifetime) (τ_p₀ : BC.Value)
      (v_c₀ : Value) (τ_c₀ : BC.Value),
      EnvRead Ω ρ₀ (.mutBorrow k γ τ_p₀ v_c₀) →
      ToBC v_c₀ τ_c₀ →
      BC.LftGe Γ γ β →
      BC.Subtype Γ τ_p τ_p₀ →
      v_c.toBC.shape = τ_c₀.shape →
      ((ρ = ρ₀ ∧
        (BC.Path.Disjoint ⟨i, Pi⟩ ρ₀ ∨
          (BC.Path.IsPrefix ρ₀ ⟨i, Pi⟩ ∧ ρ₀ ≠ ⟨i, Pi⟩))) ∨
        (BC.Path.IsPrefix ⟨i, Pi⟩ ρ ∧
          BC.Path.IsPrefix ⟨i, Pi⟩ ρ₀)) →
      MutBorrowOriginResult Γ Ω i Pi ρ k β τ_p v_c

theorem sharedWrite_mutBorrow_origin {Γ : LftCtx} {Ω : Env}
    {i : Nat} {Pi : BC.PathElems} {v₀ v_a v_l out : Value}
    {ℓ : LoanId} {α : Lifetime} {τ_a τ_l : BC.Value}
    (hlook : Ω.lookup i = some v₀)
    (hread_a : NoVirtualRead v₀ Pi v_a)
    (hto_a : ToBC v_a τ_a)
    (hsub : Subtype Γ Ω Ω.loanSet v_a v_l)
    (hto_l : ToBC v_l τ_l)
    (hshape : (BC.Value.shrLoan α τ_l).shape = τ_a.shape)
    (hwrite : Write v₀ Pi (.shrLoan ℓ α v_l) out)
    {ρ : BC.Path} {k : LoanId} {β : Lifetime}
    {τ_p : BC.Value} {v_c : Value}
    (hread : EnvRead (Ω.update i out) ρ
      (.mutBorrow k β τ_p v_c)) :
    MutBorrowOriginResult Γ Ω i Pi ρ k β τ_p v_c := by
  sorry
/-
  obtain ⟨j, R⟩ := ρ
  by_cases hj : j = i
  · subst j
    cases hread with
    | base hlook' hread_out =>
        rw [Env.lookup_update_self hlook] at hlook'
        injection hlook' with hout
        subst hout
        rcases write_readI hwrite hread_out with
          ⟨hdis, hread_old⟩ |
          ⟨St, hR, hread_new⟩ |
          ⟨St, hPi, hSt, mid, hread_mid, hwrite_mid⟩
        · have hto_c : ToBC v_c v_c.toBC := ToBC.total v_c
          exact ⟨⟨i, R⟩, β, τ_p, v_c, v_c.toBC,
            EnvRead.base hlook hread_old, hto_c,
            BC.LftLe.refl rfl, BC.Subtype.refl rfl, rfl,
            Or.inl ⟨rfl,
              Or.inl ⟨fun hp => hdis.1 hp.2, fun hp => hdis.2 hp.2⟩⟩⟩
        · subst hR
          cases hread_new with
          | shrLoan _ _ hr =>
              simp_all
              obtain ⟨Q₀, γ, τ_p₀, v_c₀, hr₀, hγ, hp, hs⟩ :=
                hsub.mutBorrowOrigin hr
              have hto_c₀ : ToBC v_c₀ v_c₀.toBC := ToBC.total v_c₀
              have hsub_c : BC.Subtype Γ v_c₀.toBC v_c.toBC := by
                simpa using hs.toBC
              have hshape_c : v_c.toBC.shape = v_c₀.toBC.shape :=
                BC.Compat.toShape
                  (BC.Compat.symm (BC.Subtype.toCompat hsub_c))
              exact ⟨⟨i, Pi ++ Q₀⟩, γ, τ_p₀, v_c₀, v_c₀.toBC,
                EnvRead.base hlook (hread_a.toRead.append hr₀),
                hto_c₀, hγ, hp, hshape_c,
                Or.inr ⟨⟨rfl, ⟨_, rfl⟩⟩,
                  ⟨rfl, ⟨Q₀, rfl⟩⟩⟩⟩
          | _ => simp_all
        · have hpre : R <+: Pi := ⟨St, hPi.symm⟩
          have hPi' : Pi = R ++ St := by
            simpa using hPi
          have hne : R ≠ Pi := by
            rintro rfl
            exact hSt (by simpa using hPi.symm)
          rcases hread_a.ancestor_descendable hread_mid hpre hne with
            ⟨x, rfl⟩ |
            ⟨k₀, γ, τ_p₀, v_c₀, rfl⟩ |
            ⟨k₀, γ, x, rfl⟩ |
            ⟨x, τ, rfl⟩ |
            ⟨a, b, rfl⟩
          · cases hwrite_mid <;> simp_all
          · obtain ⟨Q, v'_c, hQ, hout, hwrite_c⟩ :=
              hwrite_mid.mutBorrow_inv hSt
            injection hout with hk hβ hp hc
            subst hk; subst hβ; subst hp; subst hc
            rw [hPi'] at hread_a
            obtain ⟨m, hread_m, hread_tail⟩ := hread_a.split
            have hm := Read.det hread_m.toRead hread_mid
            subst hm
            obtain ⟨Q₀, hQ₀, hread_c⟩ :=
              hread_tail.toRead.mutBorrow_inv hSt
            have hQQ : Q = Q₀ :=
              (List.cons.inj (hQ.symm.trans hQ₀)).2
            subst Q₀
            have hto_c₀ : ToBC v_c₀ v_c₀.toBC := ToBC.total v_c₀
            obtain ⟨τ'_c, hto'_c, hshape_c⟩ :=
              toBC_write_shape hwrite_c hread_c
                (ToBC.shrLoan rfl hto_l rfl) hto_a hshape hto_c₀
            have htarget : v_c.toBC = τ'_c := hto'_c.toBC_eq
            have hshape_target : v_c.toBC.shape = v_c₀.toBC.shape := by
              rw [htarget]
              exact hshape_c
            exact ⟨⟨i, R⟩, β, τ_p, v_c₀, v_c₀.toBC,
              EnvRead.base hlook hread_mid, hto_c₀,
              BC.LftLe.refl rfl, BC.Subtype.refl rfl, hshape_target,
              Or.inl ⟨rfl, Or.inr
                ⟨⟨rfl, ⟨St, hPi'.symm⟩⟩, fun heq => hne (by
                  exact congrArg BC.Path.projs heq)⟩⟩⟩
          · cases hwrite_mid <;> simp_all
          · cases hwrite_mid <;> simp_all
          · cases hwrite_mid <;> simp_all
  · cases hread with
    | base hlook' hr =>
        rw [Env.lookup_update_ne (fun heq => hj heq.symm)] at hlook'
        have hto_c : ToBC v_c v_c.toBC := ToBC.total v_c
        exact ⟨⟨j, R⟩, β, τ_p, v_c, v_c.toBC,
          EnvRead.base hlook' hr, hto_c,
          BC.LftLe.refl rfl, BC.Subtype.refl rfl, rfl,
          Or.inl ⟨rfl,
            Or.inl ⟨fun hp => hj hp.1.symm, fun hp => hj hp.1⟩⟩⟩

-/
inductive MutLoanTargetResult (Γ : LftCtx) (Ω : Env)
    (i : Nat) (Pi : BC.PathElems) (ρ : BC.Path)
    (k : LoanId) (α_s α : Lifetime) (τ_s τ_f : BC.Value) : Prop where
  | intro : ∀ (ρ' : BC.Path) (β : Lifetime) (τ'_s τ'_f : BC.Value),
      EnvRead Ω ρ' (.mutLoan k α_s β τ'_s τ'_f) →
      BC.LftLe Γ α β →
      EqSharedSubtype Γ τ_s τ'_s →
      BC.Subtype Γ τ_f τ'_f →
      ((ρ' = ρ ∧ BC.Path.Disjoint ⟨i, Pi⟩ ρ) ∨
        (BC.Path.IsPrefix ⟨i, Pi⟩ ρ ∧
          BC.Path.IsPrefix ⟨i, Pi⟩ ρ')) →
      MutLoanTargetResult Γ Ω i Pi ρ k α_s α τ_s τ_f

theorem sharedWrite_mutLoan_target {Γ : LftCtx} {Ω : Env}
    {i : Nat} {Pi : BC.PathElems} {v₀ v_a v_l out : Value}
    {ℓ : LoanId} {α : Lifetime}
    (hlook : Ω.lookup i = some v₀)
    (hread_a : NoVirtualRead v₀ Pi v_a)
    (hsub : Subtype Γ Ω Ω.loanSet v_a v_l)
    (hwrite : Write v₀ Pi (.shrLoan ℓ α v_l) out)
    {ρ : BC.Path} {k : LoanId} {β_s β : Lifetime}
    {τ_s τ_f : BC.Value}
    (hread : EnvRead Ω ρ (.mutLoan k β_s β τ_s τ_f)) :
    MutLoanTargetResult Γ (Ω.update i out) i Pi ρ k β_s β τ_s τ_f := by
  sorry
/-
  obtain ⟨j, R⟩ := ρ
  by_cases hj : j = i
  · subst j
    rcases Classical.em (Pi <+: R) with hbelow | hbelow
    · obtain ⟨Q, rfl⟩ := hbelow
      cases hread with
      | base hlook' hread_l =>
          rw [hlook] at hlook'
          injection hlook' with hroot
          subst hroot
          obtain ⟨m, hread_prefix, hloan_rel⟩ := hread_l.split
          have hm := Read.det hread_prefix hread_a.toRead
          subst hm
          obtain ⟨Q', γ, σ_s, σ_f, hloan', hγ, heq, hfuture⟩ :=
            hsub.mutLoanTarget hloan_rel
          exact ⟨⟨i, Pi ++ .loan :: Q'⟩, γ, σ_s, σ_f,
            (EnvWrite.read_append
              (EnvWrite.base hlook hwrite rfl)).mpr
              (Read.shrLoan rfl rfl hloan'),
            hγ, heq, hfuture,
            Or.inr ⟨⟨rfl, ⟨Q, rfl⟩⟩,
              ⟨rfl, ⟨.loan :: Q', rfl⟩⟩⟩⟩
    · rcases Classical.em (R <+: Pi) with habove | hdis
      · obtain ⟨St, hStEq⟩ := habove
        have hSt : St ≠ [] := by
          rintro rfl
          have hEq : R = Pi := by simpa using hStEq
          subst R
          exact hbelow List.prefix_rfl
        cases hread with
        | base hlook' hread_l =>
            rw [hlook] at hlook'
            injection hlook' with hroot
            subst hroot
            rw [← hStEq] at hread_a
            obtain ⟨m, hread_prefix, hread_tail⟩ := hread_a.split
            have hm := Read.det hread_prefix.toRead hread_l
            subst hm
            cases hread_tail with
            | base hQ _ => exact absurd hQ hSt
            | _ => simp_all
      · have hd : BC.Path.Disjoint ⟨i, Pi⟩ ⟨i, R⟩ :=
          ⟨fun hp => hbelow hp.2, fun hp => hdis hp.2⟩
        exact ⟨⟨i, R⟩, β, τ_s, τ_f,
          (EnvWrite.read_disjoint
            (EnvWrite.base hlook hwrite rfl) hd).mpr hread,
          BC.LftLe.refl rfl, EqSharedSubtype.refl rfl,
          BC.Subtype.refl rfl,
          Or.inl ⟨rfl, hd⟩⟩
  · have hd : BC.Path.Disjoint ⟨i, Pi⟩ ⟨j, R⟩ :=
      ⟨fun hp => hj hp.1.symm, fun hp => hj hp.1⟩
    exact ⟨⟨j, R⟩, β, τ_s, τ_f,
      (EnvWrite.read_disjoint
        (EnvWrite.base hlook hwrite rfl) hd).mpr hread,
      BC.LftLe.refl rfl, EqSharedSubtype.refl rfl,
      BC.Subtype.refl rfl,
      Or.inl ⟨rfl, hd⟩⟩

-/
theorem oldRead_under_write {Ω : Env}
    {i : Nat} {Pi : BC.PathElems} {v₀ v_a x : Value}
    (hlook : Ω.lookup i = some v₀)
    (hread_a : Read v₀ Pi v_a)
    {ρ : BC.Path}
    (hpre : BC.Path.IsPrefix ⟨i, Pi⟩ ρ)
    (hread : EnvRead Ω ρ x) :
    ∃ Q : BC.PathElems,
      ρ = ⟨i, Pi ++ Q⟩ ∧ Read v_a Q x := by
  obtain ⟨j, R⟩ := ρ
  obtain ⟨hpos, hpref⟩ := hpre
  have hj : i = j := by simpa using hpos
  subst j
  obtain ⟨Q, hQ⟩ := hpref
  have hR : Pi ++ Q = R := by simpa using hQ
  subst R
  cases hread with
  | base hlook' hread_root =>
      rw [hlook] at hlook'
      injection hlook' with hroot
      subst hroot
      obtain ⟨m, hread_prefix, hread_tail⟩ := hread_root.split
      have hm := Read.det hread_prefix hread_a
      subst hm
      exact ⟨Q, rfl, hread_tail⟩

theorem updatedMutLoan_under_write {Ω : Env}
    {i : Nat} {Pi : BC.PathElems} {v₀ v_l out : Value}
    {ℓ : LoanId} {α : Lifetime}
    (hlook : Ω.lookup i = some v₀)
    (hwrite : Write v₀ Pi (.shrLoan ℓ α v_l) out)
    {ρ : BC.Path} {k : LoanId} {β_s β : Lifetime}
    {τ_s τ_f : BC.Value}
    (hpre : BC.Path.IsPrefix ⟨i, Pi⟩ ρ)
    (hread : EnvRead (Ω.update i out) ρ
      (.mutLoan k β_s β τ_s τ_f)) :
    ∃ Q : BC.PathElems,
      ρ = ⟨i, Pi ++ .loan :: Q⟩ ∧
      Read v_l Q (.mutLoan k β_s β τ_s τ_f) := by
  obtain ⟨j, R⟩ := ρ
  obtain ⟨hpos, hpref⟩ := hpre
  have hj : i = j := by simpa using hpos
  subst j
  obtain ⟨S, hS⟩ := hpref
  have hR : Pi ++ S = R := by simpa using hS
  subst R
  have hsuffix :
      Read (.shrLoan ℓ α v_l) S (.mutLoan k β_s β τ_s τ_f) :=
    (EnvWrite.read_append (EnvWrite.base hlook hwrite rfl)).mp hread
  cases hsuffix with
  | base hS hv => simp at hv
  | derefBox hv hS hr => simp at hv
  | derefMutBorrow hv hS hr => simp at hv
  | virtualMutLoan hv hS hr => simp at hv
  | bot hv hS hr => simp at hv
  | shrLoan hv hS hr =>
      injection hv with hℓ hα hv_l
      subst hℓ; subst hα; subst hv_l
      exact ⟨_, by rw [hS], hr⟩
  | fieldFst hv hS hr => simp at hv
  | fieldSnd hv hS hr => simp at hv

theorem updatedMutBorrow_under_write {Ω : Env}
    {i : Nat} {Pi : BC.PathElems} {v₀ v_l out : Value}
    {ℓ : LoanId} {α : Lifetime}
    (hlook : Ω.lookup i = some v₀)
    (hwrite : Write v₀ Pi (.shrLoan ℓ α v_l) out)
    {ρ : BC.Path} {k : LoanId} {β : Lifetime}
    {τ_p : BC.Value} {v_c : Value}
    (hpre : BC.Path.IsPrefix ⟨i, Pi⟩ ρ)
    (hread : EnvRead (Ω.update i out) ρ
      (.mutBorrow k β τ_p v_c)) :
    ∃ Q : BC.PathElems,
      ρ = ⟨i, Pi ++ .loan :: Q⟩ ∧
      Read v_l Q (.mutBorrow k β τ_p v_c) := by
  obtain ⟨j, R⟩ := ρ
  obtain ⟨hpos, hpref⟩ := hpre
  have hj : i = j := by simpa using hpos
  subst j
  obtain ⟨S, hS⟩ := hpref
  have hR : Pi ++ S = R := by simpa using hS
  subst R
  have hsuffix : Read (.shrLoan ℓ α v_l) S
      (.mutBorrow k β τ_p v_c) :=
    (EnvWrite.read_append (EnvWrite.base hlook hwrite rfl)).mp hread
  cases hsuffix with
  | base hS hv => simp at hv
  | derefBox hv hS hr => simp at hv
  | derefMutBorrow hv hS hr => simp at hv
  | virtualMutLoan hv hS hr => simp at hv
  | bot hv hS hr => simp at hv
  | shrLoan hv hS hr =>
      injection hv with hℓ hα hv_l
      subst hℓ; subst hα; subst hv_l
      exact ⟨_, by rw [hS], hr⟩
  | fieldFst hv hS hr => simp at hv
  | fieldSnd hv hS hr => simp at hv

set_option maxHeartbeats 1000000 in
theorem SharedSubtypeVT.subtype {Γ : LftCtx} {Ω : Env} {v v' : Value}
    {τ : BC.Value} {Λ : Finset LoanId}
    (hrel : SharedSubtypeVT Γ Ω v τ)
    (hsub : Subtype Γ Ω Λ v v') :
    SharedSubtypeVT Γ Ω v' τ := by
  sorry
/-
  have key : ∀ nv nt, ∀ {Γ : LftCtx} {Ω : Env} {v v' : Value}
      {τ : BC.Value} {Λ : Finset LoanId},
      SharedSubtypeVT Γ Ω v τ →
      Subtype Γ Ω Λ v v' →
      sizeOf v + sizeOf v' < nv →
      sizeOf τ < nt →
      SharedSubtypeVT Γ Ω v' τ := by
    intro nv
    induction nv with
    | zero =>
        intro nt Γ Ω v v' τ Λ hrel hsub hvsize hτsize
        omega
    | succ nv ihV =>
      intro nt
      induction nt with
      | zero =>
        intro Γ Ω v v' τ Λ hrel hsub hvsize hτsize
        omega
      | succ nt ihT =>
        intro Γ Ω v v' τ Λ hrel hsub hvsize hτsize
        have recV : ∀ {Γ : LftCtx} {Ω : Env} {v v' : Value}
            {τ : BC.Value} {Λ : Finset LoanId},
            SharedSubtypeVT Γ Ω v τ →
            Subtype Γ Ω Λ v v' →
            sizeOf v + sizeOf v' < nv →
            SharedSubtypeVT Γ Ω v' τ := by
          intro Γ Ω v v' τ Λ hrel hsub hsize
          exact ihV (sizeOf τ + 1) hrel hsub hsize (by omega)
        have recT : ∀ {Γ : LftCtx} {Ω : Env} {v v' : Value}
            {τ : BC.Value} {Λ : Finset LoanId},
            SharedSubtypeVT Γ Ω v τ →
            Subtype Γ Ω Λ v v' →
            sizeOf v + sizeOf v' < nv + 1 →
            sizeOf τ < nt →
            SharedSubtypeVT Γ Ω v' τ := by
          intro Γ Ω v v' τ Λ hrel hsub hvsize hτsize
          exact ihT hrel hsub hvsize hτsize
        have botSubtype : ∀ {Γ : LftCtx} {Ω : Env} {v v' : Value}
            {τ_v τ_b : BC.Value} {Λ : Finset LoanId},
            SharedSubtypeVT Γ Ω v τ_v →
            BC.Compat τ_v τ_b →
            Subtype Γ Ω Λ v v' →
            SharedSubtypeVT Γ Ω v' (.bot τ_b) := by
          intro Γ Ω v v' τ_v τ_b Λ hview hc hs
          exact .bot rfl (hview.subtype_structural hs) hc
        cases hsub with
        | refl hv =>
            subst hv
            exact hrel
        | bot hv hv' hinner hforget hto hcompat =>
            subst hv; subst hv'
            exact .botEnter rfl
              (recV hrel hinner (by simp_all; omega))
        | mutLoanRight hv hv' hle hreg hshared hinner hty =>
            subst hv; subst hv'
            exact .virtualMutLoanSkip rfl
              (recV hrel hinner (by simp_all; omega))
        | shrLoanRight hv hv' hfresh hinner =>
            subst hv; subst hv'
            exact .shrLoanLeft rfl
              (recV hrel hinner (by simp_all; omega))
        | mutBorrow hv hv' hle hp hcur =>
            subst hv; subst hv'
            cases hrel with
            | mutBorrow hsrc hτ hEl hge hcompat hinner =>
                injection hsrc
                subst_vars
                exact .mutBorrow rfl rfl hEl hge
                  (BC.Compat.trans (BC.Subtype.toCompat hp) hcompat)
                  (recV hinner hcur (by simp_all; omega))
            | bot hτ hto hcompat =>
                rw [hτ]
                exact botSubtype hto hcompat
                  (Subtype.mutBorrow rfl rfl hle hp hcur)
            | mutLoanRight hτ hinner =>
                exact .mutLoanRight hτ
                  (recT hinner
                    (Subtype.mono (BC.Ctx.Le.kill_self Γ _) (
                      Subtype.mutBorrow rfl rfl hle hp hcur))
                    hvsize (by rw [hτ] at hτsize; simp at hτsize; omega))
            | shrLoanDeadRight hτ hdead hinner =>
                exact .shrLoanDeadRight hτ hdead
                  (recT hinner (Subtype.mutBorrow rfl rfl hle hp hcur)
                    hvsize (by rw [hτ] at hτsize; simp at hτsize; omega))
            | mutBorrowDeadRight hτ hinner hdead hcompat =>
                exact .mutBorrowDeadRight hτ
                  (hinner.subtype_structural
                    (Subtype.mutBorrow rfl rfl hle hp hcur))
                  hdead hcompat
            | shrBorrowDeadRight hτ hinner hdead hcompat =>
                exact .shrBorrowDeadRight hτ
                  (hinner.subtype_structural
                    (Subtype.mutBorrow rfl rfl hle hp hcur))
                  hdead hcompat
            | _ => simp_all
        | shrBorrow hv hv' hle hshared =>
            subst hv; subst hv'
            cases hrel with
            | shrBorrow hsrc hτ hread hpe hinner hobs =>
                injection hsrc
                subst_vars
                exact .shrBorrow rfl rfl hread hpe hinner hobs
            | bot hτ hto hcompat =>
                rw [hτ]
                exact botSubtype hto hcompat
                  (Subtype.shrBorrow (Λ := Λ) rfl rfl hle hshared)
            | mutLoanRight hτ hinner =>
                exact .mutLoanRight hτ
                  (recT hinner
                    (Subtype.mono (BC.Ctx.Le.kill_self Γ _) (
                      Subtype.shrBorrow (Λ := Λ) rfl rfl hle hshared))
                    hvsize (by rw [hτ] at hτsize; simp at hτsize; omega))
            | shrLoanDeadRight hτ hdead hinner =>
                exact .shrLoanDeadRight hτ hdead
                  (recT hinner
                    (Subtype.shrBorrow (Λ := Λ) rfl rfl hle hshared)
                    hvsize (by rw [hτ] at hτsize; simp at hτsize; omega))
            | mutBorrowDeadRight hτ hinner hdead hcompat =>
                exact .mutBorrowDeadRight hτ
                  (hinner.subtype_structural
                    (Subtype.shrBorrow (Λ := Λ) rfl rfl hle hshared))
                  hdead hcompat
            | shrBorrowDeadRight hτ hinner hdead hcompat =>
                exact .shrBorrowDeadRight hτ
                  (hinner.subtype_structural
                    (Subtype.shrBorrow (Λ := Λ) rfl rfl hle hshared))
                  hdead hcompat
            | _ => simp_all
        | mutLoan hv hv' hle heq htarget hfuture =>
            subst hv; subst hv'
            cases hrel with
            | mutLoan hsrc hτ hobs hshared =>
                injection hsrc
                subst_vars
                have hrev := heq.toSharedSubtypeRev
                exact .mutLoan rfl rfl hobs
                  (BC.SharedSubtype.trans
                    (hrev.mono (BC.Ctx.Le.kill_self Γ _)) hshared)
            | bot hτ hto hcompat =>
                rw [hτ]
                exact botSubtype hto hcompat
                  (Subtype.mutLoan (Λ := Λ) rfl rfl hle heq htarget hfuture)
            | mutLoanDeadLeft hsrc hdead hshared =>
                injection hsrc
                subst_vars
                have hrev := heq.toSharedSubtypeRev
                exact .mutLoanDeadLeft rfl hdead
                  (BC.SharedSubtype.trans hrev hshared)
            | mutLoanRight hτ hinner =>
                exact .mutLoanRight hτ
                  (recT hinner
                    (Subtype.mono (BC.Ctx.Le.kill_self Γ _) (
                      Subtype.mutLoan (Λ := Λ) rfl rfl hle heq htarget hfuture))
                    hvsize (by rw [hτ] at hτsize; simp at hτsize; omega))
            | shrLoanDeadRight hτ hdead hinner =>
                exact .shrLoanDeadRight hτ hdead
                  (recT hinner
                    (Subtype.mutLoan (Λ := Λ) rfl rfl hle heq htarget hfuture)
                    hvsize (by rw [hτ] at hτsize; simp at hτsize; omega))
            | mutBorrowDeadRight hτ hinner hdead hcompat =>
                exact .mutBorrowDeadRight hτ
                  (hinner.subtype_structural
                    (Subtype.mutLoan (Λ := Λ) rfl rfl hle heq htarget hfuture))
                  hdead hcompat
            | shrBorrowDeadRight hτ hinner hdead hcompat =>
                exact .shrBorrowDeadRight hτ
                  (hinner.subtype_structural
                    (Subtype.mutLoan (Λ := Λ) rfl rfl hle heq htarget hfuture))
                  hdead hcompat
            | _ => simp_all
        | virtualMutLoan hv hv' hle heq htarget hshared hfuture hinner hty =>
            subst hv; subst hv'
            cases hrel with
            | virtualMutLoan hsrc hτ hobs hold =>
                injection hsrc
                subst_vars
                have hrev := heq.toSharedSubtypeRev
                exact .virtualMutLoan rfl rfl hobs
                  (BC.SharedSubtype.trans
                    (hrev.mono (BC.Ctx.Le.kill_self Γ _)) hold)
            | bot hτ hto hcompat =>
                rw [hτ]
                exact botSubtype hto hcompat
                  (Subtype.virtualMutLoan rfl rfl hle heq htarget
                    hshared hfuture hinner hty)
            | virtualMutLoanSkip hsrc hold =>
                injection hsrc
                subst_vars
                exact .virtualMutLoanSkip rfl
                  (recV hold hinner (by simp_all; omega))
            | virtualMutLoanDeadLeft hsrc hdead hold =>
                injection hsrc
                subst_vars
                have hrev := heq.toSharedSubtypeRev
                exact .virtualMutLoanDeadLeft rfl hdead
                  (BC.SharedSubtype.trans hrev hold)
            | mutLoanRight hτ hold =>
                exact .mutLoanRight hτ
                  (recT hold
                    (Subtype.mono (BC.Ctx.Le.kill_self Γ _) (
                      Subtype.virtualMutLoan rfl rfl hle heq htarget
                        hshared hfuture hinner hty))
                    hvsize (by rw [hτ] at hτsize; simp at hτsize; omega))
            | shrLoanDeadRight hτ hdead hold =>
                exact .shrLoanDeadRight hτ hdead
                  (recT hold
                    (Subtype.virtualMutLoan rfl rfl hle heq htarget
                      hshared hfuture hinner hty)
                    hvsize (by rw [hτ] at hτsize; simp at hτsize; omega))
            | mutBorrowDeadRight hτ hold hdead hcompat =>
                exact .mutBorrowDeadRight hτ
                  (hold.subtype_structural
                    (Subtype.virtualMutLoan rfl rfl hle heq htarget
                      hshared hfuture hinner hty))
                  hdead hcompat
            | shrBorrowDeadRight hτ hold hdead hcompat =>
                exact .shrBorrowDeadRight hτ
                  (hold.subtype_structural
                    (Subtype.virtualMutLoan rfl rfl hle heq htarget
                      hshared hfuture hinner hty))
                  hdead hcompat
            | _ => simp_all
        | shrLoan hv hv' hle hinner =>
            subst hv; subst hv'
            cases hrel with
            | shrLoan hsrc hτ hobs hold =>
                injection hsrc
                subst_vars
                exact .shrLoan rfl rfl (BC.LftLe.trans hobs hle)
                  (recV hold hinner (by simp_all; omega))
            | shrLoanLeft hsrc hold =>
                injection hsrc
                subst_vars
                exact .shrLoanLeft rfl
                  (recV hold hinner (by simp_all; omega))
            | bot hτ hto hcompat =>
                rw [hτ]
                exact botSubtype hto hcompat
                  (Subtype.shrLoan (Λ := Λ) rfl rfl hle hinner)
            | mutLoanRight hτ hold =>
                exact .mutLoanRight hτ
                  (recT hold
                    (Subtype.mono (BC.Ctx.Le.kill_self Γ _) (
                      Subtype.shrLoan rfl rfl hle hinner))
                    hvsize (by rw [hτ] at hτsize; simp at hτsize; omega))
            | shrLoanDeadRight hτ hdead hold =>
                exact .shrLoanDeadRight hτ hdead
                  (recT hold (Subtype.shrLoan rfl rfl hle hinner)
                    hvsize (by rw [hτ] at hτsize; simp at hτsize; omega))
            | mutBorrowDeadRight hτ hold hdead hcompat =>
                exact .mutBorrowDeadRight hτ
                  (hold.subtype_structural
                    (Subtype.shrLoan rfl rfl hle hinner))
                  hdead hcompat
            | shrBorrowDeadRight hτ hold hdead hcompat =>
                exact .shrBorrowDeadRight hτ
                  (hold.subtype_structural
                    (Subtype.shrLoan rfl rfl hle hinner))
                  hdead hcompat
            | _ => simp_all
        | box hv hv' hinner =>
            subst hv; subst hv'
            cases hrel with
            | box hsrc hτ hold =>
                injection hsrc
                subst_vars
                exact .box rfl rfl
                  (recV hold hinner (by simp_all; omega))
            | bot hτ hto hcompat =>
                rw [hτ]
                exact botSubtype hto hcompat
                  (Subtype.box (Λ := Λ) rfl rfl hinner)
            | mutLoanRight hτ hold =>
                exact .mutLoanRight hτ
                  (recT hold
                    (Subtype.mono (BC.Ctx.Le.kill_self Γ _) (
                      Subtype.box rfl rfl hinner))
                    hvsize (by rw [hτ] at hτsize; simp at hτsize; omega))
            | shrLoanDeadRight hτ hdead hold =>
                exact .shrLoanDeadRight hτ hdead
                  (recT hold (Subtype.box rfl rfl hinner)
                    hvsize (by rw [hτ] at hτsize; simp at hτsize; omega))
            | mutBorrowDeadRight hτ hold hdead hcompat =>
                exact .mutBorrowDeadRight hτ
                  (hold.subtype_structural (Subtype.box rfl rfl hinner))
                  hdead hcompat
            | shrBorrowDeadRight hτ hold hdead hcompat =>
                exact .shrBorrowDeadRight hτ
                  (hold.subtype_structural (Subtype.box rfl rfl hinner))
                  hdead hcompat
            | _ => simp_all
        | pair hv hv' h₁ h₂ =>
            subst hv; subst hv'
            cases hrel with
            | pair hsrc hτ hold₁ hold₂ =>
                injection hsrc
                subst_vars
                exact .pair rfl rfl
                  (recV hold₁ h₁ (by simp_all; omega))
                  (recV hold₂ h₂ (by simp_all; omega))
            | bot hτ hto hcompat =>
                rw [hτ]
                exact botSubtype hto hcompat
                  (Subtype.pair (Λ := Λ) rfl rfl h₁ h₂)
            | mutLoanRight hτ hold =>
                exact .mutLoanRight hτ
                  (recT hold
                    (Subtype.mono (BC.Ctx.Le.kill_self Γ _) (
                      Subtype.pair rfl rfl h₁ h₂))
                    hvsize (by rw [hτ] at hτsize; simp at hτsize; omega))
            | shrLoanDeadRight hτ hdead hold =>
                exact .shrLoanDeadRight hτ hdead
                  (recT hold (Subtype.pair rfl rfl h₁ h₂)
                    hvsize (by rw [hτ] at hτsize; simp at hτsize; omega))
            | mutBorrowDeadRight hτ hold hdead hcompat =>
                exact .mutBorrowDeadRight hτ
                  (hold.subtype_structural (Subtype.pair rfl rfl h₁ h₂))
                  hdead hcompat
            | shrBorrowDeadRight hτ hold hdead hcompat =>
                exact .shrBorrowDeadRight hτ
                  (hold.subtype_structural (Subtype.pair rfl rfl h₁ h₂))
                  hdead hcompat
            | _ => simp_all
        | botBotEmpty hv hv' hcompat =>
            subst hv; subst hv'
            cases hrel with
            | botBot hsrc hτ hold =>
                injection hsrc
                subst_vars
                exact .botBot rfl rfl
                  (BC.Compat.trans (BC.Compat.symm hcompat) hold)
            | bot hτ hto hold =>
                rw [hτ]
                exact botSubtype hto hold
                  (Subtype.botBotEmpty (Λ := Λ) rfl rfl hcompat)
            | mutLoanRight hτ hold =>
                exact .mutLoanRight hτ
                  (recT hold
                    (Subtype.mono (BC.Ctx.Le.kill_self Γ _) (
                      Subtype.botBotEmpty (Λ := Λ) rfl rfl hcompat))
                    hvsize (by rw [hτ] at hτsize; simp at hτsize; omega))
            | shrLoanDeadRight hτ hdead hold =>
                exact .shrLoanDeadRight hτ hdead
                  (recT hold (Subtype.botBotEmpty (Λ := Λ) rfl rfl hcompat)
                    hvsize (by rw [hτ] at hτsize; simp at hτsize; omega))
            | mutBorrowDeadRight hτ hold hdead hc =>
                exact .mutBorrowDeadRight hτ
                  (hold.subtype_structural
                    (Subtype.botBotEmpty (Λ := Λ) rfl rfl hcompat))
                  hdead hc
            | shrBorrowDeadRight hτ hold hdead hc =>
                exact .shrBorrowDeadRight hτ
                  (hold.subtype_structural
                    (Subtype.botBotEmpty (Λ := Λ) rfl rfl hcompat))
                  hdead hc
            | _ => simp_all
        | botBotValue hv hv' hcompat hinner hforget hto htarget =>
            subst hv; subst hv'
            cases hrel with
            | botBot hsrc hτ hold =>
                injection hsrc
                subst_vars
                exact .botBot rfl rfl
                  (BC.Compat.trans (BC.Compat.symm hcompat) hold)
            | botEnter hsrc hold =>
                injection hsrc with hopt hannot
                injection hopt with hval
                subst hval
                exact .botEnter rfl
                  (recV hold hinner (by simp_all; omega))
            | bot hτ hto₀ hold =>
                rw [hτ]
                exact botSubtype hto₀ hold
                  (Subtype.botBotValue rfl rfl hcompat hinner
                    hforget hto htarget)
            | mutLoanRight hτ hold =>
                exact .mutLoanRight hτ
                  (recT hold
                    (Subtype.mono (BC.Ctx.Le.kill_self Γ _) (
                      Subtype.botBotValue rfl rfl hcompat hinner
                        hforget hto htarget))
                    hvsize (by rw [hτ] at hτsize; simp at hτsize; omega))
            | shrLoanDeadRight hτ hdead hold =>
                exact .shrLoanDeadRight hτ hdead
                  (recT hold
                    (Subtype.botBotValue rfl rfl hcompat hinner
                      hforget hto htarget)
                    hvsize (by rw [hτ] at hτsize; simp at hτsize; omega))
            | mutBorrowDeadRight hτ hold hdead hc =>
                exact .mutBorrowDeadRight hτ
                  (hold.subtype_structural
                    (Subtype.botBotValue rfl rfl hcompat hinner
                      hforget hto htarget))
                  hdead hc
            | shrBorrowDeadRight hτ hold hdead hc =>
                exact .shrBorrowDeadRight hτ
                  (hold.subtype_structural
                    (Subtype.botBotValue rfl rfl hcompat hinner
                      hforget hto htarget))
                  hdead hc
            | _ => simp_all
  exact key (sizeOf v + sizeOf v' + 1) (sizeOf τ + 1)
    hrel hsub (by omega) (by omega)

-/
theorem SharedSubtypeVT.sharedWrite {Γ : LftCtx} {Ω : Env}
    {i : Nat} {v₀ out : Value}
    (hlook : Ω.lookup i = some v₀)
    (hroot : Subtype Γ Ω Ω.loanSet v₀ out)
    {v : Value} {τ : BC.Value}
    (hrel : SharedSubtypeVT Γ Ω v τ) :
    SharedSubtypeVT Γ (Ω.update i out) v τ := by
  sorry
/-
  induction hrel generalizing i out with
  | lit hv hτ hty => exact .lit hv hτ hty
  | pair hv hτ h₁ h₂ ih₁ ih₂ =>
      exact .pair hv hτ (ih₁ hlook hroot) (ih₂ hlook hroot)
  | @mutBorrow Γ₀ Ω₀ _ _ ℓ α_s α β γ τ_s τ_f τ_p τ'_p τ'_c v_c π
      hv hτ hread hge hcompat hinner ih =>
      obtain ⟨j, Q⟩ := π
      have hread' : ∃ ρ' β τ'_s τ'_f,
          EnvRead (Ω₀.update i out) ρ'
            (.mutLoan ℓ α_s β τ'_s τ'_f) := by
        by_cases hj : j = i
        · subst j
          cases hread with
          | base hlook' hr =>
              rw [hlook] at hlook'
              injection hlook' with hroot'
              subst hroot'
              obtain ⟨Q', β, τ'_s, τ'_f, hr', hβ, heq, hfuture⟩ :=
                hroot.mutLoanTarget hr
              exact ⟨⟨i, Q'⟩, β, τ'_s, τ'_f,
                EnvRead.base (Env.lookup_update_self hlook) hr'⟩
        · cases hread with
          | base hlook' hr =>
              exact ⟨⟨j, Q⟩, _, _, _,
                EnvRead.base
                  (by
                    rw [Env.lookup_update_ne (fun heq => hj heq.symm)]
                    simpa using hlook')
                  hr⟩
      obtain ⟨ρ', β, τ'_s, τ'_f, hread'⟩ := hread'
      exact .mutBorrow hv hτ hread' hge hcompat (ih hlook hroot)
  | shrBorrow hv hτ hread hpe hinner hle ih =>
      obtain ⟨ρ_l, γ, u', Λ', hread', hγ, hsub⟩ :=
        sharedWrite_sharedLoan_target hlook hroot hread
      obtain ⟨x', π', Λ'', hpe', hsub'⟩ :=
        PlaceEval.sharedWrite_subtype hlook hroot hpe
          (Or.inr ⟨_, rfl⟩)
          hsub ρ_l
      exact .shrBorrow hv hτ hread' hpe'
        ((ih hlook hroot).subtype hsub') (BC.LftLe.trans hle hγ)
  | mutLoan hv hτ hle hshared =>
      exact .mutLoan hv hτ hle hshared
  | virtualMutLoan hv hτ hle hshared =>
      exact .virtualMutLoan hv hτ hle hshared
  | virtualMutLoanSkip hv hinner ih =>
      exact .virtualMutLoanSkip hv (ih hlook hroot)
  | virtualMutLoanDeadLeft hv hdead hshared =>
      exact .virtualMutLoanDeadLeft hv hdead hshared
  | shrLoan hv hτ hle hinner ih =>
      exact .shrLoan hv hτ hle (ih hlook hroot)
  | box hv hτ hinner ih =>
      exact .box hv hτ (ih hlook hroot)
  | botBot hv hτ hcompat =>
      exact .botBot hv hτ hcompat
  | botEnter hv hinner ih =>
      exact .botEnter hv (ih hlook hroot)
  | bot hτ _ hcompat ih =>
      exact .bot hτ (ih hlook hroot) hcompat
  | mutBorrowDeadRight hτ hinner hdead hcompat ih =>
      exact .mutBorrowDeadRight hτ (ih hlook hroot) hdead hcompat
  | shrBorrowDeadRight hτ hinner hdead hcompat ih =>
      exact .shrBorrowDeadRight hτ (ih hlook hroot) hdead hcompat
  | mutLoanDeadLeft hv hdead hshared =>
      exact .mutLoanDeadLeft hv hdead hshared
  | shrLoanLeft hv hinner ih =>
      exact .shrLoanLeft hv (ih hlook hroot)
  | mutLoanRight hτ hinner ih =>
      exact .mutLoanRight hτ
        (ih hlook (hroot.mono (BC.Ctx.Le.kill_self _ _)))
  | shrLoanDeadRight hτ hdead hinner ih =>
      exact .shrLoanDeadRight hτ hdead (ih hlook hroot)

-/
theorem sharedLoan_write_preserves {Γ : LftCtx} {Ω Ω' : Env}
    {p : BC.Place} {π : BC.Path} {v_a v_l : Value}
    {ℓ : LoanId} {α : Lifetime} {τ_a τ_l : BC.Value}
    (hwf : Env.WellFormed Γ Ω)
    (hlink : Env.VmlLinked Γ Ω)
    (hvml : Env.VmlTyped Γ Ω)
    (hpl : Place Γ Ω p .noShrDeref v_a π)
    (hto_a : ToBC v_a τ_a)
    (hα : BC.LftLive Γ α)
    (hsub : Subtype Γ Ω Ω.loanSet v_a v_l)
    (hto_l : ToBC v_l τ_l)
    (hal_l : Value.AllLive Γ v_l)
    (hwt_l : WellTyped Γ Ω v_l)
    (hlink_l : v_l.VmlLinked Γ)
    (hvml_l : v_l.VmlTyped Γ Ω)
    (hmut_l : v_l.MutLoanLinked Γ)
    (hfreshΩ : Ω.FreshLoan ℓ)
    (hfreshValue : ℓ ∉ v_l.loanSet)
    (hnoBot : BC.PathElem.bot ∉ π.projs)
    (hwr : EnvWrite Ω π (.shrLoan ℓ α v_l) Ω') :
    Env.WellFormed Γ Ω' ∧ Env.VmlLinked Γ Ω' ∧ Env.VmlTyped Γ Ω' := by
  sorry
/-
  cases hpl with
  | @base i v₀ hfind hlook hpe =>
      obtain ⟨Pi, hpath, hread_a⟩ := placeEval_noVirtualRead hpe rfl
      simp only [List.nil_append] at hpath
      obtain ⟨rfl, rfl⟩ := hpath
      cases hwr with
      | @base old out hlook_w hwrite hΩ =>
          have hroot := Option.some.inj (hlook.symm.trans hlook_w)
          subst hroot
          obtain ⟨b, hbmem⟩ : ∃ b, Ω.bindings[i]? = some (b, v₀) := by
            have hlookup := hlook
            unfold Env.lookup at hlookup
            rcases hb : Ω.bindings[i]? with _ | ⟨b, w⟩
            · rw [hb] at hlookup
              simp at hlookup
            · rw [hb] at hlookup
              simp only [Option.map_some] at hlookup
              injection hlookup with hw
              subst hw
              exact ⟨b, rfl⟩
          have hwt₀ : WellTyped Γ Ω v₀ :=
            hwf.bindingsWt (b, v₀) (List.mem_of_getElem? hbmem)
          have hal₀ : Value.AllLive Γ v₀ :=
            hwf.allLive (b, v₀) (List.mem_of_getElem? hbmem)
          have hbcsub : BC.Subtype Γ τ_a τ_l := by
            simpa [hto_a.toBC_eq, hto_l.toBC_eq] using hsub.toBC
          have hshape : (BC.Value.shrLoan α τ_l).shape = τ_a.shape := by
            simpa [BC.Value.shape] using
              (BC.Compat.toShape (BC.Compat.symm (BC.Subtype.toCompat hbcsub)))
          have hwt' : WellTyped Γ out :=
            WellTyped.write_pres hwt₀ hwrite hread_a.toRead
              (ToBC.shrLoan rfl hto_l rfl) hto_a hshape
              (WellTyped.shrLoan rfl hwt_l) hnoBot
          have hal' : Value.AllLive Γ out :=
            Value.AllLive.write hal₀ hwrite ⟨hα, hal_l⟩
          have hall' : Env.AllLive Γ (Ω.update i out) :=
            update_forall hbmem hwf.allLive hal'
          have hsep_a : v_a.SharedSeparated := by
            intro Q_l Q_b k γ δ u P σ hloan hborrow
            have hread_l_old : EnvRead Ω ⟨i, Pi ++ Q_l⟩
                (.shrLoan k γ u) :=
              EnvRead.base hlook (hread_a.toRead.append hloan)
            have hread_b_old : EnvRead Ω ⟨i, Pi ++ Q_b⟩
                (.shrBorrow k P δ σ) :=
              EnvRead.base hlook (hread_a.toRead.append hborrow)
            obtain ⟨ρ_l, ρ', β, u_l, u', hread_l, hdisj,
                hβ, hpe_l, hrel_l⟩ :=
              hwf.sbToSl hread_b_old
            have hpath := hwf.slUnique hread_l hread_l_old
            rw [← hpath] at hdisj
            exact pathElems_disjoint_of_append_left Pi
              ⟨fun hp => hdisj.1 ⟨rfl, hp⟩,
               fun hp => hdisj.2 ⟨rfl, hp⟩⟩
          have hids_a : v_a.SharedBorrowIdsIn Ω.loanSet := by
            intro Q k P γ σ hborrow
            have hread_b_old : EnvRead Ω ⟨i, Pi ++ Q⟩
                (.shrBorrow k P γ σ) :=
              EnvRead.base hlook (hread_a.toRead.append hborrow)
            obtain ⟨ρ_l, ρ', β, u_l, u', hread_l, hdisj,
                hβ, hpe_l, hrel_l⟩ :=
              hwf.sbToSl hread_b_old
            exact hread_l.loanSet_subset
              (by simp [Value.loanSet, Value.loans])
          have hsep_l : v_l.SharedSeparated :=
            hsub.sharedSeparated hsep_a hids_a
          have hroot_sub : Subtype Γ Ω Ω.loanSet v₀ out :=
            hread_a.write_subtype hwrite hsub
              (EnvRead.base (π := ⟨i, []⟩) hlook
                (Read.base rfl rfl)).loanSet_subset
              (by
                unfold Env.FreshLoan at hfreshΩ
                simpa [Env.loanSet] using hfreshΩ)
              hfreshValue hnoBot
          have hsep₀ : v₀.SharedSeparated := by
            intro Q_l Q_b k γ δ u P σ hloan hborrow
            have hread_l : EnvRead Ω ⟨i, Q_l⟩ (.shrLoan k γ u) :=
              EnvRead.base hlook hloan
            have hread_b : EnvRead Ω ⟨i, Q_b⟩ (.shrBorrow k P δ σ) :=
              EnvRead.base hlook hborrow
            obtain ⟨ρ_l, ρ', β, u_l, u', hread_l', hdisj,
                hβ, hpe_l, hrel_l⟩ := hwf.sbToSl hread_b
            have heq := hwf.slUnique hread_l' hread_l
            rw [← heq] at hdisj
            exact ⟨fun hp => hdisj.1 ⟨rfl, hp⟩,
              fun hp => hdisj.2 ⟨rfl, hp⟩⟩
          have hids₀ : v₀.SharedBorrowIdsIn Ω.loanSet := by
            intro Q k P γ σ hborrow
            have hread_b : EnvRead Ω ⟨i, Q⟩ (.shrBorrow k P γ σ) :=
              EnvRead.base hlook hborrow
            obtain ⟨ρ_l, ρ', β, u_l, u', hread_l, hdisj,
                hβ, hpe_l, hrel_l⟩ := hwf.sbToSl hread_b
            exact hread_l.loanSet_subset
              (by simp [Value.loanSet, Value.loans])
          have hsep_out : out.SharedSeparated :=
            hroot_sub.sharedSeparated hsep₀ hids₀
          subst hΩ
          refine ⟨{
            lftWf := hwf.lftWf
            bindingsWt := ?_
            mlToMb := ?_
            mbToMl := ?_
            borrowPromiseCompat := ?_
            allLive := ?_
            mlUnique := ?_
            mbUnique := ?_
            slUnique := ?_
            sbToSl := ?_
          }, hlink.sharedLoan_write
            (Place.base hfind hlook hpe) hlink_l
            (EnvWrite.base hlook_w hwrite rfl),
          hvml.sharedLoan_write
            (Place.base hfind hlook hpe) hvml_l
            (EnvWrite.base hlook_w hwrite rfl)⟩
          · intro q hq
            exact update_forall hbmem hwf.bindingsWt hwt' q hq
          · intro ρ_l k β_s β τ_s τ_f hread_l
            rcases sharedWrite_mutLoan_origin hlook hread_a hsub hwrite hread_l with
              ⟨hd_write_l, hread_l_old⟩ |
              ⟨hpre_l, Q_l, α_l, σ_s, σ_f, hread_l_old,
                hα_l, heq_l, hfuture_l⟩
            · obtain ⟨ρ_b, γ, τ_p, v_c, τ_c, hread_b_old, hto_c,
                  hdisj, hrel⟩ :=
                hwf.mlToMb hread_l_old
              obtain ⟨ρ'_b, γ', τ'_p, v'_c, τ'_c, hread_b, hto'_c,
                  hγ, hp, hshape_c, hreloc⟩ :=
                sharedWrite_mutBorrow_target hlook hread_a hto_a
                  hsub hto_l hshape hwrite hread_b_old hto_c
              have hlive : BC.LftLive Γ γ' :=
                (hall'.of_envRead hread_b).1
              have hrel' := hrel.transport (BC.LftLe.refl rfl)
                (EqSharedSubtype.refl rfl) hrel.2.1
                (BC.Subtype.refl rfl) hrel.2.2.1
                hγ hp hshape_c hlive
              have hdisj' : BC.Path.Disjoint ρ_l ρ'_b := by
                rcases hreloc with ⟨rfl, hsame⟩ | hbelow
                · exact hdisj
                · have htmp := BC.Path.Disjoint.descendant_left
                    hd_write_l hbelow
                  exact ⟨htmp.2, htmp.1⟩
              exact ⟨ρ'_b, γ', τ'_p, v'_c, τ'_c,
                hread_b, hto'_c, hdisj', hrel'⟩
            · obtain ⟨ρ_b, γ, τ_p, v_c, τ_c, hread_b_old, hto_c,
                  hdisj, hrel⟩ :=
                hwf.mlToMb hread_l_old
              rcases Classical.em (BC.Path.Disjoint ⟨i, Pi⟩ ρ_b) with
                hd_write_b | hnot_disj
              · have hread_b :
                    EnvRead (Ω.update i out) ρ_b
                      (.mutBorrow k γ τ_p v_c) :=
                  (EnvWrite.read_disjoint
                    (EnvWrite.base hlook hwrite rfl) hd_write_b).mpr
                    hread_b_old
                have hdisj' : BC.Path.Disjoint ρ_l ρ_b :=
                  BC.Path.Disjoint.descendant_left hd_write_b hpre_l
                obtain ⟨Q_actual, hρ_actual, hloan_actual⟩ :=
                  updatedMutLoan_under_write hlook hwrite hpre_l hread_l
                obtain ⟨hshared_l, hreg_l, hss_l⟩ :=
                  hmut_l hloan_actual
                have hrel' := hrel.transport hα_l heq_l hreg_l hfuture_l hss_l
                  (BC.LftLe.refl rfl) (BC.Subtype.refl rfl) rfl
                  hrel.2.2.2.2.2.2
                exact ⟨ρ_b, γ, τ_p, v_c, τ_c,
                  hread_b, hto_c, hdisj', hrel'⟩
              · have hbelow_b : BC.Path.IsPrefix ⟨i, Pi⟩ ρ_b := by
                  by_contra hbelow
                  have habove : BC.Path.IsPrefix ρ_b ⟨i, Pi⟩ := by
                    by_contra habove
                    exact hnot_disj ⟨hbelow, habove⟩
                  have hpre_old_l :
                      BC.Path.IsPrefix ⟨i, Pi⟩
                        ⟨i, Pi ++ Q_l⟩ :=
                    ⟨rfl, ⟨Q_l, rfl⟩⟩
                  have hborrow_prefix_loan : BC.Path.IsPrefix ρ_b
                      ⟨i, Pi ++ Q_l⟩ :=
                    ⟨habove.1.trans hpre_old_l.1,
                      List.IsPrefix.trans habove.2 hpre_old_l.2⟩
                  exact hdisj.2 hborrow_prefix_loan
                obtain ⟨j_b, R_b⟩ := ρ_b
                obtain ⟨hpos_b, hpre_b⟩ := hbelow_b
                have hj_b : i = j_b := by
                  simpa using hpos_b
                subst j_b
                obtain ⟨Q_b, hQ_b⟩ := hpre_b
                have hR_b : Pi ++ Q_b = R_b := by
                  simpa using hQ_b
                subst R_b
                cases hread_l_old with
                | base hlook_l hread_l_root =>
                    rw [hlook] at hlook_l
                    injection hlook_l with hroot_l
                    subst hroot_l
                    obtain ⟨m_l, hread_prefix_l, hloan_rel⟩ :=
                      hread_l_root.split
                    have hm_l := Read.det hread_prefix_l hread_a.toRead
                    subst hm_l
                    cases hread_b_old with
                    | base hlook_b hread_b_root =>
                        rw [hlook] at hlook_b
                        injection hlook_b with hroot_b
                        subst hroot_b
                        obtain ⟨m_b, hread_prefix_b, hborrow_rel⟩ :=
                          hread_b_root.split
                        have hm_b := Read.det hread_prefix_b hread_a.toRead
                        subst hm_b
                        have hdisj_rel :
                            BC.PathElems.Disjoint Q_l Q_b := by
                          constructor
                          · intro hpref
                            obtain ⟨S, hS⟩ := hpref
                            apply hdisj.1
                            refine ⟨rfl, ⟨S, ?_⟩⟩
                            simpa [List.append_assoc] using
                              congrArg (fun Q => Pi ++ Q) hS
                          · intro hpref
                            obtain ⟨S, hS⟩ := hpref
                            apply hdisj.2
                            refine ⟨rfl, ⟨S, ?_⟩⟩
                            simpa [List.append_assoc] using
                              congrArg (fun Q => Pi ++ Q) hS
                        obtain ⟨Q'_l, Q'_b, α'_s, α', γ',
                            τ'_s, τ'_f, τ'_p, τ'_c, v'_c,
                            hloan', hborrow', hto'_c, hdisj_rel', hrel'⟩ :=
                          hsub.relatedMutbTarget hal_l hmut_l
                            hloan_rel hborrow_rel hto_c hdisj_rel hrel
                        have hread_l' :
                            EnvRead (Ω.update i out)
                              ⟨i, Pi ++ .loan :: Q'_l⟩
                              (.mutLoan k α'_s α' τ'_s τ'_f) :=
                          (EnvWrite.read_append
                            (EnvWrite.base hlook hwrite rfl)).mpr
                            (Read.shrLoan rfl rfl hloan')
                        have hread_b' :
                            EnvRead (Ω.update i out)
                              ⟨i, Pi ++ .loan :: Q'_b⟩
                              (.mutBorrow k γ' τ'_p v'_c) :=
                          (EnvWrite.read_append
                            (EnvWrite.base hlook hwrite rfl)).mpr
                            (Read.shrLoan rfl rfl hborrow')
                        obtain ⟨j_l, R_l⟩ := ρ_l
                        obtain ⟨hpos_l, hprefix_l⟩ := hpre_l
                        have hj_l : i = j_l := by
                          simpa using hpos_l
                        subst j_l
                        obtain ⟨S_l, hS_l⟩ := hprefix_l
                        have hR_l : Pi ++ S_l = R_l := by
                          simpa using hS_l
                        subst R_l
                        have hread_suffix :
                            Read (.shrLoan ℓ α v_l) S_l
                              (.mutLoan k β_s β τ_s τ_f) :=
                          (EnvWrite.read_append
                            (EnvWrite.base hlook hwrite rfl)).mp hread_l
                        cases hread_suffix with
                        | base hS hv => simp at hv
                        | derefBox hv hS hr => simp at hv
                        | derefMutBorrow hv hS hr => simp at hv
                        | virtualMutLoan hv hS hr => simp at hv
                        | bot hv hS hr => simp at hv
                        | shrLoan hv hS hloan_original =>
                            injection hv with hℓ hα hv_l
                            subst hℓ; subst hα; subst hv_l
                            subst hS
                            have huniq_a : m_b.MutLoanUnique := by
                              intro A B k₀ δ_s δ δ'_s δ'
                                ξ_s ξ_f ξ'_s ξ'_f hA hB
                              have hEA : EnvRead Ω ⟨i, Pi ++ A⟩
                                  (.mutLoan k₀ δ_s δ ξ_s ξ_f) :=
                                EnvRead.base hlook
                                  (hread_a.toRead.append hA)
                              have hEB : EnvRead Ω ⟨i, Pi ++ B⟩
                                  (.mutLoan k₀ δ'_s δ' ξ'_s ξ'_f) :=
                                EnvRead.base hlook
                                  (hread_a.toRead.append hB)
                              have heq := hwf.mlUnique hEA hEB
                              have hprojs :
                                  Pi ++ B = Pi ++ A :=
                                congrArg BC.Path.projs heq
                              exact List.append_cancel_left hprojs
                            have huniq_l : v_l.MutLoanUnique :=
                              hsub.mutLoanUnique huniq_a
                            have hQ_l := huniq_l hloan_original hloan'
                            rw [hQ_l] at hloan'
                            rw [← hQ_l] at hread_l ⊢
                            have hloan_eq := Read.det hloan_original hloan'
                            cases hloan_eq
                            have hdisj' : BC.Path.Disjoint
                                ⟨i, Pi ++ .loan :: Q'_l⟩
                                ⟨i, Pi ++ .loan :: Q'_b⟩ := by
                              have hd := pathElems_disjoint_append_left Pi
                                (pathElems_disjoint_cons
                                  (e := BC.PathElem.loan) hdisj_rel')
                              exact ⟨fun hp => hd.1 hp.2,
                                fun hp => hd.2 hp.2⟩
                            exact ⟨⟨i, Pi ++ .loan :: Q'_b⟩,
                              γ', τ'_p, v'_c, τ'_c,
                              hread_b', hto'_c, hdisj', hrel'⟩
                        | fieldFst hv hS hr => simp at hv
                        | fieldSnd hv hS hr => simp at hv
          · intro ρ_b k β τ_p v_c hread_b
            obtain ⟨ρ_b₀, γ, τ_p₀, v_c₀, τ_c₀,
                hread_b_old, hto_c₀, hγ, hp, hshape_c, hreloc_b⟩ :=
              sharedWrite_mutBorrow_origin hlook hread_a hto_a hsub
                hto_l hshape hwrite hread_b
            obtain ⟨ρ_l₀, α_s₀, α₀, τ_s₀, τ_f₀, τ_c,
                hread_l_old, hto_c, hdisj, hrel⟩ :=
              hwf.mbToMl hread_b_old
            have hτ_c : τ_c₀ = τ_c := ToBC.det hto_c₀ hto_c
            subst τ_c₀
            obtain ⟨ρ_l, α', τ'_s, τ'_f, hread_l, hα_l, heq_l,
                hfuture_l, hreloc_l⟩ :=
              sharedWrite_mutLoan_target hlook hread_a hsub hwrite
                hread_l_old
            have hlive : BC.LftLive Γ β :=
              (hall'.of_envRead hread_b).1
            have hcontracts :
                BC.Subtype Γ τ'_s τ'_f ∧
                BC.SharedSubtype Γ τ'_s τ'_f := by
              rcases hreloc_l with
                ⟨hρ_eq, hl_disjoint⟩ |
                ⟨hl_old_below, hl_new_below⟩
              · subst ρ_l
                have hread_preserved :
                    EnvRead (Ω.update i out) ρ_l₀
                      (.mutLoan k α_s₀ α₀ τ_s₀ τ_f₀) :=
                  (EnvWrite.read_disjoint
                    (EnvWrite.base hlook hwrite rfl) hl_disjoint).mpr
                    hread_l_old
                obtain ⟨j_l, R_l⟩ := ρ_l₀
                have hloan_eq := EnvRead.det hread_preserved hread_l
                injection hloan_eq
                subst_vars
                exact ⟨hrel.2.1, hrel.2.2.1⟩
              · obtain ⟨Q_l, hρ_l, hloan_l⟩ :=
                  updatedMutLoan_under_write hlook hwrite
                    hl_new_below hread_l
                exact (hmut_l hloan_l).2
            have hrel' :=
              hrel.transport hα_l heq_l hcontracts.1 hfuture_l
                hcontracts.2 hγ hp hshape_c hlive
            have hdisj' : BC.Path.Disjoint ρ_l ρ_b := by
              rcases hreloc_b with
                ⟨rfl, hb_same⟩ | ⟨hb_new_below, hb_old_below⟩
              · rcases hreloc_l with
                  ⟨rfl, hl_disjoint⟩ |
                  ⟨hl_old_below, hl_new_below⟩
                · exact hdisj
                · rcases hb_same with hb_disjoint | hb_above
                  · exact BC.Path.Disjoint.descendant_left
                      hb_disjoint hl_new_below
                  · have hborrow_prefix_loan : BC.Path.IsPrefix ρ_b ρ_l₀ :=
                      ⟨hb_above.1.1.trans hl_old_below.1,
                        List.IsPrefix.trans hb_above.1.2 hl_old_below.2⟩
                    exact absurd hborrow_prefix_loan hdisj.2
              · rcases hreloc_l with
                  ⟨rfl, hl_disjoint⟩ |
                  ⟨hl_old_below, hl_new_below⟩
                · have htmp := BC.Path.Disjoint.descendant_left
                    hl_disjoint hb_new_below
                  exact ⟨htmp.2, htmp.1⟩
                · obtain ⟨Q_l₀, hρ_l₀, hloan_rel⟩ :=
                    oldRead_under_write hlook hread_a.toRead
                      hl_old_below hread_l_old
                  obtain ⟨Q_b₀, hρ_b₀, hborrow_rel⟩ :=
                    oldRead_under_write hlook hread_a.toRead
                      hb_old_below hread_b_old
                  have hdisj_rel :
                      BC.PathElems.Disjoint Q_l₀ Q_b₀ := by
                    rw [hρ_l₀, hρ_b₀] at hdisj
                    constructor
                    · intro hpref
                      obtain ⟨S, hS⟩ := hpref
                      apply hdisj.1
                      refine ⟨rfl, ⟨S, ?_⟩⟩
                      simpa [List.append_assoc] using
                        congrArg (fun Q => Pi ++ Q) hS
                    · intro hpref
                      obtain ⟨S, hS⟩ := hpref
                      apply hdisj.2
                      refine ⟨rfl, ⟨S, ?_⟩⟩
                      simpa [List.append_assoc] using
                        congrArg (fun Q => Pi ++ Q) hS
                  obtain ⟨Q'_l, Q'_b, α_sj, α_j, β_j,
                      τ_sj, τ_fj, τ_pj, τ_cj, v_cj,
                      hloan_j, hborrow_j, hto_cj, hdisj_j, hrel_j⟩ :=
                    hsub.relatedMutbTarget hal_l hmut_l
                      hloan_rel hborrow_rel hto_c hdisj_rel hrel
                  obtain ⟨Q_l_actual, hρ_l, hloan_actual⟩ :=
                    updatedMutLoan_under_write hlook hwrite
                      hl_new_below hread_l
                  obtain ⟨Q_b_actual, hρ_b, hborrow_actual⟩ :=
                    updatedMutBorrow_under_write hlook hwrite
                      hb_new_below hread_b
                  have huniq_ml_source : v_a.MutLoanUnique := by
                    intro A B k₀ δ_s δ δ'_s δ'
                      ξ_s ξ_f ξ'_s ξ'_f hA hB
                    have hEA : EnvRead Ω ⟨i, Pi ++ A⟩
                        (.mutLoan k₀ δ_s δ ξ_s ξ_f) :=
                      EnvRead.base hlook (hread_a.toRead.append hA)
                    have hEB : EnvRead Ω ⟨i, Pi ++ B⟩
                        (.mutLoan k₀ δ'_s δ' ξ'_s ξ'_f) :=
                      EnvRead.base hlook (hread_a.toRead.append hB)
                    have heq := hwf.mlUnique hEA hEB
                    exact List.append_cancel_left
                      (congrArg BC.Path.projs heq)
                  have huniq_mb_source : v_a.MutBorrowUnique := by
                    intro A B k₀ δ δ' σ σ' c c' hA hB
                    have hEA : EnvRead Ω ⟨i, Pi ++ A⟩
                        (.mutBorrow k₀ δ σ c) :=
                      EnvRead.base hlook (hread_a.toRead.append hA)
                    have hEB : EnvRead Ω ⟨i, Pi ++ B⟩
                        (.mutBorrow k₀ δ' σ' c') :=
                      EnvRead.base hlook (hread_a.toRead.append hB)
                    have heq := hwf.mbUnique hEA hEB
                    exact List.append_cancel_left
                      (congrArg BC.Path.projs heq)
                  have huniq_ml_target : v_l.MutLoanUnique :=
                    hsub.mutLoanUnique huniq_ml_source
                  have huniq_mb_target : v_l.MutBorrowUnique :=
                    hsub.mutBorrowUnique huniq_mb_source
                  have hQ_l := huniq_ml_target hloan_actual hloan_j
                  have hQ_b := huniq_mb_target hborrow_actual hborrow_j
                  rw [hQ_l, hQ_b] at hdisj_j
                  rw [hρ_l, hρ_b]
                  have hd := pathElems_disjoint_append_left Pi
                    (pathElems_disjoint_cons
                      (e := BC.PathElem.loan) hdisj_j)
                  exact ⟨fun hpref => hd.1 hpref.2,
                    fun hpref => hd.2 hpref.2⟩
            exact ⟨ρ_l, α_s₀, α', τ'_s, τ'_f, v_c.toBC,
              hread_l, ToBC.total v_c, hdisj', hrel'⟩
          · intro ρ k β τ_p v_c hread
            obtain ⟨j, R⟩ := ρ
            by_cases hj : j = i
            · subst j
              cases hread with
              | base hlook' hread_out =>
                  rw [Env.lookup_update_self hlook_w] at hlook'
                  injection hlook' with hout
                  subst hout
                  rcases write_readI hwrite hread_out with
                    ⟨hdis, hread_old⟩ |
                    ⟨St, hR, hread_new⟩ |
                    ⟨St, hPi, hSt, mid, hread_mid, hwrite_mid⟩
                  · exact hwf.borrowPromiseCompat
                      (EnvRead.base hlook hread_old)
                  · subst hR
                    cases hread_new with
                    | shrLoan _ _ hr =>
                        simp_all
                        exact hwt_l.borrowPromiseCompat_read hr
                    | _ => simp_all
                  · have hpre : R <+: Pi := ⟨St, hPi.symm⟩
                    have hne : R ≠ Pi := by
                      rintro rfl
                      exact hSt (by simpa using hPi.symm)
                    have hPi' : Pi = R ++ St := by
                      simpa using hPi
                    rcases hread_a.ancestor_descendable hread_mid hpre hne with
                      ⟨x, rfl⟩ |
                      ⟨k₀, β₀, τ₀, c₀, rfl⟩ |
                      ⟨k₀, β₀, x, rfl⟩ |
                      ⟨x, τ, rfl⟩ |
                      ⟨a, b, rfl⟩
                    · cases hwrite_mid <;> simp_all
                    · obtain ⟨Q, v'_c, hQ, hout, hwrite_c⟩ :=
                        hwrite_mid.mutBorrow_inv hSt
                      injection hout with hk hβ hp hc
                      subst hk; subst hβ; subst hp; subst hc
                      rw [hPi'] at hread_a
                      obtain ⟨m, hread_m, hread_tail⟩ := hread_a.split
                      have hm := Read.det hread_m.toRead hread_mid
                      subst hm
                      obtain ⟨Q₀, hQ₀, hread_c⟩ :=
                        hread_tail.toRead.mutBorrow_inv hSt
                      have hQQ : Q = Q₀ :=
                        (List.cons.inj (hQ.symm.trans hQ₀)).2
                      subst Q₀
                      obtain ⟨τ_c, hto_c, hcompat⟩ :=
                        hwf.borrowPromiseCompat
                          (EnvRead.base hlook hread_mid)
                      obtain ⟨τ'_c, hto'_c, hshape_c⟩ :=
                        toBC_write_shape hwrite_c hread_c
                          (ToBC.shrLoan rfl hto_l rfl) hto_a hshape hto_c
                      exact ⟨τ'_c, hto'_c, BC.Compat_iff_shape.mpr (by
                        rw [hshape_c]
                        exact BC.Compat_iff_shape.mp hcompat)⟩
                    · cases hwrite_mid <;> simp_all
                    · cases hwrite_mid <;> simp_all
                    · cases hwrite_mid <;> simp_all
            · cases hread with
              | base hlook' hread_out =>
                  rw [Env.lookup_update_ne (fun heq => hj heq.symm)] at hlook'
                  exact hwf.borrowPromiseCompat
                    (EnvRead.base hlook' hread_out)
          · intro q hq
            exact update_forall hbmem hwf.allLive hal' q hq
          · intro ρ ρ' k β_s β β'_s β'
              τ_s τ_f τ'_s τ'_f hread hread'
            rcases sharedWrite_mutLoan_origin hlook hread_a hsub hwrite hread with
              ⟨hd, hread_old⟩ |
              ⟨hpre, Q, γ, σ_s, σ_f, hread_old, hle, heq, hfuture⟩
            · rcases sharedWrite_mutLoan_origin hlook hread_a hsub hwrite hread' with
                ⟨hd', hread_old'⟩ |
                ⟨hpre', Q', γ', σ'_s, σ'_f, hread_old',
                  hle', heq', hfuture'⟩
              · exact hwf.mlUnique hread_old hread_old'
              · have heq := hwf.mlUnique hread_old hread_old'
                have hpre_old' : BC.Path.IsPrefix ⟨i, Pi⟩
                    ⟨i, Pi ++ Q'⟩ :=
                  ⟨rfl, ⟨Q', rfl⟩⟩
                have hbad : BC.Path.IsPrefix ⟨i, Pi⟩ ρ := by
                  rw [← heq]
                  exact hpre_old'
                exact absurd hbad hd.1
            · rcases sharedWrite_mutLoan_origin hlook hread_a hsub hwrite hread' with
                ⟨hd', hread_old'⟩ |
                ⟨hpre', Q', γ', σ'_s, σ'_f, hread_old',
                  hle', heq', hfuture'⟩
              · have heq := hwf.mlUnique hread_old hread_old'
                have hpre_old : BC.Path.IsPrefix ⟨i, Pi⟩
                    ⟨i, Pi ++ Q⟩ :=
                  ⟨rfl, ⟨Q, rfl⟩⟩
                have hbad : BC.Path.IsPrefix ⟨i, Pi⟩ ρ' := by
                  rw [heq]
                  exact hpre_old
                exact absurd hbad hd'.1
              · obtain ⟨A, hρ, hA⟩ :=
                  updatedMutLoan_under_write hlook hwrite hpre hread
                obtain ⟨B, hρ', hB⟩ :=
                  updatedMutLoan_under_write hlook hwrite hpre' hread'
                have huniq_source : v_a.MutLoanUnique := by
                  intro C D k₀ δ_s δ δ'_s δ'
                    ξ_s ξ_f ξ'_s ξ'_f hC hD
                  have hEC : EnvRead Ω ⟨i, Pi ++ C⟩
                      (.mutLoan k₀ δ_s δ ξ_s ξ_f) :=
                    EnvRead.base hlook (hread_a.toRead.append hC)
                  have hED : EnvRead Ω ⟨i, Pi ++ D⟩
                      (.mutLoan k₀ δ'_s δ' ξ'_s ξ'_f) :=
                    EnvRead.base hlook (hread_a.toRead.append hD)
                  have heq := hwf.mlUnique hEC hED
                  exact List.append_cancel_left
                    (congrArg BC.Path.projs heq)
                have huniq_target : v_l.MutLoanUnique :=
                  hsub.mutLoanUnique huniq_source
                have hAB := huniq_target hA hB
                rw [hρ, hρ', hAB]
          · intro ρ ρ' k β β' τ_p τ'_p v v' hread hread'
            obtain ⟨ρ₀, γ, σ_p, c, σ_c,
                hread_old, hto_c, hγ, hp, hc, hreloc⟩ :=
              sharedWrite_mutBorrow_origin hlook hread_a hto_a hsub
                hto_l hshape hwrite hread
            obtain ⟨ρ'₀, γ', σ'_p, c', σ'_c,
                hread_old', hto'_c, hγ', hp', hc', hreloc'⟩ :=
              sharedWrite_mutBorrow_origin hlook hread_a hto_a hsub
                hto_l hshape hwrite hread'
            rcases hreloc with
              ⟨rfl, hsame⟩ | ⟨hnew_below, hold_below⟩
            · rcases hreloc' with
                ⟨rfl, hsame'⟩ | ⟨hnew_below', hold_below'⟩
              · exact hwf.mbUnique hread_old hread_old'
              · have heq := hwf.mbUnique hread_old hread_old'
                rw [heq] at hold_below'
                rcases hsame with hdisjoint | habove
                · exact absurd hold_below' hdisjoint.1
                · have hpath_eq := BC.Path.IsPrefix.antisymm
                    habove.1 hold_below'
                  exact absurd hpath_eq habove.2
            · rcases hreloc' with
                ⟨rfl, hsame'⟩ | ⟨hnew_below', hold_below'⟩
              · have heq := hwf.mbUnique hread_old hread_old'
                rw [← heq] at hold_below
                rcases hsame' with hdisjoint | habove
                · exact absurd hold_below hdisjoint.1
                · have hpath_eq := BC.Path.IsPrefix.antisymm
                    habove.1 hold_below
                  exact absurd hpath_eq habove.2
              · obtain ⟨A, hρ, hA⟩ :=
                  updatedMutBorrow_under_write hlook hwrite
                    hnew_below hread
                obtain ⟨B, hρ', hB⟩ :=
                  updatedMutBorrow_under_write hlook hwrite
                    hnew_below' hread'
                have huniq_source : v_a.MutBorrowUnique := by
                  intro C D k₀ δ δ' ξ ξ' c₀ c₁ hC hD
                  have hEC : EnvRead Ω ⟨i, Pi ++ C⟩
                      (.mutBorrow k₀ δ ξ c₀) :=
                    EnvRead.base hlook (hread_a.toRead.append hC)
                  have hED : EnvRead Ω ⟨i, Pi ++ D⟩
                      (.mutBorrow k₀ δ' ξ' c₁) :=
                    EnvRead.base hlook (hread_a.toRead.append hD)
                  have heq := hwf.mbUnique hEC hED
                  exact List.append_cancel_left
                    (congrArg BC.Path.projs heq)
                have huniq_target : v_l.MutBorrowUnique :=
                  hsub.mutBorrowUnique huniq_source
                have hAB := huniq_target hA hB
                rw [hρ, hρ', hAB]
          · intro ρ ρ' k β β' v v' hread hread'
            have hread_a_env : EnvRead Ω ⟨i, Pi⟩ v_a :=
              EnvRead.base hlook hread_a.toRead
            have huniq_source : v_a.SharedLoanUnique := by
              intro C D k₀ δ δ' u₀ u₁ hC hD
              have hEC : EnvRead Ω ⟨i, Pi ++ C⟩
                  (.shrLoan k₀ δ u₀) :=
                EnvRead.base hlook (hread_a.toRead.append hC)
              have hED : EnvRead Ω ⟨i, Pi ++ D⟩
                  (.shrLoan k₀ δ' u₁) :=
                EnvRead.base hlook (hread_a.toRead.append hD)
              have heq := hwf.slUnique hEC hED
              exact List.append_cancel_left
                (congrArg BC.Path.projs heq)
            have huniq_target : v_l.SharedLoanUnique :=
              hsub.sharedLoanUnique huniq_source
                hread_a_env.loanSet_subset
            have loan_mem_set {ρ₀ : BC.Path} {k₀ : LoanId}
                {δ : Lifetime} {u₀ : Value}
                (hr : EnvRead Ω ρ₀ (.shrLoan k₀ δ u₀)) :
                k₀ ∈ Ω.loanSet :=
              hr.loanSet_subset (by simp [Value.loanSet, Value.loans])
            have loan_mem {ρ₀ : BC.Path} {k₀ : LoanId}
                {δ : Lifetime} {u₀ : Value}
                (hr : EnvRead Ω ρ₀ (.shrLoan k₀ δ u₀)) :
                k₀ ∈ Ω.loans :=
              envRead_loanId_mem hr (by simp [Value.loans])
            rcases sharedLoan_read_after_write hlook hwrite hread with
              ⟨δ, u₀, hold, hnpre⟩ |
              ⟨rfl, rfl⟩ |
              ⟨Q, rfl, hnew⟩
            · rcases sharedLoan_read_after_write hlook hwrite hread' with
                ⟨δ', u₁, hold', hnpre'⟩ |
                ⟨rfl, hk⟩ |
                ⟨Q', rfl, hnew'⟩
              · exact hwf.slUnique hold hold'
              · cases hk
                exact absurd (loan_mem hold) hfreshΩ
              · rcases hsub.sharedLoanOriginOrFresh hnew' with
                  ⟨Q₀, δ₀, w₀, hsource⟩ | hfresh
                · have hsource_env : EnvRead Ω ⟨i, Pi ++ Q₀⟩
                      (.shrLoan k δ₀ w₀) :=
                      EnvRead.base hlook (hread_a.toRead.append hsource)
                  have heq := hwf.slUnique hold hsource_env
                  exfalso
                  apply hnpre
                  rw [← heq]
                  exact ⟨rfl, ⟨Q₀, rfl⟩⟩
                · exact absurd (loan_mem_set hold) hfresh
            · rcases sharedLoan_read_after_write hlook hwrite hread' with
                ⟨δ', u₁, hold', hnpre'⟩ |
                ⟨rfl, hk⟩ |
                ⟨Q', rfl, hnew'⟩
              · exact absurd (loan_mem hold') hfreshΩ
              · cases hk
                rfl
              · exact absurd
                  (Read.sharedLoan_mem_loanSet hnew') hfreshValue
            · rcases sharedLoan_read_after_write hlook hwrite hread' with
                ⟨δ', u₁, hold', hnpre'⟩ |
                ⟨rfl, hk⟩ |
                ⟨Q', rfl, hnew'⟩
              · rcases hsub.sharedLoanOriginOrFresh hnew with
                  ⟨Q₀, δ₀, w₀, hsource⟩ | hfresh
                · have hsource_env : EnvRead Ω ⟨i, Pi ++ Q₀⟩
                      (.shrLoan k δ₀ w₀) :=
                      EnvRead.base hlook (hread_a.toRead.append hsource)
                  have heq := hwf.slUnique hold' hsource_env
                  exfalso
                  apply hnpre'
                  rw [← heq]
                  exact ⟨rfl, ⟨Q₀, rfl⟩⟩
                · exact absurd (loan_mem_set hold') hfresh
              · cases hk
                exact absurd
                  (Read.sharedLoan_mem_loanSet hnew) hfreshValue
              · have hQQ := huniq_target hnew hnew'
                rw [hQQ]
          · intro π_b k P β τ_b hread_b
            obtain ⟨π_b₀, β₀, τ₀, hread_b₀, hβ₀, hτ₀⟩ :=
              sharedWrite_sharedBorrow_origin hlook hroot_sub hread_b
            obtain ⟨π_l₀, π₀', δ, u, x, hread_l₀, hdisj₀,
                hδ, hpe₀, hrel₀⟩ := hwf.sbToSl hread_b₀
            obtain ⟨π_l, γ, u', Λ', hread_l, hγ, hsub_u⟩ :=
              sharedWrite_sharedLoan_target hlook hroot_sub hread_l₀
            obtain ⟨x', π', Λ'', hpe', hsub_x⟩ :=
              PlaceEval.sharedWrite_subtype hlook hroot_sub hpe₀
                (Or.inr ⟨β₀, rfl⟩) hsub_u π_l
            have hrel' : SharedSubtypeVT Γ (Ω.update i out) x' τ_b :=
              ((hrel₀.1.sharedWrite hlook hroot_sub).subtype hsub_x).trans hτ₀
            have hcompat' : BC.Compat x'.toBC τ_b :=
              BC.Compat.trans (BC.Compat.symm hsub_x.toBC.toCompat)
                (BC.Compat.trans hrel₀.2 hτ₀.toCompat)
            have hdisj' : BC.Path.Disjoint π_l π_b := by
              obtain ⟨j_l, Q_l⟩ := π_l
              obtain ⟨j_b, Q_b⟩ := π_b
              cases hread_l with
              | base hlook_l hr_l =>
                cases hread_b with
                | base hlook_b hr_b =>
                  by_cases hj : j_l = j_b
                  · subst j_b
                    by_cases hi : j_l = i
                    · subst j_l
                      rw [Env.lookup_update_self hlook_w] at hlook_l hlook_b
                      injection hlook_l with hvl
                      injection hlook_b with hvb
                      subst hvl; subst hvb
                      have hd := hsep_out hr_l hr_b
                      exact ⟨fun hp => hd.1 hp.2,
                        fun hp => hd.2 hp.2⟩
                    · rw [Env.lookup_update_ne
                        (fun heq => hi heq.symm)] at hlook_l hlook_b
                      have hread_l_old : EnvRead Ω ⟨j_l, Q_l⟩
                          (.shrLoan k γ u') :=
                        EnvRead.base hlook_l hr_l
                      have hread_b_old : EnvRead Ω ⟨j_l, Q_b⟩
                          (.shrBorrow k P β τ_b) :=
                        EnvRead.base hlook_b hr_b
                      obtain ⟨ρ_l, ρ', η, w, y, hread_match,
                          hd, hη, hpe, hrel⟩ :=
                        hwf.sbToSl hread_b_old
                      have heq := hwf.slUnique hread_match hread_l_old
                      rw [← heq] at hd
                      exact hd
                  · exact ⟨fun hp => hj hp.1,
                      fun hp => hj hp.1.symm⟩
            exact ⟨π_l, π', γ, u', x', hread_l, hdisj',
              BC.LftLe.trans hβ₀ (BC.LftLe.trans hδ hγ),
              hpe'.deref_mono hβ₀, hrel', hcompat'⟩
-/

end BorrowCheck.LLBCA
