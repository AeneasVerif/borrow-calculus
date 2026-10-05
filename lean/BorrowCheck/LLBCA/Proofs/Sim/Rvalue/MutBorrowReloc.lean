module

public import BorrowCheck.LLBCA.Proofs.Sim.Move.MoveReloc

@[expose] public section


namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx LftLive LftGe)

/-! ### Relocation for a freshly created mutable borrow -/

def MutBorrowRelocated (i : Nat) (Pi : PathElems)
    (source target : Path) : Prop :=
  target = ⟨source.pos + 1, source.projs⟩ ∨
  (source.pos = i ∧
    ∃ Q, source.projs = Pi ++ Q ∧
      target = ⟨0, PathElem.deref :: Q⟩)

theorem MutBorrowRelocated.append {i : Nat} {Pi : PathElems}
    {source target : Path}
    (h : MutBorrowRelocated i Pi source target)
    (e : PathElem) :
    MutBorrowRelocated i Pi (source ++ [e]) (target ++ [e]) := by
  rcases h with rfl | ⟨hpos, Q, hprojs, rfl⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨hpos, Q ++ [e], by
      change source.projs ++ [e] = Pi ++ (Q ++ [e])
      rw [hprojs]
      simp [List.append_assoc], rfl⟩

private theorem mutBorrowRelocated_disjoint {i : Nat} {Pi : PathElems}
    {source₀ target₀ source₁ target₁ : Path}
    (h₀ : MutBorrowRelocated i Pi source₀ target₀)
    (h₁ : MutBorrowRelocated i Pi source₁ target₁)
    (hdisjoint : Path.Disjoint source₀ source₁) :
    Path.Disjoint target₀ target₁ := by
  obtain ⟨p₀, P₀⟩ := source₀
  obtain ⟨p₁, P₁⟩ := source₁
  simp only [Path.Disjoint, Path.IsPrefix] at hdisjoint ⊢
  rcases h₀ with rfl | ⟨rfl, Q₀, rfl, rfl⟩
  case inl =>
    rcases h₁ with rfl | ⟨hpos, Q₁, hprojs, rfl⟩
    · exact ⟨fun h => hdisjoint.1 ⟨Nat.succ.inj h.1, h.2⟩,
        fun h => hdisjoint.2 ⟨Nat.succ.inj h.1, h.2⟩⟩
    · subst hpos
      subst hprojs
      exact ⟨fun h => Nat.succ_ne_zero _ h.1,
        fun h => Nat.succ_ne_zero _ h.1.symm⟩
  case inr =>
    rcases h₁ with rfl | ⟨hpos, Q₁, hprojs, rfl⟩
    · exact ⟨fun h => Nat.succ_ne_zero _ h.1.symm,
        fun h => Nat.succ_ne_zero _ h.1⟩
    · subst hpos
      subst hprojs
      exact ⟨fun h =>
          hdisjoint.1 ⟨rfl,
            (List.prefix_self_append_iff).mpr
              (List.cons_prefix_cons.mp h.2).2⟩,
        fun h =>
          hdisjoint.2 ⟨rfl,
            (List.prefix_self_append_iff).mpr
              (List.cons_prefix_cons.mp h.2).2⟩⟩

private theorem mutBorrowReloc_zero {Ω Ω' : Env} {w v_c r : Value}
    {Pi Q : PathElems} {i : Nat} {ℓ : LoanId}
    {α β : Lifetime} {τ_p : BC.Value}
    (hlook : Ω.lookup i = some w)
    (hreadV : MutRead w Pi v_c) :
    EnvRead
        (Env.consAnon
          (.mutBorrow ℓ α (some β) τ_p v_c) Ω')
        ⟨0, PathElem.deref :: Q⟩ r ↔
      EnvRead Ω ⟨i, Pi ++ Q⟩ r := by
  rw [consAnon_envRead_zero]
  constructor
  · intro hread
    cases hread with
    | derefMutBorrow hv hP hinner =>
        injection hv
        subst_vars
        injection hP with _ hQ
        subst hQ
        exact EnvRead.base hlook
          (hreadV.toRead.append hinner)
    | base hP hv => simp at hP
    | _ => simp only [reduceCtorEq] at *
  · intro hread
    cases hread with
    | base hlook' hinner =>
        rw [hlook] at hlook'
        injection hlook' with heq
        subst heq
        obtain ⟨mid, hprefix, hrest⟩ := hinner.split
        have heq := Read.det hprefix hreadV.toRead
        subst mid
        exact Read.derefMutBorrow rfl rfl hrest

private theorem Write.mutBorrow_inv
    {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
    {τ_p : BC.Value} {current nt out : Value}
    {P : PathElems}
    (hwrite :
      Write (.mutBorrow ℓ α₀ α τ_p current) P nt out)
    (hP : P ≠ []) :
    ∃ Q current',
      P = .deref :: Q ∧
      out = .mutBorrow ℓ α₀ α τ_p current' ∧
      Write current Q nt current' := by
  cases hwrite with
  | base hP' hout => exact (hP hP').elim
  | derefMutBorrow hv hP' hout hinner =>
      injection hv
      subst_vars
      exact ⟨_, _, rfl, rfl, hinner⟩
  | _ => simp only [reduceCtorEq] at *

private theorem Read.mutBorrow_inv
    {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
    {τ_p : BC.Value} {current r : Value} {P : PathElems}
    (hread :
      Read (.mutBorrow ℓ α₀ α τ_p current) P r)
    (hP : P ≠ []) :
    ∃ Q, P = .deref :: Q ∧ Read current Q r := by
  cases hread with
  | base hP' hv => exact (hP hP').elim
  | derefMutBorrow hv hP' hinner =>
      injection hv
      subst_vars
      exact ⟨_, rfl, hinner⟩
  | _ => simp only [reduceCtorEq] at *

theorem write_read_cases {w w' nt r : Value}
    {Pi R : PathElems}
    (hwrite : Write w Pi nt w')
    (hread : Read w' R r) :
    (PathElems.Disjoint Pi R ∧ Read w R r) ∨
    (∃ suffix, R = Pi ++ suffix ∧ Read nt suffix r) ∨
    (∃ suffix, Pi = R ++ suffix ∧ suffix ≠ [] ∧
      ∃ mid, Read w R mid ∧ Write mid suffix nt r) := by
  rcases Classical.em (Pi <+: R) with hprefix | hprefix
  · obtain ⟨suffix, rfl⟩ := hprefix
    right
    left
    refine ⟨suffix, rfl, ?_⟩
    obtain ⟨mid, hleft, hright⟩ := hread.split
    have heq := Read.det hleft (Write.readback hwrite)
    subst mid
    exact hright
  · rcases Classical.em (R <+: Pi) with hprefix' | hprefix'
    · obtain ⟨suffix, rfl⟩ := hprefix'
      have hsuffix : suffix ≠ [] := by
        rintro rfl
        exact hprefix (by simp)
      right
      right
      obtain ⟨mid, mid', hreadMid, hwriteMid, hwriteOuter⟩ :=
        Write.split hwrite
      refine ⟨suffix, rfl, hsuffix, mid, hreadMid, ?_⟩
      have hreadBack : Read w' R mid' :=
        Write.readback hwriteOuter
      have heq := Read.det hread hreadBack
      subst mid'
      exact hwriteMid
    · exact Or.inl
        ⟨⟨hprefix, hprefix'⟩,
          (Write.read_disjoint_value hwrite
            ⟨hprefix, hprefix'⟩).mp hread⟩

theorem mutBorrowReloc_out_simple {Ω Ω' : Env}
    {v_c w witness : Value} {i : Nat} {Pi : PathElems}
    {ℓ : LoanId} {α β : Lifetime} {τ_p : BC.Value}
    {source : Path}
    (hlook : Ω.lookup i = some w)
    (hreadV : MutRead w Pi v_c)
    (hwrite :
      EnvWrite Ω ⟨i, Pi⟩
        (.mutLoan true ℓ α α τ_p []) Ω')
    (hnd :
      (∀ x, witness ≠ .box x) ∧
      (∀ k α₀ α' τ current,
        witness ≠ .mutBorrow k α₀ α' τ current) ∧
      (∀ value τ, witness ≠ .bot value τ) ∧
      (∀ vs, witness ≠ .tuple vs) ∧
      (∀ α value, witness ≠ .fakeMutLoan α value) ∧
      (∀ T n? cons αs τs vs,
        witness ≠ .adt T n? cons αs τs vs))
    (hread : EnvRead Ω source witness)
    (hres : ∀ k a₀ a p c vis b₀ b f ts, witness ≠ .resLoan true k a₀ a p c vis b₀ b f ts := by
      intros; simp) :
    ∃ target,
      MutBorrowRelocated i Pi source target ∧
      EnvRead
        (Env.consAnon
          (.mutBorrow ℓ α (some β) τ_p v_c) Ω')
        target witness := by
  obtain ⟨j, S⟩ := source
  by_cases hj : j = i
  · subst j
    rcases Classical.em (Pi <+: S) with hprefix | hprefix
    · obtain ⟨Q, rfl⟩ := hprefix
      exact ⟨⟨0, .deref :: Q⟩,
        Or.inr ⟨rfl, Q, rfl, rfl⟩,
        (mutBorrowReloc_zero hlook hreadV).mpr hread⟩
    · rcases Classical.em (S <+: Pi) with
        hprefix' | hprefix'
      · have hne : S ≠ Pi := by
          rintro rfl
          exact hprefix List.prefix_rfl
        cases hread with
        | base hlook' hinner =>
            rw [hlook] at hlook'
            injection hlook' with heq
            subst heq
            rcases ancestor_descendable
                hreadV hinner hprefix' hne with
              ⟨x, hx⟩ |
              ⟨k, α₀, α', τ, current, hx⟩ |
              ⟨x, τ, hx⟩ |
              ⟨vs, hx⟩ |
              ⟨T, n?, cns, αs, τs, vs, hx⟩ |
              ⟨α, value, hx⟩ | ⟨k, a₀, a, p, c, vis, b₀, b, f, ts, hx⟩
            · exact (hnd.1 x hx).elim
            · exact
                (hnd.2.1 k α₀ α' τ current hx).elim
            · exact (hnd.2.2.1 (some x) τ hx).elim
            · exact (hnd.2.2.2.1 vs hx).elim
            · exact (hnd.2.2.2.2.2 T n? cns αs τs vs hx).elim
            · exact (hnd.2.2.2.2.1 α value hx).elim
            · exact (hres k a₀ a p c vis b₀ b f ts hx).elim
      · have hdisjoint :
            Path.Disjoint ⟨i, Pi⟩ ⟨i, S⟩ :=
          ⟨fun h => hprefix h.2,
            fun h => hprefix' h.2⟩
        exact ⟨⟨i + 1, S⟩, Or.inl rfl,
          (consAnon_envRead_succ).mpr
            ((EnvWrite.read_disjoint hwrite
              hdisjoint).mpr hread)⟩
  · have hdisjoint :
        Path.Disjoint ⟨i, Pi⟩ ⟨j, S⟩ :=
      ⟨fun h => hj h.1.symm, fun h => hj h.1⟩
    exact ⟨⟨j + 1, S⟩, Or.inl rfl,
      (consAnon_envRead_succ).mpr
        ((EnvWrite.read_disjoint hwrite
          hdisjoint).mpr hread)⟩

theorem PlaceEval.mutBorrowReloc_out
    {Γ : LftCtx} {Ω Ω' : Env} {v_c w : Value}
    {i : Nat} {Pi : PathElems} {ℓ : LoanId}
    {α β : Lifetime} {τ_p : BC.Value}
    (hlook : Ω.lookup i = some w)
    (hreadV : MutRead w Pi v_c)
    (hwrite :
      EnvWrite Ω ⟨i, Pi⟩
        (.mutLoan true ℓ α α τ_p []) Ω')
    {π π' ρ : Path} {v v' : Value}
    {P : Projs} {capa : Capa}
    (hrel : MutBorrowRelocated i Pi π ρ)
    (hpe : PlaceEval Γ Ω π v P capa v' π') :
    ∃ ρ',
      MutBorrowRelocated i Pi π' ρ' ∧
      PlaceEval Γ
        (Env.consAnon
          (.mutBorrow ℓ α (some β) τ_p v_c) Ω')
        ρ v P capa v' ρ' := by
  induction hpe generalizing ρ with
  | enterReservedLoan hv hk hi ih =>
      obtain ⟨ρ', hrel', hi'⟩ := ih (hrel.append .loan)
      exact ⟨ρ', hrel', .enterReservedLoan hv hk hi'⟩
  | enterActivatedResLoan hv hi ih =>
      obtain ⟨ρ', hrel', hi'⟩ := ih (hrel.append .loan)
      exact ⟨ρ', hrel', .enterActivatedResLoan hv hi'⟩
  | enterActivatedResBorrow hv hi ih =>
      obtain ⟨ρ', hrel', hi'⟩ := ih (hrel.append .loan)
      exact ⟨ρ', hrel', .enterActivatedResBorrow hv hi'⟩
  | cyclicResBorrow hv hp hc hr hi ih =>
      obtain ⟨ρ_l, hrel_l, hr'⟩ := mutBorrowReloc_out_simple hlook hreadV hwrite
        ⟨by simp, by simp, by simp, by simp, by simp, by simp⟩ hr
      obtain ⟨ρ', hrel', hi'⟩ := ih (hrel_l.append .loan)
      exact ⟨ρ', hrel', .cyclicResBorrow hv hp hc hr' hi'⟩
  | base hP hv =>
      exact ⟨ρ, hrel, PlaceEval.base hP hv⟩
  | ifThenElse hv hi ih =>
      obtain ⟨ρ', hrel', hi'⟩ := ih (hrel.append .ifThenElse)
      exact ⟨ρ', hrel', .ifThenElse hv hi'⟩
  | derefBox hv hP hinner ih =>
      obtain ⟨ρ', hrel', hpe'⟩ :=
        ih (hrel.append .deref)
      exact ⟨ρ', hrel',
        PlaceEval.derefBox hv hP hpe'⟩
  | derefMutBorrow hv hP hallow hinner ih =>
      obtain ⟨ρ', hrel', hpe'⟩ :=
        ih (hrel.append .deref)
      exact ⟨ρ', hrel',
        PlaceEval.derefMutBorrow hv hP hallow hpe'⟩
  | derefMutBorrowDerefCapa hv hP hk hle hinner ih =>
      obtain ⟨ρ', hrel', hpe'⟩ :=
        ih (hrel.append .deref)
      exact ⟨ρ', hrel',
        PlaceEval.derefMutBorrowDerefCapa
          hv hP hk hle hpe'⟩
  | derefShrBorrow hv hloan hallow hinner ih =>
      obtain ⟨ρ_l, hrel_l, hloan'⟩ :=
        mutBorrowReloc_out_simple hlook hreadV hwrite
          ⟨by simp, by simp, by simp, by simp, by simp⟩ hloan
      obtain ⟨ρ', hrel', hpe'⟩ :=
        ih (hrel_l.append .loan)
      exact ⟨ρ', hrel',
        PlaceEval.derefShrBorrow
          hv hloan' hallow hpe'⟩
  | enterDeadMutBorrow hv hallow hinner ih =>
      obtain ⟨ρ', hrel', hpe'⟩ :=
        ih (hrel.append .bot)
      exact ⟨ρ', hrel',
        PlaceEval.enterDeadMutBorrow hv hallow hpe'⟩
  | enterDeadShrBorrow hv hallow hinner ih =>
      obtain ⟨ρ', hrel', hpe'⟩ :=
        ih (hrel.append .bot)
      exact ⟨ρ', hrel',
        PlaceEval.enterDeadShrBorrow hv hallow hpe'⟩
  | enterSharedLoan hv hk hinner ih =>
      obtain ⟨ρ', hrel', hpe'⟩ :=
        ih (hrel.append .loan)
      exact ⟨ρ', hrel',
        PlaceEval.enterSharedLoan hv hk hpe'⟩
  | enterVirtualMutLoan hv hallow hinner ih =>
      obtain ⟨ρ', hrel', hpe'⟩ :=
        ih (hrel.append .loan)
      exact ⟨ρ', hrel',
        PlaceEval.enterVirtualMutLoan hv hallow hpe'⟩
  | enterFakeMutLoan hv hinner ih =>
      obtain ⟨ρ', hrel', hpe'⟩ :=
        ih (hrel.append .loan)
      exact ⟨ρ', hrel',
        PlaceEval.enterFakeMutLoan hv hpe'⟩
  | cyclicMutLoan hv hread_b _ ih =>
      /- The environment jump: relocate the read of the matching cyclic mutable
         borrow (which `MutRead` never descends into) and continue at
         `π_b ++ [cycle]`, exactly as for `PlaceProj-Deref-SharedBorrow`. -/
      obtain ⟨ρ_b, hrel_b, hread_b'⟩ :=
        mutBorrowReloc_out_simple hlook hreadV hwrite
          ⟨by simp, by simp, by simp, by simp, by simp, by simp⟩
          hread_b
      obtain ⟨ρ', hrel', hpe'⟩ := ih (hrel_b.append .cycle)
      exact ⟨ρ', hrel',
        PlaceEval.cyclicMutLoan hv hread_b' hpe'⟩
  | enterVirtualBottom hv hinner ih =>
      obtain ⟨ρ', hrel', hpe'⟩ :=
        ih (hrel.append .bot)
      exact ⟨ρ', hrel',
        PlaceEval.enterVirtualBottom hv hpe'⟩
  | @fieldTuple π₀ π₁ source component out vs index
      P₀ Q capa hv hlookup hP hinner ih =>
      obtain ⟨ρ', hrel', hpe'⟩ :=
        ih (hrel.append (.field index))
      exact ⟨ρ', hrel',
        PlaceEval.fieldTuple hv hlookup hP hpe'⟩

  | fieldAdt hv hlookup hP hinner ih =>
      obtain ⟨ρ', hrel', hpe'⟩ :=
        ih (hrel.append (.field _))
      exact ⟨ρ', hrel',
        PlaceEval.fieldAdt hv hlookup hP hpe'⟩

theorem mutBorrowReloc_out_mutBorrow
    {Ω Ω' : Env} {v_c w current : Value}
    {i : Nat} {Pi : PathElems} {ℓ k : LoanId}
    {α β α₀ : Lifetime} {α' : Option Lifetime}
    {τ_p τ : BC.Value} {source : Path}
    (hlook : Ω.lookup i = some w)
    (hreadV : MutRead w Pi v_c)
    (hwrite :
      EnvWrite Ω ⟨i, Pi⟩
        (.mutLoan true ℓ α α τ_p []) Ω')
    (hread :
      EnvRead Ω source
        (.mutBorrow k α₀ α' τ current)) :
    ∃ target current',
      MutBorrowRelocated i Pi source target ∧
      EnvRead
        (Env.consAnon
          (.mutBorrow ℓ α (some β) τ_p v_c) Ω')
        target (.mutBorrow k α₀ α' τ current') := by
  obtain ⟨j, S⟩ := source
  by_cases hj : j = i
  · subst j
    rcases Classical.em (Pi <+: S) with hprefix | hprefix
    · obtain ⟨Q, rfl⟩ := hprefix
      exact ⟨⟨0, .deref :: Q⟩, current,
        Or.inr ⟨rfl, Q, rfl, rfl⟩,
        (mutBorrowReloc_zero hlook hreadV).mpr hread⟩
    · rcases Classical.em (S <+: Pi) with
        hprefix' | hprefix'
      · obtain ⟨suffix, hPi⟩ := hprefix'
        have hsuffix : suffix ≠ [] := by
          rintro rfl
          simp only [List.append_nil] at hPi
          subst Pi
          exact hprefix List.prefix_rfl
        cases hwrite with
        | @base old out hlook' hwriteValue hΩ =>
            change Ω.lookup i = some old at hlook'
            change Write old Pi
              (.mutLoan true ℓ α α τ_p []) out at hwriteValue
            obtain rfl : w = old :=
              Option.some.inj (hlook.symm.trans hlook')
            subst hΩ
            rw [← hPi] at hwriteValue
            obtain ⟨mid, mid', hreadMid, hwriteMid,
                hwriteOuter⟩ := Write.split hwriteValue
            cases hread with
            | base hlookSource hreadSource =>
                rw [hlook] at hlookSource
                injection hlookSource with heq
                subst heq
                have heq := Read.det hreadMid hreadSource
                subst mid
                obtain ⟨Q, current', hpath, hout,
                    hwriteCurrent⟩ :=
                  hwriteMid.mutBorrow_inv hsuffix
                subst hout
                exact ⟨⟨i + 1, S⟩, current',
                  Or.inl rfl,
                  (consAnon_envRead_succ).mpr
                    (EnvRead.base
                      (Env.lookup_update_self hlook)
                      (Write.readback hwriteOuter))⟩
      · have hdisjoint :
            Path.Disjoint ⟨i, Pi⟩ ⟨i, S⟩ :=
          ⟨fun h => hprefix h.2,
            fun h => hprefix' h.2⟩
        exact ⟨⟨i + 1, S⟩, current,
          Or.inl rfl,
          (consAnon_envRead_succ).mpr
            ((EnvWrite.read_disjoint hwrite
              hdisjoint).mpr hread)⟩
  · have hdisjoint :
        Path.Disjoint ⟨i, Pi⟩ ⟨j, S⟩ :=
      ⟨fun h => hj h.1.symm, fun h => hj h.1⟩
    exact ⟨⟨j + 1, S⟩, current,
      Or.inl rfl,
      (consAnon_envRead_succ).mpr
        ((EnvWrite.read_disjoint hwrite
          hdisjoint).mpr hread)⟩

theorem mutBorrowReloc_in_mutLoan
    {Ω Ω' : Env} {v_c w : Value} {vis : Bool}
    {i : Nat} {Pi : PathElems} {ℓ k : LoanId}
    {α β α₀ α' : Lifetime} {τ_p τ_f : BC.Value}
    {τs : List BC.Value} {target : Path}
    (hlook : Ω.lookup i = some w)
    (hreadV : MutRead w Pi v_c)
    (hwrite :
      EnvWrite Ω ⟨i, Pi⟩
        (.mutLoan true ℓ α α τ_p []) Ω')
    (hread :
      EnvRead
        (Env.consAnon
          (.mutBorrow ℓ α (some β) τ_p v_c) Ω')
        target (.mutLoan vis k α₀ α' τ_f τs)) :
    (target = ⟨i + 1, Pi⟩ ∧
      k = ℓ ∧ α₀ = α ∧ α' = α ∧
      τ_f = τ_p ∧ τs = []) ∨
    (∃ source,
      MutBorrowRelocated i Pi source target ∧
      EnvRead Ω source (.mutLoan vis k α₀ α' τ_f τs)) := by
  cases hwrite with
  | @base old out hlook' hwriteValue hΩ =>
      change Ω.lookup i = some old at hlook'
      change Write old Pi
        (.mutLoan true ℓ α α τ_p []) out at hwriteValue
      obtain rfl : w = old :=
        Option.some.inj (hlook.symm.trans hlook')
      subst hΩ
      obtain ⟨pos, projs⟩ := target
      cases pos with
      | zero =>
          rw [consAnon_envRead_zero] at hread
          cases hread with
          | derefMutBorrow hv hP hinner =>
              injection hv
              subst_vars
              right
              exact ⟨⟨i, Pi ++ _⟩,
                Or.inr ⟨rfl, _, rfl, rfl⟩,
                EnvRead.base hlook
                  (hreadV.toRead.append hinner)⟩
          | base hP hv => simp at hv
          | _ => simp only [reduceCtorEq] at *
      | succ j =>
          rw [consAnon_envRead_succ] at hread
          by_cases hj : j = i
          · subst j
            cases hread with
            | base hlookTarget hinner =>
                rw [Env.lookup_update_self hlook] at hlookTarget
                injection hlookTarget with heq
                subst heq
                rcases write_read_cases hwriteValue hinner with
                  ⟨hdisjoint, hsource⟩ |
                  ⟨suffix, hprojs, hwritten⟩ |
                  ⟨suffix, hPi, hsuffix, mid,
                    hmid, hwriteMid⟩
                · right
                  exact ⟨⟨i, projs⟩, Or.inl rfl,
                    EnvRead.base hlook hsource⟩
                · cases hwritten with
                  | base hP hv =>
                      subst hP
                      simp only [List.append_nil] at hprojs
                      subst hprojs
                      injection hv
                      subst_vars
                      left
                      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
                  | _ => simp only [reduceCtorEq] at *
                · have hprefix : projs <+: Pi :=
                    ⟨suffix, hPi.symm⟩
                  have hne : projs ≠ Pi := by
                    rintro rfl
                    exact hsuffix
                      (by simpa using hPi.symm)
                  rcases write_out_descendable
                      hwriteMid hsuffix
                      (ancestor_descendable
                        hreadV hmid hprefix hne) with
                    ⟨x, hx⟩ |
                    ⟨k, δ₀, δ, τ, current, hx⟩ |
                    ⟨x, τ, hx⟩ |
                    ⟨vs, hx⟩ |
                    ⟨T_f, n?_f, cons_f, αs_f, τs_f, vs_f, hx⟩ |
                    ⟨α_f, value_f, hx⟩ | ⟨k_f, a₀_f, a_f, p_f, c_f, vis_f, b₀_f, b_f, f_f, ts_f, hx⟩
                  · simp_all
                  · simp_all
                  · simp_all
                  · simp_all
                  · simp_all
                  · simp_all
                  · cases hx
          · right
            refine ⟨⟨j, projs⟩, Or.inl rfl, ?_⟩
            cases hread with
            | base hlookTarget hinner =>
                rw [Env.lookup_update_ne
                  (fun h => hj h.symm)] at hlookTarget
                exact EnvRead.base hlookTarget hinner

theorem mutBorrowReloc_in_mutBorrow
    {Ω Ω' : Env} {v_c w current : Value}
    {i : Nat} {Pi : PathElems} {ℓ k : LoanId}
    {α β α₀ : Lifetime} {α' : Option Lifetime}
    {τ_p τ : BC.Value} {target : Path}
    (hlook : Ω.lookup i = some w)
    (hreadV : MutRead w Pi v_c)
    (hwrite :
      EnvWrite Ω ⟨i, Pi⟩
        (.mutLoan true ℓ α α τ_p []) Ω')
    (hread :
      EnvRead
        (Env.consAnon
          (.mutBorrow ℓ α (some β) τ_p v_c) Ω')
        target (.mutBorrow k α₀ α' τ current)) :
    (target = ⟨0, []⟩ ∧ k = ℓ ∧
      α₀ = α ∧ α' = some β ∧
      τ = τ_p ∧ current = v_c) ∨
    (∃ source current₀,
      MutBorrowRelocated i Pi source target ∧
      EnvRead Ω source
        (.mutBorrow k α₀ α' τ current₀)) := by
  cases hwrite with
  | @base old out hlook' hwriteValue hΩ =>
      change Ω.lookup i = some old at hlook'
      change Write old Pi
        (.mutLoan true ℓ α α τ_p []) out at hwriteValue
      obtain rfl : w = old :=
        Option.some.inj (hlook.symm.trans hlook')
      subst hΩ
      obtain ⟨pos, projs⟩ := target
      cases pos with
      | zero =>
          rw [consAnon_envRead_zero] at hread
          cases hread with
          | base hP hv =>
              subst hP
              injection hv
              subst_vars
              left
              exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
          | derefMutBorrow hv hP hinner =>
              injection hv
              subst_vars
              right
              exact ⟨⟨i, Pi ++ _⟩, current,
                Or.inr ⟨rfl, _, rfl, rfl⟩,
                EnvRead.base hlook
                  (hreadV.toRead.append hinner)⟩
          | _ => simp only [reduceCtorEq] at *
      | succ j =>
          rw [consAnon_envRead_succ] at hread
          by_cases hj : j = i
          · subst j
            right
            cases hread with
            | base hlookTarget hinner =>
                rw [Env.lookup_update_self hlook] at hlookTarget
                injection hlookTarget with heq
                subst heq
                rcases write_read_cases hwriteValue hinner with
                  ⟨hdisjoint, hsource⟩ |
                  ⟨suffix, hprojs, hwritten⟩ |
                  ⟨suffix, hPi, hsuffix, mid,
                    hmid, hwriteMid⟩
                · exact ⟨⟨i, projs⟩, current,
                    Or.inl rfl, EnvRead.base hlook hsource⟩
                · cases hwritten with
                  | base hP hv => simp at hv
                  | _ => simp only [reduceCtorEq] at *
                · have hprefix : projs <+: Pi :=
                    ⟨suffix, hPi.symm⟩
                  have hne : projs ≠ Pi := by
                    rintro rfl
                    exact hsuffix
                      (by simpa using hPi.symm)
                  rcases ancestor_descendable
                      hreadV hmid hprefix hne with
                    ⟨x, hx⟩ |
                    ⟨k₀, δ₀, δ, τ₀, current₀, hx⟩ |
                    ⟨x, τ₀, hx⟩ |
                    ⟨vs, hx⟩ |
                    ⟨T_f, n?_f, cons_f, αs_f, τs_f, vs_f, hx⟩ |
                    ⟨α_f, value_f, hx⟩ | ⟨k_f, a₀_f, a_f, p_f, c_f, vis_f, b₀_f, b_f, f_f, ts_f, hx⟩
                  · subst hx
                    cases hwriteMid with
                    | base hP hout =>
                        exact (hsuffix hP).elim
                    | _ => simp only [reduceCtorEq] at *
                  · subst hx
                    obtain ⟨Q, current', hpath, hout,
                        hwriteCurrent⟩ :=
                      hwriteMid.mutBorrow_inv hsuffix
                    injection hout
                    subst_vars
                    exact ⟨⟨i, projs⟩, current₀,
                      Or.inl rfl, EnvRead.base hlook hmid⟩
                  · subst hx
                    cases hwriteMid with
                    | base hP hout =>
                        exact (hsuffix hP).elim
                    | _ => simp only [reduceCtorEq] at *
                  · subst hx
                    cases hwriteMid with
                    | base hP hout =>
                        exact (hsuffix hP).elim
                    | _ => simp only [reduceCtorEq] at *
                  · subst hx
                    cases hwriteMid with
                    | base hP hout =>
                        exact (hsuffix hP).elim
                    | _ => simp only [reduceCtorEq] at *
                  · subst hx
                    cases hwriteMid with
                    | base hP hout =>
                        exact (hsuffix hP).elim
                    | _ => simp only [reduceCtorEq] at *
                  · subst hx
                    cases hwriteMid with
                    | base hP hout => exact (hsuffix hP).elim
                    | _ => simp only [reduceCtorEq] at *
          · right
            refine ⟨⟨j, projs⟩, current,
              Or.inl rfl, ?_⟩
            cases hread with
            | base hlookTarget hinner =>
                rw [Env.lookup_update_ne
                  (fun h => hj h.symm)] at hlookTarget
                exact EnvRead.base hlookTarget hinner

theorem mutBorrowReloc_in_simple
    {Ω Ω' : Env} {v_c w witness : Value}
    {i : Nat} {Pi : PathElems} {ℓ : LoanId}
    {α β : Lifetime} {τ_p : BC.Value} {target : Path}
    (hlook : Ω.lookup i = some w)
    (hreadV : MutRead w Pi v_c)
    (hwrite :
      EnvWrite Ω ⟨i, Pi⟩
        (.mutLoan true ℓ α α τ_p []) Ω')
    (hnd :
      (∀ x, witness ≠ .box x) ∧
      (∀ k α₀ α' τ current,
        witness ≠ .mutBorrow k α₀ α' τ current) ∧
      (∀ value τ, witness ≠ .bot value τ) ∧
      (∀ vs, witness ≠ .tuple vs) ∧
      (∀ vis k α₀ α' τ_f τs,
        witness ≠ .mutLoan vis k α₀ α' τ_f τs) ∧
      (∀ α value, witness ≠ .fakeMutLoan α value) ∧
      (∀ T n? cons αs τs vs,
        witness ≠ .adt T n? cons αs τs vs))
    (hread :
      EnvRead
        (Env.consAnon
          (.mutBorrow ℓ α (some β) τ_p v_c) Ω')
        target witness)
    (hres : ∀ k a₀ a p c vis b₀ b f ts, witness ≠ .resLoan true k a₀ a p c vis b₀ b f ts := by
      intros; simp) :
    ∃ source,
      MutBorrowRelocated i Pi source target ∧
      EnvRead Ω source witness := by
  cases hwrite with
  | @base old out hlook' hwriteValue hΩ =>
      change Ω.lookup i = some old at hlook'
      change Write old Pi
        (.mutLoan true ℓ α α τ_p []) out at hwriteValue
      obtain rfl : w = old :=
        Option.some.inj (hlook.symm.trans hlook')
      subst hΩ
      obtain ⟨pos, projs⟩ := target
      cases pos with
      | zero =>
          rw [consAnon_envRead_zero] at hread
          cases hread with
          | derefMutBorrow hv hP hinner =>
              injection hv
              subst_vars
              exact ⟨⟨i, Pi ++ _⟩,
                Or.inr ⟨rfl, _, rfl, rfl⟩,
                EnvRead.base hlook
                  (hreadV.toRead.append hinner)⟩
          | base hP hv =>
              subst hv
              exact (hnd.2.1 _ _ _ _ _ rfl).elim
          | _ => simp only [reduceCtorEq] at *
      | succ j =>
          rw [consAnon_envRead_succ] at hread
          by_cases hj : j = i
          · subst j
            cases hread with
            | base hlookTarget hinner =>
                rw [Env.lookup_update_self hlook] at hlookTarget
                injection hlookTarget with heq
                subst heq
                rcases write_read_cases hwriteValue hinner with
                  ⟨hdisjoint, hsource⟩ |
                  ⟨suffix, hprojs, hwritten⟩ |
                  ⟨suffix, hPi, hsuffix, mid,
                    hmid, hwriteMid⟩
                · exact ⟨⟨i, projs⟩, Or.inl rfl,
                    EnvRead.base hlook hsource⟩
                · cases hwritten with
                  | base hP hv =>
                      subst hv
                      exact
                        (hnd.2.2.2.2.1 _ _ _ _ _ _ rfl).elim
                  | _ => simp only [reduceCtorEq] at *
                · have hprefix : projs <+: Pi :=
                    ⟨suffix, hPi.symm⟩
                  have hne : projs ≠ Pi := by
                    rintro rfl
                    exact hsuffix
                      (by simpa using hPi.symm)
                  rcases write_out_descendable
                      hwriteMid hsuffix
                      (ancestor_descendable
                        hreadV hmid hprefix hne) with
                    ⟨x, hx⟩ |
                    ⟨k, δ₀, δ, τ, current, hx⟩ |
                    ⟨x, τ, hx⟩ |
                    ⟨vs, hx⟩ |
                    ⟨T_f, n?_f, cons_f, αs_f, τs_f, vs_f, hx⟩ |
                    ⟨α_f, value_f, hx⟩ | ⟨k_f, a₀_f, a_f, p_f, c_f, vis_f, b₀_f, b_f, f_f, ts_f, hx⟩
                  · exact (hnd.1 x hx).elim
                  · exact
                      (hnd.2.1 k δ₀ δ τ current hx).elim
                  · exact
                      (hnd.2.2.1 (some x) τ hx).elim
                  · exact
                      (hnd.2.2.2.1 vs hx).elim
                  · exact
                      (hnd.2.2.2.2.2.2 T_f n?_f cons_f αs_f τs_f
                        vs_f hx).elim
                  · exact
                      (hnd.2.2.2.2.2.1 α_f value_f hx).elim
                  · exact (hres k_f a₀_f a_f p_f c_f vis_f b₀_f b_f f_f ts_f hx).elim
          · refine ⟨⟨j, projs⟩, Or.inl rfl, ?_⟩
            cases hread with
            | base hlookTarget hinner =>
                rw [Env.lookup_update_ne
                  (fun h => hj h.symm)] at hlookTarget
                exact EnvRead.base hlookTarget hinner

private theorem read_mutLoan_leaf
    {vis : Bool} {k : LoanId} {α₀ α : Lifetime}
    {τ_f : BC.Value} {τs : List BC.Value}
    {P : PathElems} {r : Value}
    (hread : Read (.mutLoan vis k α₀ α τ_f τs) P r) :
    r = .mutLoan vis k α₀ α τ_f τs := by
  cases hread with
  | base hP hv => exact hv
  | _ => simp only [reduceCtorEq] at *

private theorem mutBorrowReloc_vacated
    {Ω Ω' : Env} {v_c w r : Value}
    {i : Nat} {Pi R : PathElems} {ℓ : LoanId}
    {α β : Lifetime} {τ_p : BC.Value}
    (hlook : Ω.lookup i = some w)
    (hwrite :
      EnvWrite Ω ⟨i, Pi⟩
        (.mutLoan true ℓ α α τ_p []) Ω')
    (hread :
      EnvRead
        (Env.consAnon
          (.mutBorrow ℓ α (some β) τ_p v_c) Ω')
        ⟨i + 1, R⟩ r)
    (hprefix : Pi <+: R) :
    r = .mutLoan true ℓ α α τ_p [] := by
  cases hwrite with
  | @base old out hlook' hwriteValue hΩ =>
      change Ω.lookup i = some old at hlook'
      change Write old Pi
        (.mutLoan true ℓ α α τ_p []) out at hwriteValue
      obtain rfl : w = old :=
        Option.some.inj (hlook.symm.trans hlook')
      subst hΩ
      rw [consAnon_envRead_succ] at hread
      cases hread with
      | base hlookTarget hinner =>
          rw [Env.lookup_update_self hlook] at hlookTarget
          injection hlookTarget with heq
          subst heq
          obtain ⟨suffix, rfl⟩ := hprefix
          obtain ⟨mid, hleft, hright⟩ := hinner.split
          have heq := Read.det hleft
            (Write.readback hwriteValue)
          subst mid
          exact read_mutLoan_leaf hright

theorem mutBorrowReloc_old_inj
    {Ω Ω' : Env} {v_c w r₀ r₁ : Value}
    {i : Nat} {Pi : PathElems} {ℓ : LoanId}
    {α β : Lifetime} {τ_p : BC.Value}
    {source target₀ target₁ : Path}
    (hlook : Ω.lookup i = some w)
    (hwrite :
      EnvWrite Ω ⟨i, Pi⟩
        (.mutLoan true ℓ α α τ_p []) Ω')
    (h₀ : MutBorrowRelocated i Pi source target₀)
    (h₁ : MutBorrowRelocated i Pi source target₁)
    (hread₀ :
      EnvRead
        (Env.consAnon
          (.mutBorrow ℓ α (some β) τ_p v_c) Ω')
        target₀ r₀)
    (hread₁ :
      EnvRead
        (Env.consAnon
          (.mutBorrow ℓ α (some β) τ_p v_c) Ω')
        target₁ r₁)
    (hnotFresh₀ :
      r₀ ≠ .mutLoan true ℓ α α τ_p [])
    (hnotFresh₁ :
      r₁ ≠ .mutLoan true ℓ α α τ_p []) :
    target₀ = target₁ := by
  obtain ⟨j, S⟩ := source
  rcases h₀ with rfl | ⟨hj₀, Q₀, hS₀, rfl⟩
  case inl =>
    rcases h₁ with rfl | ⟨hj₁, Q₁, hS₁, rfl⟩
    · rfl
    · simp only at hj₁ hS₁
      subst hj₁
      subst hS₁
      exact (hnotFresh₀
        (mutBorrowReloc_vacated hlook hwrite hread₀
          ⟨Q₁, rfl⟩)).elim
  case inr =>
    rcases h₁ with rfl | ⟨hj₁, Q₁, hS₁, rfl⟩
    · simp only at hj₀ hS₀
      subst hj₀
      subst hS₀
      exact (hnotFresh₁
        (mutBorrowReloc_vacated hlook hwrite hread₁
          ⟨Q₀, rfl⟩)).elim
    · simp only at hS₀ hS₁
      obtain rfl :=
        List.append_cancel_left (hS₀.symm.trans hS₁)
      rfl

theorem EnvRead.loanSet_subset_reloc
    {Ω : Env} {ρ : Path} {v : Value}
    (hread : EnvRead Ω ρ v) :
    v.loanSet ⊆ Ω.loanSet := by
  intro k hmem
  have hmem' : k ∈ v.loans := by
    simpa [Value.loanSet] using hmem
  cases hread with
  | base hlook hinner =>
      obtain ⟨entry, hentry, hvalue⟩ :=
        Option.map_eq_some_iff.mp hlook
      have hroot : k ∈ entry.2.loans := by
        rw [hvalue]
        exact hinner.loans_subset k hmem'
      have henv : k ∈ Ω.loans :=
        List.mem_flatMap.mpr
          ⟨entry, List.mem_of_getElem? hentry, hroot⟩
      simpa [Env.loanSet] using henv

theorem mutBorrowReloc_out_resLoan {Ω Ω' : Env} {v_c w : Value}
    {i : Nat} {Pi : PathElems} {ℓ k : LoanId} {α β : Lifetime} {τ_p : BC.Value}
    {source : Path} {res vis : Bool} {a₀ b₀ : Lifetime} {b a : Option Lifetime}
    {p f : BC.Value} {ts : List BC.Value} {c : Value}
    (hlook : Ω.lookup i = some w) (hreadV : MutRead w Pi v_c)
    (hwrite : EnvWrite Ω ⟨i, Pi⟩ (.mutLoan true ℓ α α τ_p []) Ω')
    (hread : EnvRead Ω source (.resLoan res k a₀ a p c vis b₀ b f ts)) :
    ∃ target c', MutBorrowRelocated i Pi source target ∧
      EnvRead (Env.consAnon (.mutBorrow ℓ α (some β) τ_p v_c) Ω')
        target (.resLoan res k a₀ a p c' vis b₀ b f ts) := by
  obtain ⟨j, S⟩ := source
  by_cases hj : j = i
  · subst j
    by_cases hp : Pi <+: S
    · obtain ⟨Q, rfl⟩ := hp
      exact ⟨⟨0, .deref :: Q⟩, c, .inr ⟨rfl, Q, rfl, rfl⟩,
        (mutBorrowReloc_zero hlook hreadV).mpr hread⟩
    · by_cases hq : S <+: Pi
      · obtain ⟨Q, hQ⟩ := hq
        have hn : Q ≠ [] := by
          intro he; subst Q
          simp only [List.append_nil] at hQ
          exact hp (hQ ▸ List.prefix_rfl)
        have hpath : (⟨i, Pi⟩ : Path) = (⟨i, S⟩ : Path) ++ Q :=
          congrArg (Path.mk i) hQ.symm
        rw [hpath] at hwrite
        obtain ⟨before, after, hr, hi, ho⟩ := hwrite.split
        cases hr.det hread
        have hafter : EnvRead Ω' ⟨i, S⟩ after := by
          simpa only [List.append_nil] using ho.read_append.mpr (Read.base (projs := []) rfl rfl)
        cases hi with
        | resLoan hs hP ht hi =>
            cases hs; subst after
            exact ⟨⟨i + 1, S⟩, _, .inl rfl, consAnon_envRead_succ.mpr hafter⟩
        | base hP ht => exact (hn hP).elim
        | var hs | derefBox hs | derefMutBorrow hs | deadMutBorrow hs | deadShrBorrow hs
        | cyclicMutBorrow hs | virtualMutLoan hs | fakeMutLoan hs | activatedResLoan hs
        | activatedResBorrow hs | cyclicResLoan hs | shrLoan hs | bot hs | fieldTuple hs
        | fieldAdt hs | ifThenElse hs => cases hs
      · have hd : Path.Disjoint ⟨i, Pi⟩ ⟨i, S⟩ := ⟨fun h => hp h.2, fun h => hq h.2⟩
        exact ⟨⟨i + 1, S⟩, c, .inl rfl,
          consAnon_envRead_succ.mpr ((hwrite.read_disjoint hd).mpr hread)⟩
  · have hd : Path.Disjoint ⟨i, Pi⟩ ⟨j, S⟩ := ⟨fun h => hj h.1.symm, fun h => hj h.1⟩
    exact ⟨⟨j + 1, S⟩, c, .inl rfl,
      consAnon_envRead_succ.mpr ((hwrite.read_disjoint hd).mpr hread)⟩

theorem mutBorrowReloc_in_resLoan {Ω Ω' : Env} {v_c w : Value}
    {i : Nat} {Pi : PathElems} {ℓ k : LoanId} {α β : Lifetime} {τ_p : BC.Value}
    {target : Path} {res vis : Bool} {a₀ b₀ : Lifetime} {b a : Option Lifetime}
    {p f : BC.Value} {ts : List BC.Value} {c : Value}
    (hlook : Ω.lookup i = some w) (hreadV : MutRead w Pi v_c)
    (hwrite : EnvWrite Ω ⟨i, Pi⟩ (.mutLoan true ℓ α α τ_p []) Ω')
    (hread : EnvRead (Env.consAnon (.mutBorrow ℓ α (some β) τ_p v_c) Ω')
      target (.resLoan res k a₀ a p c vis b₀ b f ts)) :
    ∃ source c₀, MutBorrowRelocated i Pi source target ∧
      EnvRead Ω source (.resLoan res k a₀ a p c₀ vis b₀ b f ts) := by
  cases hwrite with
  | @base old out hlook' hwriteValue hΩ =>
      have he : old = w := Option.some.inj (hlook'.symm.trans hlook)
      subst old; subst Ω'
      obtain ⟨pos, projs⟩ := target
      cases pos with
      | zero =>
          have hr := consAnon_envRead_zero.mp hread
          cases hr with
          | derefMutBorrow hv hP hi =>
              cases hv
              subst projs
              exact ⟨⟨i, Pi ++ _⟩, c, .inr ⟨rfl, _, rfl, rfl⟩,
                .base hlook (hreadV.toRead.append hi)⟩
          | base hp hv => cases hv
          | var hv | derefBox hv | deadMutBorrow hv | deadShrBorrow hv | cyclicMutBorrow hv
          | virtualMutLoan hv | fakeMutLoan hv | shrLoan hv | resLoan hv | cyclicResLoan hv
          | activatedResLoan hv | activatedResBorrow hv | bot hv | fieldTuple hv | fieldAdt hv
          | ifThenElse hv => cases hv
      | succ j =>
          have hr := consAnon_envRead_succ.mp hread
          by_cases hj : j = i
          · subst j
            cases hr with
            | base hlookTarget hi =>
                rw [Env.lookup_update_self hlook] at hlookTarget
                cases Option.some.inj hlookTarget
                rcases write_read_cases hwriteValue hi with ⟨hd, hs⟩ |
                  ⟨Q, hQ, hr⟩ | ⟨Q, hQ, hn, mid, hs, hw⟩
                · exact ⟨⟨i, projs⟩, c, .inl rfl, .base hlook hs⟩
                · have he := read_mutLoan_leaf hr
                  cases he
                · cases hw with
                  | resLoan hv hp ht hi =>
                      cases ht; subst mid
                      exact ⟨⟨i, projs⟩, _, .inl rfl, .base hlook hs⟩
                  | base hp ht | var hv hp ht | derefBox hv hp ht | derefMutBorrow hv hp ht
                  | deadMutBorrow hv hp ht | deadShrBorrow hv hp ht | cyclicMutBorrow hv hp ht
                  | virtualMutLoan hv hp ht | fakeMutLoan hv hp ht | activatedResLoan hv hp ht
                  | activatedResBorrow hv hp ht | cyclicResLoan hv hp ht | shrLoan hv hp ht
                  | bot hv hp ht | fieldTuple hv hg hp ht | fieldAdt hv hg hp ht
                  | ifThenElse hv hp ht => cases ht
          · refine ⟨⟨j, projs⟩, c, .inl rfl, ?_⟩
            cases hr with
            | base hlookTarget hi =>
                rw [Env.lookup_update_ne (fun h => hj h.symm)] at hlookTarget
                exact .base hlookTarget hi

/-- Relocating a justification of a cycle anchor across a fresh mutable borrow:
    the shared loan and the place evaluation from inside it relocate out, and
    the endpoint of the relocated evaluation is the anchor's relocated path. -/
private theorem mutBorrowReloc_cyclicSetJustified_aux
    {Γ : LftCtx} {Ω Ω' : Env} {v_c w anchor : Value} {i : Nat} {Pi : PathElems}
    {ℓ : LoanId} {α β : Lifetime} {τ_p : BC.Value}
    (hlook : Ω.lookup i = some w)
    (hreadV : MutRead w Pi v_c)
    (hwrite : EnvWrite Ω ⟨i, Pi⟩ (.mutLoan true ℓ α α τ_p []) Ω')
    (hnotFresh : anchor ≠ .mutLoan true ℓ α α τ_p [])
    {source π : Path} {g : Lifetime}
    (hrel : MutBorrowRelocated i Pi source π)
    (hsrc : EnvRead Ω source anchor)
    (hnew : EnvRead (Env.consAnon (.mutBorrow ℓ α (some β) τ_p v_c) Ω') π anchor)
    (hjust : ∃ (π' : Path) (ℓ' : LoanId) (g' : Lifetime) (v' : Value) (P : Projs) (w : Value),
      EnvRead Ω π' (.shrLoan true ℓ' (some g') v') ∧
      BC.LftLe Γ (some g) (some g') ∧ BC.LftLive Γ g' ∧
      PlaceEval Γ Ω (π' ++ [PathElem.loan]) v' P (.deref g) w source) :
    ∃ (π' : Path) (ℓ' : LoanId) (g' : Lifetime) (v' : Value) (P : Projs) (w : Value),
      EnvRead (Env.consAnon (.mutBorrow ℓ α (some β) τ_p v_c) Ω') π'
        (.shrLoan true ℓ' (some g') v') ∧
      BC.LftLe Γ (some g) (some g') ∧ BC.LftLive Γ g' ∧
      PlaceEval Γ (Env.consAnon (.mutBorrow ℓ α (some β) τ_p v_c) Ω')
        (π' ++ [PathElem.loan]) v' P (.deref g) w π := by
  obtain ⟨π', ℓ', g', v', P, w', hl, hle, hlive, hp⟩ := hjust
  obtain ⟨π'', hrel', hl'⟩ := mutBorrowReloc_out_simple (β := β) hlook hreadV hwrite
    ⟨by simp, by simp, by simp, by simp, by simp, by simp⟩ hl
  obtain ⟨ρ', hrelρ, hp'⟩ :=
    PlaceEval.mutBorrowReloc_out hlook hreadV hwrite (hrel'.append .loan) hp
  have hinner : EnvRead Ω (π' ++ [PathElem.loan]) v' :=
    hl.append (Read.shrLoan rfl rfl (.base rfl rfl))
  have hw : w' = anchor := EnvRead.det (hp.read_endpoint hinner) hsrc
  subst hw
  have hinner' : EnvRead (Env.consAnon (.mutBorrow ℓ α (some β) τ_p v_c) Ω')
      (π'' ++ [PathElem.loan]) v' :=
    hl'.append (Read.shrLoan rfl rfl (.base rfl rfl))
  have hρ : ρ' = π :=
    mutBorrowReloc_old_inj hlook hwrite hrelρ hrel (hp'.read_endpoint hinner') hnew
      hnotFresh hnotFresh
  subst hρ
  exact ⟨π'', ℓ', g', v', P, w', hl', hle, hlive, hp'⟩

/-- Creating a fresh mutable borrow preserves `Env.CyclicSetJustified`. -/
private theorem mutBorrowReloc_cyclicSetJustified
    {Γ : LftCtx} {Ω Ω' : Env} {v_c w : Value} {i : Nat} {Pi : PathElems}
    {ℓ : LoanId} {α β : Lifetime} {τ_p : BC.Value}
    (hlook : Ω.lookup i = some w)
    (hreadV : MutRead w Pi v_c)
    (hwrite : EnvWrite Ω ⟨i, Pi⟩ (.mutLoan true ℓ α α τ_p []) Ω')
    (h : Env.CyclicSetJustified Γ Ω) :
    Env.CyclicSetJustified Γ (Env.consAnon (.mutBorrow ℓ α (some β) τ_p v_c) Ω') := by
  constructor
  · intro π vis k Α_c γ τ_f τs g hr hg hlive
    obtain ⟨source, hrel, hsrc⟩ := mutBorrowReloc_in_simple hlook hreadV hwrite
      ⟨by simp, by simp, by simp, by simp, by simp, by simp, by simp⟩ hr
    exact mutBorrowReloc_cyclicSetJustified_aux hlook hreadV hwrite (by simp) hrel hsrc hr
      (h.1 hsrc hg hlive)
  · intro π k Α_c β₀ γ τ_f τ_p' τs g hr hg hlive
    obtain ⟨source, hrel, hsrc⟩ := mutBorrowReloc_in_simple hlook hreadV hwrite
      ⟨by simp, by simp, by simp, by simp, by simp, by simp, by simp⟩ hr
    exact mutBorrowReloc_cyclicSetJustified_aux hlook hreadV hwrite (by simp) hrel hsrc hr
      (h.2 hsrc hg hlive)

/-- Creating a fresh mutable borrow preserves `Env.CyclicSetComplete`: reads
    and walks of the new environment come back to the source one. -/
private theorem mutBorrowReloc_cyclicSetComplete
    {Γ : LftCtx} {Ω Ω' : Env} {v_c w : Value} {i : Nat} {Pi : PathElems}
    {ℓ : LoanId} {α β : Lifetime} {τ_p : BC.Value}
    (hlook : Ω.lookup i = some w)
    (hreadV : MutRead w Pi v_c)
    (hwrite : EnvWrite Ω ⟨i, Pi⟩ (.mutLoan true ℓ α α τ_p []) Ω')
    (hloanU : ∀ {π π' : Path} {ℓ : LoanId} {v v' : Value},
      EnvRead Ω π v → EnvRead Ω π' v' →
      v.loanId = some ℓ → v'.loanId = some ℓ → π' = π)
    (hborrowU : ∀ {π π' : Path} {ℓ : LoanId} {v v' : Value},
      EnvRead Ω π v → EnvRead Ω π' v' →
      v.mutBorrowId = some ℓ → v'.mutBorrowId = some ℓ → π' = π)
    (h : Env.CyclicSetComplete Γ Ω) :
    Env.CyclicSetComplete Γ (Env.consAnon (.mutBorrow ℓ α (some β) τ_p v_c) Ω') :=
  h.mapEnvRelUnique (fun source target => MutBorrowRelocated i Pi source target)
    hloanU hborrowU (fun e hrel => hrel.append e)
    (fun hr => mutBorrowReloc_in_simple hlook hreadV hwrite
      ⟨by simp, by simp, by simp, by simp, by simp, by simp, by simp⟩ hr)
    (fun hr => mutBorrowReloc_in_simple hlook hreadV hwrite
      ⟨by simp, by simp, by simp, by simp, by simp, by simp, by simp⟩ hr)
    (fun hr => mutBorrowReloc_in_simple hlook hreadV hwrite
      ⟨by simp, by simp, by simp, by simp, by simp, by simp, by simp⟩ hr)
    (fun hr => mutBorrowReloc_in_simple hlook hreadV hwrite
      ⟨by simp, by simp, by simp, by simp, by simp, by simp, by simp⟩ hr)
    (fun hr => mutBorrowReloc_in_simple hlook hreadV hwrite
      ⟨by simp, by simp, by simp, by simp, by simp, by simp, by simp⟩ hr)

theorem wf_mutBorrow_relocate {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω Ω' : Env}
    {v_c : Value} {i : Nat} {Pi : PathElems}
    {ℓ : LoanId} {α β : Lifetime}
    {τ_p τ_c : BC.Value}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω)
    (hto : v_c.toBC = τ_c)
    (hwfτ : BC.Value.AllValidLifetimes Γ τ_p)
    (hcompat : BC.Compat D τ_p τ_c)
    (hα : LftLive Γ α)
    (hβ : LftLive Γ β)
    (hαβ : LftGe Γ (some α) (some β))
    (hfresh : Ω.FreshLoan ℓ)
    (hwrite :
      EnvWrite Ω ⟨i, Pi⟩
        (.mutLoan true ℓ α α τ_p []) Ω')
    (hpath : Env.UnfoldedPath Ω ⟨i, Pi⟩)
    (hmut : Env.MutablePath Ω ⟨i, Pi⟩ v_c) :
    PathElem.bot ∉ Pi →
    WellFormedVal D Δ Γ
      (.mutBorrow ℓ α (some β) τ_p v_c) Ω' := by
  intro hnoBot
  cases hwrite with
  | @base old out hlook hwriteValue hΩ =>
          have hreadV := place_mut_read hmut hlook
          change Write old Pi
            (.mutLoan true ℓ α α τ_p []) out at hwriteValue
          subst hΩ
          obtain ⟨binding, hget⟩ :
              ∃ binding,
                Ω.bindings[i]? = some (binding, old) := by
            have hlookup := hlook
            unfold Env.lookup at hlookup
            rcases hentry : Ω.bindings[i]? with
              _ | ⟨binding, value⟩
            · rw [hentry] at hlookup
              simp at hlookup
            · rw [hentry] at hlookup
              simp only [Option.map_some] at hlookup
              injection hlookup with hvalue
              subst value
              exact ⟨binding, rfl⟩
          have hwfOld : old.WellFormed D Δ Γ ∅ :=
            hwf.bindingsWf (binding, old)
              (List.mem_of_getElem? hget)
          have halOld : old.AllValidLifetimes Γ :=
            hwf.allLive (binding, old)
              (List.mem_of_getElem? hget)
          have hwfCurrent : v_c.WellFormed D Δ Γ ∅ :=
            hwfOld.mutRead hreadV
          have halCurrent : v_c.AllValidLifetimes Γ :=
            Value.AllValidLifetimes.read halOld hreadV.toRead
          have hwfτp : BC.Value.WellFormed D Δ.toBC τ_p :=
            (BC.Compat.wellFormed_iff hwf.declsWf hcompat).mpr
              (hto ▸ hwfCurrent.toBC)
          have hwfLoan :
              (Value.mutLoan true ℓ α α τ_p []).WellFormed D Δ Γ ∅ := by
            /- The created loan is visible (`ML true`), so the hidden-loan
               deadness conjunct of `Value.WellFormed` is vacuous. -/
            exact ⟨BC.LftLe.refl rfl, by simp, by trivial, hwfτp, by simp⟩
          have halLoan :
              Value.AllValidLifetimes Γ
                (.mutLoan true ℓ α α τ_p []) := by
            exact ⟨hα, hα, hwfτ, by simp⟩
          have hshape :
              (Value.mutLoan true ℓ α α τ_p []).toBC.shape =
                v_c.toBC.shape := by
            rw [hto]
            simpa only [Value.toBC, latestFuture,
              BC.Value.shape] using
              hcompat.toShape
          have hwfOut : out.WellFormed D Δ Γ ∅ :=
            hwfOld.write_pres hwriteValue hreadV
              hwfLoan hshape hnoBot (hpath old hlook)
          have halOut : out.AllValidLifetimes Γ :=
            Value.AllValidLifetimes.write halOld hwriteValue halLoan
          have hwfHead :
              Value.WellFormed D Δ Γ ∅
                (.mutBorrow ℓ α (some β) τ_p v_c) := by
            exact ⟨hαβ,
              (by simpa only [CompatType, hto] using BC.Compat.symm hcompat),
              by simpa using hwfCurrent, hwfτp⟩
          have halHead :
              Value.AllValidLifetimes Γ
                (.mutBorrow ℓ α (some β) τ_p v_c) := by
            exact ⟨hα, by simpa [BC.LftLiveOpt] using hβ,
              hwfτ, halCurrent⟩
          have hfreshSet : ℓ ∉ Ω.loanSet := by
            unfold Env.FreshLoan at hfresh
            simpa [Env.loanSet] using hfresh
          have hloanMem : ∀ {r : Value} {k : LoanId},
              r.loanId = some k → k ∈ r.loanSet := by
            intro r k hid
            rcases Value.loanId_eq_some_iff.mp hid with
              ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ |
                ⟨_, _, _, rfl⟩ | ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩ |
                ⟨_, _, _, _, _, _, _, rfl⟩
            · simp [Value.loanSet, Value.loans]
            · simp [Value.loanSet, Value.loans]
            · simp [Value.loanSet, Value.loans]
            · simp [Value.loanSet, Value.loans]
            · simp [Value.loanSet, Value.loans]
          have hborrowMem : ∀ {r : Value} {k : LoanId},
              r.mutBorrowId = some k → k ∈ r.loanSet := by
            intro r k hid
            rcases Value.mutBorrowId_eq_some_iff.mp hid with
              ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ |
              ⟨_, _, _, _, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, _, rfl⟩
            · simp [Value.loanSet, Value.loans]
            · simp [Value.loanSet, Value.loans]
            · simp [Value.loanSet, Value.loans]
            · simp [Value.loanSet, Value.loans]
          /- Every loan reachable after the relocation is either the freshly
             written mutable loan or the relocation of a loan of `Ω`. The
             cyclic and shared cases are `simple`: no path enters them. -/
          have loanSplit : ∀ {ρ : Path} {r : Value} {k : LoanId},
              EnvRead
                (Env.consAnon
                  (.mutBorrow ℓ α (some β) τ_p v_c)
                  (Ω.update i out)) ρ r →
              r.loanId = some k →
              (ρ = ⟨i + 1, Pi⟩ ∧ k = ℓ) ∨
              (∃ source before,
                MutBorrowRelocated i Pi source ρ ∧
                EnvRead Ω source before ∧ before.loanId = some k) := by
            intro ρ r k hread hid
            rcases Value.loanId_eq_some_iff.mp hid with
              ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ |
                ⟨_, _, _, rfl⟩ | ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩ |
                ⟨_, _, _, _, _, _, _, rfl⟩
            · rcases mutBorrowReloc_in_mutLoan
                  hlook hreadV
                  (EnvWrite.base hlook hwriteValue rfl)
                  hread with
                ⟨hpath, hk, _, _, _, _⟩ |
                ⟨source, hrel, hsource⟩
              · exact Or.inl ⟨hpath, hk⟩
              · exact Or.inr ⟨source, _, hrel, hsource, rfl⟩
            · obtain ⟨source, hrel, hsource⟩ :=
                mutBorrowReloc_in_simple hlook hreadV
                  (EnvWrite.base hlook hwriteValue rfl)
                  ⟨by simp, by simp, by simp, by simp, by simp,
                    by simp, by simp⟩ hread
              exact Or.inr ⟨source, _, hrel, hsource, rfl⟩
            · obtain ⟨source, hrel, hsource⟩ :=
                mutBorrowReloc_in_simple hlook hreadV
                  (EnvWrite.base hlook hwriteValue rfl)
                  ⟨by simp, by simp, by simp, by simp, by simp,
                    by simp, by simp⟩ hread
              exact Or.inr ⟨source, _, hrel, hsource, rfl⟩
            · obtain ⟨source, c₀, hrel, hsource⟩ := mutBorrowReloc_in_resLoan hlook hreadV
                (EnvWrite.base hlook hwriteValue rfl) hread
              exact Or.inr ⟨source, _, hrel, hsource, rfl⟩
            · obtain ⟨source, hrel, hsource⟩ :=
                mutBorrowReloc_in_simple hlook hreadV
                  (EnvWrite.base hlook hwriteValue rfl)
                  ⟨by simp, by simp, by simp, by simp, by simp,
                    by simp, by simp⟩ hread
              exact Or.inr ⟨source, _, hrel, hsource, rfl⟩
          /- Dually for mutable borrows: an ordinary borrow may have had its
             current value rewritten, so only its identifier is preserved. -/
          have borrowSplit : ∀ {ρ : Path} {r : Value} {k : LoanId},
              EnvRead
                (Env.consAnon
                  (.mutBorrow ℓ α (some β) τ_p v_c)
                  (Ω.update i out)) ρ r →
              r.mutBorrowId = some k →
              (ρ = ⟨0, []⟩ ∧ k = ℓ) ∨
              (∃ source r₀,
                MutBorrowRelocated i Pi source ρ ∧
                EnvRead Ω source r₀ ∧
                r₀.mutBorrowId = some k) := by
            intro ρ r k hread hid
            rcases Value.mutBorrowId_eq_some_iff.mp hid with
              ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ |
              ⟨_, _, _, _, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, _, rfl⟩
            · rcases mutBorrowReloc_in_mutBorrow
                  hlook hreadV
                  (EnvWrite.base hlook hwriteValue rfl)
                  hread with
                ⟨hpath, hk, _, _, _, _⟩ |
                ⟨source, current₀, hrel, hsource⟩
              · exact Or.inl ⟨hpath, hk⟩
              · exact Or.inr ⟨source, _, hrel, hsource, rfl⟩
            · obtain ⟨source, hrel, hsource⟩ :=
                mutBorrowReloc_in_simple hlook hreadV
                  (EnvWrite.base hlook hwriteValue rfl)
                  ⟨by simp, by simp, by simp, by simp, by simp,
                    by simp, by simp⟩ hread
              exact Or.inr ⟨source, _, hrel, hsource, rfl⟩
            · obtain ⟨source, hrel, hsource⟩ :=
                mutBorrowReloc_in_simple hlook hreadV
                  (EnvWrite.base hlook hwriteValue rfl)
                  ⟨by simp, by simp, by simp, by simp, by simp, by simp, by simp⟩ hread
              exact Or.inr ⟨source, _, hrel, hsource, rfl⟩
            · obtain ⟨source, hrel, hsource⟩ :=
                mutBorrowReloc_in_simple hlook hreadV
                  (EnvWrite.base hlook hwriteValue rfl)
                  ⟨by simp, by simp, by simp, by simp, by simp, by simp, by simp⟩ hread
              exact Or.inr ⟨source, _, hrel, hsource, rfl⟩
          let target :=
            Env.consAnon
              (.mutBorrow ℓ α (some β) τ_p v_c)
              (Ω.update i out)
          refine {
            declsWf := hwf.declsWf
            tyVarsWf := hwf.tyVarsWf
            bindingsWf := ?_
            mlToMb := ?_
            mbToMl := ?_
            cmlToCmb := ?_
            cmbToCml := ?_
            rlToRb := ?_
            rbToRl := ?_
            crlToCrb := ?_
            crbToCrl := ?_
            loanUnique := ?_
            borrowUnique := ?_
            sbToSl := ?_
            cyclicSetJustified :=
              mutBorrowReloc_cyclicSetJustified hlook hreadV
                (EnvWrite.base hlook hwriteValue rfl) hwf.cyclicSetJustified'
            cyclicSetComplete :=
              mutBorrowReloc_cyclicSetComplete hlook hreadV
                (EnvWrite.base hlook hwriteValue rfl) hwf.loanUnique hwf.borrowUnique
                hwf.cyclicSetComplete'
            symbolicAgreement := fun hr hr' => by
              obtain ⟨ρ₀, hrel₀, hr₀⟩ := mutBorrowReloc_in_simple hlook hreadV
                (EnvWrite.base hlook hwriteValue rfl) (by simp) hr
              obtain ⟨ρ₁, hrel₁, hr₁⟩ := mutBorrowReloc_in_simple hlook hreadV
                (EnvWrite.base hlook hwriteValue rfl) (by simp) hr'
              exact hwf.symbolicAgreement hr₀ hr₁
            symbolicConditionalAgreement := fun hr hr' => by
              obtain ⟨ρ₀, hrel₀, hr₀⟩ := mutBorrowReloc_in_simple hlook hreadV
                (EnvWrite.base hlook hwriteValue rfl) (by simp) hr
              obtain ⟨ρ₁, hrel₁, hr₁⟩ := mutBorrowReloc_in_simple hlook hreadV
                (EnvWrite.base hlook hwriteValue rfl) (by simp) hr'
              exact hwf.symbolicConditionalAgreement hr₀ hr₁
            conditionalAgreement := fun hr hr' => by
              obtain ⟨ρ₀, hrel₀, hr₀⟩ := mutBorrowReloc_in_simple hlook hreadV
                (EnvWrite.base hlook hwriteValue rfl) (by simp) hr
              obtain ⟨ρ₁, hrel₁, hr₁⟩ := mutBorrowReloc_in_simple hlook hreadV
                (EnvWrite.base hlook hwriteValue rfl) (by simp) hr'
              exact hwf.conditionalAgreement hr₀ hr₁
            allLive := ?_
          }
          · intro entry hmem
            simp only [Env.bindings_consAnon, List.mem_cons] at hmem
            rcases hmem with rfl | hmem
            · exact hwfHead
            · exact update_forall (P := fun w => w.WellFormed D Δ Γ ∅)
                hget hwf.bindingsWf hwfOut entry hmem
          · intro π_l vis k α_l₀ α_l τ_f τs hloan
            rcases mutBorrowReloc_in_mutLoan
                hlook hreadV
                (EnvWrite.base hlook hwriteValue rfl)
                hloan with
              ⟨hpath, hk, hα₀, hαl, hτf, hτs⟩ |
              ⟨source_l, hrel_l, hloanSource⟩
            · subst π_l
              subst k
              subst α_l₀
              subst α_l
              subst τ_f
              subst τs
              refine ⟨⟨0, []⟩, α, some β, τ_p, v_c,
                ?_, ?_⟩
              · exact EnvRead.base
                  (consAnon_lookup_zero _ _)
                  (Read.base rfl rfl)
              · exact ⟨rfl, BC.Subtype.refl rfl⟩
            · obtain ⟨source_b, α_b₀, α_b, τ_b,
                current, hborrowSource,
                hrelated⟩ := hwf.mlToMb hloanSource
              obtain ⟨π_b, current', hrel_b, hborrow⟩ :=
                mutBorrowReloc_out_mutBorrow
                  hlook hreadV
                  (EnvWrite.base hlook hwriteValue rfl)
                  hborrowSource
              exact ⟨π_b, α_b₀, α_b, τ_b, current',
                hborrow, hrelated⟩
          · intro π_b k α_b₀ α_b τ_b current hborrow
            rcases mutBorrowReloc_in_mutBorrow
                hlook hreadV
                (EnvWrite.base hlook hwriteValue rfl)
                hborrow with
              ⟨hpath, hk, hα₀, hαb, hτb, hcurrent⟩ |
              ⟨source_b, current₀, hrel_b,
                hborrowSource⟩
            · subst π_b
              subst k
              subst α_b₀
              subst α_b
              subst τ_b
              subst current
              refine ⟨⟨i + 1, Pi⟩, true, α, α, τ_p, [],
                ?_, ?_⟩
              · exact (consAnon_envRead_succ).mpr
                  (EnvRead.base
                    (Env.lookup_update_self hlook)
                    (Write.readback hwriteValue))
              · exact ⟨rfl, BC.Subtype.refl rfl⟩
            · obtain ⟨source_l, vis, α_l₀, α_l, τ_f, τs,
                hloanSource, hrelated⟩ :=
                hwf.mbToMl hborrowSource
              obtain ⟨π_l, hrel_l, hloan⟩ :=
                mutBorrowReloc_out_simple
                  hlook hreadV
                  (EnvWrite.base hlook hwriteValue rfl)
                  ⟨by simp, by simp, by simp, by simp, by simp⟩
                  hloanSource
              exact ⟨π_l, vis, α_l₀, α_l, τ_f, τs,
                hloan, hrelated⟩
          · -- cmlToCmb
            intro π_l vis k Α_c α_c τ_f τs hloan
            obtain ⟨source_l, hrel_l, hloanSource⟩ :=
              mutBorrowReloc_in_simple hlook hreadV
                (EnvWrite.base hlook hwriteValue rfl)
                ⟨by simp, by simp, by simp, by simp, by simp,
                  by simp, by simp⟩ hloan
            obtain ⟨source_b, γ, σ_p, σ_c, w_c,
                hborrowSource, hty⟩ :=
              hwf.cmlToCmb hloanSource
            obtain ⟨π_b, hrel_b, hborrow⟩ :=
              mutBorrowReloc_out_simple hlook hreadV
                (EnvWrite.base hlook hwriteValue rfl)
                ⟨by simp, by simp, by simp, by simp, by simp,
                  by simp⟩ hborrowSource
            exact ⟨π_b, γ, σ_p, σ_c, w_c, hborrow, hty⟩
          · -- cmbToCml
            intro π_b k Α_c γ σ_p σ_c w_c hborrow
            obtain ⟨source_b, hrel_b, hborrowSource⟩ :=
              mutBorrowReloc_in_simple hlook hreadV
                (EnvWrite.base hlook hwriteValue rfl)
                ⟨by simp, by simp, by simp, by simp, by simp,
                  by simp, by simp⟩ hborrow
            obtain ⟨source_l, vis, α_c, τ_f, τs,
                hloanSource, hty⟩ :=
              hwf.cmbToCml hborrowSource
            obtain ⟨π_l, hrel_l, hloan⟩ :=
              mutBorrowReloc_out_simple hlook hreadV
                (EnvWrite.base hlook hwriteValue rfl)
                ⟨by simp, by simp, by simp, by simp, by simp,
                  by simp⟩ hloanSource
            exact ⟨π_l, vis, α_c, τ_f, τs, hloan, hty⟩
          · intro π res vis k α₀ β₀ β_l α_l p f ts c hr
            obtain ⟨π₀, c₀, hrel, hr₀⟩ := mutBorrowReloc_in_resLoan hlook hreadV
              (EnvWrite.base hlook hwriteValue rfl) hr
            obtain ⟨π_b, res_b, α_b, β_b, p_b, f_b, ts_b, hb, hp, hf⟩ := hwf.rlToRb hr₀
            obtain ⟨π_b', hrel_b, hb'⟩ := mutBorrowReloc_out_simple hlook hreadV
              (EnvWrite.base hlook hwriteValue rfl)
              ⟨by simp, by simp, by simp, by simp, by simp, by simp⟩ hb
            exact ⟨π_b', res_b, α_b, β_b, p_b, f_b, ts_b, hb', hp, hf⟩
          · intro π res_b k α₀ α_b β₀ β_b p f ts hr
            obtain ⟨π₀, hrel, hr₀⟩ := mutBorrowReloc_in_simple hlook hreadV
              (EnvWrite.base hlook hwriteValue rfl)
              ⟨by simp, by simp, by simp, by simp, by simp, by simp, by simp⟩ hr
            obtain ⟨π_l, res, vis, α_l, β_l, p_l, f_l, ts_l, c, hl, hp, hf⟩ := hwf.rbToRl hr₀
            obtain ⟨π_l', c', hrel_l, hl'⟩ := mutBorrowReloc_out_resLoan hlook hreadV
              (EnvWrite.base hlook hwriteValue rfl) hl
            exact ⟨π_l', res, vis, α_l, β_l, p_l, f_l, ts_l, c', hl', hp, hf⟩
          · intro π vis k Α_c β₀ β_l f ts c hr
            obtain ⟨π₀, hrel, hr₀⟩ := mutBorrowReloc_in_simple hlook hreadV
              (EnvWrite.base hlook hwriteValue rfl)
              ⟨by simp, by simp, by simp, by simp, by simp, by simp, by simp⟩ hr
            obtain ⟨π_b, β_b, f_b, p, ts_b, hb, ht, hf⟩ := hwf.crlToCrb hr₀
            obtain ⟨π_b', hrel_b, hb'⟩ := mutBorrowReloc_out_simple hlook hreadV
              (EnvWrite.base hlook hwriteValue rfl)
              ⟨by simp, by simp, by simp, by simp, by simp, by simp⟩ hb
            exact ⟨π_b', β_b, f_b, p, ts_b, hb', ht, hf⟩
          · intro π k Α_c β₀ β_b f p ts hr
            obtain ⟨π₀, hrel, hr₀⟩ := mutBorrowReloc_in_simple hlook hreadV
              (EnvWrite.base hlook hwriteValue rfl)
              ⟨by simp, by simp, by simp, by simp, by simp, by simp, by simp⟩ hr
            obtain ⟨π_l, vis, β_l, f_l, ts_l, c, hl, ht, hf⟩ := hwf.crbToCrl hr₀
            obtain ⟨π_l', hrel_l, hl'⟩ := mutBorrowReloc_out_simple hlook hreadV
              (EnvWrite.base hlook hwriteValue rfl)
              ⟨by simp, by simp, by simp, by simp, by simp, by simp⟩ hl
            exact ⟨π_l', vis, β_l, f_l, ts_l, c, hl', ht, hf⟩
          · -- loanUnique
            intro π₀ π₁ k r₀ r₁ hread₀ hread₁ hid₀ hid₁
            rcases loanSplit hread₀ hid₀ with
              ⟨hpath₀, rfl⟩ | ⟨source₀, before₀, hrel₀, hsource₀, hid'₀⟩
            · rcases loanSplit hread₁ hid₁ with
                ⟨hpath₁, _⟩ | ⟨source₁, before₁, hrel₁, hsource₁, hid'₁⟩
              · rw [hpath₀, hpath₁]
              · exact absurd
                  (hsource₁.loanSet_subset_reloc (hloanMem hid'₁))
                  hfreshSet
            · rcases loanSplit hread₁ hid₁ with
                ⟨hpath₁, rfl⟩ | ⟨source₁, before₁, hrel₁, hsource₁, hid'₁⟩
              · exact absurd
                  (hsource₀.loanSet_subset_reloc (hloanMem hid'₀))
                  hfreshSet
              · have hne : k ≠ ℓ := by
                  intro hk
                  subst hk
                  exact hfreshSet
                    (hsource₀.loanSet_subset_reloc (hloanMem hid'₀))
                have heq := hwf.loanUnique hsource₀ hsource₁ hid'₀ hid'₁
                subst heq
                exact (mutBorrowReloc_old_inj hlook
                  (EnvWrite.base hlook hwriteValue rfl)
                  hrel₀ hrel₁ hread₀ hread₁
                  (by
                    rintro rfl
                    simp only [Value.loanId,
                      Option.some.injEq] at hid₀
                    exact hne hid₀.symm)
                  (by
                    rintro rfl
                    simp only [Value.loanId,
                      Option.some.injEq] at hid₁
                    exact hne hid₁.symm)).symm
          · -- borrowUnique
            intro π₀ π₁ k r₀ r₁ hread₀ hread₁ hid₀ hid₁
            rcases borrowSplit hread₀ hid₀ with
              ⟨hpath₀, rfl⟩ | ⟨source₀, w₀, hrel₀, hsource₀, hw₀⟩
            · rcases borrowSplit hread₁ hid₁ with
                ⟨hpath₁, _⟩ | ⟨source₁, w₁, hrel₁, hsource₁, hw₁⟩
              · rw [hpath₀, hpath₁]
              · exact absurd
                  (hsource₁.loanSet_subset_reloc (hborrowMem hw₁))
                  hfreshSet
            · rcases borrowSplit hread₁ hid₁ with
                ⟨hpath₁, rfl⟩ | ⟨source₁, w₁, hrel₁, hsource₁, hw₁⟩
              · exact absurd
                  (hsource₀.loanSet_subset_reloc (hborrowMem hw₀))
                  hfreshSet
              · have heq := hwf.borrowUnique hsource₀ hsource₁ hw₀ hw₁
                subst heq
                exact (mutBorrowReloc_old_inj hlook
                  (EnvWrite.base hlook hwriteValue rfl)
                  hrel₀ hrel₁ hread₀ hread₁
                  (by
                    rintro rfl
                    simp [Value.mutBorrowId] at hid₀)
                  (by
                    rintro rfl
                    simp [Value.mutBorrowId] at hid₁)).symm
          · intro π_b k α₀ τ₀ α' τ hborrow
            obtain ⟨source_b, hrel_b, hborrowSource⟩ :=
              mutBorrowReloc_in_simple
                hlook hreadV
                (EnvWrite.base hlook hwriteValue rfl)
                ⟨by simp, by simp, by simp, by simp,
                  by simp⟩ hborrow
            obtain ⟨source_l, vis, γ, v_l, hloanSource, hle, hshared⟩ :=
              hwf.sbToSl hborrowSource
            obtain ⟨π_l, -, hloan⟩ :=
              mutBorrowReloc_out_simple
                hlook hreadV
                (EnvWrite.base hlook hwriteValue rfl)
                ⟨by simp, by simp, by simp, by simp, by simp⟩
                hloanSource
            exact ⟨π_l, vis, γ, v_l, hloan, hle, hshared⟩
          · intro entry hmem
            simp only [Env.bindings_consAnon, List.mem_cons] at hmem
            rcases hmem with rfl | hmem
            · exact halHead
            · exact update_forall hget hwf.allLive
                halOut entry hmem

end BorrowCheck.LLBCA

end
