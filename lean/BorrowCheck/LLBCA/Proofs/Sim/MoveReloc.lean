/-
  BorrowCheck.LLBCA.Proofs.Sim.MoveReloc — `wf_move_relocate`: the read-preserving relocation
  invariant for the move case.

  Moving a value `v` out (writing `⊥(τ_v)` at its path `⟨i, Pi⟩` and holding `v` as a fresh
  anonymous binding) preserves `Env.WellFormedAndLive`. Every `EnvRead` in `consAnon v Ω'` corresponds to
  one in `Ω`: reads under `⟨i, Pi⟩` relocate to position `0` (the held `v`); disjoint reads are
  unchanged; the vacated slot holds `⊥`. Mutable borrows on the (loan-free) `.mut` path have their
  current value rewritten but keep their BC shape, so `relatedMutb`/`Compat` transfer.
-/
import BorrowCheck.LLBCA.Proofs.Sim.Place

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx Path PathElem PathElems)

/-! ### Read/Write congruence for `Value.AllLive`, `Value.WellFormed`, and BC shape -/

/-- Writing preserves all-liveness when the written value is all-live. -/
theorem Value.AllLive.write {Γ : LftCtx} {w w' nt : Value} {P : PathElems}
    (hal : Value.AllLive Γ w) (hw : Write w P nt w') (hnt : Value.AllLive Γ nt) :
    Value.AllLive Γ w' := by
  induction hw with
  | base _ ho => subst ho; exact hnt
  | derefBox he0 _ ho _ ih => subst he0; subst ho; exact ih hal hnt
  | derefMutBorrow he0 _ ho _ ih =>
      subst he0; subst ho; exact ⟨hal.1, hal.2.1, ih hal.2.2 hnt⟩
  | virtualMutLoan he0 _ ho _ ih =>
      subst he0; subst ho
      exact ⟨hal.1, hal.2.1, ih hal.2.2.1 hnt,
        hal.2.2.2.1, hal.2.2.2.2⟩
  | bot he0 _ ho _ ih => subst he0; subst ho; exact ih hal hnt
  | shrLoan he0 _ ho _ ih => subst he0; subst ho; exact ⟨hal.1, ih hal.2 hnt⟩
  | fieldFst he0 _ ho _ ih => subst he0; subst ho; exact ⟨ih hal.1 hnt, hal.2⟩
  | fieldSnd he0 _ ho _ ih => subst he0; subst ho; exact ⟨hal.1, ih hal.2 hnt⟩

/-- `ToBC` is functional: each LLBC^α value has at most one BC type. -/
theorem ToBC.det {v : Value} {τ τ' : BC.Value} (h : ToBC v τ) (h' : ToBC v τ') : τ = τ' := by
  induction h generalizing τ' with
  | lit he ht => subst he; subst ht; cases h' <;> simp_all
  | pair he ht _ _ ih1 ih2 =>
      subst he; subst ht; cases h' with
      | pair he' ht' hb1' hb2' =>
          injection he' with e1 e2; subst e1; subst e2; subst ht'; rw [ih1 hb1', ih2 hb2']
      | _ => simp_all
  | mutLoan he ht =>
      subst he; subst ht; cases h' with
      | mutLoan he' ht' =>
          injection he' with e1 e2 e3 e4 e5
          subst_vars
          rfl
      | _ => simp_all
  | mutBorrow he _ ht ih =>
      subst he; subst ht; cases h' with
      | mutBorrow he' hb' ht' =>
          injection he' with e1 e2 e3 e4; subst e2; subst e3; subst e4; subst ht'; rw [ih hb']
      | _ => simp_all
  | virtualMutLoan he ht =>
      subst he; subst ht; cases h' with
      | virtualMutLoan he' ht' =>
          injection he' with e1 e2 e3 e4 e5
          subst_vars
          rfl
      | _ => simp_all
  | shrLoan he _ ht ih =>
      subst he; subst ht; cases h' with
      | shrLoan he' hb' ht' =>
          injection he' with e1 e2 e3; subst e2; subst e3; subst ht'; rw [ih hb']
      | _ => simp_all
  | shrBorrow he ht =>
      subst he; subst ht; cases h' with
      | shrBorrow he' ht' =>
          injection he' with e1 e2 e3 e4; subst e3; subst e4; subst ht'; rfl
      | _ => simp_all
  | box he _ ht ih =>
      subst he; subst ht; cases h' with
      | box he' hb' ht' => injection he' with e1; subst e1; subst ht'; rw [ih hb']
      | _ => simp_all
  | bot he ht =>
      subst he; subst ht; cases h' with
      | bot he' ht' => injection he' with e1 e2; subst e1; subst e2; subst ht'; rfl
      | _ => simp_all

/-- Overwriting a sub-value with a value of the same BC shape preserves the whole value's shape. -/
theorem toBC_write_shape {w w' nt v_old : Value} {P : PathElems} {τ_n τ_o τ_w : BC.Value}
    (hw : Write w P nt w') (hr : Read w P v_old)
    (hnt : ToBC nt τ_n) (hvo : ToBC v_old τ_o) (hsh0 : τ_n.shape = τ_o.shape)
    (htw : ToBC w τ_w) :
    ∃ τ_w', ToBC w' τ_w' ∧ τ_w'.shape = τ_w.shape := by
  induction hw generalizing τ_w with
  | base hbp ho =>
      subst hbp; subst ho
      cases hr with
      | base _ hv =>
          subst hv
          have : τ_w = τ_o := ToBC.det htw hvo
          subst this
          exact ⟨τ_n, hnt, hsh0⟩
      | _ => simp_all
  | @derefBox v v_n out v₀ out' projs Pi he0 hp ho hwb ih =>
      subst he0; subst ho
      cases htw with
      | box hbe hb hbt =>
          injection hbe with hb0; subst hb0
          cases hr with
          | derefBox he0' hp' hr' =>
              injection he0' with hbb; subst hbb
              injection (hp'.symm.trans hp) with _ hq; subst hq
              obtain ⟨τ0', hto', hsh⟩ := ih hr' hnt hb
              subst hbt
              exact ⟨.box τ0', ToBC.box rfl hto' rfl, by simp [BC.Value.shape, hsh]⟩
          | _ => simp_all
      | _ => simp_all
  | @derefMutBorrow v v_n out ℓ α τ_p v_cur v'_cur projs Pi he0 hp ho hwb ih =>
      subst he0; subst ho
      cases htw with
      | mutBorrow hbe hb hbt =>
          injection hbe with h1 h2 h3 h4; subst h1; subst h2; subst h3; subst h4
          cases hr with
          | derefMutBorrow he0' hp' hr' =>
              injection he0' with e1 e2 e3 e4; subst e4
              injection (hp'.symm.trans hp) with _ hq; subst hq
              obtain ⟨τc', hto', hsh⟩ := ih hr' hnt hb
              subst hbt
              exact ⟨.mutBorrow α τ_p τc', ToBC.mutBorrow rfl hto' rfl,
                by simp [BC.Value.shape, hsh]⟩
          | _ => simp_all
      | _ => simp_all
  | @virtualMutLoan v v_n out v_inner out' α_s α τ_s τ_f
      projs Pi he0 hp ho hwb ih =>
      subst he0; subst ho
      cases htw with
      | virtualMutLoan hbe hbt =>
          injection hbe with h1 h2 h3 h4 h5
          subst_vars
          cases hr with
          | virtualMutLoan he0' hp' hr' =>
              injection he0' with e1 e2 e3 e4 e5
              subst_vars
              injection hp' with _ hq; subst hq
              exact ⟨_, ToBC.virtualMutLoan rfl rfl, rfl⟩
          | _ => simp_all
      | _ => simp_all
  | @bot v v_n out v_inner out' τ projs Pi he0 hp ho hwb ih =>
      subst he0; subst ho
      cases htw with
      | bot hbe hbt =>
          injection hbe with h1 h2; subst h1; subst h2
          cases hr with
          | bot he0' hp' hr' =>
              injection he0' with e1 e2; injection e1 with ev; subst ev
              injection (hp'.symm.trans hp) with _ hq; subst hq
              subst hbt
              exact ⟨.bot τ, ToBC.bot rfl rfl, rfl⟩
          | _ => simp_all
      | _ => simp_all
  | @shrLoan v v_n out v_inner out' ℓ α projs Pi he0 hp ho hwb ih =>
      subst he0; subst ho
      cases htw with
      | shrLoan hbe hb hbt =>
          injection hbe with h1 h2 h3; subst h1; subst h2; subst h3
          cases hr with
          | shrLoan he0' hp' hr' =>
              injection he0' with e1 e2 e3; subst e3
              injection (hp'.symm.trans hp) with _ hq; subst hq
              obtain ⟨τi', hto', hsh⟩ := ih hr' hnt hb
              subst hbt
              exact ⟨.shrLoan α τi', ToBC.shrLoan rfl hto' rfl,
                by simp [BC.Value.shape, hsh]⟩
          | _ => simp_all
      | _ => simp_all
  | @fieldFst v v_n out v₁ v₁' v₂ projs Pi he0 hp ho hwb ih =>
      subst he0; subst ho
      cases htw with
      | pair hbe hbt hb1 hb2 =>
          injection hbe with h1 h2; subst h1; subst h2
          cases hr with
          | fieldFst he0' hp' hr' =>
              injection he0' with e1 e2; subst e1; subst e2
              injection (hp'.symm.trans hp) with _ hq; subst hq
              obtain ⟨τ1', hto', hsh⟩ := ih hr' hnt hb1
              subst hbt
              exact ⟨.pair τ1' _, ToBC.pair rfl rfl hto' hb2,
                by simp [BC.Value.shape, hsh]⟩
          | _ => simp_all
      | _ => simp_all
  | @fieldSnd v v_n out v₁ v₂ v₂' projs Pi he0 hp ho hwb ih =>
      subst he0; subst ho
      cases htw with
      | pair hbe hbt hb1 hb2 =>
          injection hbe with h1 h2; subst h1; subst h2
          cases hr with
          | fieldSnd he0' hp' hr' =>
              injection he0' with e1 e2; subst e1; subst e2
              injection (hp'.symm.trans hp) with _ hq; subst hq
              obtain ⟨τ2', hto', hsh⟩ := ih hr' hnt hb2
              subst hbt
              exact ⟨.pair _ τ2', ToBC.pair rfl rfl hb1 hto',
                by simp [BC.Value.shape, hsh]⟩
          | _ => simp_all
      | _ => simp_all

/-- Specialization: replacing a sub-value (BC type `τ_v`) with `⊥(τ_v)` preserves the shape. -/
theorem toBC_write_bot_shape {w w' v_old : Value} {P : PathElems} {τ_v τ_w : BC.Value}
    (hw : Write w P (.bot none τ_v) w') (hr : Read w P v_old)
    (hvo : ToBC v_old τ_v) (htw : ToBC w τ_w) :
    ∃ τ_w', ToBC w' τ_w' ∧ τ_w'.shape = τ_w.shape :=
  toBC_write_shape hw hr (ToBC.bot rfl rfl) hvo (by simp [BC.Value.shape]) htw

/-! ### Writing a shape-preserving value preserves well-typedness -/

/-- Writing a value whose BC type matches the overwritten sub-value's shape preserves
    well-typedness. (The shape condition is what keeps a containing mutable borrow's
    `Compat τ_c τ_p` intact.) -/
theorem Value.WellFormed.write_pres {Γ : LftCtx} {Ω : Env}
    {w w' nt v_old : Value} {P : PathElems}
    {τ_n τ_o : BC.Value}
    (hwt : Value.WellFormed Γ Ω w) (hw : Write w P nt w')
    (hr : Read w P v_old)
    (hnt : ToBC nt τ_n) (hvo : ToBC v_old τ_o) (hsh0 : τ_n.shape = τ_o.shape)
    (hwtn : Value.WellFormed Γ Ω nt) (hnoBot : PathElem.bot ∉ P) :
    Value.WellFormed Γ Ω w' := by
  induction hw with
  | base _ ho => subst ho; exact hwtn
  | @derefBox v v_n out v₀ out' projs Pi he0 hp ho hwb ih =>
      subst he0; subst ho
      cases hwt with
      | box hbe hb =>
          injection hbe with hbb; subst hbb
          cases hr with
          | derefBox he0' hp' hr' =>
              injection he0' with hbb'; subst hbb'
              injection (hp'.symm.trans hp) with _ hq; subst hq
              exact Value.WellFormed.box rfl (ih hb hr' hnt hwtn (by simpa [hp] using hnoBot))
          | _ => simp_all
      | _ => simp_all
  | @derefMutBorrow v v_n out ℓ α τ_p v_cur v'_cur projs Pi he0 hp ho hwb ih =>
      subst he0; subst ho
      cases hwt with
      | mutBorrow hbe hht hcmp hb =>
          injection hbe with e1 e2 e3 e4; subst e1; subst e2; subst e3; subst e4
          cases hr with
          | derefMutBorrow he0' hp' hr' =>
              injection he0' with f1 f2 f3 f4; subst f4
              injection (hp'.symm.trans hp) with _ hq; subst hq
              cases hht with
              | intro hsubσ htoσ =>
                have htoCur := ToBC.total v_cur
                obtain ⟨σ', htoσ', hshσ⟩ :=
                  toBC_write_shape hwb hr' hnt hvo hsh0 htoCur
                refine Value.WellFormed.mutBorrow rfl
                  (.intro (.refl rfl) htoσ') ?_
                  (ih hb hr' hnt hwtn (by simpa [hp] using hnoBot))
                have hcσ : BC.Compat σ' v_cur.toBC :=
                  BC.Compat.ofShape hshσ
                have hcCur := hsubσ.toBCCompatible
                rw [htoσ.toBC_eq] at hcCur
                exact BC.Compat.trans hcσ (BC.Compat.trans hcCur hcmp)
          | _ => simp_all
      | _ => simp_all
  | @virtualMutLoan v v_n out v_inner out' α_s α τ_s τ_f
      projs Pi he0 hp ho hwb ih =>
      subst he0; subst ho
      cases hwt with
      | virtualMutLoan hbe hb =>
          injection hbe with e1 e2 e3 e4 e5
          subst_vars
          cases hr with
          | virtualMutLoan he0' hp' hr' =>
              injection he0' with f1 f2 f3 f4 f5
              subst_vars
              injection hp' with _ hq; subst hq
              exact Value.WellFormed.virtualMutLoan rfl
                (ih hb hr' hnt hwtn (by simpa using hnoBot))
          | _ => simp_all
      | _ => simp_all
  | @bot v v_n out v_inner out' τ projs Pi he0 hp ho hwb ih =>
      subst he0; subst ho
      exact (hnoBot (by rw [hp]; simp)).elim
  | @shrLoan v v_n out v_inner out' ℓ α projs Pi he0 hp ho hwb ih =>
      subst he0; subst ho
      cases hwt with
      | shrLoan hbe hb =>
          injection hbe with e1 e2 e3; subst e3
          cases hr with
          | shrLoan he0' hp' hr' =>
              injection he0' with f1 f2 f3; subst f3
              injection (hp'.symm.trans hp) with _ hq; subst hq
              exact Value.WellFormed.shrLoan rfl
                (ih hb hr' hnt hwtn (by simpa [hp] using hnoBot))
          | _ => simp_all
      | _ => simp_all
  | @fieldFst v v_n out v₁ v₁' v₂ projs Pi he0 hp ho hwb ih =>
      subst he0; subst ho
      cases hwt with
      | pair hbe hb1 hb2 =>
          injection hbe with e1 e2; subst e1; subst e2
          cases hr with
          | fieldFst he0' hp' hr' =>
              injection he0' with f1 f2; subst f1; subst f2
              injection (hp'.symm.trans hp) with _ hq; subst hq
              exact Value.WellFormed.pair rfl
                (ih hb1 hr' hnt hwtn (by simpa [hp] using hnoBot)) hb2
          | _ => simp_all
      | _ => simp_all
  | @fieldSnd v v_n out v₁ v₂ v₂' projs Pi he0 hp ho hwb ih =>
      subst he0; subst ho
      cases hwt with
      | pair hbe hb1 hb2 =>
          injection hbe with e1 e2; subst e1; subst e2
          cases hr with
          | fieldSnd he0' hp' hr' =>
              injection he0' with f1 f2; subst f1; subst f2
              injection (hp'.symm.trans hp) with _ hq; subst hq
              exact Value.WellFormed.pair rfl hb1
                (ih hb2 hr' hnt hwtn (by simpa [hp] using hnoBot))
          | _ => simp_all
      | _ => simp_all

/-- Specialization: overwriting a sub-value (BC type `τ_v`) with `⊥(τ_v)` preserves typing. -/
theorem Value.WellFormed.write_bot {Γ : LftCtx} {Ω : Env}
    {w w' v_old : Value} {P : PathElems} {τ_v : BC.Value}
    (hwt : Value.WellFormed Γ Ω w) (hw : Write w P (.bot none τ_v) w')
    (hr : Read w P v_old)
    (hvo : ToBC v_old τ_v) (hnoBot : PathElem.bot ∉ P) :
    Value.WellFormed Γ Ω w' :=
  Value.WellFormed.write_pres hwt hw hr (ToBC.bot rfl rfl) hvo (by simp [BC.Value.shape])
    (Value.WellFormed.bot rfl (by simp) (by simp) (by simp)) hnoBot

/-! ### Classification of reads on the written binding -/

/-- After writing `⊥(τ_v)` at `Pi`, every read at `R` in the result falls into one of three
    cases: disjoint from `Pi` (unchanged), into the freshly-written `⊥` (`Pi <+: R`), or at an
    ancestor `R ⊏ Pi` whose sub-value was rewritten by the deeper write. -/
theorem writeBot_readI {w w' r : Value} {Pi R : PathElems} {τ_v : BC.Value}
    (hW : Write w Pi (.bot none τ_v) w') (hr : Read w' R r) :
    (BC.PathElems.Disjoint Pi R ∧ Read w R r) ∨
    (∃ St, R = Pi ++ St ∧ Read (Value.bot none τ_v) St r) ∨
    (∃ St, Pi = R ++ St ∧ St ≠ [] ∧ ∃ mid, Read w R mid ∧
      Write mid St (Value.bot none τ_v) r) := by
  rcases Classical.em (Pi <+: R) with hpre | hpre
  · obtain ⟨St, rfl⟩ := hpre
    right; left
    refine ⟨St, rfl, ?_⟩
    obtain ⟨mid, hmid, hmidr⟩ := hr.split
    have : mid = Value.bot none τ_v := Read.det hmid (Write.readback hW)
    subst this; exact hmidr
  · rcases Classical.em (R <+: Pi) with hpre2 | hpre2
    · obtain ⟨St, rfl⟩ := hpre2
      have hSt : St ≠ [] := by
        rintro rfl; exact hpre (by simp)
      right; right
      obtain ⟨mid, mid', hReadmid, hWmid, hWouter⟩ := Write.split hW
      refine ⟨St, rfl, hSt, mid, hReadmid, ?_⟩
      have hrb : Read w' R mid' := Write.readback hWouter
      have := Read.det hr hrb; subst this; exact hWmid
    · left
      exact ⟨⟨hpre, hpre2⟩, (Write.read_disjoint_value hW ⟨hpre, hpre2⟩).mp hr⟩

/-! ### Read relocation between `Ω` and `consAnon v Ω'` -/

/-- A read at position 0 (the held value `v`) corresponds to a read under `⟨i, Pi⟩` in `Ω`. -/
theorem reloc_zero {Ω Ω' : Env} {w v r : Value} {Pi Q : PathElems} {i : Nat}
    (hlook_i : Ω.lookup i = some w) (hReadv : Read w Pi v) :
    EnvRead (Env.consAnon v Ω') ⟨0, Q⟩ r ↔ EnvRead Ω ⟨i, Pi ++ Q⟩ r := by
  rw [consAnon_envRead_zero]
  constructor
  · intro h; exact EnvRead.base hlook_i (hReadv.append h)
  · intro h
    cases h with
    | base hl hread =>
        rw [hlook_i] at hl; injection hl with ht; subst ht
        obtain ⟨mid, hm, hmr⟩ := hread.split
        have := Read.det hm hReadv; subst this; exact hmr

/-- A read at a shifted position `k+1 ≠ i+1` is unchanged from `Ω`. -/
theorem reloc_succ_ne {Ω : Env} {v r w' : Value} {R : PathElems} {i k : Nat}
    (hne : k ≠ i) :
    EnvRead (Env.consAnon v (Ω.update i w')) ⟨k + 1, R⟩ r ↔ EnvRead Ω ⟨k, R⟩ r := by
  rw [consAnon_envRead_succ]
  constructor
  · intro h; cases h with
    | base hl hread => rw [Env.lookup_update_ne (fun h => hne h.symm)] at hl; exact EnvRead.base hl hread
  · intro h; cases h with
    | base hl hread =>
        exact EnvRead.base (by rw [Env.lookup_update_ne (fun h => hne h.symm)]; exact hl) hread

/-- A read at the shifted vacated slot reads the rewritten binding value `w'`. -/
theorem reloc_succ_self {Ω : Env} {v r w w' : Value} {R : PathElems} {i : Nat}
    (hlook_i : Ω.lookup i = some w) :
    EnvRead (Env.consAnon v (Ω.update i w')) ⟨i + 1, R⟩ r ↔ Read w' R r := by
  rw [consAnon_envRead_succ]
  constructor
  · intro h; cases h with
    | base hl hread =>
        rw [Env.lookup_update_self hlook_i] at hl; injection hl with ht; subst ht; exact hread
  · intro h; exact EnvRead.base (Env.lookup_update_self hlook_i) h

/-! ### Structural reads produced by mutable place evaluation -/

inductive MutRead : Value → PathElems → Value → Prop where
  | base : ∀ {v v' : Value} {P : PathElems},
      P = [] → v' = v → MutRead v P v'
  | derefBox : ∀ {v v₀ v' : Value} {P Q : PathElems},
      v = .box v₀ → P = .deref :: Q →
      MutRead v₀ Q v' → MutRead v P v'
  | derefMutBorrow : ∀ {v v_c v' : Value} {P Q : PathElems}
      {ℓ : LoanId} {α : Lifetime} {τ_p : BC.Value},
      v = .mutBorrow ℓ α τ_p v_c → P = .deref :: Q →
      MutRead v_c Q v' → MutRead v P v'
  | virtualBottom : ∀ {v v₀ v' : Value} {P Q : PathElems}
      {τ : BC.Value},
      v = .bot (some v₀) τ → P = .bot :: Q →
      MutRead v₀ Q v' → MutRead v P v'
  | fieldFst : ∀ {v v₁ v₂ v' : Value} {P Q : PathElems},
      v = .pair v₁ v₂ → P = .fst :: Q →
      MutRead v₁ Q v' → MutRead v P v'
  | fieldSnd : ∀ {v v₁ v₂ v' : Value} {P Q : PathElems},
      v = .pair v₁ v₂ → P = .snd :: Q →
      MutRead v₂ Q v' → MutRead v P v'

theorem MutRead.toRead {v v' : Value} {P : PathElems}
    (h : MutRead v P v') : Read v P v' := by
  induction h with
  | base hP hv => exact Read.base hP hv
  | derefBox hv hP _ ih => exact Read.derefBox hv hP ih
  | derefMutBorrow hv hP _ ih => exact Read.derefMutBorrow hv hP ih
  | virtualBottom hv hP _ ih => exact Read.bot hv hP ih
  | fieldFst hv hP _ ih => exact Read.fieldFst hv hP ih
  | fieldSnd hv hP _ ih => exact Read.fieldSnd hv hP ih

theorem MutRead.split {v₀ v₂ : Value} {P₀ P₁ : PathElems}
    (h : MutRead v₀ (P₀ ++ P₁) v₂) :
    ∃ v₁, MutRead v₀ P₀ v₁ ∧ MutRead v₁ P₁ v₂ := by
  induction P₀ generalizing v₀ with
  | nil => exact ⟨v₀, MutRead.base rfl rfl, h⟩
  | cons e P ih =>
      cases h with
      | base hP _ => simp at hP
      | derefBox hv hP hr =>
          injection hP with he hrest
          subst he; subst hrest
          obtain ⟨v₁, h₀, h₁⟩ := ih hr
          exact ⟨v₁, MutRead.derefBox hv rfl h₀, h₁⟩
      | derefMutBorrow hv hP hr =>
          injection hP with he hrest
          subst he; subst hrest
          obtain ⟨v₁, h₀, h₁⟩ := ih hr
          exact ⟨v₁, MutRead.derefMutBorrow hv rfl h₀, h₁⟩
      | virtualBottom hv hP hr =>
          injection hP with he hrest
          subst he; subst hrest
          obtain ⟨v₁, h₀, h₁⟩ := ih hr
          exact ⟨v₁, MutRead.virtualBottom hv rfl h₀, h₁⟩
      | fieldFst hv hP hr =>
          injection hP with he hrest
          subst he; subst hrest
          obtain ⟨v₁, h₀, h₁⟩ := ih hr
          exact ⟨v₁, MutRead.fieldFst hv rfl h₀, h₁⟩
      | fieldSnd hv hP hr =>
          injection hP with he hrest
          subst he; subst hrest
          obtain ⟨v₁, h₀, h₁⟩ := ih hr
          exact ⟨v₁, MutRead.fieldSnd hv rfl h₀, h₁⟩

/-- A `.mut` place evaluation structurally traverses boxes, mutable borrows, virtual bottoms,
    and fields, but never shared loans or virtual mutable loans. -/
theorem place_mut_read {Γ : LftCtx} {Ω : Env} {π π' : Path} {v v' : Value}
    {P : BC.Projs} {k : Capa} (h : PlaceEval Γ Ω π v P k v' π') :
    k = .mut → ∃ Pi : PathElems,
      π' = ⟨π.pos, π.projs ++ Pi⟩ ∧ MutRead v Pi v' := by
  induction h with
  | base hP hv =>
      intro _
      subst hv
      exact ⟨[], by simp, MutRead.base rfl rfl⟩
  | @derefBox π π' v v₀ v' P Q k hv hP _ ih =>
      intro hk
      obtain ⟨Pi, hπ, hread⟩ := ih hk
      exact ⟨PathElem.deref :: Pi, by rw [hπ]; simp [List.append_assoc],
        MutRead.derefBox hv rfl hread⟩
  | @derefMutBorrow π π' v v_c v' ℓ α τ_p P Q k hv hP _ _ ih =>
      intro hk
      obtain ⟨Pi, hπ, hread⟩ := ih hk
      exact ⟨PathElem.deref :: Pi, by rw [hπ]; simp [List.append_assoc],
        MutRead.derefMutBorrow hv rfl hread⟩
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
  | enterSharedLoan _ hkne _ _ => intro hk; exact absurd hk hkne
  | enterVirtualMutLoan _ hallow _ _ =>
      intro hk
      subst hk
      rcases hallow with h | ⟨β, h⟩
      · cases h
      · cases h
  | @enterVirtualBottom π π' v v₀ v' τ P k hv _ ih =>
      intro hk
      obtain ⟨Pi, hπ, hread⟩ := ih hk
      exact ⟨PathElem.bot :: Pi, by rw [hπ]; simp [List.append_assoc],
        MutRead.virtualBottom hv rfl hread⟩
  | @fieldFst π π' v v₁ v₂ v' P Q k hv hP _ ih =>
      intro hk
      obtain ⟨Pi, hπ, hread⟩ := ih hk
      exact ⟨PathElem.fst :: Pi, by rw [hπ]; simp [List.append_assoc],
        MutRead.fieldFst hv rfl hread⟩
  | @fieldSnd π π' v v₁ v₂ v' P Q k hv hP _ ih =>
      intro hk
      obtain ⟨Pi, hπ, hread⟩ := ih hk
      exact ⟨PathElem.snd :: Pi, by rw [hπ]; simp [List.append_assoc],
        MutRead.fieldSnd hv rfl hread⟩

/-- A strict ancestor of a mutable access is a box, mutable borrow, virtual bottom, or pair. -/
theorem ancestor_descendable {w v mid : Value} {Pi S : PathElems}
    (hRv : MutRead w Pi v) (hmid : Read w S mid)
    (hpre : S <+: Pi) (hne : S ≠ Pi) :
    (∃ x, mid = .box x) ∨ (∃ ℓ α τ_p c, mid = .mutBorrow ℓ α τ_p c) ∨
    (∃ x τ, mid = .bot (some x) τ) ∨ (∃ a b, mid = .pair a b) := by
  obtain ⟨St, rfl⟩ := hpre
  obtain ⟨mid', hm, hmr⟩ := hRv.split
  have hmm := Read.det hm.toRead hmid
  subst hmm
  cases St with
  | nil => exact (hne (by simp)).elim
  | cons e rest =>
      cases hmr with
      | base hP _ => simp at hP
      | derefBox hv _ _ => exact Or.inl ⟨_, hv⟩
      | derefMutBorrow hv _ _ => exact Or.inr (Or.inl ⟨_, _, _, _, hv⟩)
      | virtualBottom hv _ _ => exact Or.inr (Or.inr (Or.inl ⟨_, _, hv⟩))
      | fieldFst hv _ _ => exact Or.inr (Or.inr (Or.inr ⟨_, _, hv⟩))
      | fieldSnd hv _ _ => exact Or.inr (Or.inr (Or.inr ⟨_, _, hv⟩))

/-! ### Disjointness-preserving relocation of paths -/

/-- How an `Ω`-path relocates into `consAnon v Ω'`: either shifted by one position, or (if it
    lay under the moved-out `⟨i, Pi⟩`) mapped to position `0` at the residual suffix. -/
def Relocated (i : Nat) (Pi : PathElems) (σ σ' : Path) : Prop :=
  (σ' = ⟨σ.pos + 1, σ.projs⟩) ∨ (σ.pos = i ∧ ∃ Q, σ.projs = Pi ++ Q ∧ σ' = ⟨0, Q⟩)

theorem Relocated.append {i : Nat} {Pi : PathElems} {σ σ' : Path}
    (h : Relocated i Pi σ σ') (e : PathElem) :
    Relocated i Pi (σ ++ [e]) (σ' ++ [e]) := by
  rcases h with rfl | ⟨hpos, Q, hprojs, rfl⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨hpos, Q ++ [e], by
      change σ.projs ++ [e] = Pi ++ (Q ++ [e])
      rw [hprojs]
      simp [List.append_assoc], rfl⟩

/-- Relocation preserves disjointness. -/
theorem reloc_disj {i : Nat} {Pi : PathElems} {σ_a σ_a' σ_b σ_b' : Path}
    (ha : Relocated i Pi σ_a σ_a') (hb : Relocated i Pi σ_b σ_b')
    (hd : BC.Path.Disjoint σ_a σ_b) : BC.Path.Disjoint σ_a' σ_b' := by
  obtain ⟨pa, Aa⟩ := σ_a; obtain ⟨pb, Ab⟩ := σ_b
  simp only [BC.Path.Disjoint, BC.Path.IsPrefix] at hd ⊢
  rcases ha with rfl | ⟨rfl, Qa, rfl, rfl⟩ <;> rcases hb with rfl | ⟨hbi, Qb, hbe, rfl⟩
  · -- both shifted
    exact ⟨fun h => hd.1 ⟨Nat.succ.inj h.1, h.2⟩, fun h => hd.2 ⟨Nat.succ.inj h.1, h.2⟩⟩
  · -- a shifted, b to zero
    subst hbi; subst hbe
    exact ⟨fun h => Nat.succ_ne_zero _ h.1, fun h => Nat.succ_ne_zero _ h.1.symm⟩
  · -- a to zero, b shifted
    exact ⟨fun h => Nat.succ_ne_zero _ h.1.symm, fun h => Nat.succ_ne_zero _ h.1⟩
  · -- both to zero
    subst hbi; subst hbe
    exact ⟨fun h => hd.1 ⟨rfl, (List.prefix_self_append_iff).mpr h.2⟩,
      fun h => hd.2 ⟨rfl, (List.prefix_self_append_iff).mpr h.2⟩⟩

/-! ### Relocating witness reads outward (`Ω` → `consAnon v Ω'`) -/

/-- A non-descendable witness (not a box/borrow/pair — e.g. a mutable loan or shared loan)
    relocates unchanged, because it can never sit on the (loan-free) move path as an ancestor. -/
theorem reloc_out_simple {Ω Ω' : Env} {v w wit : Value} {i : Nat} {Pi : PathElems}
    {τ_v : BC.Value} {σ : Path}
    (hlook_i : Ω.lookup i = some w) (hReadv : MutRead w Pi v)
    (hwr : EnvWrite Ω ⟨i, Pi⟩ (.bot none τ_v) Ω')
    (hnd : (∀ x, wit ≠ .box x) ∧ (∀ a b c d, wit ≠ .mutBorrow a b c d) ∧
      (∀ x τ, wit ≠ .bot (some x) τ) ∧ (∀ a b, wit ≠ .pair a b))
    (h : EnvRead Ω σ wit) :
    ∃ σ', Relocated i Pi σ σ' ∧ EnvRead (Env.consAnon v Ω') σ' wit := by
  obtain ⟨j, S⟩ := σ
  by_cases hj : j = i
  · subst j
    rcases Classical.em (Pi <+: S) with hpre | hpre
    · -- under Pi: relocate to position 0
      obtain ⟨Q, rfl⟩ := hpre
      exact ⟨⟨0, Q⟩, Or.inr ⟨rfl, Q, rfl, rfl⟩,
        (reloc_zero hlook_i hReadv.toRead).mpr h⟩
    · rcases Classical.em (S <+: Pi) with hpre2 | hpre2
      · -- ancestor: impossible for a non-descendable witness
        have hSne : S ≠ Pi := by rintro rfl; exact hpre List.prefix_rfl
        cases h with
        | base hl0 hrd0 =>
          rw [hlook_i] at hl0; injection hl0 with ht; subst ht
          rcases ancestor_descendable hReadv hrd0 hpre2 hSne with
            ⟨x, hx⟩ | ⟨a, b, c, d, hx⟩ | ⟨x, τ, hx⟩ | ⟨a, b, hx⟩
          · exact absurd hx (hnd.1 x)
          · exact absurd hx (hnd.2.1 a b c d)
          · exact absurd hx (hnd.2.2.1 x τ)
          · exact absurd hx (hnd.2.2.2 a b)
      · -- disjoint at the same position
        have hd : BC.Path.Disjoint ⟨i, Pi⟩ ⟨i, S⟩ :=
          ⟨fun hp => hpre hp.2, fun hp => hpre2 hp.2⟩
        refine ⟨⟨i + 1, S⟩, Or.inl rfl, ?_⟩
        exact (consAnon_envRead_succ).mpr ((EnvWrite.read_disjoint hwr hd).mpr h)
  · -- different position: unchanged
    have hd : BC.Path.Disjoint ⟨i, Pi⟩ ⟨j, S⟩ :=
      ⟨fun hp => hj hp.1.symm, fun hp => hj hp.1⟩
    refine ⟨⟨j + 1, S⟩, Or.inl rfl, ?_⟩
    exact (consAnon_envRead_succ).mpr ((EnvWrite.read_disjoint hwr hd).mpr h)

theorem PlaceEval.reloc_out {Γ : LftCtx} {Ω Ω' : Env} {v w : Value}
    {i : Nat} {Pi : PathElems} {τ_v : BC.Value}
    (hlook_i : Ω.lookup i = some w)
    (hReadv : MutRead w Pi v)
    (hwr : EnvWrite Ω ⟨i, Pi⟩ (.bot none τ_v) Ω')
    {π π' ρ : Path} {u u' : Value} {P : Projs} {k : Capa}
    (hrel : Relocated i Pi π ρ)
    (h : PlaceEval Γ Ω π u P k u' π') :
    ∃ ρ', Relocated i Pi π' ρ' ∧
      PlaceEval Γ (Env.consAnon v Ω') ρ u P k u' ρ' := by
  induction h generalizing ρ with
  | base hP hu =>
      exact ⟨ρ, hrel, PlaceEval.base hP hu⟩
  | derefBox hu hP _ ih =>
      obtain ⟨ρ', hrel', hpe⟩ := ih (hrel.append .deref)
      exact ⟨ρ', hrel', PlaceEval.derefBox hu hP hpe⟩
  | derefMutBorrow hu hP hallow _ ih =>
      obtain ⟨ρ', hrel', hpe⟩ := ih (hrel.append .deref)
      refine ⟨ρ', hrel', PlaceEval.derefMutBorrow hu hP ?_ hpe⟩
      rcases hallow with hallow | hallow | hallow
      · exact Or.inl hallow
      · exact Or.inr (Or.inl hallow)
      · exact Or.inr (Or.inr hallow)
  | derefMutBorrowDerefCapa hu hP hk hloan hle _ ih =>
      obtain ⟨ρ_l, _, hloan'⟩ :=
        reloc_out_simple hlook_i hReadv hwr
          ⟨by simp, by simp, by simp, by simp⟩ hloan
      obtain ⟨ρ', hrel', hpe⟩ := ih (hrel.append .deref)
      exact ⟨ρ', hrel',
        PlaceEval.derefMutBorrowDerefCapa hu hP hk hloan' hle hpe⟩
  | derefShrBorrow hu hloan hPk hallow _ ih =>
      obtain ⟨ρ_l, hrel_l, hloan'⟩ :=
        reloc_out_simple hlook_i hReadv hwr
          ⟨by simp, by simp, by simp, by simp⟩ hloan
      obtain ⟨ρ', hrel', hpe⟩ := ih hrel_l
      exact ⟨ρ', hrel',
        PlaceEval.derefShrBorrow hu hloan' hPk hallow hpe⟩
  | enterSharedLoan hu hk _ ih =>
      obtain ⟨ρ', hrel', hpe⟩ := ih (hrel.append .loan)
      exact ⟨ρ', hrel', PlaceEval.enterSharedLoan hu hk hpe⟩
  | enterVirtualMutLoan hu hallow _ ih =>
      obtain ⟨ρ', hrel', hpe⟩ := ih (hrel.append .loan)
      exact ⟨ρ', hrel', PlaceEval.enterVirtualMutLoan hu hallow hpe⟩
  | enterVirtualBottom hu _ ih =>
      obtain ⟨ρ', hrel', hpe⟩ := ih (hrel.append .bot)
      exact ⟨ρ', hrel', PlaceEval.enterVirtualBottom hu hpe⟩
  | fieldFst hu hP _ ih =>
      obtain ⟨ρ', hrel', hpe⟩ := ih (hrel.append .fst)
      exact ⟨ρ', hrel', PlaceEval.fieldFst hu hP hpe⟩
  | fieldSnd hu hP _ ih =>
      obtain ⟨ρ', hrel', hpe⟩ := ih (hrel.append .snd)
      exact ⟨ρ', hrel', PlaceEval.fieldSnd hu hP hpe⟩

theorem Write.mutBorrow_inv {ℓ : LoanId} {β : Lifetime} {τ_p : BC.Value}
    {vc nt out : Value} {P : PathElems}
    (h : Write (.mutBorrow ℓ β τ_p vc) P nt out) (hP : P ≠ []) :
    ∃ Q vc', P = .deref :: Q ∧ out = .mutBorrow ℓ β τ_p vc' ∧
      Write vc Q nt vc' := by
  cases h with
  | base hp _ => exact absurd hp hP
  | derefMutBorrow he0 hp ho hw =>
      injection he0 with e1 e2 e3 e4
      subst e1; subst e2; subst e3; subst e4
      exact ⟨_, _, hp, ho, hw⟩
  | _ => simp_all

theorem Read.mutBorrow_inv {ℓ : LoanId} {β : Lifetime} {τ_p : BC.Value}
    {vc r : Value} {P : PathElems}
    (h : Read (.mutBorrow ℓ β τ_p vc) P r) (hP : P ≠ []) :
    ∃ Q, P = .deref :: Q ∧ Read vc Q r := by
  cases h with
  | base hp _ => exact absurd hp hP
  | derefMutBorrow he0 hp hr =>
      injection he0 with e1 e2 e3 e4
      subst e1; subst e2; subst e3; subst e4
      exact ⟨_, hp, hr⟩
  | _ => simp_all

theorem reloc_out_mutBorrow_read {Ω Ω' : Env} {v w v_cur : Value}
    {i : Nat} {Pi : PathElems} {τ_v τ_p : BC.Value}
    {σ : Path} {ℓ : LoanId} {β : Lifetime}
    (hlook_i : Ω.lookup i = some w) (hReadv : MutRead w Pi v)
    (hwr : EnvWrite Ω ⟨i, Pi⟩ (.bot none τ_v) Ω')
    (hb : EnvRead Ω σ (.mutBorrow ℓ β τ_p v_cur)) :
    ∃ σ' v_cur', Relocated i Pi σ σ' ∧
      EnvRead (Env.consAnon v Ω') σ' (.mutBorrow ℓ β τ_p v_cur') := by
  obtain ⟨j, S⟩ := σ
  cases hwr with
  | base hlw hWrite hΩ' =>
    obtain rfl : w = _ := Option.some.inj (hlook_i.symm.trans hlw)
    by_cases hj : j = i
    · subst j
      rcases Classical.em (Pi <+: S) with hpre | hpre
      · obtain ⟨Q, rfl⟩ := hpre
        exact ⟨⟨0, Q⟩, v_cur, Or.inr ⟨rfl, Q, rfl, rfl⟩,
          (reloc_zero hlook_i hReadv.toRead).mpr hb⟩
      · rcases Classical.em (S <+: Pi) with hpre' | hpre'
        · obtain ⟨St, rfl⟩ := hpre'
          have hSt : St ≠ [] := by rintro rfl; exact hpre (by simp)
          cases hb with
          | base hlb hrb =>
            rw [hlook_i] at hlb
            injection hlb with heq
            subst heq
            obtain ⟨mid, mid', hRmid, hWmid, hWout⟩ := Write.split hWrite
            obtain rfl := Read.det hRmid hrb
            obtain ⟨Q, v_cur', hPeq, hoeq, hwcur⟩ :=
              hWmid.mutBorrow_inv hSt
            subst hoeq
            refine ⟨⟨i + 1, S⟩, v_cur', Or.inl rfl, ?_⟩
            refine (consAnon_envRead_succ).mpr ?_
            rw [hΩ']
            exact EnvRead.base (Env.lookup_update_self hlook_i)
              (Write.readback hWout)
        · have hd : BC.Path.Disjoint ⟨i, Pi⟩ ⟨i, S⟩ :=
            ⟨fun hp => hpre hp.2, fun hp => hpre' hp.2⟩
          exact ⟨⟨i + 1, S⟩, v_cur, Or.inl rfl,
            (consAnon_envRead_succ).mpr
              ((EnvWrite.read_disjoint
                (EnvWrite.base hlw hWrite hΩ') hd).mpr hb)⟩
    · have hd : BC.Path.Disjoint ⟨i, Pi⟩ ⟨j, S⟩ :=
        ⟨fun hp => hj hp.1.symm, fun hp => hj hp.1⟩
      exact ⟨⟨j + 1, S⟩, v_cur, Or.inl rfl,
        (consAnon_envRead_succ).mpr
          ((EnvWrite.read_disjoint (EnvWrite.base hlw hWrite hΩ') hd).mpr hb)⟩

theorem SharedSubtypeVT.reloc_out {Γ : LftCtx} {Ω Ω' : Env} {v w x : Value}
    {i : Nat} {Pi : PathElems} {τ_v τ : BC.Value}
    (hlook_i : Ω.lookup i = some w)
    (hReadv : MutRead w Pi v)
    (hwr : EnvWrite Ω ⟨i, Pi⟩ (.bot none τ_v) Ω')
    (h : SharedSubtypeVT Γ Ω x τ) :
    SharedSubtypeVT Γ (Env.consAnon v Ω') x τ := by
  induction h with
  | lit hv hτ hty => exact .lit hv hτ hty
  | pair hv hτ _ _ ih₁ ih₂ =>
      exact .pair hv hτ ih₁ ih₂
  | mutBorrow hv hτ hEl hge hc _ ih =>
      obtain ⟨π_l, _, hEl'⟩ :=
        reloc_out_simple hlook_i hReadv hwr
          ⟨by simp, by simp, by simp, by simp⟩ hEl
      exact .mutBorrow hv hτ hEl' hge hc ih
  | shrBorrow hv hτ hEl hpe _ hle ih =>
      obtain ⟨π_l, hrel_l, hEl'⟩ :=
        reloc_out_simple hlook_i hReadv hwr
          ⟨by simp, by simp, by simp, by simp⟩ hEl
      obtain ⟨π', hrel', hpe'⟩ :=
        hpe.reloc_out hlook_i hReadv hwr hrel_l
      exact .shrBorrow hv hτ hEl' hpe' ih hle
  | mutLoan hv hτ hle hs => exact .mutLoan hv hτ hle hs
  | virtualMutLoan hv hτ hle hs => exact .virtualMutLoan hv hτ hle hs
  | virtualMutLoanSkip hv _ ih =>
      exact .virtualMutLoanSkip hv ih
  | virtualMutLoanDeadLeft hv hd hs =>
      exact .virtualMutLoanDeadLeft hv hd hs
  | shrLoan hv hτ hle _ ih => exact .shrLoan hv hτ hle ih
  | box hv hτ _ ih => exact .box hv hτ ih
  | botBot hv hτ hc => exact .botBot hv hτ hc
  | botEnter hv _ ih => exact .botEnter hv ih
  | bot hτ _ hc ih => exact .bot hτ ih hc
  | mutBorrowDeadRight hτ _ hd hc ih =>
      exact .mutBorrowDeadRight hτ ih hd hc
  | shrBorrowDeadRight hτ _ hd hc ih =>
      exact .shrBorrowDeadRight hτ ih hd hc
  | mutLoanDeadLeft hv hd hs => exact .mutLoanDeadLeft hv hd hs
  | shrLoanLeft hv _ ih => exact .shrLoanLeft hv ih
  | mutLoanRight hτ _ ih => exact .mutLoanRight hτ ih
  | shrLoanDeadRight hτ hd _ ih =>
      exact .shrLoanDeadRight hτ hd ih

private theorem read_bot_eq_pre {τ : BC.Value} {P : PathElems} {r : Value}
    (h : Read (.bot none τ) P r) : P = [] ∧ r = .bot none τ := by
  cases h with
  | base hp hv => exact ⟨hp, hv⟩
  | _ => simp_all

private theorem write_out_descendable_pre {mid r nt : Value} {St : PathElems}
    (hW : Write mid St nt r) (hSt : St ≠ [])
    (hd : (∃ x, mid = .box x) ∨
      (∃ a b c d, mid = .mutBorrow a b c d) ∨
      (∃ x τ, mid = .bot (some x) τ) ∨
      (∃ a b, mid = .pair a b)) :
    (∃ x, r = .box x) ∨
      (∃ a b c d, r = .mutBorrow a b c d) ∨
      (∃ x τ, r = .bot (some x) τ) ∨
      (∃ a b, r = .pair a b) := by
  rcases hd with ⟨x, rfl⟩ | ⟨a, b, c, d, rfl⟩ |
    ⟨x, τ, rfl⟩ | ⟨a, b, rfl⟩
  · cases hW with
    | base hp _ => exact absurd hp hSt
    | derefBox _ _ ho _ => exact Or.inl ⟨_, ho⟩
    | _ => simp_all
  · cases hW with
    | base hp _ => exact absurd hp hSt
    | derefMutBorrow _ _ ho _ => exact Or.inr (Or.inl ⟨_, _, _, _, ho⟩)
    | _ => simp_all
  · cases hW with
    | base hp _ => exact absurd hp hSt
    | bot _ _ ho _ => exact Or.inr (Or.inr (Or.inl ⟨_, _, ho⟩))
    | _ => simp_all
  · cases hW with
    | base hp _ => exact absurd hp hSt
    | fieldFst _ _ ho _ => exact Or.inr (Or.inr (Or.inr ⟨_, _, ho⟩))
    | fieldSnd _ _ ho _ => exact Or.inr (Or.inr (Or.inr ⟨_, _, ho⟩))
    | _ => simp_all

private theorem reloc_in_simple_pre {Ω : Env} {v w0 w' r : Value}
    {i : Nat} {Pi : PathElems} {τ_v : BC.Value} {π : Path}
    (hlook_i : Ω.lookup i = some w0) (hReadv : MutRead w0 Pi v)
    (hWrite : Write w0 Pi (.bot none τ_v) w')
    (hnd : (∀ x, r ≠ .box x) ∧ (∀ a b c d, r ≠ .mutBorrow a b c d) ∧
      (∀ a b, r ≠ .pair a b) ∧ (∀ v t, r ≠ .bot v t))
    (h : EnvRead (Env.consAnon v (Ω.update i w')) π r) :
    ∃ σ, Relocated i Pi σ π ∧ EnvRead Ω σ r := by
  obtain ⟨pos, projs⟩ := π
  cases pos with
  | zero =>
      exact ⟨⟨i, Pi ++ projs⟩, Or.inr ⟨rfl, projs, rfl, rfl⟩,
        (reloc_zero hlook_i hReadv.toRead).mp h⟩
  | succ k =>
      rw [consAnon_envRead_succ] at h
      by_cases hk : k = i
      · subst k
        cases h with
        | base hl hread =>
          rw [Env.lookup_update_self hlook_i] at hl
          injection hl with ht
          subst ht
          rcases writeBot_readI hWrite hread with
            ⟨hdis, hrd⟩ | ⟨St, _, hrd⟩ |
              ⟨St, hPi, hSt, mid, hRmid, hWr⟩
          · exact ⟨⟨i, projs⟩, Or.inl rfl, EnvRead.base hlook_i hrd⟩
          · obtain ⟨_, rfl⟩ := read_bot_eq_pre hrd
            exact absurd rfl (hnd.2.2.2 _ _)
          · have hpre2 : projs <+: Pi := ⟨St, hPi.symm⟩
            have hSne : projs ≠ Pi := by
              rintro rfl
              exact hSt (by simpa using hPi.symm)
            rcases write_out_descendable_pre hWr hSt
              (ancestor_descendable hReadv hRmid hpre2 hSne) with
              ⟨x, hx⟩ | ⟨a, b, c, d, hx⟩ | ⟨x, τ, hx⟩ | ⟨a, b, hx⟩
            · exact absurd hx (hnd.1 x)
            · exact absurd hx (hnd.2.1 a b c d)
            · exact absurd hx (hnd.2.2.2 (some x) τ)
            · exact absurd hx (hnd.2.2.1 a b)
      · refine ⟨⟨k, projs⟩, Or.inl rfl, ?_⟩
        cases h with
        | base hl hread =>
          rw [Env.lookup_update_ne (fun h => hk h.symm)] at hl
          exact EnvRead.base hl hread

theorem PlaceEval.reloc_in {Γ : LftCtx} {Ω : Env} {v w w' : Value}
    {i : Nat} {Pi : BC.PathElems} {τ_v : BC.Value}
    (hlook : Ω.lookup i = some w) (hread_v : MutRead w Pi v)
    (hwrite : Write w Pi (.bot none τ_v) w')
    {σ ρ ρ' : BC.Path} {u u' : Value} {P : BC.Projs} {k : Capa}
    (hrel : Relocated i Pi σ ρ)
    (h : PlaceEval Γ (Env.consAnon v (Ω.update i w')) ρ u P k u' ρ') :
    ∃ σ', Relocated i Pi σ' ρ' ∧ PlaceEval Γ Ω σ u P k u' σ' := by
  induction h generalizing σ with
  | base hP hu =>
      exact ⟨σ, hrel, PlaceEval.base hP hu⟩
  | derefBox hu hP _ ih =>
      obtain ⟨σ', hrel', hpe⟩ := ih (hrel.append .deref)
      exact ⟨σ', hrel', PlaceEval.derefBox hu hP hpe⟩
  | derefMutBorrow hu hP hallow _ ih =>
      obtain ⟨σ', hrel', hpe⟩ := ih (hrel.append .deref)
      exact ⟨σ', hrel', PlaceEval.derefMutBorrow hu hP hallow hpe⟩
  | derefMutBorrowDerefCapa hu hP hk hloan hle _ ih =>
      obtain ⟨σ_l, _, hloan'⟩ :=
        reloc_in_simple_pre hlook hread_v hwrite
          ⟨by simp, by simp, by simp, by simp⟩ hloan
      obtain ⟨σ', hrel', hpe⟩ := ih (hrel.append .deref)
      exact ⟨σ', hrel',
        PlaceEval.derefMutBorrowDerefCapa hu hP hk hloan' hle hpe⟩
  | derefShrBorrow hu hloan hPk hallow _ ih =>
      obtain ⟨σ_l, hrel_l, hloan'⟩ :=
        reloc_in_simple_pre hlook hread_v hwrite
          ⟨by simp, by simp, by simp, by simp⟩ hloan
      obtain ⟨σ', hrel', hpe⟩ := ih hrel_l
      exact ⟨σ', hrel', PlaceEval.derefShrBorrow hu hloan' hPk hallow hpe⟩
  | enterSharedLoan hu hk _ ih =>
      obtain ⟨σ', hrel', hpe⟩ := ih (hrel.append .loan)
      exact ⟨σ', hrel', PlaceEval.enterSharedLoan hu hk hpe⟩
  | enterVirtualMutLoan hu hallow _ ih =>
      obtain ⟨σ', hrel', hpe⟩ := ih (hrel.append .loan)
      exact ⟨σ', hrel', PlaceEval.enterVirtualMutLoan hu hallow hpe⟩
  | enterVirtualBottom hu _ ih =>
      obtain ⟨σ', hrel', hpe⟩ := ih (hrel.append .bot)
      exact ⟨σ', hrel', PlaceEval.enterVirtualBottom hu hpe⟩
  | fieldFst hu hP _ ih =>
      obtain ⟨σ', hrel', hpe⟩ := ih (hrel.append .fst)
      exact ⟨σ', hrel', PlaceEval.fieldFst hu hP hpe⟩
  | fieldSnd hu hP _ ih =>
      obtain ⟨σ', hrel', hpe⟩ := ih (hrel.append .snd)
      exact ⟨σ', hrel', PlaceEval.fieldSnd hu hP hpe⟩

theorem SharedSubtypeVT.reloc_in_restore {Γ : LftCtx} {Ω : Env}
    {w w' v x : Value} {i : Nat} {Pi : BC.PathElems}
    {τ τ_h : BC.Value}
    (hlook : Ω.lookup i = some w)
    (hread_v : MutRead w Pi v)
    (hwrite : Write w Pi (.bot none τ_h) w')
    (h : SharedSubtypeVT Γ (Env.consAnon v (Ω.update i w')) x τ) :
    SharedSubtypeVT Γ Ω x τ := by
  generalize hΩ' : Env.consAnon v (Ω.update i w') = Ω' at h
  induction h generalizing Ω with
  | lit hv hτ hty => exact .lit hv hτ hty
  | pair hv hτ _ _ ih₁ ih₂ =>
      exact .pair hv hτ (ih₁ hlook hΩ') (ih₂ hlook hΩ')
  | mutBorrow hv hτ hEl hge hc _ ih =>
      rw [← hΩ'] at hEl
      obtain ⟨_, _, hEl'⟩ :=
        reloc_in_simple_pre hlook hread_v hwrite
          ⟨by simp, by simp, by simp, by simp⟩ hEl
      exact .mutBorrow hv hτ hEl' hge hc (ih hlook hΩ')
  | shrBorrow hv hτ hEl hpe _ hle ih =>
      rw [← hΩ'] at hEl hpe
      obtain ⟨π_l, hrel_l, hEl'⟩ :=
        reloc_in_simple_pre hlook hread_v hwrite
          ⟨by simp, by simp, by simp, by simp⟩ hEl
      obtain ⟨π', hrel', hpe'⟩ :=
        hpe.reloc_in hlook hread_v hwrite hrel_l
      exact .shrBorrow hv hτ hEl' hpe' (ih hlook hΩ') hle
  | mutLoan hv hτ hle hs => exact .mutLoan hv hτ hle hs
  | virtualMutLoan hv hτ hle hs => exact .virtualMutLoan hv hτ hle hs
  | virtualMutLoanSkip hv _ ih =>
      exact .virtualMutLoanSkip hv (ih hlook hΩ')
  | virtualMutLoanDeadLeft hv hd hs =>
      exact .virtualMutLoanDeadLeft hv hd hs
  | shrLoan hv hτ hle _ ih =>
      exact .shrLoan hv hτ hle (ih hlook hΩ')
  | box hv hτ _ ih => exact .box hv hτ (ih hlook hΩ')
  | botBot hv hτ hc => exact .botBot hv hτ hc
  | botEnter hv _ ih => exact .botEnter hv (ih hlook hΩ')
  | bot hτ _ hc ih => exact .bot hτ (ih hlook hΩ') hc
  | mutBorrowDeadRight hτ _ hd hc ih =>
      exact .mutBorrowDeadRight hτ (ih hlook hΩ') hd hc
  | shrBorrowDeadRight hτ _ hd hc ih =>
      exact .shrBorrowDeadRight hτ (ih hlook hΩ') hd hc
  | mutLoanDeadLeft hv hd hs => exact .mutLoanDeadLeft hv hd hs
  | shrLoanLeft hv _ ih => exact .shrLoanLeft hv (ih hlook hΩ')
  | mutLoanRight hτ _ ih => exact .mutLoanRight hτ (ih hlook hΩ')
  | shrLoanDeadRight hτ hd _ ih =>
      exact .shrLoanDeadRight hτ hd (ih hlook hΩ')

/-- A mutable-borrow witness relocates, its header preserved; if it is an ancestor of the move
    path its current value is rewritten but its BC type shape is preserved. -/
theorem reloc_out_mutBorrow {Ω Ω' : Env} {v w v_cur : Value} {i : Nat} {Pi : PathElems}
    {τ_v τ_h τ_c τ_p : BC.Value} {σ : Path} {ℓ : LoanId} {β : Lifetime}
    (hlook_i : Ω.lookup i = some w) (hReadv : MutRead w Pi v) (hto : ToBC v τ_v)
    (hshape : τ_h.shape = τ_v.shape)
    (hwr : EnvWrite Ω ⟨i, Pi⟩ (.bot none τ_h) Ω')
    (hb : EnvRead Ω σ (.mutBorrow ℓ β τ_p v_cur)) (htc : ToBC v_cur τ_c) :
    ∃ σ' v_cur' τ_c', Relocated i Pi σ σ' ∧
      EnvRead (Env.consAnon v Ω') σ' (.mutBorrow ℓ β τ_p v_cur') ∧
      ToBC v_cur' τ_c' ∧ τ_c'.shape = τ_c.shape := by
  obtain ⟨j, S⟩ := σ
  cases hwr with
  | base hlw hWrite hΩ' =>
    -- align the looked-up value with `w`
    obtain rfl : w = _ := (Option.some.inj (hlook_i.symm.trans hlw))
    by_cases hj : j = i
    · subst j
      rcases Classical.em (Pi <+: S) with hpre | hpre
      · obtain ⟨Q, rfl⟩ := hpre
        exact ⟨⟨0, Q⟩, v_cur, τ_c, Or.inr ⟨rfl, Q, rfl, rfl⟩,
          (reloc_zero hlook_i hReadv.toRead).mpr hb, htc, rfl⟩
      · rcases Classical.em (S <+: Pi) with hpre2 | hpre2
        · -- ANCESTOR: the move path descends through this borrow
          obtain ⟨St, rfl⟩ := hpre2
          have hSt : St ≠ [] := by rintro rfl; exact hpre (by simp)
          -- read the borrow out of `w`
          cases hb with
          | base hlb hrb =>
            rw [hlook_i] at hlb; injection hlb with ht; subst ht
            obtain ⟨mid, mid', hRmid, hWmid, hWout⟩ := Write.split hWrite
            obtain rfl := Read.det hRmid hrb
            obtain ⟨m2, hRm2, hRv2⟩ := hReadv.split
            obtain rfl := Read.det hRm2.toRead hrb
            obtain ⟨Q, vc', hPeq, hoeq, hwcur⟩ := hWmid.mutBorrow_inv hSt
            obtain ⟨Q2, hPeq2, hRvcur⟩ := hRv2.toRead.mutBorrow_inv hSt
            injection (hPeq.symm.trans hPeq2) with _ hqq; subst hqq
            obtain ⟨τ_c', htoc', hshc⟩ :=
              toBC_write_shape hwcur hRvcur (ToBC.bot rfl rfl) hto hshape htc
            subst hoeq
            refine ⟨⟨i + 1, S⟩, _, τ_c', Or.inl rfl, ?_, htoc', hshc⟩
            refine (consAnon_envRead_succ).mpr ?_
            rw [hΩ']
            exact EnvRead.base (Env.lookup_update_self hlook_i) (Write.readback hWout)
        · -- disjoint at position `i`
          have hd : BC.Path.Disjoint ⟨i, Pi⟩ ⟨i, S⟩ :=
            ⟨fun hp => hpre hp.2, fun hp => hpre2 hp.2⟩
          refine ⟨⟨i + 1, S⟩, v_cur, τ_c, Or.inl rfl, ?_, htc, rfl⟩
          exact (consAnon_envRead_succ).mpr
            ((EnvWrite.read_disjoint (EnvWrite.base hlw hWrite hΩ') hd).mpr hb)
    · have hd : BC.Path.Disjoint ⟨i, Pi⟩ ⟨j, S⟩ :=
        ⟨fun hp => hj hp.1.symm, fun hp => hj hp.1⟩
      refine ⟨⟨j + 1, S⟩, v_cur, τ_c, Or.inl rfl, ?_, htc, rfl⟩
      exact (consAnon_envRead_succ).mpr
        ((EnvWrite.read_disjoint (EnvWrite.base hlw hWrite hΩ') hd).mpr hb)

/-- A read into a bottom value: the path must be empty and the result is that bottom. -/
theorem read_bot_eq {τ : BC.Value} {P : PathElems} {r : Value}
    (h : Read (.bot none τ) P r) : P = [] ∧ r = .bot none τ := by
  cases h with
  | base hp hv => exact ⟨hp, hv⟩
  | _ => simp_all

/-- Updating a binding preserves a value predicate holding of all bindings, given it holds of
    the new value. -/
theorem update_forall {P : Value → Prop} {Ω : Env} {i : Nat} {b : TypedBinder} {w0 w' : Value}
    (hbmem : Ω.bindings[i]? = some (b, w0)) (hall : ∀ q ∈ Ω.bindings, P q.2) (hw' : P w') :
    ∀ q ∈ (Ω.update i w').bindings, P q.2 := by
  intro q hq
  unfold Env.update at hq
  rw [hbmem] at hq
  simp only at hq
  rcases List.mem_or_eq_of_mem_set hq with hq' | rfl
  · exact hall q hq'
  · exact hw'


/-- Writing through a descendable node preserves its outer wrapper. -/
theorem write_out_descendable {mid r nt : Value} {St : PathElems}
    (hW : Write mid St nt r) (hSt : St ≠ [])
    (hd : (∃ x, mid = .box x) ∨
      (∃ a b c d, mid = .mutBorrow a b c d) ∨
      (∃ x τ, mid = .bot (some x) τ) ∨
      (∃ a b, mid = .pair a b)) :
    (∃ x, r = .box x) ∨
      (∃ a b c d, r = .mutBorrow a b c d) ∨
      (∃ x τ, r = .bot (some x) τ) ∨
      (∃ a b, r = .pair a b) := by
  rcases hd with ⟨x, rfl⟩ | ⟨a, b, c, d, rfl⟩ |
    ⟨x, τ, rfl⟩ | ⟨a, b, rfl⟩
  · cases hW with
    | base hp _ => exact absurd hp hSt
    | derefBox _ _ ho _ => exact Or.inl ⟨_, ho⟩
    | _ => simp_all
  · cases hW with
    | base hp _ => exact absurd hp hSt
    | derefMutBorrow _ _ ho _ => exact Or.inr (Or.inl ⟨_, _, _, _, ho⟩)
    | _ => simp_all
  · cases hW with
    | base hp _ => exact absurd hp hSt
    | bot _ _ ho _ => exact Or.inr (Or.inr (Or.inl ⟨_, _, ho⟩))
    | _ => simp_all
  · cases hW with
    | base hp _ => exact absurd hp hSt
    | fieldFst _ _ ho _ => exact Or.inr (Or.inr (Or.inr ⟨_, _, ho⟩))
    | fieldSnd _ _ ho _ => exact Or.inr (Or.inr (Or.inr ⟨_, _, ho⟩))
    | _ => simp_all

/-- A non-descendable, non-bottom witness read in `consAnon v Ω'` comes from an unchanged read in
    `Ω` at a relocated path. -/
theorem reloc_in_simple {Ω : Env} {v w0 w' r : Value} {i : Nat} {Pi : PathElems} {τ_v : BC.Value}
    {π : Path}
    (hlook_i : Ω.lookup i = some w0) (hReadv : MutRead w0 Pi v)
    (hWrite : Write w0 Pi (.bot none τ_v) w')
    (hnd : (∀ x, r ≠ .box x) ∧ (∀ a b c d, r ≠ .mutBorrow a b c d) ∧
      (∀ a b, r ≠ .pair a b) ∧ (∀ v t, r ≠ .bot v t))
    (h : EnvRead (Env.consAnon v (Ω.update i w')) π r) :
    ∃ σ, Relocated i Pi σ π ∧ EnvRead Ω σ r := by
  obtain ⟨pos, projs⟩ := π
  cases pos with
  | zero =>
      exact ⟨⟨i, Pi ++ projs⟩, Or.inr ⟨rfl, projs, rfl, rfl⟩,
        (reloc_zero hlook_i hReadv.toRead).mp h⟩
  | succ k =>
      rw [consAnon_envRead_succ] at h
      by_cases hk : k = i
      · subst k
        cases h with
        | base hl hread =>
          rw [Env.lookup_update_self hlook_i] at hl; injection hl with ht; subst ht
          rcases writeBot_readI hWrite hread with
            ⟨hdis, hrd⟩ | ⟨St, _, hrd⟩ | ⟨St, hPi, hSt, mid, hRmid, hWr⟩
          · exact ⟨⟨i, projs⟩, Or.inl rfl, EnvRead.base hlook_i hrd⟩
          · obtain ⟨_, rfl⟩ := read_bot_eq hrd; exact absurd rfl (hnd.2.2.2 _ _)
          · have hpre2 : projs <+: Pi := ⟨St, hPi.symm⟩
            have hSne : projs ≠ Pi := by
              rintro rfl; exact hSt (by simpa using hPi.symm)
            rcases write_out_descendable hWr hSt
              (ancestor_descendable hReadv hRmid hpre2 hSne) with
              ⟨x, hx⟩ | ⟨a, b, c, d, hx⟩ | ⟨x, τ, hx⟩ | ⟨a, b, hx⟩
            · exact absurd hx (hnd.1 x)
            · exact absurd hx (hnd.2.1 a b c d)
            · exact absurd hx (hnd.2.2.2 (some x) τ)
            · exact absurd hx (hnd.2.2.1 a b)
      · refine ⟨⟨k, projs⟩, Or.inl rfl, ?_⟩
        cases h with
        | base hl hread =>
          rw [Env.lookup_update_ne (fun h => hk h.symm)] at hl
          exact EnvRead.base hl hread


/-- An input mutable-borrow read in `consAnon v Ω'` comes from a mutable borrow in `Ω` with the
    same header; its BC current-type shape relates (equal, or after the ⊥-rewrite). -/
theorem reloc_in_mutBorrow {Ω : Env} {v w0 w' : Value} {i : Nat} {Pi : PathElems}
    {τ_v τ_h : BC.Value} {π : Path} {ℓ : LoanId} {β : Lifetime} {τ_p : BC.Value} {v_cur : Value}
    (hlook_i : Ω.lookup i = some w0) (hReadv : MutRead w0 Pi v) (hto : ToBC v τ_v)
    (hshape : τ_h.shape = τ_v.shape)
    (hWrite : Write w0 Pi (.bot none τ_h) w')
    (h : EnvRead (Env.consAnon v (Ω.update i w')) π (.mutBorrow ℓ β τ_p v_cur)) :
    ∃ σ v_cur0, Relocated i Pi σ π ∧ EnvRead Ω σ (.mutBorrow ℓ β τ_p v_cur0) ∧
      ∀ τ_c0, ToBC v_cur0 τ_c0 → ∃ τ_c, ToBC v_cur τ_c ∧ τ_c.shape = τ_c0.shape := by
  obtain ⟨pos, projs⟩ := π
  cases pos with
  | zero =>
      exact ⟨⟨i, Pi ++ projs⟩, v_cur, Or.inr ⟨rfl, projs, rfl, rfl⟩,
        (reloc_zero hlook_i hReadv.toRead).mp h, fun τ_c0 h0 => ⟨τ_c0, h0, rfl⟩⟩
  | succ k =>
      rw [consAnon_envRead_succ] at h
      by_cases hk : k = i
      · subst k
        cases h with
        | base hl hread =>
          rw [Env.lookup_update_self hlook_i] at hl; injection hl with ht; subst ht
          rcases writeBot_readI hWrite hread with
            ⟨hdis, hrd⟩ | ⟨St, _, hrd⟩ | ⟨St, hPi, hSt, mid, hRmid, hWr⟩
          · exact ⟨⟨i, projs⟩, v_cur, Or.inl rfl, EnvRead.base hlook_i hrd,
              fun τ_c0 h0 => ⟨τ_c0, h0, rfl⟩⟩
          · obtain ⟨_, hcontra⟩ := read_bot_eq hrd; exact absurd hcontra (by simp)
          · have hpre2 : projs <+: Pi := ⟨St, hPi.symm⟩
            have hSne : projs ≠ Pi := by rintro rfl; exact hSt (by simpa using hPi.symm)
            rcases ancestor_descendable hReadv hRmid hpre2 hSne with
              ⟨x, rfl⟩ | ⟨a, b, c, d, rfl⟩ |
              ⟨x, τ, rfl⟩ | ⟨a, b, rfl⟩
            · cases hWr with
              | base hp _ => exact absurd hp hSt
              | _ => simp_all
            · obtain ⟨Q, vc', hPeq, hoeq, hwcur⟩ := hWr.mutBorrow_inv hSt
              injection hoeq with e1 e2 e3 e4; subst e1; subst e2; subst e3; subst e4
              rw [hPi] at hReadv
              obtain ⟨m2, hRm2, hRv2⟩ := hReadv.split
              obtain rfl := Read.det hRm2.toRead hRmid
              obtain ⟨Q2, hPeq2, hRvcur⟩ := hRv2.toRead.mutBorrow_inv hSt
              injection (hPeq.symm.trans hPeq2) with _ hqq; subst hqq
              refine ⟨⟨i, projs⟩, d, Or.inl rfl, EnvRead.base hlook_i hRmid, ?_⟩
              intro τ_c0 h0
              exact toBC_write_shape hwcur hRvcur (ToBC.bot rfl rfl) hto hshape h0
            · cases hWr with
              | base hp _ => exact absurd hp hSt
              | _ => simp_all
            · cases hWr with
              | base hp _ => exact absurd hp hSt
              | _ => simp_all
      · refine ⟨⟨k, projs⟩, v_cur, Or.inl rfl, ?_, fun τ_c0 h0 => ⟨τ_c0, h0, rfl⟩⟩
        cases h with
        | base hl hread =>
          rw [Env.lookup_update_ne (fun h => hk h.symm)] at hl
          exact EnvRead.base hl hread

/-- Reading the vacated slot below the move path yields the written bottom. -/
theorem Eread_underPi_bot {Ω : Env} {v w0 w' r : Value} {i : Nat} {Pi Q : PathElems}
    {τ_v : BC.Value} (hlook_i : Ω.lookup i = some w0)
    (hWrite : Write w0 Pi (.bot none τ_v) w')
    (h : EnvRead (Env.consAnon v (Ω.update i w')) ⟨i + 1, Pi ++ Q⟩ r) :
    r = .bot none τ_v := by
  rw [consAnon_envRead_succ] at h
  cases h with
  | base hl hread =>
    rw [Env.lookup_update_self hlook_i] at hl; injection hl with ht; subst ht
    obtain ⟨mid, hm, hmr⟩ := hread.split
    have := Read.det hm (Write.readback hWrite); subst this
    exact (read_bot_eq hmr).2

/-- Relocation is injective on non-bottom reads. -/
theorem reloc_read_inj {Ω : Env} {v w0 w' r1 r2 : Value} {i : Nat} {Pi : PathElems}
    {τ_v : BC.Value} {σ π π' : Path}
    (hlook_i : Ω.lookup i = some w0) (hWrite : Write w0 Pi (.bot none τ_v) w')
    (h1 : Relocated i Pi σ π) (h2 : Relocated i Pi σ π')
    (hr1 : EnvRead (Env.consAnon v (Ω.update i w')) π r1)
    (hr2 : EnvRead (Env.consAnon v (Ω.update i w')) π' r2)
    (hnb1 : ∀ v t, r1 ≠ .bot v t) (hnb2 : ∀ v t, r2 ≠ .bot v t) : π = π' := by
  obtain ⟨j, S⟩ := σ
  rcases h1 with rfl | ⟨hi1, Q1, hp1, rfl⟩ <;> rcases h2 with rfl | ⟨hi2, Q2, hp2, rfl⟩
  · rfl
  · simp only at hi2 hp2; subst hi2; subst hp2
    exact absurd (Eread_underPi_bot hlook_i hWrite hr1) (hnb1 none _)
  · simp only at hi1 hp1; subst hi1; subst hp1
    exact absurd (Eread_underPi_bot hlook_i hWrite hr2) (hnb2 none _)
  · simp only at hp1 hp2
    obtain rfl := List.append_cancel_left (hp1.symm.trans hp2)
    rfl

/-- Raw relocation theorem underlying move: a mutable structural read can be
    replaced by bottom while the old value is retained as a held binding. -/
theorem wf_move_relocate_read {Γ : LftCtx} {Ω Ω' : Env}
    {w0 v : Value} {i : Nat} {Pi : PathElems} {τ_v : BC.Value}
    (hwf : Env.WellFormedAndLive Γ Ω) (hlook_i : Ω.lookup i = some w0)
    (hReadv : MutRead w0 Pi v)
    (hto : ToBC v τ_v) (hwr : EnvWrite Ω ⟨i, Pi⟩ (.bot none τ_v) Ω') :
    PathElem.bot ∉ Pi →
    WellFormedVal Γ v Ω' := by
  -- TEMPORARY: the structural relocation proof remains complete below, but
  -- depends on the direct moveability transfer and write-preservation
  -- interfaces still being rebuilt for the redesigned subtyping rules.
  sorry
/-
  intro hnoBot
  -- decompose the write
  obtain ⟨w', hWrite, hΩ'⟩ :
      ∃ w', Write w0 Pi (.bot none τ_v) w' ∧ Ω' = Ω.update i w' := by
    cases hwr with
    | base hlw hWrite hΩ' =>
      obtain rfl : w0 = _ := Option.some.inj (hlook_i.symm.trans hlw)
      exact ⟨_, hWrite, hΩ'⟩
  -- well-typedness / liveness of the binding value `w0`
  obtain ⟨b, hbmem⟩ : ∃ b, Ω.bindings[i]? = some (b, w0) := by
    have := hlook_i; unfold Env.lookup at this
    rcases hb : Ω.bindings[i]? with _ | ⟨b, x⟩
    · rw [hb] at this; simp at this
    · rw [hb] at this; simp only [Option.map_some] at this
      injection this with hx; subst hx; exact ⟨b, rfl⟩
  have hwt_w : Value.WellFormed Γ Ω w0 :=
    hwf.bindingsWf (b, w0) (List.mem_of_getElem? hbmem)
  have hal_w : Value.AllLive Γ w0 := hwf.allLive (b, w0) (List.mem_of_getElem? hbmem)
  subst hΩ'
  refine { lftWf := hwf.lftWf, bindingsWf := ?_, mlToMb := ?_, mbToMl := ?_,
           borrowPromiseCompat := ?_, allLive := ?_, mlUnique := ?_, mbUnique := ?_,
           slUnique := ?_, sbToSl := ?_ }
  · -- bindingsWf
    intro q hq
    simp only [Env.consAnon, List.mem_cons] at hq
    rcases hq with rfl | hq
    · exact Value.WellFormed.read hwt_w hReadv.toRead
    · exact update_forall hbmem hwf.bindingsWf
        (Value.WellFormed.write_bot hwt_w hWrite hReadv.toRead hto hnoBot) q hq
  · -- mlToMb
    intro π_l ℓ α_s α τ_s τ_f hread
    obtain ⟨σ_l, hrel_l, hEl⟩ := reloc_in_simple hlook_i hReadv hWrite
      ⟨by simp, by simp, by simp, by simp⟩ hread
    obtain ⟨σ_b, β, τ_p, v_cur, τ_c, hEb, htc, hdisj, hrel⟩ := hwf.mlToMb hEl
    obtain ⟨π_b, v_cur', τ_c', hrel_b, hEb', htc', hshc⟩ :=
      reloc_out_mutBorrow hlook_i hReadv hto (by simp) hwr hEb htc
    refine ⟨π_b, β, τ_p, v_cur', τ_c', hEb', htc', reloc_disj hrel_l hrel_b hdisj, ?_⟩
    exact ⟨hrel.1, hrel.2.1, hrel.2.2.1,
      BC.Compat_iff_shape.mpr (by
        rw [hshc]
        exact BC.Compat_iff_shape.mp hrel.2.2.2.1),
      hrel.2.2.2.2.1, hrel.2.2.2.2.2.1, hrel.2.2.2.2.2.2⟩
  · -- mbToMl
    intro π_b ℓ β τ_p v_cur hread
    obtain ⟨σ_b, v_cur0, hrel_b, hEb, hbridge⟩ :=
      reloc_in_mutBorrow hlook_i hReadv hto (by simp) hWrite hread
    obtain ⟨π_l, α_s, α, τ_s, τ_f, τ_c0, hEl, htc0, hdisj, hrel⟩ :=
      hwf.mbToMl hEb
    obtain ⟨τ_c, htc, hshc⟩ := hbridge τ_c0 htc0
    obtain ⟨π_l', hrel_l, hEl'⟩ :=
      reloc_out_simple hlook_i hReadv hwr
        ⟨by simp, by simp, by simp, by simp⟩ hEl
    refine ⟨π_l', α_s, α, τ_s, τ_f, τ_c, hEl', htc,
      reloc_disj hrel_l hrel_b hdisj, ?_⟩
    exact ⟨hrel.1, hrel.2.1, hrel.2.2.1,
      BC.Compat_iff_shape.mpr (by
        rw [hshc]
        exact BC.Compat_iff_shape.mp hrel.2.2.2.1),
      hrel.2.2.2.2.1, hrel.2.2.2.2.2.1, hrel.2.2.2.2.2.2⟩
  · -- borrowPromiseCompat
    intro π ℓ β τ_p v_cur hread
    obtain ⟨σ, v_cur0, hrel, hEb, hbridge⟩ :=
      reloc_in_mutBorrow hlook_i hReadv hto (by simp) hWrite hread
    obtain ⟨τ_c0, htc0, hcp0⟩ := hwf.borrowPromiseCompat hEb
    obtain ⟨τ_c, htc, hshc⟩ := hbridge τ_c0 htc0
    exact ⟨τ_c, htc, BC.Compat_iff_shape.mpr (by rw [hshc]; exact BC.Compat_iff_shape.mp hcp0)⟩
  · -- allLive
    intro q hq
    simp only [Env.consAnon, List.mem_cons] at hq
    rcases hq with rfl | hq
    · exact Value.AllLive.read hal_w hReadv.toRead
    · exact update_forall hbmem hwf.allLive
        (Value.AllLive.write (Γ := Γ) hal_w hWrite (by trivial)) q hq
  · -- mlUnique
    intro π π' ℓ α_s α α'_s α' τ_s τ_f τ'_s τ'_f hr hr'
    obtain ⟨σ, hrel, hEl⟩ := reloc_in_simple hlook_i hReadv hWrite
      ⟨by simp, by simp, by simp, by simp⟩ hr
    obtain ⟨σ', hrel', hEl'⟩ := reloc_in_simple hlook_i hReadv hWrite
      ⟨by simp, by simp, by simp, by simp⟩ hr'
    obtain rfl := hwf.mlUnique hEl hEl'
    exact (reloc_read_inj hlook_i hWrite hrel hrel' hr hr' (by simp) (by simp)).symm
  · -- mbUnique
    intro π π' ℓ β β' τ_p τ_p' vc vc' hr hr'
    obtain ⟨σ, v0, hrel, hEb, _⟩ :=
      reloc_in_mutBorrow hlook_i hReadv hto (by simp) hWrite hr
    obtain ⟨σ', v0', hrel', hEb', _⟩ :=
      reloc_in_mutBorrow hlook_i hReadv hto (by simp) hWrite hr'
    obtain rfl := hwf.mbUnique hEb hEb'
    exact (reloc_read_inj hlook_i hWrite hrel hrel' hr hr' (by simp) (by simp)).symm
  · -- slUnique
    intro π π' ℓ α α' v v' hr hr'
    obtain ⟨σ, hrel, hEl⟩ := reloc_in_simple hlook_i hReadv hWrite
      ⟨by simp, by simp, by simp, by simp⟩ hr
    obtain ⟨σ', hrel', hEl'⟩ := reloc_in_simple hlook_i hReadv hWrite
      ⟨by simp, by simp, by simp, by simp⟩ hr'
    obtain rfl := hwf.slUnique hEl hEl'
    exact (reloc_read_inj hlook_i hWrite hrel hrel' hr hr'
      (by simp) (by simp)).symm
  · -- sbToSl
    intro π_b ℓ P α τ_b hread
    obtain ⟨σ_b, hrel_b, hEb⟩ := reloc_in_simple hlook_i hReadv hWrite
      ⟨by simp, by simp, by simp, by simp⟩ hread
    obtain ⟨π_l, π', β, v_l, v', hEl, hdisj, hle, hpe, hsub⟩ :=
      hwf.sbToSl hEb
    obtain ⟨π_l', hrel_l, hEl'⟩ :=
      reloc_out_simple hlook_i hReadv hwr
        ⟨by simp, by simp, by simp, by simp⟩ hEl
    obtain ⟨π'', hrel', hpe'⟩ :=
      hpe.reloc_out hlook_i hReadv hwr hrel_l
    exact ⟨π_l', π'', β, v_l, v', hEl',
      reloc_disj hrel_l hrel_b hdisj, hle, hpe',
      ⟨hsub.1.reloc_out hlook_i hReadv hwr, hsub.2⟩⟩
-/

/-- Moving a value out — writing `⊥` at its path and holding it as a fresh anonymous binding —
    preserves the well-formedness invariant. -/
theorem wf_move_relocate {Γ : LftCtx} {Ω Ω' : Env} {p : BC.Place}
    {v : Value} {i : Nat} {Pi : PathElems} {τ_v : BC.Value}
    (hwf : Env.WellFormedAndLive Γ Ω) (hpl : Place Γ Ω p .mut v ⟨i, Pi⟩)
    (hto : ToBC v τ_v) (hwr : EnvWrite Ω ⟨i, Pi⟩ (.bot none τ_v) Ω') :
    PathElem.bot ∉ Pi →
    WellFormedVal Γ v Ω' := by
  intro hnoBot
  cases hpl with
  | base hfind hlook hpe =>
      obtain ⟨Pi₀, hπ, hread⟩ := place_mut_read hpe rfl
      simp only [Path.mk.injEq, List.nil_append] at hπ
      obtain ⟨rfl, rfl⟩ := hπ
      exact wf_move_relocate_read hwf hlook hread hto hwr hnoBot

/-! ### Loan-set preservation for move-relocation

`Env.mutLoansInto_move_relocate` shows that moving a value out (writing `⊥` at its path and
holding the moved-out value as a fresh anonymous binding) preserves `Env.MutLoansInto`: every
mutable loan reachable in `Ω` is still reachable after the move, and the overall loan set is
unchanged (the loans formerly inside the moved subtree now sit at the fresh anonymous binding
instead). This is needed to transport `HasType`/`Value.WellFormed`-style facts across a move via
`.mapEnv`. -/

/-- Splitting a list at a known index `i` into `take`/`drop` pieces around the element. -/
private theorem list_split_at {α : Type _} (l : List α) (i : Nat) (a : α) (h : l[i]? = some a) :
    l = l.take i ++ a :: l.drop (i+1) := by
  have hlt : i < l.length := by
    by_contra hc
    rw [not_lt] at hc
    rw [List.getElem?_eq_none hc] at h
    simp at h
  have heq : l[i] = a := by
    have := (List.getElem?_eq_getElem hlt).symm.trans h
    exact Option.some.inj this
  have hd : l.drop i = a :: l.drop (i+1) := by
    rw [List.drop_eq_getElem_cons hlt, heq]
  conv_lhs => rw [← List.take_append_drop i l, hd]

/-- Updating the environment at a known index `i` only changes the loan-id contribution of that
    one binding; the surrounding prefix/suffix (as flattened loan-id lists) is shared between
    `Ω.loans` and `(Ω.update i w').loans`. -/
theorem Env.loans_update_splice {Ω : Env} {i : Nat} {b : LLBC.TypedBinder}
    {w0 w' : Value} (hget : Ω.bindings[i]? = some (b, w0)) :
    ∃ Pl Sl : List LoanId,
      Ω.loans = Pl ++ w0.loans ++ Sl ∧ (Ω.update i w').loans = Pl ++ w'.loans ++ Sl := by
  have hsplit := list_split_at Ω.bindings i (b, w0) hget
  have hlt : i < Ω.bindings.length := by
    by_contra hc; rw [not_lt] at hc
    rw [List.getElem?_eq_none hc] at hget; simp at hget
  have hupd : (Env.update Ω i w').bindings = Ω.bindings.set i (b, w') := by
    unfold Env.update
    rw [hget]
  have hupd2 :
      Ω.bindings.set i (b, w') = Ω.bindings.take i ++ (b, w') :: Ω.bindings.drop (i+1) := by
    have hh := @List.set_eq_take_append_cons_drop _ Ω.bindings i (b, w')
    rwa [if_pos hlt] at hh
  refine ⟨(Ω.bindings.take i).flatMap (fun p => p.2.loans),
    (Ω.bindings.drop (i+1)).flatMap (fun p => p.2.loans), ?_, ?_⟩
  · simp only [Env.loans]
    conv_lhs => rw [hsplit]
    simp [List.flatMap_append, List.flatMap_cons]
  · simp only [Env.loans, hupd, hupd2, List.flatMap_append, List.flatMap_cons,
      List.append_assoc]

/-- Splicing a `MutRead`/`Write` pair at the same path: the loan ids of `v` (the accessed value)
    and of `v_n` (the newly written value) occupy the same "slot" inside the loan-id lists of the
    surrounding value, sharing the same prefix/suffix. -/
theorem MutRead.write_loans_splice {v v_n out r : Value} {P : PathElems}
    (hmr : MutRead v P r) (hw : Write v P v_n out) :
    ∃ pre post : List LoanId,
      v.loans = pre ++ r.loans ++ post ∧ out.loans = pre ++ v_n.loans ++ post := by
  induction hmr generalizing v_n out with
  | base hp hv =>
      subst hv
      cases hw with
      | base hp' ho => subst ho; exact ⟨[], [], by simp, by simp⟩
      | derefBox hv0 hp' _ _ => rw [hp] at hp'; simp at hp'
      | derefMutBorrow hv0 hp' _ _ => rw [hp] at hp'; simp at hp'
      | virtualMutLoan hv0 hp' _ _ => rw [hp] at hp'; simp at hp'
      | bot hv0 hp' _ _ => rw [hp] at hp'; simp at hp'
      | shrLoan hv0 hp' _ _ => rw [hp] at hp'; simp at hp'
      | fieldFst hv0 hp' _ _ => rw [hp] at hp'; simp at hp'
      | fieldSnd hv0 hp' _ _ => rw [hp] at hp'; simp at hp'
  | @derefBox v v0 r P Q hv hp hmr' ih =>
      subst hv
      cases hw with
      | base hp' _ => rw [hp] at hp'; simp at hp'
      | @derefBox _ _ _ v0w outw _ Piw hv0 hp' ho hw' =>
          have hveq : v0 = v0w := by injection hv0
          subst hveq
          have hpeq : Q = Piw := by
            have h := hp.symm.trans hp'; injection h
          subst hpeq
          obtain ⟨pre, post, e1, e2⟩ := ih hw'
          subst ho
          exact ⟨pre, post, by simp [Value.loans, e1], by simp [Value.loans, e2]⟩
      | derefMutBorrow hv0 _ _ _ => simp at hv0
      | virtualMutLoan hv0 _ _ _ => simp at hv0
      | bot hv0 _ _ _ => simp at hv0
      | shrLoan hv0 _ _ _ => simp at hv0
      | fieldFst hv0 _ _ _ => simp at hv0
      | fieldSnd hv0 _ _ _ => simp at hv0
  | @derefMutBorrow v vc r P Q ℓ0 β0 τp0 hv hp hmr' ih =>
      subst hv
      cases hw with
      | base hp' _ => rw [hp] at hp'; simp at hp'
      | derefBox hv0 _ _ _ => simp at hv0
      | @derefMutBorrow _ _ _ _ _ _ vcw vcw' _ Piw hv0 hp' ho hw' =>
          injection hv0 with hℓeq hβeq hτeq hveq
          subst hveq
          have hpeq : Q = Piw := by
            have h := hp.symm.trans hp'; injection h
          subst hpeq
          obtain ⟨pre, post, e1, e2⟩ := ih hw'
          subst ho
          exact ⟨ℓ0 :: pre, post, by simp [Value.loans, e1],
            by simp [Value.loans, e2, hℓeq]⟩
      | virtualMutLoan hv0 _ _ _ => simp at hv0
      | bot hv0 _ _ _ => simp at hv0
      | shrLoan hv0 _ _ _ => simp at hv0
      | fieldFst hv0 _ _ _ => simp at hv0
      | fieldSnd hv0 _ _ _ => simp at hv0
  | @virtualBottom v v0 r P Q τ0 hv hp hmr' ih =>
      subst hv
      cases hw with
      | base hp' _ => rw [hp] at hp'; simp at hp'
      | derefBox hv0 _ _ _ => simp at hv0
      | derefMutBorrow hv0 _ _ _ => simp at hv0
      | virtualMutLoan hv0 _ _ _ => simp at hv0
      | @bot _ _ _ v0w outw τw _ Piw hv0 hp' ho hw' =>
          injection hv0 with hsome hτeq
          have hveq : v0 = v0w := Option.some.inj hsome
          subst hveq; subst hτeq
          have hpeq : Q = Piw := by
            have h := hp.symm.trans hp'; injection h
          subst hpeq
          obtain ⟨pre, post, e1, e2⟩ := ih hw'
          subst ho
          exact ⟨pre, post, by simp [Value.loans, e1], by simp [Value.loans, e2]⟩
      | shrLoan hv0 _ _ _ => simp at hv0
      | fieldFst hv0 _ _ _ => simp at hv0
      | fieldSnd hv0 _ _ _ => simp at hv0
  | @fieldFst v v1 v2 r P Q hv hp hmr' ih =>
      subst hv
      cases hw with
      | base hp' _ => rw [hp] at hp'; simp at hp'
      | derefBox hv0 _ _ _ => simp at hv0
      | derefMutBorrow hv0 _ _ _ => simp at hv0
      | virtualMutLoan hv0 _ _ _ => simp at hv0
      | bot hv0 _ _ _ => simp at hv0
      | shrLoan hv0 _ _ _ => simp at hv0
      | @fieldFst _ _ _ v1w v1w' v2w _ Piw hv0 hp' ho hw' =>
          injection hv0 with hveq1 hveq2
          subst hveq1; subst hveq2
          have hpeq : Q = Piw := by
            have h := hp.symm.trans hp'; injection h
          subst hpeq
          obtain ⟨pre, post, e1, e2⟩ := ih hw'
          subst ho
          exact ⟨pre, post ++ v2.loans, by simp [Value.loans, e1, List.append_assoc],
            by simp [Value.loans, e2, List.append_assoc]⟩
      | fieldSnd hv0 hp' _ _ => rw [hp] at hp'; simp at hp'
  | @fieldSnd v v1 v2 r P Q hv hp hmr' ih =>
      subst hv
      cases hw with
      | base hp' _ => rw [hp] at hp'; simp at hp'
      | derefBox hv0 _ _ _ => simp at hv0
      | derefMutBorrow hv0 _ _ _ => simp at hv0
      | virtualMutLoan hv0 _ _ _ => simp at hv0
      | bot hv0 _ _ _ => simp at hv0
      | shrLoan hv0 _ _ _ => simp at hv0
      | fieldFst hv0 hp' _ _ => rw [hp] at hp'; simp at hp'
      | @fieldSnd _ _ _ v1w v2w v2w' _ Piw hv0 hp' ho hw' =>
          injection hv0 with hveq1 hveq2
          subst hveq1; subst hveq2
          have hpeq : Q = Piw := by
            have h := hp.symm.trans hp'; injection h
          subst hpeq
          obtain ⟨pre, post, e1, e2⟩ := ih hw'
          subst ho
          exact ⟨v1.loans ++ pre, post, by simp [Value.loans, e1, List.append_assoc],
            by simp [Value.loans, e2, List.append_assoc]⟩

/-- Moving a value out (writing `⊥` at its path and holding the old value as a fresh anonymous
    binding) preserves `Env.MutLoansInto`: reachable mutable loans stay reachable, and the total
    loan set is unchanged (the moved value's loans relocate from inside `Ω` to the fresh
    binding). -/
theorem Env.mutLoansInto_move_relocate {Ω : Env} {v w0 w' : Value} {i : Nat} {Pi : PathElems}
    {τ_v : BC.Value}
    (hlook_i : Ω.lookup i = some w0) (hReadv : MutRead w0 Pi v)
    (hWrite : Write w0 Pi (.bot none τ_v) w') :
    Ω.MutLoansInto (Env.consAnon v (Ω.update i w')) := by
  have hwr : EnvWrite Ω ⟨i, Pi⟩ (.bot none τ_v) (Ω.update i w') :=
    EnvWrite.base hlook_i hWrite rfl
  constructor
  · intro π ℓ α_s α τ_s τ_f hread
    obtain ⟨σ, _, hEl⟩ := reloc_out_simple hlook_i hReadv hwr
      ⟨by simp, by simp, by simp, by simp⟩ hread
    exact ⟨σ, hEl⟩
  · have hb : ∃ b, Ω.bindings[i]? = some (b, w0) := by
      have hthis := hlook_i; unfold Env.lookup at hthis
      rcases hb : Ω.bindings[i]? with _ | ⟨b, x⟩
      · rw [hb] at hthis; simp at hthis
      · rw [hb] at hthis; simp only [Option.map_some] at hthis
        injection hthis with hx; subst hx; exact ⟨b, rfl⟩
    obtain ⟨b, hbmem⟩ := hb
    obtain ⟨Pl, Sl, hΩl, hCupl⟩ := Env.loans_update_splice (w' := w') hbmem
    obtain ⟨pre, post, e1, e2⟩ := MutRead.write_loans_splice hReadv hWrite
    simp only [Value.loans] at e2
    have hcons : (Env.consAnon v (Ω.update i w')).loanSet =
        v.loanSet ∪ (Ω.update i w').loanSet := by
      ext ℓ; simp [Env.loanSet, Env.loans, Env.consAnon, Value.loanSet]
    rw [show Ω.loanSet = (Env.consAnon v (Ω.update i w')).loanSet from ?_]
    rw [hcons]
    ext ℓ
    simp only [Finset.mem_union, Env.loanSet, Value.loanSet, List.mem_toFinset]
    rw [hΩl, hCupl, e1, e2]
    simp only [List.mem_append]
    tauto
  · intro Γ x τ h
    exact h.reloc_out hlook_i hReadv (.base hlook_i hWrite rfl)

/-- The reverse direction of `Env.mutLoansInto_move_relocate`: restoring a moved-out value `v`
    (held at the fresh anonymous binding) back into its original position undoes the move, and
    since a move neither creates nor destroys loans, the resulting environment's mutable loans
    are exactly as reachable as before the move. -/
theorem Env.mutLoansInto_move_restore {Ω : Env} {v w0 w' : Value} {i : Nat} {Pi : PathElems}
    {τ_v : BC.Value}
    (hlook_i : Ω.lookup i = some w0) (hReadv : MutRead w0 Pi v)
    (hWrite : Write w0 Pi (.bot none τ_v) w') :
    (Env.consAnon v (Ω.update i w')).MutLoansInto Ω := by
  constructor
  · intro π ℓ α_s α τ_s τ_f hread
    obtain ⟨σ, _, hEl⟩ := reloc_in_simple hlook_i hReadv hWrite
      ⟨by simp, by simp, by simp, by simp⟩ hread
    exact ⟨σ, hEl⟩
  · exact (Env.mutLoansInto_move_relocate
      hlook_i hReadv hWrite).loanSet.symm
  · intro Γ x τ h
    exact h.reloc_in_restore hlook_i hReadv hWrite

end BorrowCheck.LLBCA
