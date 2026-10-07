module

public import BorrowCheck.PL.Proofs.Simulation.Proofs.Free
public import BorrowCheck.PL.Proofs.Simulation.Proofs.PLEnv
public import BorrowCheck.PL.Proofs.Simulation.Proofs.Assign
public import BorrowCheck.PL.Proofs.Simulation.Proofs.FramePush

@[expose] public section

namespace BorrowCheck.PL.Sim

/-! # Popping a frame below a pending root (Call-Body-Return)

The old LLBC environment is `tmp ↦ w` (the moved output, a pending root) above the callee
bindings `Rc` (no frame), a frame and the caller environment `R`; LLBC `popFrame` makes the
callee bindings anonymous and drops the frame. The PL callee bindings `Ec` are removed and
their blocks freed. New positions `p ≤ |Rc|` are kept, the others come from `p + 1` (`gp`);
reads are in bijection. The freed blocks hold only the in-place regions of the callee values,
which are overwritable, hence not reached any more (`notFreed`). -/

variable {D : BC.DeclCtx}

/-- A callee binding made anonymous. -/
def anonOne : LLBC.EnvElem → LLBC.EnvElem
  | .binding _ v => .binding .anon v
  | .frame => .frame

/-- Callee bindings made anonymous. -/
def anonE (es : List LLBC.EnvElem) : List LLBC.EnvElem := es.map anonOne

/-- The environment before the pop. -/
def popO (tmp : String) (w : LLBC.Value) (Rc R : List LLBC.EnvElem) : LLBC.Env :=
  ⟨.binding (.named tmp) w :: (Rc ++ .frame :: R)⟩

/-- The environment after the pop. -/
def popN (tmp : String) (w : LLBC.Value) (Rc R : List LLBC.EnvElem) : LLBC.Env :=
  ⟨.binding (.named tmp) w :: (anonE Rc ++ R)⟩

/-- New position ↦ old position. -/
def gp (k p : Nat) : Nat := if p ≤ k then p else p + 1

/-- Old position ↦ new position. -/
def fp (k q : Nat) : Nat := if q ≤ k then q else q - 1

/-- New path ↦ old path. -/
def gP (k : Nat) (ρ : LLBC.Path) : LLBC.Path := ⟨gp k ρ.pos, ρ.projs⟩

/-- Old path ↦ new path. -/
def fP (k : Nat) (ρ : LLBC.Path) : LLBC.Path := ⟨fp k ρ.pos, ρ.projs⟩

theorem gP_append (k : Nat) (ρ : LLBC.Path) (P : LLBC.PathElems) : gP k (ρ ++ P) = gP k ρ ++ P :=
  rfl

theorem fP_append (k : Nat) (ρ : LLBC.Path) (P : LLBC.PathElems) : fP k (ρ ++ P) = fP k ρ ++ P :=
  rfl

theorem fp_gp (k p : Nat) : fp k (gp k p) = p := by
  unfold gp fp
  by_cases h : p ≤ k
  · rw [if_pos h, if_pos h]
  · rw [if_neg h, if_neg (by omega)]
    omega

theorem fP_gP (k : Nat) (ρ : LLBC.Path) : fP k (gP k ρ) = ρ := by
  simp only [fP, gP, fp_gp]

theorem gp_inj {k p p' : Nat} (h : gp k p = gp k p') : p = p' := by
  rw [← fp_gp k p, ← fp_gp k p', h]

theorem gP_inj {k : Nat} {ρ ρ' : LLBC.Path} (h : gP k ρ = gP k ρ') : ρ = ρ' := by
  rw [← fP_gP k ρ, ← fP_gP k ρ', h]

theorem anonE_length (es : List LLBC.EnvElem) : (anonE es).length = es.length := by
  simp [anonE]

section Elems

variable {tmp : String} {w : LLBC.Value} {Rc R : List LLBC.EnvElem}

theorem val_anonOne (e : LLBC.EnvElem) :
    ((some (anonOne e)).bind fun e => match e with
      | .binding _ v => some v
      | .frame => none) =
    ((some e).bind fun e => match e with
      | .binding _ v => some v
      | .frame => none) := by
  cases e with
  | binding b v => rfl
  | frame => rfl

theorem popN_lookup (p : Nat) :
    (popN tmp w Rc R).lookup p = (popO tmp w Rc R).lookup (gp Rc.length p) := by
  cases p with
  | zero => rfl
  | succ q =>
      simp only [LLBC.Env.lookup, popN, popO, gp]
      by_cases hq : q < Rc.length
      · rw [if_pos (by omega), List.getElem?_cons_succ, List.getElem?_cons_succ,
          List.getElem?_append_left (by simpa [anonE] using hq),
          List.getElem?_append_left (by simpa using hq)]
        simp only [anonE, List.getElem?_map]
        cases Rc[q]? with
        | none => rfl
        | some e => exact val_anonOne e
      · rw [if_neg (by omega), List.getElem?_cons_succ, List.getElem?_cons_succ,
          List.getElem?_append_right (by simp [anonE]; omega),
          List.getElem?_append_right (by omega)]
        simp only [anonE, List.length_map]
        rw [show q + 1 - Rc.length = (q - Rc.length) + 1 by omega, List.getElem?_cons_succ]

theorem popO_lookup_frame : (popO tmp w Rc R).lookup (Rc.length + 1) = none := by
  simp only [popO, LLBC.Env.lookup, List.getElem?_cons_succ]
  rw [List.getElem?_append_right (by simp)]
  simp

theorem popO_lookup (q : Nat) {v : LLBC.Value} (h : (popO tmp w Rc R).lookup q = some v) :
    gp Rc.length (fp Rc.length q) = q := by
  unfold gp fp
  by_cases hq : q ≤ Rc.length
  · rw [if_pos hq, if_pos hq]
  · by_cases hqf : q = Rc.length + 1
    · subst hqf
      rw [popO_lookup_frame] at h
      cases h
    · rw [if_neg hq, if_neg (by omega)]
      omega

theorem popN_read_bwd {ρ : LLBC.Path} {v : LLBC.Value}
    (h : LLBC.EnvRead (popN tmp w Rc R) ρ v) : LLBC.EnvRead (popO tmp w Rc R) (gP Rc.length ρ) v := by
  cases h with
  | base hl hr =>
      refine .base ?_ hr
      change (popO tmp w Rc R).lookup (gp Rc.length ρ.pos) = _
      rw [← popN_lookup]
      exact hl

theorem popN_read_fwd {ρ : LLBC.Path} {v : LLBC.Value}
    (h : LLBC.EnvRead (popO tmp w Rc R) ρ v) :
    LLBC.EnvRead (popN tmp w Rc R) (fP Rc.length ρ) v ∧ gP Rc.length (fP Rc.length ρ) = ρ := by
  cases h with
  | base hl hr =>
      have hg := popO_lookup ρ.pos hl
      refine ⟨.base ?_ hr, ?_⟩
      · change (popN tmp w Rc R).lookup (fp Rc.length ρ.pos) = _
        rw [popN_lookup, hg]
        exact hl
      · simp only [gP, fP, hg]

theorem popN_root {p : Nat} {x : String} {v : LLBC.Value}
    (h : (popN tmp w Rc R).elems[p]? = some (.binding (.named x) v)) :
    (popO tmp w Rc R).elems[gp Rc.length p]? = some (.binding (.named x) v) ∧
      ¬ (1 ≤ p ∧ p ≤ Rc.length) := by
  cases p with
  | zero =>
      simp only [popN, List.getElem?_cons_zero, Option.some.injEq] at h
      exact ⟨by simp [popO, gp, h], by omega⟩
  | succ q =>
      simp only [popN, List.getElem?_cons_succ] at h
      by_cases hq : q < Rc.length
      · rw [List.getElem?_append_left (by simpa [anonE] using hq)] at h
        simp only [anonE, List.getElem?_map] at h
        cases he : Rc[q]? with
        | none => simp [he] at h
        | some e =>
            rw [he] at h
            cases e with
            | binding b u => simp [anonOne] at h
            | frame => simp [anonOne] at h
      · rw [List.getElem?_append_right (by simp [anonE]; omega)] at h
        simp only [anonE, List.length_map] at h
        refine ⟨?_, by omega⟩
        simp only [popO, gp, show ¬ q + 1 ≤ Rc.length by omega, if_false, List.getElem?_cons_succ]
        rw [List.getElem?_append_right (by omega),
          show q + 1 - Rc.length = (q - Rc.length) + 1 by omega, List.getElem?_cons_succ]
        exact h

end Elems

/-! ## Alignment of the callee bindings -/

/-- The callee PL bindings `Ec` aligned with the callee LLBC elements `Rc` (no frames). -/
inductive AlignedPre : Env → List LLBC.EnvElem → Prop where
  | nil : AlignedPre [] []
  | binder : ∀ {Ec : Env} {Rc : List LLBC.EnvElem} {x : String} {i : BlockId} {v : LLBC.Value},
      AlignedPre Ec Rc → AlignedPre (.binding x i :: Ec) (.binding (.named x) v :: Rc)
  | anon : ∀ {Ec : Env} {Rc : List LLBC.EnvElem} {v : LLBC.Value},
      AlignedPre Ec Rc → AlignedPre Ec (.binding .anon v :: Rc)

theorem Aligned.splitFrame {Ω_l : Env} {es : List LLBC.EnvElem} (h : Aligned Ω_l es) :
    ∀ {Ec E : Env}, Ω_l = Ec ++ .frame :: E → (∀ e ∈ Ec, e ≠ .frame) →
      ∃ Rc R, es = Rc ++ .frame :: R ∧ (∀ e ∈ Rc, e ≠ .frame) ∧ AlignedPre Ec Rc ∧
        Aligned E R := by
  induction h with
  | nil hl _ =>
      intro Ec E he _
      subst hl
      cases Ec with
      | nil => cases he
      | cons _ _ => cases he
  | frame hal hl he' _ =>
      intro Ec E he hEc
      subst hl he'
      cases Ec with
      | nil =>
          simp only [List.nil_append, List.cons.injEq, true_and] at he
          subst he
          exact ⟨[], _, rfl, (fun _ h => by cases h), .nil, hal⟩
      | cons e Ec =>
          simp only [List.cons_append, List.cons.injEq] at he
          exact absurd he.1.symm (hEc e (List.mem_cons_self ..))
  | binder _ hl he' ih =>
      intro Ec E he hEc
      subst hl he'
      cases Ec with
      | nil =>
          simp only [List.nil_append, List.cons.injEq] at he
          cases he.1
      | cons e Ec =>
          simp only [List.cons_append, List.cons.injEq] at he
          obtain ⟨rfl, he⟩ := he
          obtain ⟨Rc, R, hes, hRc, hpre, hal⟩ := ih he (fun e' h' => hEc e' (List.mem_cons_of_mem _ h'))
          refine ⟨_ :: Rc, R, by rw [hes]; rfl, fun e' h' => ?_, .binder hpre, hal⟩
          rcases List.mem_cons.mp h' with rfl | h'
          · exact fun h => by cases h
          · exact hRc e' h'
  | anon _ he' ih =>
      intro Ec E he hEc
      subst he'
      obtain ⟨Rc, R, hes, hRc, hpre, hal⟩ := ih he hEc
      refine ⟨_ :: Rc, R, by rw [hes]; rfl, fun e' h' => ?_, .anon hpre, hal⟩
      rcases List.mem_cons.mp h' with rfl | h'
      · exact fun h => by cases h
      · exact hRc e' h'

theorem MatchedBinder.overPre {x : String} {i : BlockId} {E : Env} {R : List LLBC.EnvElem}
    {j : Nat} (hm : MatchedBinder x i E R j) {Ec : Env} {Rc : List LLBC.EnvElem}
    (h : AlignedPre Ec Rc) :
    MatchedBinder x i (Ec ++ .frame :: E) (Rc ++ .frame :: R) (j + Rc.length + 1) := by
  induction h with
  | nil => exact .frame rfl rfl hm rfl
  | binder _ ih => exact .binder rfl rfl ih (by simp; omega)
  | anon _ ih => exact .anon rfl ih (by simp; omega)

theorem MatchedBinder.inPre {x : String} {i : BlockId} {Ec : Env} {Rc : List LLBC.EnvElem}
    (h : AlignedPre Ec Rc) (hm : EnvElem.binding x i ∈ Ec) (T_l : Env) (T : List LLBC.EnvElem) :
    ∃ c u, c < Rc.length ∧ Rc[c]? = some (.binding (.named x) u) ∧
      MatchedBinder x i (Ec ++ T_l) (Rc ++ T) c := by
  induction h with
  | nil => cases hm
  | @binder Ec Rc y j v _ ih =>
      by_cases hxy : x = y ∧ i = j
      · obtain ⟨rfl, rfl⟩ := hxy
        exact ⟨0, v, by simp, rfl, .here rfl rfl rfl⟩
      · rcases List.mem_cons.mp hm with he | hm
        · cases he
          exact absurd ⟨rfl, rfl⟩ hxy
        · obtain ⟨c, u, hc, hget, hm'⟩ := ih hm
          exact ⟨c + 1, u, by simp; omega, by simpa using hget, .binder rfl rfl hm' rfl⟩
  | anon _ ih =>
      obtain ⟨c, u, hc, hget, hm'⟩ := ih hm
      exact ⟨c + 1, u, by simp; omega, by simpa using hget, .anon rfl hm' rfl⟩

theorem MatchedBinder.anonSkip {x : String} {i : BlockId} {E : Env} {R : List LLBC.EnvElem} :
    ∀ {Rc : List LLBC.EnvElem} {p : Nat}, MatchedBinder x i E (anonE Rc ++ R) p →
      (∀ e ∈ Rc, e ≠ .frame) → ∃ j, p = j + Rc.length ∧ MatchedBinder x i E R j
  | [], p, hm, _ => ⟨p, by simp, hm⟩
  | e :: Rc, p, hm, hRc => by
      cases e with
      | frame => exact absurd rfl (hRc _ (List.mem_cons_self ..))
      | binding b v =>
          cases hm with
          | here _ h2 => cases h2
          | frame _ h2 => cases h2
          | binder _ h2 => cases h2
          | anon h2 hm' hp =>
              cases h2
              obtain ⟨j, hj, hm''⟩ := MatchedBinder.anonSkip hm'
                (fun e' h' => hRc e' (List.mem_cons_of_mem _ h'))
              exact ⟨j, by simp; omega, hm''⟩

/-! ## Transport along the pop -/

/-- Equality as a backward root agreement. -/
theorem eqOps : AgreeOps D (fun w w' : LLBC.Value => w = w') where
  loan h hl := h ▸ hl
  exclusive h hl := h ▸ hl
  exclusiveLoan h hl := h ▸ hl
  shrBorrow h := h
  box h := ⟨_, h⟩
  shrLoan h _ := ⟨_, h.symm, fun _ hc => hc⟩
  concreteCell h hc := h ▸ hc

section Transport

variable {tmp : String} {w : LLBC.Value} {Rc R : List LLBC.EnvElem} {φ : BlockId} {Ec E : Env}
  {σ : IdSubst}

theorem popMB_bwd (hRc : ∀ e ∈ Rc, e ≠ .frame) (hpre : AlignedPre Ec Rc) {x : String}
    {i : BlockId} {p : Nat}
    (hm : MatchedBinder x i (.binding tmp φ :: E) (popN tmp w Rc R).elems p) :
    MatchedBinder x i (.binding tmp φ :: (Ec ++ .frame :: E)) (popO tmp w Rc R).elems
      (gp Rc.length p) := by
  cases hm with
  | here h1 h2 hp =>
      cases h1
      cases h2
      subst hp
      exact .here rfl rfl rfl
  | frame h1 => cases h1
  | binder h1 h2 hm' hp =>
      cases h1
      cases h2
      subst hp
      obtain ⟨j, hj, hm''⟩ := MatchedBinder.anonSkip hm' hRc
      subst hj
      refine .binder rfl rfl (hm''.overPre hpre) ?_
      simp only [gp]
      rw [if_neg (by omega)]
  | anon h2 => cases h2

theorem popReach_bwd {ρ : LLBC.Path} (h : Reach (popN tmp w Rc R) ρ) :
    Reach (popO tmp w Rc R) (gP Rc.length ρ) := by
  induction h with
  | root hget hρ =>
      subst hρ
      exact .root (popN_root hget).1 rfl
  | child _ hread hstep he hρ ih =>
      subst hρ
      exact .child ih (popN_read_bwd hread) hstep he rfl
  | mutLoan _ hl hb hρ ih =>
      subst hρ
      exact .mutLoan ih (popN_read_bwd hl) (popN_read_bwd hb) rfl
  | cyclicMutLoan _ hl hb hρ ih =>
      subst hρ
      exact .cyclicMutLoan ih (popN_read_bwd hl) (popN_read_bwd hb) rfl
  | shrBorrow _ hb hl hρ ih =>
      subst hρ
      exact .shrBorrow ih (popN_read_bwd hb) (popN_read_bwd hl) rfl
  | resBorrow _ hb hl hρ ih =>
      subst hρ
      exact .resBorrow ih (popN_read_bwd hb) (popN_read_bwd hl) rfl
  | cyclicResBorrow _ hb hl hρ ih =>
      subst hρ
      exact .cyclicResBorrow ih (popN_read_bwd hb) (popN_read_bwd hl) rfl

theorem popLoc_bwd (hRc : ∀ e ∈ Rc, e ≠ .frame) (hpre : AlignedPre Ec Rc) {ρ : LLBC.Path}
    {q : Path} (h : Loc (.binding tmp φ :: E) (popN tmp w Rc R) σ ρ q) :
    Loc (.binding tmp φ :: (Ec ++ .frame :: E)) (popO tmp w Rc R) σ (gP Rc.length ρ) q := by
  induction h with
  | binder hm hρ hπ =>
      subst hρ
      exact .binder (popMB_bwd hRc hpre hm) rfl hπ
  | loan hread hloan hσ => exact .loan (popN_read_bwd hread) hloan hσ
  | mutBorrow hread hσ hρ =>
      subst hρ
      exact .mutBorrow (popN_read_bwd hread) hσ rfl
  | cyclicMutBorrow hread hσ hρ =>
      subst hρ
      exact .cyclicMutBorrow (popN_read_bwd hread) hσ rfl
  | box hread hσ hρ hπ =>
      subst hρ
      exact .box (popN_read_bwd hread) hσ rfl hπ
  | field _ hread hf hρ hπ ih =>
      subst hρ
      exact .field ih (popN_read_bwd hread) hf rfl hπ
  | transparentLoan _ hread ht hρ ih =>
      subst hρ
      exact .transparentLoan ih (popN_read_bwd hread) ht rfl

theorem popInPlace_fwd {a c : LLBC.Path} {Pi : PathElems}
    (h : InPlace (popO tmp w Rc R) a Pi c) :
    InPlace (popN tmp w Rc R) (fP Rc.length a) Pi (fP Rc.length c) := by
  induction h with
  | base hPi hρ =>
      subst hρ
      exact .base hPi rfl
  | field hread hf _ hPi ih => exact .field (popN_read_fwd hread).1 hf ih hPi
  | transparentLoan hread ht _ ih => exact .transparentLoan (popN_read_fwd hread).1 ht ih
  | mutLoan hl hb _ ih => exact .mutLoan (popN_read_fwd hl).1 (popN_read_fwd hb).1 ih
  | cyclicMutLoan hl hb _ ih =>
      exact .cyclicMutLoan (popN_read_fwd hl).1 (popN_read_fwd hb).1 ih

theorem popDep_bwd {ℓ ℓ' : LLBC.LoanId} {k : Nat} (h : BorrowDep (popN tmp w Rc R) ℓ ℓ' k) :
    BorrowDep (popO tmp w Rc R) ℓ ℓ' k := by
  induction h with
  | borrow hread hcur hpath hex hk => exact .borrow (popN_read_bwd hread) hcur hpath hex hk
  | loan hread hcur hpath hex hk => exact .loan (popN_read_bwd hread) hcur hpath hex hk
  | trans _ _ hn ih₁ ih₂ => exact .trans ih₁ ih₂ hn

theorem popEnvInv (h : EnvInv D (popO tmp w Rc R)) : EnvInv D (popN tmp w Rc R) := by
  refine EnvInv.corr eqOps (gP Rc.length) h (fun b v hm => ?_)
    (fun ρ' w' hr => ⟨w', popN_read_bwd hr, rfl⟩)
    (fun ρ₁ ρ₂ _ _ _ _ he => gP_inj he)
    (fun _ _ _ ρ_b v_b _ _ _ _ hA hb hlink => ⟨_, v_b, (popN_read_fwd hb).1, hA ▸ hlink⟩)
    (fun _ _ _ ρ_l v_l _ _ _ _ hA hl hlink => ⟨_, v_l, (popN_read_fwd hl).1, hA ▸ hlink⟩)
    (fun _ _ _ hd => popDep_bwd hd)
  rw [mem_bindings_iff] at hm
  simp only [popN, List.mem_cons, List.mem_append] at hm
  rcases hm with hm | hm | hm
  · exact h.layoutWf b v (mem_bindings_iff.mpr (by simp [popO, hm]))
  · simp only [anonE, List.mem_map] at hm
    obtain ⟨e, he, hee⟩ := hm
    cases e with
    | binding b₀ v₀ =>
        simp only [anonOne, LLBC.EnvElem.binding.injEq] at hee
        obtain ⟨_, rfl⟩ := hee
        exact h.layoutWf b₀ v₀ (mem_bindings_iff.mpr (by simp [popO, he]))
    | frame => cases hee
  · exact h.layoutWf b v (mem_bindings_iff.mpr (by simp [popO, hm]))

end Transport

/-! ## Separation, freed blocks and the relation -/

section Rel

variable {tmp : String} {w : LLBC.Value} {Rc R : List LLBC.EnvElem} {φ : BlockId} {Ec E : Env}
  {σ : IdSubst} {Ω₀ : LLBC.Env}

theorem popSep (hRc : ∀ e ∈ Rc, e ≠ .frame) (hpre : AlignedPre Ec Rc)
    (h : Separated (.binding tmp φ :: (Ec ++ .frame :: E)) (popO tmp w Rc R) σ) :
    Separated (.binding tmp φ :: E) (popN tmp w Rc R) σ where
  locUnique ρ q q' hl hl' := h.locUnique _ q q' (popLoc_bwd hRc hpre hl) (popLoc_bwd hRc hpre hl')
  inPlace ρ ρ' q Pi v v' hl hl' hr hr' hc hc' := by
    have := popInPlace_fwd (h.inPlace _ _ q Pi v v' (popLoc_bwd hRc hpre hl)
      (popLoc_bwd hRc hpre hl') (popN_read_bwd hr) (popN_read_bwd hr') hc hc')
    rwa [fP_gP, fP_gP] at this
  boxFresh b i x hσ hm := by
    refine h.boxFresh b i x hσ ?_
    rcases List.mem_cons.mp hm with he | hm
    · rw [he]
      exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _ hm))
  blocksDistinct := by
    refine h.blocksDistinct.sublist (List.Sublist.filterMap _ ?_)
    exact .cons_cons _ ((List.sublist_cons_self _ _).trans (List.sublist_append_right _ _))

theorem popNotIn (hRc : ∀ e ∈ Rc, e ≠ .frame)
    (hov : ∀ (c : Nat) b u, Rc[c]? = some (LLBC.EnvElem.binding b u) → LLBC.Overwritable Ω₀ u)
    (hSB0 : ∀ ρ ℓ τ, LLBC.EnvRead (popO tmp w Rc R) ρ (.shrBorrow ℓ τ) →
      ∃ ρ', LLBC.EnvRead Ω₀ ρ' (.shrBorrow ℓ τ))
    {ρ : LLBC.Path} (hr : Reach (popN tmp w Rc R) ρ) :
    ∀ c X, c < Rc.length → ρ = ⟨c + 1, X⟩ → IPElems X → False := by
  have hcell : ∀ c, c < Rc.length → ∃ b u, Rc[c]? = some (LLBC.EnvElem.binding b u) := by
    intro c hc
    cases he : Rc[c]? with
    | none =>
        simp at he
        omega
    | some e =>
        cases e with
        | binding b u => exact ⟨b, u, rfl⟩
        | frame => exact absurd rfl (hRc _ (List.mem_of_getElem? he))
  have hroot : ∀ c b u, Rc[c]? = some (LLBC.EnvElem.binding b u) →
      LLBC.EnvRead (popO tmp w Rc R) ⟨c + 1, []⟩ u := by
    intro c b u hget
    have hc : c < Rc.length := (List.getElem?_eq_some_iff.mp hget).1
    refine .base ?_ (.base rfl rfl)
    simp only [popO, LLBC.Env.lookup, List.getElem?_cons_succ]
    rw [List.getElem?_append_left hc, hget]
    rfl
  have hin : ∀ c P x, c < Rc.length → IPElems P →
      LLBC.EnvRead (popN tmp w Rc R) ⟨c + 1, P⟩ x → LLBC.Overwritable Ω₀ x := by
    intro c P x hc hP hx
    obtain ⟨b, u, hget⟩ := hcell c hc
    have hx' := popN_read_bwd hx
    have hg : gp Rc.length (c + 1) = c + 1 := by simp only [gp]; rw [if_pos (by omega)]
    change LLBC.EnvRead _ ⟨gp Rc.length (c + 1), P⟩ x at hx'
    rw [hg] at hx'
    exact (hov c b u hget).read_ip (EnvRead.split (hroot c b u hget) hx') hP
  induction hr with
  | root hget hρ =>
      intro c X hc he _
      rw [hρ] at he
      cases he
      exact (popN_root hget).2 ⟨by omega, by omega⟩
  | @child ρ₁ ρ₂ u x e _ _ _ _ hρ ih =>
      intro c X hc he hX
      subst hρ
      obtain ⟨i, P⟩ := ρ₁
      cases he
      exact ih c P hc rfl (fun e' he' => hX e' (by simp [he']))
  | @mutLoan _ ρ_b _ _ _ _ _ _ _ hρ =>
      intro c X hc he hX
      subst hρ
      obtain ⟨i, P⟩ := ρ_b
      cases he
      exact (hX _ (by simp) : IPElem LLBC.PathElem.deref)
  | @cyclicMutLoan _ ρ_b _ _ _ _ _ _ _ _ hρ =>
      intro c X hc he hX
      subst hρ
      obtain ⟨i, P⟩ := ρ_b
      cases he
      exact (hX _ (by simp) : IPElem LLBC.PathElem.cycle)
  | @shrBorrow ρ₁ ρ_l ρ₂ ℓ τ x _ hread hl hρ =>
      intro c X hc he hX
      subst hρ
      obtain ⟨i, P⟩ := ρ_l
      cases he
      have hP : IPElems P := fun e' he' => hX e' (by simp [he'])
      rcases (hin c P _ hc hP hl).inv with hcc | ⟨ℓ', x', hx', hno, _⟩
      · exact hcc
      · cases hx'
        obtain ⟨ρ', h₀⟩ := hSB0 _ _ _ (popN_read_bwd hread)
        exact hno _ _ h₀
  | @resBorrow ρ₁ ρ_l ρ₂ ℓ τ τ_f x _ _ hl hρ =>
      intro c X hc he hX
      subst hρ
      obtain ⟨i, P⟩ := ρ_l
      cases he
      have hP : IPElems P := fun e' he' => hX e' (by simp [he'])
      rcases (hin c P _ hc hP hl).inv with hcc | ⟨_, _, hx', _⟩
      · exact hcc
      · cases hx'
  | @cyclicResBorrow ρ₁ ρ_l ρ₂ ℓ τ τ_f x _ _ hl hρ =>
      intro c X hc he hX
      subst hρ
      obtain ⟨i, P⟩ := ρ_l
      cases he
      have hP : IPElems P := fun e' he' => hX e' (by simp [he'])
      rcases (hin c P _ hc hP hl).inv with hcc | ⟨_, _, hx', _⟩
      · exact hcc
      · cases hx'

theorem snoc_ne_root {ρ : LLBC.Path} {e : LLBC.PathElem} {i : Nat} : ρ ++ [e] ≠ ⟨i, []⟩ := by
  intro he
  have hl : (ρ.projs ++ [e]).length = 0 := congrArg (fun p : LLBC.Path => p.projs.length) he
  simp at hl

theorem popChainBack {c : Nat} {a m : LLBC.Path}
    (hc : Relation.ReflTransGen (SStep (popO tmp w Rc R)) a m) (hm : InReg ⟨c + 1, []⟩ m) :
    InReg ⟨c + 1, []⟩ a := by
  induction hc using Relation.ReflTransGen.head_induction_on with
  | refl => exact hm
  | head hs _ ih =>
      cases hs with
      | loan _ _ hb' =>
          subst hb'
          exact ih.of_snoc snoc_ne_root
      | mutLoan _ _ hb' =>
          subst hb'
          exact absurd (ih.eq_of_snoc (fun h => h)) snoc_ne_root
      | cyclicMutLoan _ _ hb' =>
          subst hb'
          exact absurd (ih.eq_of_snoc (fun h => h)) snoc_ne_root

theorem popNotFreed (hRc : ∀ e ∈ Rc, e ≠ .frame) (hpre : AlignedPre Ec Rc)
    (hov : ∀ (c : Nat) b u, Rc[c]? = some (LLBC.EnvElem.binding b u) → LLBC.Overwritable Ω₀ u)
    (hSB0 : ∀ ρ ℓ τ, LLBC.EnvRead (popO tmp w Rc R) ρ (.shrBorrow ℓ τ) →
      ∃ ρ', LLBC.EnvRead Ω₀ ρ' (.shrBorrow ℓ τ))
    (henv : EnvInv D (popO tmp w Rc R))
    (hsep : Separated (.binding tmp φ :: (Ec ++ .frame :: E)) (popO tmp w Rc R) σ)
    (hσl : ∀ m q X ℓ, Loc (.binding tmp φ :: (Ec ++ .frame :: E)) (popO tmp w Rc R) σ m q →
      LLBC.EnvRead (popO tmp w Rc R) m X → loan X = some ℓ → ∃ p, σ.loan ℓ = some p)
    {ρ : LLBC.Path} {q : Path} (hr : Reach (popN tmp w Rc R) ρ)
    (hl : Loc (.binding tmp φ :: E) (popN tmp w Rc R) σ ρ q) :
    ∀ x, EnvElem.binding x q.id_block ∉ Ec := by
  intro x hm
  obtain ⟨c, u, hc, hget, hmb⟩ := MatchedBinder.inPre hpre hm (.frame :: E) (.frame :: R)
  have hl0 : Loc (.binding tmp φ :: (Ec ++ .frame :: E)) (popO tmp w Rc R) σ ⟨c + 1, []⟩
      ⟨q.id_block, []⟩ := .binder (.binder rfl rfl hmb rfl) rfl rfl
  have h0 : LLBC.EnvRead (popO tmp w Rc R) ⟨c + 1, []⟩ u := by
    refine .base ?_ (.base rfl rfl)
    simp only [popO, LLBC.Env.lookup, List.getElem?_cons_succ]
    rw [List.getElem?_append_left hc, hget]
    rfl
  obtain ⟨v, hv⟩ := hr.read
  have hl₀ : Loc (.binding tmp φ :: (Ec ++ .frame :: E)) (popO tmp w Rc R) σ (gP Rc.length ρ)
      ((⟨q.id_block, []⟩ : Path) ++ q.projs) := popLoc_bwd hRc hpre hl
  obtain ⟨m, hcm, hm'⟩ := Separated.owned henv hsep hσl h0 (hov c _ u hget) hl0 _ _ _ hl₀
    (popN_read_bwd hv)
  obtain ⟨X, hX, hρ⟩ := popChainBack hcm hm'
  obtain ⟨i, P⟩ := ρ
  have hpos : gp Rc.length i = c + 1 := congrArg LLBC.Path.pos hρ
  have hP : P = X := congrArg LLBC.Path.projs hρ
  have hi : i = c + 1 := by
    apply gp_inj (k := Rc.length)
    rw [hpos]
    simp only [gp]
    rw [if_pos (by omega)]
  subst hi hP
  exact popNotIn hRc hov hSB0 hr c P hc rfl hX

end Rel

/-! ## The relation after the pop -/

section Rel2

variable {tmp : String} {w : LLBC.Value} {Rc R : List LLBC.EnvElem} {φ : BlockId} {Ec E : Env}
  {σ : IdSubst} {Ω₀ : LLBC.Env}

theorem Aligned.anonE {E : Env} {R : List LLBC.EnvElem} (h : Aligned E R) :
    ∀ {Rc : List LLBC.EnvElem}, (∀ e ∈ Rc, e ≠ .frame) → Aligned E (anonE Rc ++ R)
  | [], _ => h
  | e :: Rc, hRc => by
      cases e with
      | frame => exact absurd rfl (hRc _ (List.mem_cons_self ..))
      | binding b v =>
          exact .anon (Aligned.anonE h (fun e' h' => hRc e' (List.mem_cons_of_mem _ h'))) rfl

theorem popLocalOK (hRc : ∀ e ∈ Rc, e ≠ .frame) (hpre : AlignedPre Ec Rc)
    (hov : ∀ (c : Nat) b u, Rc[c]? = some (LLBC.EnvElem.binding b u) → LLBC.Overwritable Ω₀ u)
    (hSB0 : ∀ ρ ℓ τ, LLBC.EnvRead (popO tmp w Rc R) ρ (.shrBorrow ℓ τ) →
      ∃ ρ', LLBC.EnvRead Ω₀ ρ' (.shrBorrow ℓ τ))
    {H H' : Heap} (henv : EnvInv D (popO tmp w Rc R))
    (hsep : Separated (.binding tmp φ :: (Ec ++ .frame :: E)) (popO tmp w Rc R) σ)
    (hrel : ∀ n, EnvRel D H (popO tmp w Rc R) σ n (.binding tmp φ :: (Ec ++ .frame :: E))
      (popO tmp w Rc R))
    (hσl : ∀ m q X ℓ, Loc (.binding tmp φ :: (Ec ++ .frame :: E)) (popO tmp w Rc R) σ m q →
      LLBC.EnvRead (popO tmp w Rc R) m X → loan X = some ℓ → ∃ p, σ.loan ℓ = some p)
    (hH : ∀ q v, HeapRead H q v → (∀ x, EnvElem.binding x q.id_block ∉ Ec) → HeapRead H' q v)
    (ρ : LLBC.Path) (q : Path) (hr : Reach (popN tmp w Rc R) ρ)
    (hl : Loc (.binding tmp φ :: E) (popN tmp w Rc R) σ ρ q) :
    ∃ v_r v_l, LLBC.EnvRead (popN tmp w Rc R) ρ v_r ∧ HeapRead H' q v_l ∧
      LocalOK D H' (popN tmp w Rc R) σ q v_l v_r := by
  obtain ⟨u, hu⟩ := hr.read
  obtain ⟨u₀, v_l, hu₀, hh, hok, _⟩ :=
    Reach.localOK henv hsep hrel (popReach_bwd hr) (popLoc_bwd hRc hpre hl)
  cases LLBC.EnvRead.deterministic hu₀ (popN_read_bwd hu)
  have hok' : ∀ (q' : Path) (ρ'' : LLBC.Path), Reach (popN tmp w Rc R) ρ'' →
      Loc (.binding tmp φ :: E) (popN tmp w Rc R) σ ρ'' q' → ∀ v', HeapRead H q' v' →
      HeapRead H' q' v' :=
    fun q' ρ'' hr'' hl'' v' hh' =>
      hH q' v' hh' (popNotFreed hRc hpre hov hSB0 henv hsep hσl hr'' hl'')
  refine ⟨u, v_l, hu, hok' q ρ hr hl v_l hh, ?_⟩
  refine hok.transportH (R := fun a c => a = c) (.refl rfl) (LayRel.refl u)
    (fun _ _ hp => hp) (fun _ _ hb => hb) (fun _ _ _ _ _ hb => ⟨_, _, (popN_read_fwd hb).1⟩)
    (fun _ _ _ _ _ _ hb => ⟨_, _, _, (popN_read_fwd hb).1⟩)
    (fun _ _ _ _ _ _ hl' => ⟨_, _, _, (popN_read_fwd hl').1⟩)
    (fun _ _ _ _ _ _ hl' => ⟨_, _, _, (popN_read_fwd hl').1⟩)
    (fun _ _ _ _ _ hsl => ⟨_, _, popN_read_bwd hsl⟩) ?_ ?_ ?_ ?_ ?_
  · intro ℓ' w' π' v' hu' hσ' hh'
    subst hu'
    exact hok' π' _ (.child hr hu (.mutBorrow rfl rfl (.base rfl rfl)) (by simp) rfl)
      (.mutBorrow hu hσ' rfl) v' hh'
  · intro ℓ' τ π' v' ρ_l w' hu' hσ' hsl hh'
    subst hu'
    exact hok' π' _ (.shrBorrow hr hu hsl rfl)
      (.transparentLoan (.loan hsl rfl hσ') hsl (.inl ⟨_, _, rfl⟩) rfl) v' hh'
  · intro ℓ' τ π' v' hu' hσ' hh'
    subst hu'
    obtain ⟨ρ_l, v_l', hl', hlink⟩ := henv.exclusiveLinked _ _ ℓ' (popN_read_bwd hu) rfl
    cases hlink with
    | resLoan h1 h2 _ _ =>
        subst h1
        cases h2
        have hw' := (popN_read_fwd hl').1
        exact hok' π' _ (.resBorrow hr hu hw' rfl)
          (.transparentLoan (.loan hw' rfl hσ') hw' (.inr (.inl ⟨_, _, _, rfl⟩)) rfl) v' hh'
    | mutLoan _ h2 | cyclicMutLoan _ h2 | cyclicResLoan _ h2 => cases h2
  · intro ℓ' τ π' v' hu' hσ' hh'
    subst hu'
    obtain ⟨ρ_l, v_l', hl', hlink⟩ := henv.exclusiveLinked _ _ ℓ' (popN_read_bwd hu) rfl
    cases hlink with
    | cyclicResLoan h1 h2 _ _ =>
        subst h1
        cases h2
        have hw' := (popN_read_fwd hl').1
        exact hok' π' _ (.cyclicResBorrow hr hu hw' rfl)
          (.transparentLoan (.loan hw' rfl hσ') hw' (.inr (.inr ⟨_, _, _, rfl⟩)) rfl) v' hh'
    | mutLoan _ h2 | cyclicMutLoan _ h2 | resLoan _ h2 => cases h2
  · intro b' w' i v' hu' hσ' hh'
    subst hu'
    exact hok' ⟨i, []⟩ _ (.child hr hu (.derefBox rfl rfl (.base rfl rfl)) (by simp) rfl)
      (.box hu hσ' rfl rfl) v' hh'

theorem popEnvRel (hRc : ∀ e ∈ Rc, e ≠ .frame) (hpre : AlignedPre Ec Rc) (hal : Aligned E R)
    (hov : ∀ (c : Nat) b u, Rc[c]? = some (LLBC.EnvElem.binding b u) → LLBC.Overwritable Ω₀ u)
    (hSB0 : ∀ ρ ℓ τ, LLBC.EnvRead (popO tmp w Rc R) ρ (.shrBorrow ℓ τ) →
      ∃ ρ', LLBC.EnvRead Ω₀ ρ' (.shrBorrow ℓ τ))
    {H H' : Heap} (henv : EnvInv D (popO tmp w Rc R))
    (hsep : Separated (.binding tmp φ :: (Ec ++ .frame :: E)) (popO tmp w Rc R) σ)
    (hrel : ∀ n, EnvRel D H (popO tmp w Rc R) σ n (.binding tmp φ :: (Ec ++ .frame :: E))
      (popO tmp w Rc R))
    (hσl : ∀ m q X ℓ, Loc (.binding tmp φ :: (Ec ++ .frame :: E)) (popO tmp w Rc R) σ m q →
      LLBC.EnvRead (popO tmp w Rc R) m X → loan X = some ℓ → ∃ p, σ.loan ℓ = some p)
    (hH : ∀ q v, HeapRead H q v → (∀ x, EnvElem.binding x q.id_block ∉ Ec) → HeapRead H' q v) :
    ∀ n, EnvRel D H' (popN tmp w Rc R) σ n (.binding tmp φ :: E) (popN tmp w Rc R) :=
  EnvRel.ofLocal (popEnvInv henv) (.binder (hal.anonE hRc) rfl rfl)
    (popLocalOK hRc hpre hov hSB0 henv hsep hrel hσl hH)

end Rel2

/-! ## The PL frame pop -/

/-- The heap after freeing the blocks of the bindings `Ec`. -/
def freeAll (H : Heap) : Env → Heap
  | .binding _ i :: Ec => (freeAll H Ec).update i .freed
  | .frame :: Ec => freeAll H Ec
  | [] => H

theorem freeAll_lookup {H : Heap} : ∀ {Ec : Env} {i : BlockId},
    (∀ x, EnvElem.binding x i ∉ Ec) → (freeAll H Ec).lookup i = H.lookup i
  | [], _, _ => rfl
  | .frame :: Ec, i, h => freeAll_lookup (Ec := Ec) (fun x hm => h x (List.mem_cons_of_mem _ hm))
  | .binding y j :: Ec, i, h => by
      have hne : i ≠ j := fun he => h y (he ▸ List.mem_cons_self ..)
      simp only [freeAll]
      rw [Heap.lookup_update_ne _ _ hne]
      exact freeAll_lookup (fun x hm => h x (List.mem_cons_of_mem _ hm))

theorem freeAll_mem_dom {H : Heap} : ∀ {Ec : Env} {i : BlockId},
    i ∈ (freeAll H Ec).dom → i ∈ H.dom ∨ ∃ x, EnvElem.binding x i ∈ Ec
  | [], _, h => .inl h
  | .frame :: Ec, _, h => (freeAll_mem_dom (Ec := Ec) h).imp_right
      fun ⟨x, hx⟩ => ⟨x, List.mem_cons_of_mem _ hx⟩
  | .binding y j :: Ec, i, h => by
      simp only [freeAll] at h
      rcases Heap.mem_dom_update.mp h with rfl | h
      · exact .inr ⟨y, List.mem_cons_self ..⟩
      · exact (freeAll_mem_dom h).imp_right fun ⟨x, hx⟩ => ⟨x, List.mem_cons_of_mem _ hx⟩

theorem freeAll_dom_of_mem {H : Heap} : ∀ {Ec : Env} {i : BlockId}, i ∈ H.dom →
    i ∈ (freeAll H Ec).dom
  | [], _, h => h
  | .frame :: Ec, _, h => freeAll_dom_of_mem (Ec := Ec) h
  | .binding y j :: Ec, i, h => by
      simp only [freeAll]
      exact Heap.mem_dom_update.mpr (.inr (freeAll_dom_of_mem h))

theorem popFrame_build (H : Heap) (E : Env) : ∀ (Ec : Env), (∀ e ∈ Ec, e ≠ .frame) →
    PL.PopFrame ⟨H, Ec ++ .frame :: E⟩ ⟨freeAll H Ec, E⟩
  | [], _ => .frame rfl rfl
  | .frame :: _, h => absurd rfl (h _ (List.mem_cons_self ..))
  | .binding _ _ :: Ec, h =>
      .binding rfl (popFrame_build H E Ec (fun e he => h e (List.mem_cons_of_mem _ he))) rfl rfl

/-! ## Environment shapes around the pop -/

theorem takeWhile_frame {Rc R : List LLBC.EnvElem} (hRc : ∀ e ∈ Rc, e ≠ .frame) :
    (Rc ++ .frame :: R).takeWhile (fun e => match e with | .frame => false | _ => true) = Rc := by
  induction Rc with
  | nil => rfl
  | cons e Rc ih =>
      cases e with
      | frame => exact absurd rfl (hRc _ (List.mem_cons_self ..))
      | binding b v =>
          simp only [List.cons_append, List.takeWhile_cons]
          rw [ih (fun e' h' => hRc e' (List.mem_cons_of_mem _ h'))]
          rfl

theorem popFrameElems_split {Rc R : List LLBC.EnvElem} (hRc : ∀ e ∈ Rc, e ≠ .frame) :
    LLBC.Env.popFrameElems (Rc ++ .frame :: R) = anonE Rc ++ R := by
  induction Rc with
  | nil => rfl
  | cons e Rc ih =>
      cases e with
      | frame => exact absurd rfl (hRc _ (List.mem_cons_self ..))
      | binding b v =>
          simp only [List.cons_append, LLBC.Env.popFrameElems]
          rw [ih (fun e' h' => hRc e' (List.mem_cons_of_mem _ h'))]
          rfl

theorem AlignedPre.modify {Ec : Env} {Rc : List LLBC.EnvElem} (h : AlignedPre Ec Rc)
    (v : LLBC.Value) : ∀ i, AlignedPre Ec (Rc.modify i (setv v)) := by
  induction h with
  | nil =>
      intro i
      simp only [List.modify_nil]
      exact .nil
  | binder h' ih =>
      intro i
      cases i with
      | zero => exact .binder h'
      | succ i => exact .binder (ih i)
  | anon h' ih =>
      intro i
      cases i with
      | zero => exact .anon h'
      | succ i => exact .anon (ih i)

end BorrowCheck.PL.Sim

end
