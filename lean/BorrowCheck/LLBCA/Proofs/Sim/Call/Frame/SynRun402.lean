module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.OuterNFSynKitA402
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.MembersUnexposedWriteKit248

@[expose] public section

/-! # The V1 clauses along the End run: the pending-activation exemption (round m402A)

Proof-only (`reports/bc3-wA-m402.md`; V1's End-run carry, `reports/bc3-wI-m363.md` cp. 5, A5 of
`reports/bc3-wC-m365.md`). Along the End's checked run, ReorgEnd-ReservedBorrow-Activate at an
outer reserved borrow on a folded spine writes `ARB(…, MB(ℓ, β₀, …, v_p))` there; under V1 neither
the borrow nor the given-back content is exempt. The borrow's initial lifetime is dying (`β₀ = α₀`,
the RB part of `outer_nf_syn`), so it is killed later in the same run, its content going back to its
loan's slot. The run therefore carries the clauses with a PENDING exemption
(`Value.PendMb_m402A dy`: at or below a mutable borrow of a dying initial lifetime, `dy`), discharged
at the run's end by the End rule's premise `Ω_e.noLifetimeFor (Γ.kill Α)` (no mutable borrow with a
dead initial lifetime is left, m365C's `noLifetimeFor_mb_live`).

* `Value.PendMb_m402A`, `Value.FreeP_m402A` (off the folded spine or pending): kept by a write not
  above the path (a write through a mutable borrow keeps its header), by a same-shape rewrite, and
  below a free slot (the arrivals).
* `Env.SynRunG_m402A n S g dy E Ω`: the clauses from the binding position `n` on, subjects `S`
  (`Value.SubjA_m402A` for `outer_nf_syn`, `Value.MbAt_m402A` for `outer_mb_syn`), gate `g`, chains
  read in `E`, conclusion `FreeP ∨ chain`; its binding-update kit, parametric in a subject kit
  (`Env.SubjKit_m402A`).
* `Env.SoftP_m402A dy Ω`: the soft slots of the outer bindings are free.
-/

namespace BorrowCheck.LLBCA

/-! ### The pending exemption -/

/-- Proof-only (round m402A): **`P` is at or below a mutable borrow whose initial lifetime is
    dying** (`dy`). -/
def Value.PendMb_m402A (dy : Lifetime → Prop) (root : Value) (P : PathElems) : Prop :=
  ∃ (Q R : PathElems) (ℓ : LoanId) (β₀ : Lifetime) (β : Option Lifetime) (τ0 τ : BC.Ty) (w : Value),
    P = Q ++ R ∧ Read root Q (.mutBorrow ℓ β₀ β τ0 τ w) ∧ dy β₀

/-- Proof-only (round m402A): **a free path along the End run**: off the folded spine or
    pending. -/
def Value.FreeP_m402A (dy : Lifetime → Prop) (root : Value) (P : PathElems) : Prop :=
  ¬ root.FoldedSpineAlong P ∨ root.PendMb_m402A dy P

/-- Proof-only (round m402A): **a mutable borrow of initial lifetime `a` read at `P`** (the subjects
    of `outer_mb_syn`). -/
def Value.MbAt_m402A (root : Value) (P : PathElems) (a : Lifetime) : Prop :=
  ∃ (ℓ : LoanId) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
    Read root P (.mutBorrow ℓ a α τ_p_0 τ_p w)

/-- Proof-only: **a mutable borrow of view `some a` read at `P`** (the view twin of
    `Value.MbAt_m402A`, used for `CurHiddenPinned2V` at the post-phase walk start). -/
def Value.MbViewAt_m625A (root : Value) (P : PathElems) (a : Lifetime) : Prop :=
  ∃ (ℓ : LoanId) (α₀ : Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
    Read root P (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w)

theorem Value.PendMb_m402A.append {dy : Lifetime → Prop} {root : Value} {P : PathElems}
    (h : root.PendMb_m402A dy P) (Y : PathElems) : root.PendMb_m402A dy (P ++ Y) := by
  obtain ⟨Q, R, ℓ, β₀, β, τ0, τ, w, rfl, hr, hd⟩ := h
  exact ⟨Q, R ++ Y, ℓ, β₀, β, τ0, τ, w, by rw [List.append_assoc], hr, hd⟩

/-- Pending at a sub-value is pending at the root. -/
theorem Value.PendMb_m402A.of_sub {dy : Lifetime → Prop} {root v : Value} {W P : PathElems}
    (hr : Read root W v) (h : v.PendMb_m402A dy P) : root.PendMb_m402A dy (W ++ P) := by
  obtain ⟨Q, R, ℓ, β₀, β, τ0, τ, w, rfl, hq, hd⟩ := h
  exact ⟨W ++ Q, R, ℓ, β₀, β, τ0, τ, w, by rw [List.append_assoc], hr.append hq, hd⟩

/-- **The mutable borrow read at `Q` survives a write not above `Q`** (a write strictly inside it
    keeps its header). -/
theorem Value.mb_write_m402A {root out x : Value} {W Q : PathElems} {ℓ : LoanId} {β₀ : Lifetime}
    {β : Option Lifetime} {τ0 τ : BC.Ty} {w : Value}
    (hr : Read root Q (.mutBorrow ℓ β₀ β τ0 τ w)) (hw : Write root W x out) (hW : ¬ W <+: Q) :
    ∃ w', Read out Q (.mutBorrow ℓ β₀ β τ0 τ w') := by
  obtain ⟨n', hr', hn'⟩ := Write.read_not_below_tuD hw hr hW
  rcases hn' with rfl | ⟨Z, -, hZ, hwZ⟩
  · exact ⟨w, hr'⟩
  · obtain ⟨w', rfl⟩ := Write.mutBorrow_fwd_tuD hwZ hZ
    exact ⟨w', hr'⟩

/-- **Pending is kept by a write not above the path.** -/
theorem Value.PendMb_m402A.write {dy : Lifetime → Prop} {root out x : Value} {W P : PathElems}
    (h : root.PendMb_m402A dy P) (hw : Write root W x out) (hW : ¬ W <+: P) :
    out.PendMb_m402A dy P := by
  obtain ⟨Q, R, ℓ, β₀, β, τ0, τ, w, rfl, hr, hd⟩ := h
  obtain ⟨w', hr'⟩ := Value.mb_write_m402A hr hw fun h' => hW (h'.trans (List.prefix_append _ _))
  exact ⟨Q, R, ℓ, β₀, β, τ0, τ, w', rfl, hr', hd⟩

/-- **Free is kept by a write not above the path.** -/
theorem Value.FreeP_m402A.write {dy : Lifetime → Prop} {root out x u : Value} {W P : PathElems}
    (h : root.FreeP_m402A dy P) (hm : Read root W u) (hw : Write root W x out) (hW : ¬ W <+: P) :
    out.FreeP_m402A dy P := by
  rcases h with hns | hp
  · exact .inl fun hs' => hns (Value.FoldedSpineAlong.write_tuD hs' (Write.reverse_tuD hw hm)
      fun e Y he => hW ⟨e :: Y, he.symm⟩)
  · exact .inr (hp.write hw hW)

/-- **Below a free slot holding no mutable borrow, whatever is written stays free** (the
    arrivals). -/
theorem Value.FreeP_m402A.arrival {dy : Lifetime → Prop} {root out x u : Value} {W : PathElems}
    (h : root.FreeP_m402A dy W) (hm : Read root W u) (hw : Write root W x out)
    (hu : ∀ ℓ β₀ β τ0 τ w, u ≠ .mutBorrow ℓ β₀ β τ0 τ w) (Y : PathElems) :
    out.FreeP_m402A dy (W ++ Y) := by
  rcases h with hns | ⟨Q, R, ℓ, β₀, β, τ0, τ, w, rfl, hr, hd⟩
  · exact .inl (Value.offSpine_arrival_m402A hns hm hw Y)
  · cases R with
    | nil =>
        rw [List.append_nil] at hm
        exact absurd (Read.det hm hr) (hu ℓ β₀ β τ0 τ w)
    | cons e R =>
        refine .inr ?_
        have hW : ¬ Q ++ e :: R <+: Q := fun h' => by
          have := h'.length_le
          simp at this
          omega
        obtain ⟨w', hr'⟩ := Value.mb_write_m402A hr hw hW
        exact ⟨Q, (e :: R) ++ Y, ℓ, β₀, β, τ0, τ, w', by rw [List.append_assoc], hr', hd⟩

/-- **Free at the written path, the old node being no mutable borrow or a mutable borrow
    rewritten as one of the same initial lifetime** (`hum`). -/
theorem Value.FreeP_m402A.write_at {dy : Lifetime → Prop} {root out x u : Value} {W : PathElems}
    (h : root.FreeP_m402A dy W) (hm : Read root W u) (hw : Write root W x out)
    (hum : ∀ ℓ β₀ β τ0 τ w, u = .mutBorrow ℓ β₀ β τ0 τ w → dy β₀ →
      ∃ ℓ' β' τ0' τ' w', x = .mutBorrow ℓ' β₀ β' τ0' τ' w') :
    out.FreeP_m402A dy W := by
  rcases h with hns | ⟨Q, R, ℓ, β₀, β, τ0, τ, w, rfl, hr, hd⟩
  · exact .inl fun hs => hns ((Value.FoldedSpineAlong.write_at_iff_m360A hm hw).mp hs)
  · cases R with
    | nil =>
        rw [List.append_nil] at hm hw ⊢
        obtain ⟨ℓ', β', τ0', τ', w', rfl⟩ := hum ℓ β₀ β τ0 τ w (Read.det hm hr) hd
        exact .inr ⟨Q, [], ℓ', β₀, β', τ0', τ', w', by rw [List.append_nil], hw.readback, hd⟩
    | cons e R =>
        refine .inr ?_
        have hW : ¬ Q ++ e :: R <+: Q := fun h' => by
          have := h'.length_le
          simp at this
          omega
        obtain ⟨w', hr'⟩ := Value.mb_write_m402A hr hw hW
        exact ⟨Q, e :: R, ℓ, β₀, β, τ0, τ, w', rfl, hr', hd⟩

/-! ### The generic clause along the run -/

/-- Proof-only (round m402A): **a subject kit**: subjects are read nodes, read back across a write
    not above them, and those below a write are the written node's. -/
structure Env.SubjKit_m402A (S : Value → PathElems → Lifetime → Prop) : Prop where
  back : ∀ {root out x u : Value} {W P : PathElems} {a : Lifetime}, Read root W u →
    Write root W x out → ¬ W <+: P → S out P a → S root P a
  below : ∀ {root out x : Value} {W Y : PathElems} {a : Lifetime}, Write root W x out →
    S out (W ++ Y) a → S x Y a
  ofRead : ∀ {root n : Value} {P : PathElems} {a : Lifetime}, Read root P n → S n [] a → S root P a
  sameBack : ∀ {root out x u : Value} {W P : PathElems} {a : Lifetime}, Write out W u root →
    Read out W x → (∀ e, u.childAt e = x.childAt e) → (∀ a, S x [] a → S u [] a) →
    S out P a → S root P a

/-- The subject kit of `Value.LandSubjectAt`. -/
theorem Env.subjKitLand_m402A : Env.SubjKit_m402A Value.LandSubjectAt where
  back hm hw hW hs := hs.write_tuD (Write.reverse_tuD hw hm) hW
  below hw hs := by
    obtain ⟨n, hrn, hn⟩ := Value.LandSubjectAt.split_tuD hs
    obtain ⟨w, hrw, hwn⟩ := Read.split hrn
    obtain rfl := Read.det hrw hw.readback
    exact Value.LandSubjectAt.of_read_tuD hwn hn
  ofRead hr hs := Value.LandSubjectAt.of_read_tuD hr hs
  sameBack hwr hrx hc hat hs := by
    obtain ⟨m, hrm, hm⟩ := Value.LandSubjectAt.split_tuD hs
    obtain ⟨m', hrm', hm'⟩ := Write.read_same_tuD hwr hrx hc hrm
    rcases hm' with ⟨-, rfl, rfl⟩ | rfl | ⟨Z, -, hZ, hwZ⟩
    · exact Value.LandSubjectAt.of_read_tuD hrm' (hat _ hm)
    · exact Value.LandSubjectAt.of_read_tuD hrm' hm
    · exact Value.LandSubjectAt.of_read_tuD hrm' (Value.LandSubjectAt.fwd_tuD hm hwZ hZ)

/-- The subject kit of `Value.RbNeAt_m402A`. -/
theorem Env.subjKitRb_m402A : Env.SubjKit_m402A Value.RbNeAt_m402A where
  back hm hw hW hs := hs.write (Write.reverse_tuD hw hm) hW
  below hw hs := by
    obtain ⟨res, ℓ, α, τ_p, τs, β₀, β, τ_f_0, τ_f, hr, hne⟩ := hs
    obtain ⟨w, hrw, hwn⟩ := Read.split hr
    obtain rfl := Read.det hrw hw.readback
    exact ⟨res, ℓ, α, τ_p, τs, β₀, β, τ_f_0, τ_f, hwn, hne⟩
  ofRead hr hs := by
    have h := hs.append hr
    rwa [List.append_nil] at h
  sameBack hwr hrx hc hat hs := by
    obtain ⟨m, hrm, hm⟩ := hs.split
    obtain ⟨m', hrm', hm'⟩ := Write.read_same_tuD hwr hrx hc hrm
    rcases hm' with ⟨-, rfl, rfl⟩ | rfl | ⟨Z, -, hZ, hwZ⟩
    · have h := (hat _ hm).append hrm'
      rwa [List.append_nil] at h
    · have h := hm.append hrm'
      rwa [List.append_nil] at h
    · obtain ⟨_, _, _, _, _, _, _, _, _, rfl, -⟩ := hm.nil_cases
      obtain ⟨u, -, hu, -, -⟩ := Write.split (π₀ := Z) (π₁ := [])
        (by rw [List.append_nil]; exact hwZ)
      exact absurd (Value.resBorrow_read_nil_m402A hu) hZ

/-- The subject kit of `outer_nf_syn`. -/
theorem Env.subjKitA_m402A : Env.SubjKit_m402A Value.SubjA_m402A where
  back hm hw hW hs := hs.write (Write.reverse_tuD hw hm) hW
  below hw hs := by
    obtain ⟨n, hrn, hn⟩ := hs.split
    obtain ⟨w, hrw, hwn⟩ := Read.split hrn
    obtain rfl := Read.det hrw hw.readback
    exact Value.SubjA_m402A.of_read hwn hn
  ofRead hr hs := Value.SubjA_m402A.of_read hr hs
  sameBack hwr hrx hc hat hs := by
    obtain ⟨m, hrm, hm⟩ := hs.split
    obtain ⟨m', hrm', hm'⟩ := Write.read_same_tuD hwr hrx hc hrm
    rcases hm' with ⟨-, rfl, rfl⟩ | rfl | ⟨Z, -, hZ, hwZ⟩
    · exact Value.SubjA_m402A.of_read hrm' (hat _ hm)
    · exact Value.SubjA_m402A.of_read hrm' hm
    · exact Value.SubjA_m402A.of_read hrm' (hm.fwd hwZ hZ)

/-- The subject kit of `outer_mb_syn`. -/
theorem Env.subjKitMb_m402A : Env.SubjKit_m402A Value.MbAt_m402A where
  back hm hw hW hs := by
    obtain ⟨ℓ, α, τ0, τ, w, hr⟩ := hs
    obtain ⟨w₀, hr₀⟩ := Write.mutBorrow_back_m248B hw hm hr hW
    exact ⟨ℓ, α, τ0, τ, w₀, hr₀⟩
  below hw hs := by
    obtain ⟨ℓ, α, τ0, τ, w, hr⟩ := hs
    obtain ⟨n, hrn, hn⟩ := Read.split hr
    obtain rfl := Read.det hrn hw.readback
    exact ⟨ℓ, α, τ0, τ, w, hn⟩
  ofRead hr hs := by
    obtain ⟨ℓ, α, τ0, τ, w, hn⟩ := hs
    obtain rfl := (Read.det hn (.base rfl rfl)).symm
    exact ⟨ℓ, α, τ0, τ, w, hr⟩
  sameBack hwr hrx hc hat hs := by
    obtain ⟨ℓ, α, τ0, τ, w, hrm⟩ := hs
    obtain ⟨m', hrm', hm'⟩ := Write.read_same_tuD hwr hrx hc hrm
    rcases hm' with ⟨-, rfl, rfl⟩ | rfl | ⟨Z, -, hZ, hwZ⟩
    · obtain ⟨ℓ', α', τ0', τ', w', hu⟩ := hat _ ⟨ℓ, α, τ0, τ, w, .base rfl rfl⟩
      obtain rfl := (Read.det hu (.base rfl rfl)).symm
      exact ⟨ℓ', α', τ0', τ', w', hrm'⟩
    · exact ⟨ℓ, α, τ0, τ, w, hrm'⟩
    · obtain ⟨w', rfl⟩ := Write.mutBorrow_fwd_tuD hwZ hZ
      exact ⟨ℓ, α, τ0, τ, w', hrm'⟩

/-- The subject kit of `Value.MbViewAt_m625A` (the view twin of `Env.subjKitMb_m402A`). -/
theorem Env.subjKitMbView_m625A : Env.SubjKit_m402A Value.MbViewAt_m625A where
  back hm hw hW hs := by
    obtain ⟨ℓ, α₀, τ0, τ, w, hr⟩ := hs
    obtain ⟨w₀, hr₀⟩ := Write.mutBorrow_back_m248B hw hm hr hW
    exact ⟨ℓ, α₀, τ0, τ, w₀, hr₀⟩
  below hw hs := by
    obtain ⟨ℓ, α₀, τ0, τ, w, hr⟩ := hs
    obtain ⟨n, hrn, hn⟩ := Read.split hr
    obtain rfl := Read.det hrn hw.readback
    exact ⟨ℓ, α₀, τ0, τ, w, hn⟩
  ofRead hr hs := by
    obtain ⟨ℓ, α₀, τ0, τ, w, hn⟩ := hs
    obtain rfl := (Read.det hn (.base rfl rfl)).symm
    exact ⟨ℓ, α₀, τ0, τ, w, hr⟩
  sameBack hwr hrx hc hat hs := by
    obtain ⟨ℓ, α₀, τ0, τ, w, hrm⟩ := hs
    obtain ⟨m', hrm', hm'⟩ := Write.read_same_tuD hwr hrx hc hrm
    rcases hm' with ⟨-, rfl, rfl⟩ | rfl | ⟨Z, -, hZ, hwZ⟩
    · obtain ⟨ℓ', α₀', τ0', τ', w', hu⟩ := hat _ ⟨ℓ, α₀, τ0, τ, w, .base rfl rfl⟩
      obtain rfl := (Read.det hu (.base rfl rfl)).symm
      exact ⟨ℓ', α₀', τ0', τ', w', hrm'⟩
    · exact ⟨ℓ, α₀, τ0, τ, w, hrm'⟩
    · obtain ⟨w', rfl⟩ := Write.mutBorrow_fwd_tuD hwZ hZ
      exact ⟨ℓ, α₀, τ0, τ, w', hrm'⟩

/-- Proof-only (round m402A): **the clauses along the End run**: from the binding position `n` on,
    a subject `S` of a lifetime passing the gate `g` is free (off the folded spine or pending) or
    chain-landed in `E`. -/
def Env.SynRunG_m402A (n : Nat) (S : Value → PathElems → Lifetime → Prop) (g : Lifetime → Prop)
    (dy : Lifetime → Prop) (E Ω : Env) : Prop :=
  ∀ (i : Nat) (x : String) (root : Value) (P : PathElems) (a : Lifetime),
    n ≤ i → Ω.bindings[i]? = some (.named x, root) → S root P a → g a →
    root.FreeP_m402A dy P ∨ root.InsideFoldedHidingChainAlong E P a

/-- Into the run form from the V1 form (`¬ spine ∨ chain`). -/
theorem Env.SynRunG_m402A.of_plain {n : Nat} {S : Value → PathElems → Lifetime → Prop}
    {g : Lifetime → Prop} (dy : Lifetime → Prop) {E Ω : Env}
    (h : ∀ (i : Nat) (x : String) (root : Value) (P : PathElems) (a : Lifetime),
      n ≤ i → Ω.bindings[i]? = some (.named x, root) → S root P a → g a →
      ¬ root.FoldedSpineAlong P ∨ root.InsideFoldedHidingChainAlong E P a) :
    Env.SynRunG_m402A n S g dy E Ω := by
  intro i x root P a hi hb hs hg
  rcases h i x root P a hi hb hs hg with h1 | h2
  · exact .inl (.inl h1)
  · exact .inr h2

/-- **Out of the run form when nothing is pending** (no mutable borrow of a dying initial
    lifetime is read in an outer binding). -/
theorem Env.SynRunG_m402A.to_plain {n : Nat} {S : Value → PathElems → Lifetime → Prop}
    {g : Lifetime → Prop} {dy : Lifetime → Prop} {E Ω : Env} (h : Env.SynRunG_m402A n S g dy E Ω)
    (hno : ∀ (i : Nat) (b : BC.Binder) (root : Value) (Q : PathElems) (ℓ : LoanId) (β₀ : Lifetime)
      (β : Option Lifetime) (τ0 τ : BC.Ty) (w : Value), n ≤ i → Ω.bindings[i]? = some (b, root) →
      Read root Q (.mutBorrow ℓ β₀ β τ0 τ w) → ¬ dy β₀) :
    ∀ (i : Nat) (x : String) (root : Value) (P : PathElems) (a : Lifetime),
      n ≤ i → Ω.bindings[i]? = some (.named x, root) → S root P a → g a →
      ¬ root.FoldedSpineAlong P ∨ root.InsideFoldedHidingChainAlong E P a := by
  intro i x root P a hi hb hs hg
  rcases h i x root P a hi hb hs hg with (h1 | ⟨Q, R, ℓ, β₀, β, τ0, τ, w, -, hr, hd⟩) | h2
  · exact .inl h1
  · exact absurd hd (hno i _ root Q ℓ β₀ β τ0 τ w hi hb hr)
  · exact .inr h2

/-- The gate may shrink, the offset grow, the chain environment's chains grow. -/
theorem Env.SynRunG_m402A.mono {n n' : Nat} {S : Value → PathElems → Lifetime → Prop}
    {g g' : Lifetime → Prop} {dy : Lifetime → Prop} {E E' Ω : Env}
    (h : Env.SynRunG_m402A n S g dy E Ω) (hn : n ≤ n') (hg : ∀ a, g' a → g a)
    (hC : ∀ a, Env.chain E a ⊆ Env.chain E' a) : Env.SynRunG_m402A n' S g' dy E' Ω := by
  intro i x root P a hi hb hs hg'
  rcases h i x root P a (hn.trans hi) hb hs (hg a hg') with h1 | h2
  · exact .inl h1
  · exact .inr (h2.of_chain_m354A hC)

/-- **Across the update of one binding by a write** (any frame): a subject not below the write is
    an old one; one below it, in a named binding from the offset on, is handled by `hx`. -/
theorem Env.SynRunG_m402A.update {n : Nat} {S : Value → PathElems → Lifetime → Prop}
    {g : Lifetime → Prop} {dy : Lifetime → Prop} {E Ω : Env} (K : Env.SubjKit_m402A S) {i : Nat}
    {b : BC.Binder} {root out u x : Value} {W : PathElems}
    (h : Env.SynRunG_m402A n S g dy E Ω) (hget : Ω.bindings[i]? = some (b, root))
    (hm : Read root W u) (hw : Write root W x out)
    (hx : n ≤ i → ∀ x', b = .named x' → ∀ Y a, S x Y a → g a →
      out.FreeP_m402A dy (W ++ Y) ∨ out.InsideFoldedHidingChainAlong E (W ++ Y) a) :
    Env.SynRunG_m402A n S g dy E (Ω.update i out) := by
  intro j x' r P a hj hb hs hg
  rw [Env.bindings_update Ω i out hget] at hb
  have hlt : i < Ω.bindings.length := (List.getElem?_eq_some_iff.mp hget).1
  by_cases hji : j = i
  · subst hji
    rw [List.getElem?_set_self hlt] at hb
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
    by_cases hWP : W <+: P
    · obtain ⟨Y, rfl⟩ := hWP
      exact hx hj x' rfl Y a (K.below hw hs) hg
    · rcases h j x' root P a hj hget (K.back hm hw hWP hs) hg with h1 | h2
      · exact .inl (h1.write hm hw hWP)
      · exact .inr (h2.write_tuD hw hWP)
  · rw [List.getElem?_set_ne (Ne.symm hji)] at hb
    exact h j x' r P a hj hb hs hg

/-- **Across a write at a free slot holding no mutable borrow** (the give-backs' arrivals). -/
theorem Env.SynRunG_m402A.slotWrite {n : Nat} {S : Value → PathElems → Lifetime → Prop}
    {g : Lifetime → Prop} {dy : Lifetime → Prop} {E Ω : Env} (K : Env.SubjKit_m402A S) {i : Nat}
    {b : BC.Binder} {root out u x : Value} {W : PathElems}
    (h : Env.SynRunG_m402A n S g dy E Ω) (hget : Ω.bindings[i]? = some (b, root))
    (hm : Read root W u) (hw : Write root W x out)
    (hu : ∀ ℓ β₀ β τ0 τ w, u ≠ .mutBorrow ℓ β₀ β τ0 τ w)
    (hs : n ≤ i → ∀ x', b = .named x' → root.FreeP_m402A dy W) :
    Env.SynRunG_m402A n S g dy E (Ω.update i out) :=
  h.update K hget hm hw fun hi x' hx Y _ _ _ => .inl ((hs hi x' hx).arrival hm hw hu Y)

/-- **Across a gated write**: the written node's subjects at its root are the old node's (`hat`),
    an old mutable borrow there of a dying initial lifetime is rewritten as one (`hum`), its deeper
    subjects are free in it (`hbelow`). -/
theorem Env.SynRunG_m402A.writeGate {n : Nat} {S : Value → PathElems → Lifetime → Prop}
    {g : Lifetime → Prop} {dy : Lifetime → Prop} {E Ω : Env} (K : Env.SubjKit_m402A S) {i : Nat}
    {b : BC.Binder} {root out u x : Value} {W : PathElems}
    (h : Env.SynRunG_m402A n S g dy E Ω) (hget : Ω.bindings[i]? = some (b, root))
    (hm : Read root W u) (hw : Write root W x out)
    (hbelow : ∀ e Y a, S x (e :: Y) a → x.FreeP_m402A dy (e :: Y))
    (hat : ∀ a, S x [] a → S u [] a)
    (hum : ∀ ℓ β₀ β τ0 τ w, u = .mutBorrow ℓ β₀ β τ0 τ w → dy β₀ →
      ∃ ℓ' β' τ0' τ' w', x = .mutBorrow ℓ' β₀ β' τ0' τ' w') :
    Env.SynRunG_m402A n S g dy E (Ω.update i out) := by
  refine h.update K hget hm hw fun hi x' hx Y a hl hg => ?_
  subst hx
  cases Y with
  | nil =>
      rw [List.append_nil]
      rcases h i x' root W a hi hget (K.ofRead hm (hat a hl)) hg with h1 | h2
      · exact .inl (h1.write_at hm hw hum)
      · exact .inr (h2.write_at_m1w3 hw)
  | cons e Y =>
      rcases hbelow e Y a hl with hns | hp
      · exact .inl (.inl fun hs => hns ((Value.FoldedSpineAlong.append_iff_tuD hw.readback).mp hs).2)
      · exact .inl (.inr (hp.of_sub hw.readback))

/-- **Across the write of a leaf that is no subject.** -/
theorem Env.SynRunG_m402A.leaf {n : Nat} {S : Value → PathElems → Lifetime → Prop}
    {g : Lifetime → Prop} {dy : Lifetime → Prop} {E Ω : Env} (K : Env.SubjKit_m402A S) {i : Nat}
    {b : BC.Binder} {root out u x : Value} {W : PathElems}
    (h : Env.SynRunG_m402A n S g dy E Ω) (hget : Ω.bindings[i]? = some (b, root))
    (hm : Read root W u) (hw : Write root W x out)
    (hxS : ∀ e Y, ¬ x.FoldedSpineAlong (e :: Y)) (hxL : ∀ a, ¬ S x [] a) :
    Env.SynRunG_m402A n S g dy E (Ω.update i out) := by
  refine h.update K hget hm hw fun hi x' hx Y a hl _ => ?_
  cases Y with
  | nil => exact absurd hl (hxL a)
  | cons e T =>
      exact .inl (.inl fun hs => hxS e T ((Value.FoldedSpineAlong.append_iff_tuD hw.readback).mp hs).2)

/-- **Free is kept by a same-shape rewrite** (children kept, `hc`; an old mutable borrow of a dying
    initial lifetime at the rewritten node rewritten as one, `hum`). -/
theorem Value.FreeP_m402A.write_same {dy : Lifetime → Prop} {root out x n : Value}
    {W P : PathElems} (h : root.FreeP_m402A dy P) (hw : Write root W x out) (hr : Read root W n)
    (hH : Value.WalkHeadEqTuD n x) (hH' : Value.WalkHeadEqTuD x n)
    (hum : ∀ ℓ β₀ β τ0 τ w, n = .mutBorrow ℓ β₀ β τ0 τ w → dy β₀ →
      ∃ ℓ' β' τ0' τ' w', x = .mutBorrow ℓ' β₀ β' τ0' τ' w') :
    out.FreeP_m402A dy P := by
  have hwr := Write.reverse_tuD hw hr
  have hrx := hw.readback
  rcases h with hns | ⟨Q, R, ℓ, β₀, β, τ0, τ, w, rfl, hq, hd⟩
  · exact .inl fun hs' => hns (Value.FoldedSpineAlong.write_same_tuD hs' hwr hrx hH')
  · refine .inr ?_
    obtain ⟨m', hrm', hm'⟩ := Write.read_same_tuD hw hr hH.1 hq
    rcases hm' with ⟨rfl, hmn, rfl⟩ | rfl | ⟨Z, rfl, hZ, hwZ⟩
    · obtain ⟨ℓ', β', τ0', τ', w', rfl⟩ := hum ℓ β₀ β τ0 τ w hmn.symm hd
      exact ⟨W, R, ℓ', β₀, β', τ0', τ', w', rfl, hrm', hd⟩
    · exact ⟨Q, R, ℓ, β₀, β, τ0, τ, w, rfl, hrm', hd⟩
    · obtain ⟨w', rfl⟩ := Write.mutBorrow_fwd_tuD hwZ hZ
      exact ⟨Q, R, ℓ, β₀, β, τ0, τ, w', rfl, hrm', hd⟩

/-- **Across a same-shape rewrite of one binding** (any frame; children kept): a subject of the
    target is one of the source (`hat` at the rewritten node), its freedom and hiding chain carry
    over. -/
theorem Env.SynRunG_m402A.same {n : Nat} {S : Value → PathElems → Lifetime → Prop}
    {g : Lifetime → Prop} {dy : Lifetime → Prop} {E Ω : Env} (K : Env.SubjKit_m402A S) {i : Nat}
    {b : BC.Binder} {root out x u : Value} {W : PathElems}
    (h : Env.SynRunG_m402A n S g dy E Ω) (hget : Ω.bindings[i]? = some (b, root))
    (hw : Write root W x out) (hr : Read root W u)
    (hH : Value.WalkHeadEqTuD u x) (hH' : Value.WalkHeadEqTuD x u)
    (hat : ∀ a, S x [] a → S u [] a)
    (hum : ∀ ℓ β₀ β τ0 τ w, u = .mutBorrow ℓ β₀ β τ0 τ w → dy β₀ →
      ∃ ℓ' β' τ0' τ' w', x = .mutBorrow ℓ' β₀ β' τ0' τ' w') :
    Env.SynRunG_m402A n S g dy E (Ω.update i out) := by
  have hwr := Write.reverse_tuD hw hr
  have hrx := hw.readback
  have hlt : i < Ω.bindings.length := (List.getElem?_eq_some_iff.mp hget).1
  intro j x' r P a hj hb hs hg
  rw [Env.bindings_update Ω i out hget] at hb
  by_cases hji : j = i
  · subst hji
    rw [List.getElem?_set_self hlt] at hb
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
    rcases h j x' root P a hj hget (K.sameBack hwr hrx hH'.1 hat hs) hg with h1 | h2
    · exact .inl (Value.FreeP_m402A.write_same h1 hw hr hH hH' hum)
    · exact .inr (h2.write_same_tuD hw hr hH)
  · rw [List.getElem?_set_ne (Ne.symm hji)] at hb
    exact h j x' r P a hj hb hs hg

end BorrowCheck.LLBCA

end
