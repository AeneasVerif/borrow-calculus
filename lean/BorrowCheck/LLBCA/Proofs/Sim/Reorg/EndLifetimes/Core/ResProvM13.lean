module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Core.SlotClassM11
public import BorrowCheck.LLBCA.Proofs.Typing.ReservedTransport
public import BorrowCheck.LLBCA.Proofs.Sim.Paths.WriteReadCases

/-!
# The provenance of reserved borrows along a lifetime-ending run (round m13)

Every reserved borrow at a later state of a `ReorgEnd` run was, with the same reservation and
initial future lifetime, a reserved borrow of its start (`ReorgEnd.resBorrowProv_m13`): the
in-place steps rewrite nodes keeping their children, the moving steps write values built from
the moved content and leaves, and value subtyping keeps the reserved pairing fields
(`Subtype.reserved_origin`). This discharges the named residue `ReorgEnd.ResBorrowProvM11`.
Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

/-- Proof-only (m13): **`v` holds a reserved borrow with reservation `a` and initial future
    lifetime `b`**. -/
def Value.HasResPairM13 (v : Value) (a b : Lifetime) : Prop :=
  ∃ (R : PathElems) (res : Bool) (ℓ : LoanId) (α : Lifetime) (τ_p : BC.Ty) (τs : List BC.Ty)
    (β : Option Lifetime) (τ_f_0 τ_f : BC.Ty),
    Read v R (.resBorrow res ℓ a α τ_p τs b β τ_f_0 τ_f)

/-- Proof-only (m13): **`Ω` holds a reserved borrow with the pair `(a, b)`**. -/
def Env.HasResPairM13 (Ω : Env) (a b : Lifetime) : Prop :=
  ∃ (π : Path) (res : Bool) (ℓ : LoanId) (α : Lifetime) (τ_p : BC.Ty) (τs : List BC.Ty)
    (β : Option Lifetime) (τ_f_0 τ_f : BC.Ty),
    EnvRead Ω π (.resBorrow res ℓ a α τ_p τs b β τ_f_0 τ_f)

theorem Value.HasResPairM13.child_m13 {v c : Value} {e : PathElem} {a b : Lifetime}
    (hc : v.childAt e = some c) (h : c.HasResPairM13 a b) : v.HasResPairM13 a b := by
  obtain ⟨R, res, ℓ, α, τ_p, τs, β, τ_f_0, τ_f, hr⟩ := h
  exact ⟨e :: R, res, ℓ, α, τ_p, τs, β, τ_f_0, τ_f, Read.cons_iff.mpr ⟨c, hc, hr⟩⟩

theorem Env.HasResPairM13.of_read_m13 {Ω : Env} {π : Path} {v : Value} {a b : Lifetime}
    (hr : EnvRead Ω π v) (h : v.HasResPairM13 a b) : Env.HasResPairM13 Ω a b := by
  obtain ⟨R, res, ℓ, α, τ_p, τs, β, τ_f_0, τ_f, hR⟩ := h
  obtain ⟨pos, P⟩ := π
  exact ⟨⟨pos, P ++ R⟩, res, ℓ, α, τ_p, τs, β, τ_f_0, τ_f, EnvRead.append hr hR⟩

/-- A value without reserved records holds no reserved borrow. -/
theorem Value.HasResPairM13.records_m13 {v : Value} {a b : Lifetime} (h : v.HasResPairM13 a b) :
    v.reservedRecords ≠ [] := by
  obtain ⟨R, res, ℓ, α, τ_p, τs, β, τ_f_0, τ_f, hr⟩ := h
  have hm := hr.reservedRecords_mem (d := ⟨1, ℓ, [a, b], τ_p, none, ∅, τ_f⟩) rfl
  intro he
  rw [he] at hm
  exact List.not_mem_nil hm

/-- **Value subtyping keeps the reserved pairs** (backwards, `Subtype.reserved_origin`). -/
theorem Value.HasResPairM13.of_subtype_m13 {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {Λ : Finset LoanId} {v w : Value} {a b : Lifetime}
    (hs : Subtype D Δ Γ Α Λ v w) (h : w.HasResPairM13 a b) : v.HasResPairM13 a b := by
  obtain ⟨R, res, ℓ, α, τ_p, τs, β, τ_f_0, τ_f, hr⟩ := h
  obtain ⟨Q, src, d₀, hrq, hd₀, hrel, -⟩ :=
    hs.reserved_origin hr (d := ⟨1, ℓ, [a, b], τ_p, none, ∅, τ_f⟩) rfl
  obtain ⟨hkey, -⟩ := hrel
  obtain ⟨f₀, ℓ₀, ls₀, p₀, c₀, cs₀, k₀⟩ := d₀
  simp only [ReservedDescriptor.key, Prod.mk.injEq] at hkey
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hkey
  obtain ⟨res', α', ts', β', f₀', rfl⟩ := Value.reservedDescriptor_resBorrow hd₀
  exact ⟨Q, res', _, α', _, ts', β', f₀', k₀, hrq⟩

/-- **Value sequences keep the reserved pairs** (backwards). -/
theorem Value.HasResPairM13.of_seq_m13 {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {a b : Lifetime} :
    ∀ {Λ : Finset LoanId} {v : Value} {τs : List BC.Ty} {v_f : Value},
      subtypedValSequence D Δ Γ Α Λ v τs v_f → v_f.HasResPairM13 a b → v.HasResPairM13 a b
  | _, v, [], v_f, h, hf => by
      have h' : v = v_f := h
      subst h'
      exact hf
  | _, _, _ :: _, _, h, hf => by
      obtain ⟨v', hsub, -, -, hrest⟩ := h
      exact Value.HasResPairM13.of_subtype_m13 hsub (Value.HasResPairM13.of_seq_m13 hrest hf)

/-- A reserved borrow has no children. -/
theorem Value.resBorrow_childAt_m13 {res : Bool} {ℓ : LoanId} {a α b : Lifetime} {τ_p : BC.Ty}
    {τs : List BC.Ty} {β : Option Lifetime} {τ_f_0 τ_f : BC.Ty} (e : PathElem) :
    (Value.resBorrow res ℓ a α τ_p τs b β τ_f_0 τ_f).childAt e = none := by
  cases e with
  | var | deref | loan | cycle | bot | field | ifThenElse => rfl

/-- **Reserved pairs inside a written value come from the source or from the new node**. -/
theorem Value.HasResPairM13.of_write_m13 {v n v' : Value} {P : PathElems} {a b : Lifetime}
    (hw : Write v P n v') (h : v'.HasResPairM13 a b) :
    v.HasResPairM13 a b ∨ n.HasResPairM13 a b := by
  obtain ⟨R, res, ℓ, α, τ_p, τs, β, τ_f_0, τ_f, hr⟩ := h
  rcases Write.read_cases hw hr with ⟨-, hr'⟩ | ⟨S, -, hrn⟩ | ⟨S, -, hS, old, -, hwo⟩
  · exact .inl ⟨R, res, ℓ, α, τ_p, τs, β, τ_f_0, τ_f, hr'⟩
  · exact .inr ⟨S, res, ℓ, α, τ_p, τs, β, τ_f_0, τ_f, hrn⟩
  · exfalso
    cases hwo with
    | base hp _ => exact hS hp
    | _ => simp_all

/-- **Reserved pairs of the target of an environment write** come from the source or from the
    written value: a reserved borrow has no children, so it is not strictly above the write. -/
theorem Env.HasResPairM13.of_write_m13 {s t : Env} {p : Path} {n : Value} {a b : Lifetime}
    (hw : EnvWrite s p n t) (h : Env.HasResPairM13 t a b) :
    Env.HasResPairM13 s a b ∨ n.HasResPairM13 a b := by
  obtain ⟨q, res, ℓ, α, τ_p, τs, β, τ_f_0, τ_f, hrq⟩ := h
  by_cases hd : Path.Disjoint p q
  · exact .inl ⟨q, res, ℓ, α, τ_p, τs, β, τ_f_0, τ_f, (EnvWrite.read_disjoint hw hd).mp hrq⟩
  obtain ⟨pp, Pp⟩ := p
  obtain ⟨qp, Qp⟩ := q
  by_cases hpq : Path.IsPrefix ⟨pp, Pp⟩ ⟨qp, Qp⟩
  · obtain ⟨hpos, R, hR⟩ := hpq
    simp only at hpos hR
    subst hpos hR
    exact .inr ⟨R, res, ℓ, α, τ_p, τs, β, τ_f_0, τ_f, (EnvWrite.read_append hw).mp hrq⟩
  · have hqp : Path.IsPrefix ⟨qp, Qp⟩ ⟨pp, Pp⟩ :=
      Classical.byContradiction fun h2 => hd ⟨hpq, h2⟩
    obtain ⟨hpos, R, hR⟩ := hqp
    simp only at hpos hR
    subst hpos hR
    cases R with
    | nil => exact absurd ⟨rfl, [], by simp⟩ hpq
    | cons e S =>
        exfalso
        have hrn : EnvRead t ⟨qp, Qp ++ e :: S⟩ n := by
          have h' := (EnvWrite.read_append (π' := []) (r := n) hw).mpr (.base rfl rfl)
          simpa using h'
        obtain ⟨x, hx, hxn⟩ := EnvRead.split hrn
        cases EnvRead.det hx hrq
        obtain ⟨c, hc, -⟩ := Read.cons_iff.mp hxn
        rw [Value.resBorrow_childAt_m13] at hc
        cases hc

/-- **An in-place write keeps the reserved pairs** (backwards): the written node has the old
    node's children, and is a reserved borrow only with a pair the source holds (`hroot`). -/
theorem Env.HasResPairM13.of_sameChildren_m13 {s t : Env} {p : Path} {old new : Value}
    {a b : Lifetime} (hr : EnvRead s p old) (hw : EnvWrite s p new t)
    (hc : ∀ e, new.childAt e = old.childAt e)
    (hroot : ∀ (res : Bool) (ℓ : LoanId) (α : Lifetime) (τ_p : BC.Ty) (τs : List BC.Ty)
      (β : Option Lifetime) (τ_f_0 τ_f : BC.Ty),
      new = .resBorrow res ℓ a α τ_p τs b β τ_f_0 τ_f → Env.HasResPairM13 s a b)
    (h : Env.HasResPairM13 t a b) : Env.HasResPairM13 s a b := by
  rcases Env.HasResPairM13.of_write_m13 hw h with hs | ⟨R, res, ℓ, α, τ_p, τs, β, τ_f_0, τ_f, hrn⟩
  · exact hs
  · cases R with
    | nil => exact hroot res ℓ α τ_p τs β τ_f_0 τ_f (Read.det (.base rfl rfl) hrn)
    | cons e S =>
        obtain ⟨x, hx, hxr⟩ := Read.cons_iff.mp hrn
        rw [hc e] at hx
        exact Env.HasResPairM13.of_read_m13 hr
          ⟨e :: S, res, ℓ, α, τ_p, τs, β, τ_f_0, τ_f, Read.cons_iff.mpr ⟨x, hx, hxr⟩⟩

/-- A value with a single child `w` holds a reserved pair only through `w`, unless it is itself a
    reserved borrow. -/
theorem Value.HasResPairM13.of_single_m13 {v w : Value} {a b : Lifetime}
    (hc : ∀ e c, v.childAt e = some c → c = w)
    (hroot : ∀ (res : Bool) (ℓ : LoanId) (α : Lifetime) (τ_p : BC.Ty) (τs : List BC.Ty)
      (β : Option Lifetime) (τ_f_0 τ_f : BC.Ty), v ≠ .resBorrow res ℓ a α τ_p τs b β τ_f_0 τ_f)
    (h : v.HasResPairM13 a b) : w.HasResPairM13 a b := by
  obtain ⟨R, res, ℓ, α, τ_p, τs, β, τ_f_0, τ_f, hr⟩ := h
  cases R with
  | nil => exact absurd (Read.det (.base rfl rfl) hr) (hroot res ℓ α τ_p τs β τ_f_0 τ_f)
  | cons e S =>
      obtain ⟨c, hce, hcr⟩ := Read.cons_iff.mp hr
      cases hc e c hce
      exact ⟨S, res, ℓ, α, τ_p, τs, β, τ_f_0, τ_f, hcr⟩

/-- A childless value other than a reserved borrow holds no reserved pair. -/
theorem Value.HasResPairM13.leaf_m13 {v : Value} {a b : Lifetime}
    (hc : ∀ e, v.childAt e = none)
    (hroot : ∀ (res : Bool) (ℓ : LoanId) (α : Lifetime) (τ_p : BC.Ty) (τs : List BC.Ty)
      (β : Option Lifetime) (τ_f_0 τ_f : BC.Ty), v ≠ .resBorrow res ℓ a α τ_p τs b β τ_f_0 τ_f)
    (h : v.HasResPairM13 a b) : False := by
  obtain ⟨R, res, ℓ, α, τ_p, τs, β, τ_f_0, τ_f, hr⟩ := h
  cases R with
  | nil => exact hroot res ℓ α τ_p τs β τ_f_0 τ_f (Read.det (.base rfl rfl) hr)
  | cons e S =>
      obtain ⟨c, hce, -⟩ := Read.cons_iff.mp hr
      rw [hc e] at hce
      cases hce

/-- A fake mutable loan or its bare content holds the reserved pairs of the content. -/
theorem Value.HasResPairM13.of_fake_m13 {vis : Bool} {α : Option Lifetime} {v : Value}
    {a b : Lifetime} (h : (if vis then Value.fakeMutLoan α v else v).HasResPairM13 a b) :
    v.HasResPairM13 a b := by
  cases vis with
  | false => simpa using h
  | true =>
      simp only [↓reduceIte] at h
      exact h.of_single_m13 (fun e c hc => by
          cases e with
          | loan => simpa [Value.childAt] using hc.symm
          | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc)
        (fun _ _ _ _ _ _ _ _ he => by cases he)

/-- A conditional value holds the reserved pairs of its branches. -/
theorem Value.HasResPairM13.of_ite_m13 {c : Prop} [Decidable c] {x y : Value} {a b : Lifetime}
    (h : (if c then x else y).HasResPairM13 a b) (hx : x.HasResPairM13 a b → y.HasResPairM13 a b) :
    y.HasResPairM13 a b := by
  split at h
  · exact hx h
  · exact h

/-- **Enlarging the cyclic sets keeps the reserved pairs** (backwards): it rewrites two cyclic
    nodes with the same contents. -/
theorem EnlargeCyclicSets.resPair_back_m13 {Γ : BC.LftCtx} {s t : Env} {a b : Lifetime}
    (he : EnlargeCyclicSets Γ s t) : Env.HasResPairM13 t a b → Env.HasResPairM13 s a b := by
  induction he with
  | refl => exact id
  | tail _ hlast ih =>
      refine fun h => ih ?_
      cases hlast with
      | mutable hrb _ _ _ hw₁ hw₂ =>
          rcases Env.HasResPairM13.of_write_m13 hw₂ h with h₁ | hl
          · rcases Env.HasResPairM13.of_write_m13 hw₁ h₁ with hs | hn
            · exact hs
            · exact Env.HasResPairM13.of_read_m13 hrb (Value.HasResPairM13.child_m13 (e := .cycle) rfl
                (hn.of_single_m13 (fun e c hc => by
                  cases e with
                  | cycle => simpa [Value.childAt] using hc.symm
                  | var | deref | loan | bot | field | ifThenElse => simp [Value.childAt] at hc)
                  (fun _ _ _ _ _ _ _ _ he => by cases he)))
          · exact (hl.leaf_m13 (fun e => by cases e with | _ => rfl)
              (fun _ _ _ _ _ _ _ _ he => by cases he)).elim
      | reserved hrl _ _ _ hw₁ hw₂ =>
          rcases Env.HasResPairM13.of_write_m13 hw₂ h with h₁ | hl
          · rcases Env.HasResPairM13.of_write_m13 hw₁ h₁ with hs | hn
            · exact hs
            · exact Env.HasResPairM13.of_read_m13 hrl (Value.HasResPairM13.child_m13 (e := .loan) rfl
                (hn.of_single_m13 (fun e c hc => by
                  cases e with
                  | loan => simpa [Value.childAt] using hc.symm
                  | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc)
                  (fun _ _ _ _ _ _ _ _ he => by cases he)))
          · exact (hl.leaf_m13 (fun e => by cases e with | _ => rfl)
              (fun _ _ _ _ _ _ _ _ he => by cases he)).elim

/-- **One lifetime-ending step keeps the reserved pairs** (backwards). -/
theorem DirectReorgEnd.resPair_back_m13 {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {s t : Env} {a b : Lifetime} (hst : DirectReorgEnd D Δ Γ s t)
    (h : Env.HasResPairM13 t a b) : Env.HasResPairM13 s a b := by
  cases hst with
  | @deadMutBorrow _ _ _ _ _ _ v? hr hw =>
      cases v? with
      | none =>
          exact Env.HasResPairM13.of_sameChildren_m13 hr hw (fun e => by cases e with | _ => rfl)
            (fun _ _ _ _ _ _ _ _ hh => by cases hh) h
      | some w =>
          exact Env.HasResPairM13.of_sameChildren_m13 hr hw (fun e => by cases e with | _ => rfl)
            (fun _ _ _ _ _ _ _ _ hh => by cases hh) h
  | pinnedMutBorrowReset hr _ hw =>
      exact Env.HasResPairM13.of_sameChildren_m13 hr hw (fun e => by cases e with | _ => rfl)
        (fun _ _ _ _ _ _ _ _ hh => by cases hh) h
  | @deadShrBorrow _ _ _ _ v? hr hw =>
      cases v? with
      | none =>
          exact Env.HasResPairM13.of_sameChildren_m13 hr hw (fun e => by cases e with | _ => rfl)
            (fun _ _ _ _ _ _ _ _ hh => by cases hh) h
      | some w =>
          exact Env.HasResPairM13.of_sameChildren_m13 hr hw (fun e => by cases e with | _ => rfl)
            (fun _ _ _ _ _ _ _ _ hh => by cases hh) h
  | shrBorrowKeep hr _ _ hw =>
      exact Env.HasResPairM13.of_sameChildren_m13 hr hw (fun e => by cases e with | _ => rfl)
        (fun _ _ _ _ _ _ _ _ hh => by cases hh) h
  | shrBorrowKill hr _ hw =>
      exact Env.HasResPairM13.of_sameChildren_m13 hr hw (fun e => by cases e with | _ => rfl)
        (fun _ _ _ _ _ _ _ _ hh => by cases hh) h
  | shrLoan hr _ hw =>
      exact Env.HasResPairM13.of_sameChildren_m13 hr hw (fun e => by cases e with | _ => rfl)
        (fun _ _ _ _ _ _ _ _ hh => by cases hh) h
  | mutBorrowKeep hr _ _ hw =>
      exact Env.HasResPairM13.of_sameChildren_m13 hr hw (fun e => by cases e with | _ => rfl)
        (fun _ _ _ _ _ _ _ _ hh => by cases hh) h
  | fakeMutLoan hr _ hw =>
      exact Env.HasResPairM13.of_sameChildren_m13 hr hw (fun e => by cases e with | _ => rfl)
        (fun _ _ _ _ _ _ _ _ hh => by cases hh) h
  | cyclicMutBorrowKeep hr hw =>
      exact Env.HasResPairM13.of_sameChildren_m13 hr hw (fun e => by cases e with | _ => rfl)
        (fun _ _ _ _ _ _ _ _ hh => by cases hh) h
  | cyclicMutLoan hr _ hw =>
      exact Env.HasResPairM13.of_sameChildren_m13 hr hw (fun e => by cases e with | _ => rfl)
        (fun _ _ _ _ _ _ _ _ hh => by cases hh) h
  | resBorrowKeep hr _ _ hw =>
      exact Env.HasResPairM13.of_sameChildren_m13 hr hw (fun e => by cases e with | _ => rfl)
        (fun _ _ _ _ _ _ _ _ hh => by
          cases hh
          exact ⟨_, _, _, _, _, _, _, _, _, hr⟩) h
  | cyclicResBorrowKeep hr _ _ hw =>
      exact Env.HasResPairM13.of_sameChildren_m13 hr hw (fun e => by cases e with | _ => rfl)
        (fun _ _ _ _ _ _ _ _ hh => by cases hh) h
  | activatedResBorrow hr _ _ hw =>
      exact Env.HasResPairM13.of_sameChildren_m13 hr hw (fun e => by cases e with | _ => rfl)
        (fun _ _ _ _ _ _ _ _ hh => by cases hh) h
  | resLoanKeep hr _ _ hw =>
      exact Env.HasResPairM13.of_sameChildren_m13 hr hw (fun e => by cases e with | _ => rfl)
        (fun _ _ _ _ _ _ _ _ hh => by cases hh) h
  | activatedResLoan hr _ _ hw =>
      exact Env.HasResPairM13.of_sameChildren_m13 hr hw (fun e => by cases e with | _ => rfl)
        (fun _ _ _ _ _ _ _ _ hh => by cases hh) h
  | enlargeCyclicSets he => exact EnlargeCyclicSets.resPair_back_m13 he h
  | mutBorrowKill hrb _ _ _ _ hw₁ _ _ hseq hw₂ =>
      rcases Env.HasResPairM13.of_write_m13 hw₂ h with h₁ | hn
      · rcases Env.HasResPairM13.of_write_m13 hw₁ h₁ with hs | hd
        · exact hs
        · exact (hd.leaf_m13 (fun e => by cases e with | _ => rfl)
            (fun _ _ _ _ _ _ _ _ he => by cases he)).elim
      · exact Env.HasResPairM13.of_read_m13 hrb
          (Value.HasResPairM13.child_m13 (e := .deref) rfl (hn.of_fake_m13.of_seq_m13 hseq))
  | virtualMutLoan hr _ _ _ _ hseq hw =>
      rcases Env.HasResPairM13.of_write_m13 hw h with hs | hn
      · exact hs
      · have hv := (hn.of_single_m13 (fun e c hc => by
            cases e with
            | loan => simpa [Value.childAt] using hc.symm
            | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc)
          (fun _ _ _ _ _ _ _ _ he => by cases he)).of_seq_m13 hseq
        exact Env.HasResPairM13.of_read_m13 hr (Value.HasResPairM13.child_m13 (e := .loan) rfl hv)
  | mutBorrowCyclic hrb _ _ _ hwc hw =>
      rcases Env.HasResPairM13.of_write_m13 hw h with hs | hn
      · exact hs
      · have hc := hn.of_single_m13 (fun e c hc => by
            cases e with
            | cycle => simpa [Value.childAt] using hc.symm
            | var | deref | loan | bot | field | ifThenElse => simp [Value.childAt] at hc)
          (fun _ _ _ _ _ _ _ _ he => by cases he)
        rcases hc.of_write_m13 hwc with hv | hl
        · exact Env.HasResPairM13.of_read_m13 hrb (Value.HasResPairM13.child_m13 (e := .deref) rfl hv)
        · exact (hl.leaf_m13 (fun e => by cases e with | _ => rfl)
            (fun _ _ _ _ _ _ _ _ he => by cases he)).elim
  | pinnedMutBorrowKill hrb _ _ _ _ hw₁ _ _ hseq hw₂ =>
      rcases Env.HasResPairM13.of_write_m13 hw₂ h with h₁ | hn
      · rcases Env.HasResPairM13.of_write_m13 hw₁ h₁ with hs | hd
        · exact hs
        · exact (hd.leaf_m13 (fun e => by cases e with | _ => rfl)
            (fun _ _ _ _ _ _ _ _ he => by cases he)).elim
      · exact Env.HasResPairM13.of_read_m13 hrb
          (Value.HasResPairM13.child_m13 (e := .deref) rfl (hn.of_fake_m13.of_seq_m13 hseq))
  | pinnedMutBorrowCyclic hrb _ _ _ hwc hw =>
      rcases Env.HasResPairM13.of_write_m13 hw h with hs | hn
      · exact hs
      · have hc := hn.of_single_m13 (fun e c hc => by
            cases e with
            | cycle => simpa [Value.childAt] using hc.symm
            | var | deref | loan | bot | field | ifThenElse => simp [Value.childAt] at hc)
          (fun _ _ _ _ _ _ _ _ he => by cases he)
        rcases hc.of_write_m13 hwc with hv | hl
        · exact Env.HasResPairM13.of_read_m13 hrb (Value.HasResPairM13.child_m13 (e := .deref) rfl hv)
        · exact (hl.leaf_m13 (fun e => by cases e with | _ => rfl)
            (fun _ _ _ _ _ _ _ _ he => by cases he)).elim
  | cyclicMutBorrow hrb _ _ hw₁ _ _ hseq hw₂ =>
      rcases Env.HasResPairM13.of_write_m13 hw₂ h with h₁ | hn
      · rcases Env.HasResPairM13.of_write_m13 hw₁ h₁ with hs | hd
        · exact hs
        · exact (hd.leaf_m13 (fun e => by cases e with | _ => rfl)
            (fun _ _ _ _ _ _ _ _ he => by cases he)).elim
      · exact Env.HasResPairM13.of_read_m13 hrb
          (Value.HasResPairM13.child_m13 (e := .cycle) rfl (hn.of_fake_m13.of_seq_m13 hseq))
  | resBorrowActivate hrl hrb _ _ _ _ hseq hvb hvb' _ _ hvl hvl' hvl'' hw₁ hw₂ =>
      subst hvb hvb' hvl hvl' hvl''
      rcases Env.HasResPairM13.of_write_m13 hw₂ h with h₁ | hn
      · rcases Env.HasResPairM13.of_write_m13 hw₁ h₁ with hs | hl
        · exact hs
        · exfalso
          have hl₁ := hl.of_ite_m13 fun hx => hx.of_single_m13 (fun e c hc => by
              cases e with
              | loan => simpa [Value.childAt] using hc.symm
              | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc)
            (fun _ _ _ _ _ _ _ _ he => by cases he)
          have hl₂ := hl₁.of_ite_m13 fun hx => hx.of_single_m13 (fun e c hc => by
              cases e with
              | loan => simpa [Value.childAt] using hc.symm
              | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc)
            (fun _ _ _ _ _ _ _ _ he => by cases he)
          exact hl₂.leaf_m13 (fun e => by cases e with | _ => rfl)
            (fun _ _ _ _ _ _ _ _ he => by cases he)
      · have hm := hn.of_ite_m13 fun hx => hx.of_single_m13 (fun e c hc => by
              cases e with
              | loan => simpa [Value.childAt] using hc.symm
              | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc)
            (fun _ _ _ _ _ _ _ _ he => by cases he)
        have hp := hm.of_single_m13 (fun e c hc => by
            cases e with
            | deref => simpa [Value.childAt] using hc.symm
            | var | loan | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc)
          (fun _ _ _ _ _ _ _ _ he => by cases he)
        exact Env.HasResPairM13.of_read_m13 hrl
          (Value.HasResPairM13.child_m13 (e := .loan) rfl (hp.of_seq_m13 hseq))
  | resBorrowCyclic hrl _ _ hvb hvb' hwc _ _ hvl hvl' hvl'' hw =>
      subst hvb hvb' hvl hvl' hvl''
      rcases Env.HasResPairM13.of_write_m13 hw h with hs | hn
      · exact hs
      · have h₁ := hn.of_ite_m13 fun hx => hx.of_single_m13 (fun e c hc => by
              cases e with
              | loan => simpa [Value.childAt] using hc.symm
              | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc)
            (fun _ _ _ _ _ _ _ _ he => by cases he)
        have h₂ := h₁.of_ite_m13 fun hx => hx.of_single_m13 (fun e c hc => by
              cases e with
              | loan => simpa [Value.childAt] using hc.symm
              | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc)
            (fun _ _ _ _ _ _ _ _ he => by cases he)
        have h₃ := h₂.of_single_m13 (fun e c hc => by
              cases e with
              | loan => simpa [Value.childAt] using hc.symm
              | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc)
            (fun _ _ _ _ _ _ _ _ he => by cases he)
        rcases h₃.of_write_m13 hwc with hv | hb
        · exact Env.HasResPairM13.of_read_m13 hrl (Value.HasResPairM13.child_m13 (e := .loan) rfl hv)
        · exfalso
          have hb' := hb.of_ite_m13 fun hx => hx.of_single_m13 (fun e c hc => by
              cases e with
              | loan => simpa [Value.childAt] using hc.symm
              | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc)
            (fun _ _ _ _ _ _ _ _ he => by cases he)
          exact hb'.leaf_m13 (fun e => by cases e with | _ => rfl)
            (fun _ _ _ _ _ _ _ _ he => by cases he)
  | cyclicResBorrow hrl _ _ _ _ hseq hw₁ hw₂ =>
      rcases Env.HasResPairM13.of_write_m13 hw₂ h with h₁ | hn
      · rcases Env.HasResPairM13.of_write_m13 hw₁ h₁ with hs | hl
        · exact hs
        · exact (hl.leaf_m13 (fun e => by cases e with | _ => rfl)
            (fun _ _ _ _ _ _ _ _ he => by cases he)).elim
      · have hp := hn.of_single_m13 (fun e c hc => by
            cases e with
            | deref => simpa [Value.childAt] using hc.symm
            | var | loan | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc)
          (fun _ _ _ _ _ _ _ _ he => by cases he)
        exact Env.HasResPairM13.of_read_m13 hrl
          (Value.HasResPairM13.child_m13 (e := .loan) rfl (hp.of_seq_m13 hseq))
  | cyclicResBorrowMutReturn hrl _ _ hwc hseq₁ _ _ hseq hβ' hv' hw =>
      subst hβ' hv'
      rcases Env.HasResPairM13.of_write_m13 hw h with hs | hn
      · exact hs
      · rcases (hn.of_fake_m13.of_seq_m13 hseq).of_seq_m13 hseq₁ |>.of_write_m13 hwc with hv | hd
        · exact Env.HasResPairM13.of_read_m13 hrl (Value.HasResPairM13.child_m13 (e := .loan) rfl hv)
        · exact (hd.leaf_m13 (fun e => by cases e with | _ => rfl)
            (fun _ _ _ _ _ _ _ _ he => by cases he)).elim

/-- **A lifetime-ending run keeps the reserved pairs** (backwards). -/
theorem ReorgEnd.resPair_back_m13 {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {s u : Env} {a b : Lifetime} (h : ReorgEnd D Δ Γ s u) :
    Env.HasResPairM13 u a b → Env.HasResPairM13 s a b := by
  induction h with
  | refl => exact id
  | tail _ hlast ih => exact fun hu => ih (hlast.resPair_back_m13 hu)

/-- **The provenance residue of the activation's vacuity holds** (m13): `ReorgEnd.ResBorrowProvM11`
    along any lifetime-ending run from the phase start. -/
theorem ReorgEnd.resBorrowProv_m13 {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω s : Env} (h : ReorgEnd D Δ Γ Ω s) : ReorgEnd.ResBorrowProvM11 Ω s := by
  intro π res ℓ α₀ α β₀ β τ_p τ_f_0 τ_f τs hr
  obtain ⟨ρ, res', ℓ', α', τ_p', τs', β', τ_f_0', τ_f', hr'⟩ :=
    ReorgEnd.resPair_back_m13 h ⟨π, res, ℓ, α, τ_p, τs, β, τ_f_0, τ_f, hr⟩
  exact ⟨ρ, res', ℓ', α', β', τ_p', τ_f_0', τ_f', τs', hr'⟩

/-- **The activation's vacuity without residue** (m13): `ReorgEnd.ksClass_activation_m11` with its
    provenance (`ReorgEnd.resBorrowProv_m13`): along a lifetime-ending run from the phase start, the
    new borrow of ReservedBorrow-Activate (initial lifetime `β₀`) is never in KSClass's
    hidden-unprotected part. -/
theorem ReorgEnd.ksClass_activation_m13 {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Alpha : Finset Lifetime} {Ξ : BC.LftCtx} {Ω s : Env} (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hrun : ReorgEnd D Δ Ξ Ω s) {π_b : Path} {res : Bool} {ℓ : LoanId} {α₀ α β₀ : Lifetime}
    {β : Option Lifetime} {τ_p τ_f_0 τ_f : BC.Ty} {τs : List BC.Ty}
    (hrb : EnvRead s π_b (.resBorrow res ℓ α₀ α τ_p τs β₀ β τ_f_0 τ_f))
    (hdead : BC.LftDead (Env.hctx (Γ.kill Alpha) Ω) (some α₀)) :
    ¬ (β₀ ∈ Ω.hidden.toFinset \ Env.prot Γ Ω) :=
  ReorgEnd.ksClass_activation_m11 hinv (ReorgEnd.resBorrowProv_m13 hrun) hrb hdead

/-- **A class member in the current frame is in the class's hidden-unprotected part** (m13). -/
theorem ReorgEnd.KSClass.curFrame_m13 {Γ : BC.LftCtx} {Ω t : Env} {π : Path} {a : Lifetime}
    {o : Option Lifetime} (hc : ReorgEnd.KSClass Γ Ω t π a o) (hcur : ¬ Ω.OutsideCurFrame π) :
    a ∈ Ω.hidden.toFinset \ Env.prot Γ Ω := by
  obtain ⟨hab, -⟩ := hc
  rcases hab with ha | ⟨hout, -⟩
  · exact ha
  · exact absurd hout hcur

/-- **OUT-A's class has no member in the current frame** (m15, label L1): `ReorgEnd.KSClassA`
    reads `Ω.OutsideCurFrame`, so label L1 is vacuous in every row of OUT-A's moving rest. -/
theorem ReorgEnd.KSClassA.not_curFrame_m15 {Γ : BC.LftCtx} {Ω t : Env} {π : Path} {a : Lifetime}
    {o : Option Lifetime} (hc : ReorgEnd.KSClassA Γ Ω t π a o) (hcur : ¬ Ω.OutsideCurFrame π) :
    False :=
  hcur hc.1

/-- **K-C's activation row has no class member in the current frame** (m13, label L1): such a
    member would be in KSClass's hidden-unprotected part (`ReorgEnd.KSClass.curFrame_m13`), which
    the activation's new borrow never is (`ReorgEnd.ksClass_activation_m13`). -/
theorem ReorgEnd.ksClass_activation_curFrame_m13 {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime} {Ξ : BC.LftCtx} {Ω s t : Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω) (hrun : ReorgEnd D Δ Ξ Ω s) {π_b ρ : Path} {res : Bool}
    {ℓ : LoanId} {α₀ α β₀ : Lifetime} {β : Option Lifetime} {τ_p τ_f_0 τ_f : BC.Ty}
    {τs : List BC.Ty} {o : Option Lifetime}
    (hrb : EnvRead s π_b (.resBorrow res ℓ α₀ α τ_p τs β₀ β τ_f_0 τ_f))
    (hdead : BC.LftDead (Env.hctx (Γ.kill Alpha) Ω) (some α₀))
    (hc : ReorgEnd.KSClass Γ Ω t ρ β₀ o) (hcur : ¬ Ω.OutsideCurFrame ρ) : False :=
  ReorgEnd.ksClass_activation_m13 hinv hrun hrb hdead (hc.curFrame_m13 hcur)

end BorrowCheck.LLBCA

end
