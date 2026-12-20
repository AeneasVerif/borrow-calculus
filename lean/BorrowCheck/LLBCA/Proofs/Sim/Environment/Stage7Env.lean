module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HiddenTransport
public import BorrowCheck.LLBCA.Proofs.Stage7
public import BorrowCheck.LLBCA.Proofs.ProtWP2
public import BorrowCheck.LLBCA.Proofs.Sim.Paths.WriteReadCases
public import BorrowCheck.LLBCA.Proofs.Sim.Paths.Place

/-!
# Stage-7 conjuncts across simulation steps

Proof-only. Transports of `hidden_pinned`'s conjunct 2 (`Env.HiddenPinned2`, L7.2) and of
`anchors_acyclic` (`Env.AnchorsAcyclic`, L10), stated on the real bodies, with their alias forms.
The aliases `Env.HiddenPinned2W` and `Env.AnchorsAcyclicW` are reducible to the real bodies, and
`….ofReal` / `….real` are the identity.

A step preserves L7.2 when every mutable borrow of the target at a position pinnable for its
hidden initial lifetime comes from one of the source at a pinnable position
(`Env.HiddenPinned2.transport`), the hidden lifetimes only shrink and the protected ones only grow.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

/-- **L7.2 across a step**, from the origin of the target's pinnable borrows. -/
theorem Env.HiddenPinned2.transport {Γ Γ' : BC.LftCtx} {Ω Ω' : Env} (h : Env.HiddenPinned2 Γ Ω)
    (hmb : ∀ (π : Path) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty)
      (w : Value), EnvRead Ω' π (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) → Ω'.PinnablePath α₀ π →
      α₀ ∈ Ω'.hidden →
      ∃ (π₀ : Path) (α₁ : Option Lifetime) (τ_p₁ : BC.Ty) (w₁ : Value),
        EnvRead Ω π₀ (.mutBorrow ℓ α₀ α₁ τ_p_0 τ_p₁ w₁) ∧ Ω.PinnablePath α₀ π₀)
    (hhid : ∀ a ∈ Ω'.hidden, a ∈ Ω.hidden) (hP : Env.prot Γ Ω ⊆ Env.prot Γ' Ω') :
    Env.HiddenPinned2 Γ' Ω' := by
  intro π ℓ α₀ α τ_p_0 τ_p w hr hpin hα₀
  obtain ⟨π₀, α₁, τ₁, w₁, hr₀, hpin₀⟩ := hmb π ℓ α₀ α τ_p_0 τ_p w hr hpin hα₀
  exact hP (h π₀ ℓ α₀ α₁ τ_p_0 τ₁ w₁ hr₀ hpin₀ (hhid _ hα₀))

/-- Pushing an anonymous value without hidden lifetime keeps the hidden lifetimes and the anchor
    pairs. -/
theorem Env.hidden_anchors_consAnon_of_hidden_nil {v : Value} (Ω : Env) (hv : v.hidden = []) :
    (Env.consAnon v Ω).hidden = Ω.hidden ∧ (Env.consAnon v Ω).anchors = Ω.anchors := by
  refine ⟨by rw [Env.hidden_consAnon, hv, List.nil_append], ?_⟩
  rw [Env.anchors_consAnon, Value.anchorList_eq_nil_of_hidden hv, List.nil_append]

/-- **L7.2 across the push of an anonymous value without hidden lifetime**: the named bindings
    are shifted by one, with the same hidden lifetimes and anchor pairs. -/
theorem Env.HiddenPinned2.consAnon {Γ : BC.LftCtx} {Ω : Env} {v : Value}
    (h : Env.HiddenPinned2 Γ Ω) (hv : v.hidden = []) : Env.HiddenPinned2 Γ (Env.consAnon v Ω) := by
  obtain ⟨hh, ha⟩ := Env.hidden_anchors_consAnon_of_hidden_nil Ω hv
  have hchain : ∀ α₀, (Env.consAnon v Ω).chain α₀ = Ω.chain α₀ := fun α₀ =>
    Env.chain_congr hh ha α₀
  refine h.transport ?_ (fun a ha' => by rwa [hh] at ha')
    (by rw [Env.prot_congr (Ω := Ω) (Ω' := Env.consAnon v Ω) rfl hh.symm ha.symm])
  rintro ⟨pos, P⟩ ℓ α₀ α τ_p_0 τ_p w ⟨hl, hrd⟩ ⟨x, root, hb, hal⟩ -
  cases pos with
  | zero => simp at hb
  | succ k =>
      simp only [Env.bindings_consAnon, List.getElem?_cons_succ] at hb
      refine ⟨⟨k, P⟩, α, τ_p, w, .base ?_ hrd, x, root, hb, ?_⟩
      · simpa [Env.lookup] using hl
      · rw [← hchain]; exact hal

/-- `anchors_acyclic` across the push of an anonymous value without anchor pairs. -/
theorem Env.AnchorsAcyclic.consAnon {Ω : Env} {v : Value} (h : Env.AnchorsAcyclic Ω)
    (hv : v.anchorList = []) : Env.AnchorsAcyclic (Env.consAnon v Ω) :=
  h.of_anchors_eq (by rw [Env.anchors_consAnon, hv, List.nil_append])

/-- Alias form: the push of a held value without hidden lifetime. -/
theorem Env.HiddenPinned2W.consAnonList_cons {Γ : BC.LftCtx} {held : List Value} {Ω : Env}
    {v : Value} (h : Env.HiddenPinned2W Γ (Env.consAnonList held Ω)) (hv : v.hidden = []) :
    Env.HiddenPinned2W Γ (Env.consAnonList (v :: held) Ω) :=
  Env.HiddenPinned2W.ofReal (h.real.consAnon hv)

/-- Alias form: the push of a held value without anchor pairs. -/
theorem Env.AnchorsAcyclicW.consAnonList_cons {held : List Value} {Ω : Env} {v : Value}
    (h : Env.AnchorsAcyclicW (Env.consAnonList held Ω)) (hv : v.anchorList = []) :
    Env.AnchorsAcyclicW (Env.consAnonList (v :: held) Ω) :=
  Env.AnchorsAcyclicW.ofReal (h.real.consAnon hv)

/-- A named binding of `consAnonList B X` sits past the held prefix `B`. -/
theorem Env.consAnonList_named_getElem? {B : List Value} {X : Env} {pos : Nat} {x : String}
    {root : Value} (hb : (Env.consAnonList B X).bindings[pos]? = some (.named x, root)) :
    ∃ i, pos = i + B.length ∧ X.bindings[i]? = some (.named x, root) := by
  rw [Env.bindings_consAnonList] at hb
  by_cases hlt : pos < B.length
  · rw [List.getElem?_append_left (by simpa using hlt)] at hb
    simp at hb
  · refine ⟨pos - B.length, by omega, ?_⟩
    rw [List.getElem?_append_right (by simp; omega)] at hb
    simpa using hb

/-- **L7.2 across a step that only rewrites the held (anonymous) prefix**, keeping the hidden
    lifetimes and the anchor pairs up to permutation: the named bindings are those of `X`. -/
theorem Env.HiddenPinned2.consAnonList_swap {Γ : BC.LftCtx} {A B : List Value} {X : Env}
    (h : Env.HiddenPinned2 Γ (Env.consAnonList A X))
    (hh : ∀ a, a ∈ (Env.consAnonList B X).hidden ↔ a ∈ (Env.consAnonList A X).hidden)
    (ha : ∀ p, p ∈ (Env.consAnonList B X).anchors ↔ p ∈ (Env.consAnonList A X).anchors) :
    Env.HiddenPinned2 Γ (Env.consAnonList B X) := by
  refine h.transport ?_ (fun a h' => (hh a).mp h')
    (Env.prot_congr_perm rfl fun p => (ha p).symm).subset
  rintro ⟨pos, P⟩ ℓ α₀ α τ_p_0 τ_p w ⟨hl, hrd⟩ ⟨x, root, hb, hal⟩ -
  obtain ⟨i, rfl, hX⟩ := Env.consAnonList_named_getElem? hb
  have hbA : (Env.consAnonList A X).bindings[i + A.length]? = some (.named x, root) := by
    rw [Env.bindings_consAnonList, List.getElem?_append_right (by simp)]
    simpa using hX
  have hroot : (Env.consAnonList B X).lookup (i + B.length) = some root := by
    simp only [Env.lookup, hb, Option.map_some]
  have hv₀ := Option.some.inj (hroot.symm.trans hl)
  subst hv₀
  have hlA : (Env.consAnonList A X).lookup (i + A.length) = some root := by
    simp only [Env.lookup, hbA, Option.map_some]
  refine ⟨⟨i + A.length, P⟩, α, τ_p, w, .base hlA hrd, x, root, hbA, ?_⟩
  rw [Env.chain_congr_perm (Ω := Env.consAnonList A X) (Ω' := Env.consAnonList B X)
    (fun a => (hh a).symm) (fun p => (ha p).symm)]
  exact hal

/-- Alias form of `Env.HiddenPinned2.consAnonList_swap`. -/
theorem Env.HiddenPinned2W.consAnonList_swap {Γ : BC.LftCtx} {A B : List Value} {X : Env}
    (h : Env.HiddenPinned2W Γ (Env.consAnonList A X))
    (hh : ∀ a, a ∈ (Env.consAnonList B X).hidden ↔ a ∈ (Env.consAnonList A X).hidden)
    (ha : ∀ p, p ∈ (Env.consAnonList B X).anchors ↔ p ∈ (Env.consAnonList A X).anchors) :
    Env.HiddenPinned2W Γ (Env.consAnonList B X) :=
  Env.HiddenPinned2W.ofReal (h.real.consAnonList_swap hh ha)

/-- A reserved loan blocks pinning exactly when it is no longer reserved. -/
theorem Value.pinBlocks_resLoan {H : Lifetime → Prop} {res vis : Bool} {ℓ : LoanId}
    {α₀ β₀ : Lifetime} {α β : Option Lifetime} {τ_p τ_f : BC.Ty} {v : Value}
    {τs : List BC.Ty} :
    (Value.resLoan res ℓ α₀ α τ_p v vis β₀ β τ_f τs).PinBlocks H ↔ res = false := by
  cases res with | false | true => simp [Value.PinBlocks, Value.ownHidden, Value.foldInfo]

/-- Writing strictly below a value keeps its head: whether it blocks pinning, and its mutable
    borrow signature. -/
theorem Write.head_cons {old new r : Value} {e : PathElem} {S : PathElems}
    (hw : Write old (e :: S) new r) :
    (∀ H, r.PinBlocks H ↔ old.PinBlocks H) ∧
      (∀ ℓ α₀ α τ_p_0 τ_p w', r = .mutBorrow ℓ α₀ α τ_p_0 τ_p w' →
        ∃ w, old = .mutBorrow ℓ α₀ α τ_p_0 τ_p w) := by
  cases hw with
  | base | resLoan =>
    (try (rename_i h; cases h))
    subst_vars
    simp_all [Value.pinBlocks_resLoan]
  | var | derefBox | derefMutBorrow | cyclicMutBorrow | pinnedMutBorrow | virtualMutLoan
    | fakeMutLoan | bot | shrLoan | activatedResBorrow | activatedResLoan | cyclicResLoan
    | fieldTuple | fieldAdt | fieldVariants | ifThenElse | deadMutBorrow | deadShrBorrow =>
    (try (rename_i h; cases h))
    subst_vars
    simp_all [Value.PinBlocks, Value.ownHidden, Value.foldInfo]

/-- A write keeps the binder at every position: a named binding of the target is one of the
    source, with the same value off the written position. -/
theorem EnvWrite.named_getElem? {Ω Ω' : Env} {π : Path} {nt : Value} (hw : EnvWrite Ω π nt Ω')
    {k : Nat} {x : String} {root : Value} (hb : Ω'.bindings[k]? = some (.named x, root)) :
    ∃ root₀, Ω.bindings[k]? = some (.named x, root₀) := by
  cases hw with
  | @base v₀ v' hl hwr hΩ =>
      subst hΩ
      obtain ⟨⟨b, w⟩, hget, -⟩ := Option.map_eq_some_iff.mp hl
      rw [Env.bindings_update _ _ _ hget, List.getElem?_set] at hb
      by_cases hk : π.pos = k
      · subst hk
        have hlt : π.pos < Ω.bindings.length := (List.getElem?_eq_some_iff.mp hget).1
        simp only [hlt, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hb
        obtain ⟨rfl, -⟩ := hb
        exact ⟨w, hget⟩
      · simp only [hk, ↓reduceIte] at hb
        exact ⟨root, hb⟩

theorem Path.mk_eq_append {k a : Nat} {P Q S : PathElems} :
    ((⟨k, P⟩ : Path) = (⟨a, Q⟩ : Path) ++ S) ↔ (k = a ∧ P = Q ++ S) := by
  show (⟨k, P⟩ : Path) = ⟨a, Q ++ S⟩ ↔ _
  simp only [Path.mk.injEq]

/-- **L7.2 across a write followed by the push of an anonymous value** (moves, mutable borrows,
    assignments): the written value carries no mutable borrow, and the hidden lifetimes and the
    anchor pairs are kept up to permutation. A borrow of a named binding of the target, at a
    position pinnable for it, is off the written subtree: it is one of the source, at the same
    position, under the same heads (`Write.head_cons`). -/
theorem Env.HiddenPinned2.writePush {Γ : BC.LftCtx} {Ω Ω'' : Env} {π : Path} {nt v : Value}
    (h : Env.HiddenPinned2 Γ Ω) (hw : EnvWrite Ω π nt Ω'')
    (hnt : ∀ (S : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
      (τ_p_0 τ_p : BC.Ty) (w : Value), ¬ Read nt S (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    (hh : ∀ a, a ∈ (Env.consAnon v Ω'').hidden ↔ a ∈ Ω.hidden)
    (ha : ∀ p, p ∈ (Env.consAnon v Ω'').anchors ↔ p ∈ Ω.anchors) :
    Env.HiddenPinned2 Γ (Env.consAnon v Ω'') := by
  obtain ⟨a, Q⟩ := π
  refine h.transport ?_ (fun a h' => (hh a).mp h')
    (Env.prot_congr_perm rfl fun p => (ha p).symm).subset
  rintro ⟨pos, P⟩ ℓ α₀ α τ_p_0 τ_p w ⟨hl, hrd⟩ ⟨x, root, hb, hal⟩ -
  cases pos with
  | zero => simp at hb
  | succ k =>
  simp only [Env.bindings_consAnon, List.getElem?_cons_succ] at hb
  have hv₀ : _ = root := Option.some.inj (hl.symm.trans (by simp [Env.lookup, hb]))
  subst hv₀
  rw [Env.chain_congr_perm (Ω := Env.consAnon v Ω'') (Ω' := Ω) hh ha] at hal
  have hr'' : EnvRead Ω'' ⟨k, P⟩ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) :=
    .base (by simp [Env.lookup, hb]) hrd
  obtain ⟨root₀, hb₀⟩ := hw.named_getElem? hb
  have hl₀ : Ω.lookup k = some root₀ := by simp [Env.lookup, hb₀]
  -- the borrow is not at or below the written position
  have hnotBelow : ∀ S : PathElems, k = a → P = Q ++ S → False := by
    intro S hk hP
    subst hk hP
    rcases EnvWrite.read_cases hw hr'' with ⟨hd, -⟩ | ⟨S', hS', hrS⟩ | ⟨S', hS', hne, -⟩
    · exact hd.1 ⟨rfl, ⟨S, rfl⟩⟩
    · exact hnt S' _ _ _ _ _ _ hrS
    · obtain ⟨-, h2⟩ := Path.mk_eq_append.mp hS'
      have := congrArg List.length h2
      simp only [List.length_append] at this
      exact hne (List.eq_nil_of_length_eq_zero (by omega))
  -- the source borrow at the same position
  obtain ⟨α₁, τ₁, w₁, hr₀⟩ : ∃ α₁ τ₁ w₁,
      EnvRead Ω ⟨k, P⟩ (.mutBorrow ℓ α₀ α₁ τ_p_0 τ₁ w₁) := by
    rcases EnvWrite.read_cases hw hr'' with ⟨-, hr⟩ | ⟨S', hS', -⟩ | ⟨S', -, hne, old, hold, hW⟩
    · exact ⟨α, τ_p, w, hr⟩
    · obtain ⟨hk, hP⟩ := Path.mk_eq_append.mp hS'
      exact (hnotBelow S' hk hP).elim
    · obtain ⟨e, S'', rfl⟩ := List.exists_cons_of_ne_nil hne
      obtain ⟨w₁, rfl⟩ := (Write.head_cons hW).2 _ _ _ _ _ _ rfl
      exact ⟨α, τ_p, w₁, hold⟩
  refine ⟨⟨k, P⟩, α₁, τ₁, w₁, hr₀, x, root₀, hb₀, ?_⟩
  intro P₁ e P₂ u hP hu
  obtain ⟨u'', hu'', -⟩ := Read.split (π₀ := P₁) (π₁ := e :: P₂) (hP ▸ hrd)
  have hr₁ : EnvRead Ω'' ⟨k, P₁⟩ u'' := .base (by simp [Env.lookup, hb]) hu''
  have hu₀ : EnvRead Ω ⟨k, P₁⟩ u := .base hl₀ hu
  rcases EnvWrite.read_cases hw hr₁ with ⟨-, hr⟩ | ⟨S', hS', -⟩ | ⟨S', -, hne, old, hold, hW⟩
  · rw [← EnvRead.det hr hu₀]
    exact hal P₁ e P₂ u'' hP hu''
  · obtain ⟨hk, h1⟩ := Path.mk_eq_append.mp hS'
    exact (hnotBelow (S' ++ e :: P₂) hk (by simp only at hP; rw [hP, h1, List.append_assoc])).elim
  · obtain ⟨e', S'', rfl⟩ := List.exists_cons_of_ne_nil hne
    rw [← EnvRead.det hold hu₀, ← (Write.head_cons hW).1]
    exact hal P₁ e P₂ u'' hP hu''

/-- Alias form of `Env.HiddenPinned2.writePush`, from and to the held-prefixed environments. -/
theorem Env.HiddenPinned2W.writePush {Γ : BC.LftCtx} {held : List Value} {Ω Ω'' : Env}
    {π : Path} {nt v : Value}
    (h : Env.HiddenPinned2W Γ (Env.consAnonList held Ω))
    (hw : EnvWrite (Env.consAnonList held Ω) π nt (Env.consAnonList held Ω''))
    (hnt : ∀ (S : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
      (τ_p_0 τ_p : BC.Ty) (w : Value), ¬ Read nt S (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    (hh : ∀ a, a ∈ (Env.consAnonList (v :: held) Ω'').hidden ↔
      a ∈ (Env.consAnonList held Ω).hidden)
    (ha : ∀ p, p ∈ (Env.consAnonList (v :: held) Ω'').anchors ↔
      p ∈ (Env.consAnonList held Ω).anchors) :
    Env.HiddenPinned2W Γ (Env.consAnonList (v :: held) Ω'') :=
  Env.HiddenPinned2W.ofReal (h.real.writePush hw hnt hh ha)

/-- A value without children reads only itself; so a written leaf that is not a mutable borrow
    carries none. -/
theorem Read.no_mutBorrow_of_leaf {nt : Value} (hc : ∀ e, nt.childAt e = none)
    (hroot : ∀ ℓ α₀ α τ_p_0 τ_p w, nt ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w) :
    ∀ (S : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
      (τ_p_0 τ_p : BC.Ty) (w : Value), ¬ Read nt S (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) := by
  intro S ℓ α₀ α τ_p_0 τ_p w hr
  cases S with
  | nil => exact hroot _ _ _ _ _ _ (Read.det (.base rfl rfl) hr)
  | cons e S =>
      obtain ⟨d, hd, -⟩ := Read.cons_iff.mp hr
      rw [hc e] at hd
      cases hd

theorem Values.mem_folds_of_getElem {f : List Lifetime × Option Lifetime} :
    ∀ {vs : List Value} {k : Nat} (hk : k < vs.length), f ∈ vs[k].folds →
      f ∈ Values.folds vs
  | _ :: _, 0, _, h => by
      simp only [Values.folds, List.mem_append]
      exact Or.inl h
  | _ :: _, k + 1, hk, h => by
      simp only [Values.folds, List.mem_append]
      exact Or.inr (Values.mem_folds_of_getElem (by simpa using hk) h)

/-- A read value carries no fold that its source does not. -/
theorem Read.folds_subset {w r : Value} {P : PathElems} (h : Read w P r) :
    ∀ f ∈ r.folds, f ∈ w.folds := by
  induction h with
  | base _ hv =>
      subst hv
      exact fun _ h => h
  | fieldTuple hv hl _ _ ih =>
      subst hv
      obtain ⟨hi, hget⟩ := List.getElem?_eq_some_iff.mp hl
      intro f hf
      simp only [Value.folds]
      exact Values.mem_folds_of_getElem hi (hget ▸ ih f hf)
  | fieldAdt hv hl _ _ ih =>
      subst hv
      obtain ⟨hi, hget⟩ := List.getElem?_eq_some_iff.mp hl
      intro f hf
      simp only [Value.folds]
      exact List.mem_cons_of_mem _ (Values.mem_folds_of_getElem hi (hget ▸ ih f hf))
  | fieldVariants hv hl _ _ ih =>
      subst hv
      obtain ⟨hi, hget⟩ := List.getElem?_eq_some_iff.mp hl
      intro f hf
      simp only [Value.folds]
      exact List.mem_cons_of_mem _ (Values.mem_folds_of_getElem hi (hget ▸ ih f hf))
  | var hv _ _ ih | derefBox hv _ _ ih | derefMutBorrow hv _ _ ih | pinnedMutBorrow hv _ _ ih
  | cyclicMutBorrow hv _ _ ih | virtualMutLoan hv _ _ ih | fakeMutLoan hv _ _ ih | bot hv _ _ ih
  | deadMutBorrow hv _ _ ih | deadShrBorrow hv _ _ ih
  | shrLoan hv _ _ ih | activatedResBorrow hv _ _ ih | resLoan hv _ _ ih
  | activatedResLoan hv _ _ ih | cyclicResLoan hv _ _ ih | ifThenElse hv _ _ ih =>
      subst hv
      intro f hf
      simpa only [Value.folds] using ih f hf

/-- The anchor pairs of a value read in `Ω` are anchor pairs of `Ω`. -/
theorem EnvRead.anchorList_sub {Ω : Env} {π : Path} {v : Value} (hr : EnvRead Ω π v) :
    ∀ p ∈ v.anchorList, p ∈ Ω.anchors := by
  obtain ⟨hl, hrd⟩ := hr
  rename_i root
  obtain ⟨⟨b, r⟩, hget, hr⟩ := Option.map_eq_some_iff.mp hl
  simp only at hr
  subst hr
  intro p hp
  rw [Env.anchors_eq_flatMap, List.mem_flatMap]
  refine ⟨(b, r), List.mem_of_getElem? hget, ?_⟩
  obtain ⟨f, hf, hpf⟩ := List.mem_flatMap.mp hp
  exact List.mem_flatMap.mpr ⟨f, Read.folds_subset hrd f hf, hpf⟩

/-- **L10 across a write followed by the push of an anonymous value**, when the written and the
    pushed values carry only anchor pairs of the overwritten one. -/
theorem Env.AnchorsAcyclic.writePush {Ω Ω' : Env} {π : Path} {old new w : Value}
    (h : Env.AnchorsAcyclic Ω) (hr : EnvRead Ω π old) (hw : EnvWrite Ω π new Ω')
    (hsub : ∀ p ∈ new.anchorList ++ w.anchorList, p ∈ old.anchorList) :
    Env.AnchorsAcyclic (Env.consAnon w Ω') := by
  refine h.of_subset fun p hp => ?_
  rw [Env.anchors_consAnon, List.mem_append] at hp
  rcases hp with hp | hp
  · exact hr.anchorList_sub p (hsub p (List.mem_append_right _ hp))
  · have := (hw.anchors_perm hr).subset (List.mem_append_left _ hp)
    rcases List.mem_append.mp this with h' | h'
    · exact h'
    · exact hr.anchorList_sub p (hsub p (List.mem_append_left _ h'))

/-- The pinnable prefixes of a position of a written environment that is not at or below the
    written position are those of the source (`Write.head_cons`). -/
theorem EnvWrite.pinnableAlong_off {Ω Ω'' : Env} {a k : Nat} {Q P : PathElems} {nt root root₀ : Value}
    (hw : EnvWrite Ω ⟨a, Q⟩ nt Ω'') (hl : Ω''.lookup k = some root) (hl₀ : Ω.lookup k = some root₀)
    (hoff : ∀ S : PathElems, k = a → P = Q ++ S → False) {H : Lifetime → Prop} {r : Value}
    (hrd : Read root P r) (hal : root.PinnableAlong H P) : root₀.PinnableAlong H P := by
  intro P₁ e P₂ u hP hu
  obtain ⟨u'', hu'', -⟩ := Read.split (π₀ := P₁) (π₁ := e :: P₂) (hP ▸ hrd)
  have hr₁ : EnvRead Ω'' ⟨k, P₁⟩ u'' := .base hl hu''
  have hu₀ : EnvRead Ω ⟨k, P₁⟩ u := .base hl₀ hu
  rcases EnvWrite.read_cases hw hr₁ with ⟨-, hr⟩ | ⟨S', hS', -⟩ | ⟨S', -, hne, old, hold, hW⟩
  · rw [← EnvRead.det hr hu₀]
    exact hal P₁ e P₂ u'' hP hu''
  · obtain ⟨hk, h1⟩ := Path.mk_eq_append.mp hS'
    exact (hoff (S' ++ e :: P₂) hk (by rw [hP, h1, List.append_assoc])).elim
  · obtain ⟨e', S'', rfl⟩ := List.exists_cons_of_ne_nil hne
    rw [← EnvRead.det hold hu₀, ← (Write.head_cons hW).1]
    exact hal P₁ e P₂ u'' hP hu''

/-- **L7.2 across a write that wraps the overwritten value in a node with a single child**
    (`E`), followed by the push of an anonymous value: shared and reserved borrows, whose loan
    keeps the current value in place. The borrows below the wrapper are those of the overwritten
    value, one step deeper. -/
theorem Env.HiddenPinned2.wrapPush {Γ : BC.LftCtx} {Ω Ω'' : Env} {π : Path} {old nt v : Value}
    {E : PathElem} (h : Env.HiddenPinned2 Γ Ω) (hr : EnvRead Ω π old) (hw : EnvWrite Ω π nt Ω'')
    (hch : ∀ e d, nt.childAt e = some d → e = E ∧ d = old) (hE : nt.childAt E = some old)
    (hroot : ∀ ℓ α₀ α τ_p_0 τ_p w, nt ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w)
    (hh : ∀ a, a ∈ (Env.consAnon v Ω'').hidden ↔ a ∈ Ω.hidden)
    (ha : ∀ p, p ∈ (Env.consAnon v Ω'').anchors ↔ p ∈ Ω.anchors) :
    Env.HiddenPinned2 Γ (Env.consAnon v Ω'') := by
  obtain ⟨a, Q⟩ := π
  refine h.transport ?_ (fun a h' => (hh a).mp h')
    (Env.prot_congr_perm rfl fun p => (ha p).symm).subset
  rintro ⟨pos, P⟩ ℓ α₀ α τ_p_0 τ_p w hrE ⟨x, root, hb, hal⟩ -
  cases pos with
  | zero => simp at hb
  | succ k =>
  simp only [Env.bindings_consAnon, List.getElem?_cons_succ] at hb
  have hrd : Read root P (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) := by
    obtain ⟨hl, hrd⟩ := hrE
    have hlk' : (Env.consAnon v Ω'').lookup (k + 1) = some root := by simp [Env.lookup, hb]
    rw [Option.some.inj (hl.symm.trans hlk')] at hrd
    exact hrd
  rw [Env.chain_congr_perm (Ω := Env.consAnon v Ω'') (Ω' := Ω) hh ha] at hal
  have hlk : Ω''.lookup k = some root := by simp [Env.lookup, hb]
  have hr'' : EnvRead Ω'' ⟨k, P⟩ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) := .base hlk hrd
  obtain ⟨root₀, hb₀⟩ := hw.named_getElem? hb
  have hl₀ : Ω.lookup k = some root₀ := by simp [Env.lookup, hb₀]
  rcases EnvWrite.read_cases hw hr'' with ⟨hd, hr₀⟩ | ⟨S, hS, hrS⟩ | ⟨S', hS', hne, old', hold, hW⟩
  · -- off the written subtree
    refine ⟨⟨k, P⟩, α, τ_p, w, hr₀, x, root₀, hb₀, hw.pinnableAlong_off hlk hl₀ ?_ hrd hal⟩
    intro S hk hP
    subst hk hP
    exact hd.1 ⟨rfl, ⟨S, rfl⟩⟩
  · -- below the wrapper: one step deeper in the overwritten value
    obtain ⟨hk, hP⟩ := Path.mk_eq_append.mp hS
    subst hk hP
    cases S with
    | nil => exact (hroot _ _ _ _ _ _ (Read.det (.base rfl rfl) hrS)).elim
    | cons e S' =>
    obtain ⟨d, hd, hrd'⟩ := Read.cons_iff.mp hrS
    obtain ⟨he, hdo⟩ := hch e d hd
    rw [hdo] at hrd'
    have hEe : nt.childAt e = some old := by rw [he]; exact hE
    have hro : Read root₀ Q old := by
      obtain ⟨hlo, hro⟩ := hr
      rw [Option.some.inj (hlo.symm.trans hl₀)] at hro
      exact hro
    refine ⟨⟨k, Q ++ S'⟩, α, τ_p, w, .base hl₀ (Read.append hro hrd'), x, root₀, hb₀, ?_⟩
    have hnt : Read root Q nt := by
      obtain ⟨hl', hrd''⟩ := EnvWrite.read_written hw
      rw [hlk] at hl'
      cases hl'
      exact hrd''
    intro P₁ e₁ P₂ u hP hu
    rcases List.append_eq_append_iff.mp hP with ⟨a', h1, h2⟩ | ⟨c', h1, h2⟩
    · -- inside the overwritten value
      subst h1
      obtain ⟨o, ho, hou⟩ := Read.split hu
      rw [Read.det ho hro] at hou
      have hE' : Read nt [e] old := Read.cons_iff.mpr ⟨old, hEe, .base rfl rfl⟩
      refine hal (Q ++ e :: a') e₁ P₂ u ?_ ?_
      · rw [h2]; simp
      · have := Read.append (Read.append hnt hE') hou
        simpa using this
    · cases c' with
      | nil =>
          simp only [List.append_nil] at h1
          subst h1
          simp only [List.nil_append] at h2
          rw [Read.det hu hro]
          have hE' : Read nt [e] old := Read.cons_iff.mpr ⟨old, hEe, .base rfl rfl⟩
          refine hal (Q ++ [e]) e₁ P₂ old ?_ (Read.append hnt hE')
          rw [← h2]; simp
      | cons c₀ c'' =>
          -- a strict ancestor of the written position
          subst h1
          obtain ⟨u'', hu'', -⟩ := Read.split (π₀ := P₁) (π₁ := c₀ :: (c'' ++ e :: S')) (by
            simpa using hrd)
          have hr₁ : EnvRead Ω'' ⟨k, P₁⟩ u'' := .base hlk hu''
          rcases EnvWrite.read_cases hw hr₁ with ⟨hd, -⟩ | ⟨S₁, hS₁, -⟩ |
              ⟨S₁, hS₁, hne₁, o₁, ho₁, hW₁⟩
          · exact (hd.2 ⟨rfl, ⟨c₀ :: c'', rfl⟩⟩).elim
          · obtain ⟨-, h3⟩ := Path.mk_eq_append.mp hS₁
            have := congrArg List.length h3
            simp at this
          · obtain ⟨-, h3⟩ := Path.mk_eq_append.mp hS₁
            have h4 : S₁ = c₀ :: c'' := List.append_cancel_left h3.symm
            subst h4
            rw [← EnvRead.det ho₁ (.base hl₀ hu), ← (Write.head_cons hW₁).1]
            exact hal P₁ c₀ (c'' ++ e :: S') u'' (by simp) hu''
  · -- a strict ancestor of the written position
    obtain ⟨e, S'', rfl⟩ := List.exists_cons_of_ne_nil hne
    obtain ⟨w₁, rfl⟩ := (Write.head_cons hW).2 _ _ _ _ _ _ rfl
    refine ⟨⟨k, P⟩, α, τ_p, w₁, hold, x, root₀, hb₀, hw.pinnableAlong_off hlk hl₀ ?_ hrd hal⟩
    intro S hk hP
    obtain ⟨-, h2⟩ := Path.mk_eq_append.mp hS'
    have := congrArg List.length h2
    have hP' : P = Q ++ S := hP
    rw [hP'] at this
    simp at this

/-- A write of a value with the anchor pairs of the overwritten one keeps the anchor pairs of the
    environment, and the push of a value without fold keeps them too. -/
theorem EnvWrite.anchors_mem_iff_push {Ω Ω' : Env} {π : Path} {old new w : Value}
    (hw : EnvWrite Ω π new Ω') (hr : EnvRead Ω π old) (h : new.anchorList = old.anchorList)
    (hw0 : w.anchorList = []) :
    ∀ p, p ∈ (Env.consAnon w Ω').anchors ↔ p ∈ Ω.anchors := by
  intro p
  have hp := hw.anchors_perm hr
  rw [h] at hp
  rw [Env.anchors_consAnon, hw0, List.nil_append]
  exact ((List.perm_append_right_iff _).mp hp).mem_iff

/-- Alias form of `Env.HiddenPinned2.wrapPush`. -/
theorem Env.HiddenPinned2W.wrapPush {Γ : BC.LftCtx} {Ω Ω'' : Env} {π : Path} {old nt v : Value}
    {E : PathElem} (h : Env.HiddenPinned2W Γ Ω) (hr : EnvRead Ω π old)
    (hw : EnvWrite Ω π nt Ω'')
    (hch : ∀ e d, nt.childAt e = some d → e = E ∧ d = old) (hE : nt.childAt E = some old)
    (hroot : ∀ ℓ α₀ α τ_p_0 τ_p w, nt ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w)
    (hh : ∀ a, a ∈ (Env.consAnon v Ω'').hidden ↔ a ∈ Ω.hidden)
    (ha : ∀ p, p ∈ (Env.consAnon v Ω'').anchors ↔ p ∈ Ω.anchors) :
    Env.HiddenPinned2W Γ (Env.consAnon v Ω'') :=
  Env.HiddenPinned2W.ofReal (h.real.wrapPush hr hw hch hE hroot hh ha)

/-- L7.2 survives a growth of the live lifetimes (`Env.prot_mono`). -/
theorem Env.HiddenPinned2.mono_live {Γ Γ' : BC.LftCtx} {Ω : Env} (h : Env.HiddenPinned2 Γ Ω)
    (hl : Γ.live ⊆ Γ'.live) : Env.HiddenPinned2 Γ' Ω :=
  fun π ℓ α₀ α τ_p_0 τ_p w hr hpin hα₀ => Env.prot_mono Ω hl (h π ℓ α₀ α τ_p_0 τ_p w hr hpin hα₀)

/-- Alias form of `Env.HiddenPinned2.mono_live`. -/
theorem Env.HiddenPinned2W.mono_live {Γ Γ' : BC.LftCtx} {Ω : Env} (h : Env.HiddenPinned2W Γ Ω)
    (hl : Γ.live ⊆ Γ'.live) : Env.HiddenPinned2W Γ' Ω :=
  Env.HiddenPinned2W.ofReal (h.real.mono_live hl)

/-- L7.2 forgets an anonymous value without hidden lifetime pushed in front. -/
theorem Env.HiddenPinned2.of_consAnon {Γ : BC.LftCtx} {X : Env} {v : Value}
    (h : Env.HiddenPinned2 Γ (Env.consAnon v X)) (hv : v.hidden = []) : Env.HiddenPinned2 Γ X := by
  obtain ⟨hh, ha⟩ := Env.hidden_anchors_consAnon_of_hidden_nil X hv
  refine h.transport ?_ (fun a h' => by rwa [hh]) (by rw [Env.prot_congr rfl hh ha])
  rintro ⟨k, P⟩ ℓ α₀ α τ_p_0 τ_p w ⟨hl, hrd⟩ ⟨x, root, hb, hal⟩ -
  refine ⟨⟨k + 1, P⟩, α, τ_p, w, .base (by simpa [Env.lookup] using hl) hrd, x, root,
    by simpa using hb, ?_⟩
  rw [Env.chain_congr hh ha]
  exact hal

/-- **L7.2 across a write of a value without mutable borrow** (`Env.HiddenPinned2.writePush`
    without the push). -/
theorem Env.HiddenPinned2.write {Γ : BC.LftCtx} {Ω Ω' : Env} {π : Path} {nt : Value}
    (h : Env.HiddenPinned2 Γ Ω) (hw : EnvWrite Ω π nt Ω')
    (hnt : ∀ (S : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
      (τ_p_0 τ_p : BC.Ty) (w : Value), ¬ Read nt S (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    (hh : ∀ a, a ∈ Ω'.hidden ↔ a ∈ Ω.hidden) (ha : ∀ p, p ∈ Ω'.anchors ↔ p ∈ Ω.anchors) :
    Env.HiddenPinned2 Γ Ω' := by
  obtain ⟨hh₀, ha₀⟩ := Env.hidden_anchors_consAnon_of_hidden_nil (v := .tuple []) Ω'
    (by simp [Value.hidden, Values.hidden])
  refine (h.writePush (v := .tuple []) hw hnt (fun a => by rw [hh₀]; exact hh a)
    (fun p => by rw [ha₀]; exact ha p)).of_consAnon (by simp [Value.hidden, Values.hidden])

/-- **L7.2 across a write that wraps the overwritten value** (`Env.HiddenPinned2.wrapPush`
    without the push). -/
theorem Env.HiddenPinned2.wrap {Γ : BC.LftCtx} {Ω Ω' : Env} {π : Path} {old nt : Value}
    {E : PathElem} (h : Env.HiddenPinned2 Γ Ω) (hr : EnvRead Ω π old) (hw : EnvWrite Ω π nt Ω')
    (hch : ∀ e d, nt.childAt e = some d → e = E ∧ d = old) (hE : nt.childAt E = some old)
    (hroot : ∀ ℓ α₀ α τ_p_0 τ_p w, nt ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w)
    (hh : ∀ a, a ∈ Ω'.hidden ↔ a ∈ Ω.hidden) (ha : ∀ p, p ∈ Ω'.anchors ↔ p ∈ Ω.anchors) :
    Env.HiddenPinned2 Γ Ω' := by
  obtain ⟨hh₀, ha₀⟩ := Env.hidden_anchors_consAnon_of_hidden_nil (v := .tuple []) Ω'
    (by simp [Value.hidden, Values.hidden])
  refine (h.wrapPush (v := .tuple []) hr hw hch hE hroot (fun a => by rw [hh₀]; exact hh a)
    (fun p => by rw [ha₀]; exact ha p)).of_consAnon (by simp [Value.hidden, Values.hidden])

/-- **L7.2 across a write of a pinning blocker** that is not itself a mutable borrow (a pin): a
    borrow at or below the written position is the written value, or lies on a path that enters
    its content and is not pinnable; the other borrows are those of the source. -/
theorem Env.HiddenPinned2.writeBlocker {Γ : BC.LftCtx} {Ω Ω' : Env} {π : Path} {nt : Value}
    (h : Env.HiddenPinned2 Γ Ω) (hw : EnvWrite Ω π nt Ω')
    (hblk : ∀ H, nt.PinBlocks H)
    (hroot : ∀ ℓ α₀ α τ_p_0 τ_p w, nt ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w)
    (hh : ∀ a, a ∈ Ω'.hidden ↔ a ∈ Ω.hidden) (ha : ∀ p, p ∈ Ω'.anchors ↔ p ∈ Ω.anchors) :
    Env.HiddenPinned2 Γ Ω' := by
  obtain ⟨a, Q⟩ := π
  refine h.transport ?_ (fun a h' => (hh a).mp h')
    (Env.prot_congr_perm rfl fun p => (ha p).symm).subset
  rintro ⟨k, P⟩ ℓ α₀ α τ_p_0 τ_p w ⟨hl, hrd⟩ ⟨x, root, hb, hal⟩ -
  have hv₀ : _ = root := Option.some.inj (hl.symm.trans (by simp [Env.lookup, hb]))
  subst hv₀
  rw [Env.chain_congr_perm (Ω := Ω') (Ω' := Ω) hh ha] at hal
  have hr' : EnvRead Ω' ⟨k, P⟩ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) := .base hl hrd
  obtain ⟨root₀, hb₀⟩ := hw.named_getElem? hb
  have hl₀ : Ω.lookup k = some root₀ := by simp [Env.lookup, hb₀]
  have hnotBelow : ∀ S : PathElems, k = a → P = Q ++ S → False := by
    intro S hk hP
    subst hk hP
    rcases EnvWrite.read_cases hw hr' with ⟨hd, -⟩ | ⟨S', hS', hrS⟩ | ⟨S', hS', hne, -⟩
    · exact hd.1 ⟨rfl, ⟨S, rfl⟩⟩
    · obtain ⟨-, h2⟩ := Path.mk_eq_append.mp hS'
      have hS : S = S' := List.append_cancel_left h2
      subst hS
      cases S with
      | nil => exact hroot _ _ _ _ _ _ (Read.det hrS (.base rfl rfl)).symm
      | cons e S'' =>
          have hnt : EnvRead Ω' ⟨k, Q⟩ nt := hw.read_written
          cases hnt with
          | base hl' hrq =>
              rw [hl] at hl'
              cases hl'
              exact hal Q e S'' nt rfl hrq (hblk _)
    · obtain ⟨-, h2⟩ := Path.mk_eq_append.mp hS'
      have := congrArg List.length h2
      simp only [List.length_append] at this
      exact hne (List.eq_nil_of_length_eq_zero (by omega))
  obtain ⟨α₁, τ₁, w₁, hr₀⟩ : ∃ α₁ τ₁ w₁,
      EnvRead Ω ⟨k, P⟩ (.mutBorrow ℓ α₀ α₁ τ_p_0 τ₁ w₁) := by
    rcases EnvWrite.read_cases hw hr' with ⟨-, hr⟩ | ⟨S', hS', -⟩ | ⟨S', -, hne, old, hold, hW⟩
    · exact ⟨α, τ_p, w, hr⟩
    · obtain ⟨hk, hP⟩ := Path.mk_eq_append.mp hS'
      exact (hnotBelow S' hk hP).elim
    · obtain ⟨e, S'', rfl⟩ := List.exists_cons_of_ne_nil hne
      obtain ⟨w₁, rfl⟩ := (Write.head_cons hW).2 _ _ _ _ _ _ rfl
      exact ⟨α, τ_p, w₁, hold⟩
  exact ⟨⟨k, P⟩, α₁, τ₁, w₁, hr₀, x, root₀, hb₀,
    hw.pinnableAlong_off hl hl₀ hnotBelow hrd hal⟩

/-- An environment without hidden lifetime has no anchor pair, hence acyclic anchors. -/
theorem Env.AnchorsAcyclic.of_hidden_nil {Ω : Env} (h : Ω.hidden = []) : Env.AnchorsAcyclic Ω := by
  intro ζ hc
  cases hc with
  | single h₁ => simpa [h] using Env.mem_hidden_of_mem_anchors h₁
  | tail _ h₁ => simpa [h] using Env.mem_hidden_of_mem_anchors h₁

/-- A write of a value with the anchor pairs of the overwritten one keeps the anchor pairs. -/
theorem EnvWrite.anchors_mem_iff {Ω Ω' : Env} {π : Path} {old new : Value}
    (hw : EnvWrite Ω π new Ω') (hr : EnvRead Ω π old) (h : new.anchorList = old.anchorList) :
    ∀ p, p ∈ Ω'.anchors ↔ p ∈ Ω.anchors := by
  intro p
  have hp := hw.anchors_perm hr
  rw [h] at hp
  exact ((List.perm_append_right_iff _).mp hp).mem_iff

/-- **A chain member that becomes live protects `α₀`**: along the anchor path from a live chain
    member `η` to `α₀`, every later node is hidden or live in the target, so `reach` climbs from
    the last live node to `α₀` (`bc3-assess-s7-foldunfold.md` §4). -/
theorem Env.mem_prot_of_chain_live {Γ' : BC.LftCtx} {Ω Ω' : Env} {α₀ η : Lifetime}
    (hη : η ∈ Ω.chain α₀) (hlive : η ∈ Γ'.live) (ha : ∀ p ∈ Ω.anchors, p ∈ Ω'.anchors)
    (hmem : ∀ z, Relation.TransGen (Env.ChainStep Ω) z α₀ → z ∈ Ω'.hidden ∨ z ∈ Γ'.live)
    (hα₀ : α₀ ∈ Ω'.hidden) : α₀ ∈ Env.prot Γ' Ω' := by
  unfold Env.prot
  have key : ∀ z, Relation.TransGen (Env.ChainStep Ω) z α₀ →
      (z ∈ Γ'.live ∨ Env.Reaches Ω' (· ∈ Γ'.live) z) → Env.Reaches Ω' (· ∈ Γ'.live) α₀ := by
    intro z hz
    induction hz using Relation.TransGen.head_induction_on with
    | single h =>
        rintro (hz | ⟨ζ, hζ, ht⟩)
        · exact ⟨_, hz, .single ⟨ha _ h.1, hα₀⟩⟩
        · exact ⟨ζ, hζ, ht.tail ⟨ha _ h.1, hα₀⟩⟩
    | @head z w h hw ih =>
        intro hz
        apply ih
        rcases hmem w hw with hwH | hwL
        · rcases hz with hz | ⟨ζ, hζ, ht⟩
          · exact .inr ⟨_, hz, .single ⟨ha _ h.1, hwH⟩⟩
          · exact .inr ⟨ζ, hζ, ht.tail ⟨ha _ h.1, hwH⟩⟩
        · exact .inl hwL
  exact Env.mem_reach.mpr (key η (Env.mem_chain.mp hη) (.inl hlive))

/-- `Value.PinBlocks` is monotone in the lifetimes. -/
theorem Value.PinBlocks.of_imp {H H' : Lifetime → Prop} (hH : ∀ η, H η → H' η) {u : Value}
    (h : u.PinBlocks H) : u.PinBlocks H' := by
  cases u with
  | bot w τ =>
      cases w with | none | some => trivial
  | resLoan res =>
      cases res
      · trivial
      · obtain ⟨η, h1, h2⟩ := h
        exact ⟨η, h1, hH η h2⟩
  | pinnedMutBorrow | cyclicMutBorrow | cyclicResLoan | virtualMutLoan | deadMutBorrow
    | deadShrBorrow => trivial
  | lit | var | tuple | mutLoan | mutBorrow | cyclicMutLoan | fakeMutLoan
    | shrLoan | shrBorrow | resBorrow | activatedResBorrow | cyclicResBorrow
    | activatedResLoan | box | adt | variants | fnPtr | ifThenElse =>
      obtain ⟨η, h1, h2⟩ := h
      exact ⟨η, h1, hH η h2⟩

/-- **L7.2 across an unfold** (`bc3-assess-s7-foldunfold.md` §5): the write of `new` over the
    folded `old` at `π` reveals `γ⃗` (now live in `Γ.extend γ⃗ []`), keeps the children and the
    anchor pairs. If a lifetime of `γ⃗` is in `chain_Ω(α₀)`, `α₀` becomes protected
    (`Env.mem_prot_of_chain_live`); otherwise the chain of `α₀` is unchanged, `old` blocks
    nothing on it, and the target's pinnable borrow is one of the source at a pinnable path. -/
theorem Env.HiddenPinned2.unfold {Γ : BC.LftCtx} {Ω Ω' : Env} {π : Path} {old new : Value}
    {γs : List Lifetime} (h : Env.HiddenPinned2 Γ Ω) (hrπ : EnvRead Ω π old)
    (hw : EnvWrite Ω π new Ω') (hc : ∀ e, old.childAt e = new.childAt e)
    (hold : ∀ H, old.PinBlocks H → ∃ η ∈ γs, H η)
    (hnew : ∀ ℓ α₀ α τ_p_0 τ_p w, new ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w)
    (hA : ∀ p, p ∈ Ω'.anchors ↔ p ∈ Ω.anchors)
    (hmemH : ∀ a, a ∈ Ω.hidden ↔ a ∈ Ω'.hidden ∨ a ∈ γs)
    (hγnh : ∀ a ∈ γs, a ∉ Ω'.hidden)
    (hch : ∀ α₀ η, η ∈ Env.chain Ω α₀ → η ∈ Ω'.hidden → η ∈ Env.chain Ω' α₀) :
    Env.HiddenPinned2 (Γ.extend γs []) Ω' := by
  rintro ⟨k, P⟩ ℓ α₀ α τ_p_0 τ_p w hr ⟨x, root', hb', hal'⟩ hα₀
  have hlive : ∀ z, z ∈ γs → z ∈ (Γ.extend γs []).live := fun z hz =>
    (BC.LftCtx.extend_nil_live Γ γs z).mpr (.inr hz)
  by_cases hcase : ∃ η ∈ γs, η ∈ Ω.chain α₀
  · obtain ⟨η, hηγ, hηc⟩ := hcase
    refine Env.mem_prot_of_chain_live hηc (hlive η hηγ) (fun p hp => (hA p).mpr hp)
      (fun z hz => ?_) hα₀
    obtain ⟨c, hzc, -⟩ := Relation.TransGen.head'_iff.mp hz
    exact ((hmemH z).mp hzc.2).imp_right (hlive z)
  have hcase' : ∀ η ∈ γs, η ∉ Ω.chain α₀ := fun η hη hc' => hcase ⟨η, hη, hc'⟩
  have hHsub : ∀ η, (η = α₀ ∨ η ∈ Ω.chain α₀) → (η = α₀ ∨ η ∈ Ω'.chain α₀) := by
    rintro η (rfl | hη)
    · exact .inl rfl
    · have hηh : η ∈ Ω.hidden := List.mem_toFinset.mp (Env.chain_subset_hidden Ω α₀ hη)
      exact .inr (hch α₀ η hη (((hmemH η).mp hηh).resolve_right fun hγ => hcase' η hγ hη))
  have hP : Env.prot Γ Ω ⊆ Env.prot (Γ.extend γs []) Ω' :=
    Env.prot_mono_of_anchors (fun z hz => (BC.LftCtx.extend_nil_live Γ γs z).mpr (.inl hz))
      (fun p hp => (hA p).mpr hp)
  -- the target borrow and its root
  have hl' : Ω'.lookup k = some root' := by simp [Env.lookup, hb']
  have hrd : Read root' P (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) := by
    cases hr with
    | base hl hrd =>
        rw [hl'] at hl
        cases hl
        exact hrd
  obtain ⟨root₀, hb₀⟩ := hw.named_getElem? hb'
  have hl₀ : Ω.lookup k = some root₀ := by simp [Env.lookup, hb₀]
  obtain ⟨a, Q⟩ := π
  -- the source borrow at the same path
  have hsrc : ∃ α₁ τ₁ w₁, EnvRead Ω ⟨k, P⟩ (.mutBorrow ℓ α₀ α₁ τ_p_0 τ₁ w₁) := by
    rcases EnvWrite.read_cases hw hr with ⟨-, hr0⟩ | ⟨S, hS, hRS⟩ | ⟨S, -, hne, old', hold', hW⟩
    · exact ⟨α, τ_p, w, hr0⟩
    · cases S with
      | nil => exact absurd (Read.det hRS (.base rfl rfl)).symm (hnew _ _ _ _ _ _)
      | cons e S' =>
          obtain ⟨d, hd, hdS⟩ := Read.cons_iff.mp hRS
          rw [← hc] at hd
          refine ⟨α, τ_p, w, ?_⟩
          rw [hS]
          exact hrπ.append (Read.cons_iff.mpr ⟨d, hd, hdS⟩)
    · obtain ⟨e, S'', rfl⟩ := List.exists_cons_of_ne_nil hne
      obtain ⟨w₁, rfl⟩ := (Write.head_cons hW).2 _ _ _ _ _ _ rfl
      exact ⟨α, τ_p, w₁, hold'⟩
  obtain ⟨α₁, τ₁, w₁, hr₀⟩ := hsrc
  refine hP (h ⟨k, P⟩ ℓ α₀ α₁ τ_p_0 τ₁ w₁ hr₀ ⟨x, root₀, hb₀, ?_⟩ ((hmemH α₀).mpr (.inl hα₀)))
  intro P₁ e P₂ u hP hu hblk
  obtain ⟨u'', hu'', -⟩ := Read.split (π₀ := P₁) (π₁ := e :: P₂)
    ((show P = P₁ ++ e :: P₂ from hP) ▸ hrd)
  have hr₁ : EnvRead Ω' ⟨k, P₁⟩ u'' := .base hl' hu''
  have hu₀ : EnvRead Ω ⟨k, P₁⟩ u := .base hl₀ hu
  have hblk' : u.PinBlocks (fun η => η = α₀ ∨ η ∈ Ω'.chain α₀) := hblk.of_imp hHsub
  rcases EnvWrite.read_cases hw hr₁ with ⟨-, hr⟩ | ⟨S, hS, hRS⟩ | ⟨S, -, hne, old', hold', hW⟩
  · rw [EnvRead.det hr hu₀] at hu''
    exact hal' P₁ e P₂ u hP hu'' hblk'
  · cases S with
    | nil =>
        have hu0 : u = old := by
          have hS' : (⟨k, P₁⟩ : Path) = ⟨a, Q⟩ := by
            obtain ⟨h1, h2⟩ := Path.mk_eq_append.mp hS
            simp [h1, h2]
          rw [hS'] at hu₀
          exact EnvRead.det hu₀ hrπ
        subst hu0
        obtain ⟨η, hηγ, hη⟩ := hold _ hblk
        rcases hη with rfl | hη
        · exact hγnh _ hηγ hα₀
        · exact hcase' η hηγ hη
    | cons e' S' =>
        obtain ⟨d, hd, hdS⟩ := Read.cons_iff.mp hRS
        rw [← hc] at hd
        have hsrc' : EnvRead Ω ⟨k, P₁⟩ u'' := by
          rw [hS]
          exact hrπ.append (Read.cons_iff.mpr ⟨d, hd, hdS⟩)
        rw [EnvRead.det hsrc' hu₀] at hu''
        exact hal' P₁ e P₂ u hP hu'' hblk'
  · obtain ⟨e', S'', rfl⟩ := List.exists_cons_of_ne_nil hne
    rw [← EnvRead.det hold' hu₀] at hblk'
    exact hal' P₁ e P₂ u'' hP hu'' ((Write.head_cons hW).1 _ |>.mpr hblk')

/-- **Protection across a hide** (`bc3-migrate-P2.md` Round 29, item 1): a lifetime protected
    before is protected after, or a source of its protection was hidden, and is then a chain
    member of it: along the reach path every later source is an earlier target, hence hidden. -/
theorem Env.prot_or_chain {Γ₀ Γ' : BC.LftCtx} {Ω Ω' : Env} {α₀ : Lifetime}
    (ha : ∀ p ∈ Ω.anchors, p ∈ Ω'.anchors) (hh : ∀ a ∈ Ω.hidden, a ∈ Ω'.hidden)
    (hlive : ∀ z ∈ Γ₀.live, z ∉ Γ'.live → z ∈ Ω'.hidden) (h : α₀ ∈ Env.prot Γ₀ Ω) :
    α₀ ∈ Env.prot Γ' Ω' ∨ ∃ γ ∈ Γ₀.live, γ ∉ Γ'.live ∧ γ ∈ Env.chain Ω' α₀ := by
  unfold Env.prot at h ⊢
  obtain ⟨ζ, hζ, ht⟩ := Env.mem_reach.mp h
  by_cases hz : ζ ∈ Γ'.live
  · refine .inl (Env.mem_reach.mpr ⟨ζ, hz, ?_⟩)
    clear hz h
    induction ht with
    | single hab => exact .single ⟨ha _ hab.1, hh _ hab.2⟩
    | tail _ hab ih => exact ih.tail ⟨ha _ hab.1, hh _ hab.2⟩
  · refine .inr ⟨ζ, hζ, hz, Env.mem_chain.mpr ?_⟩
    have key : ∀ x y, Relation.TransGen (Env.AnchorStep Ω) x y → x ∈ Ω'.hidden →
        Relation.TransGen (Env.ChainStep Ω') x y := by
      intro x y hxy
      induction hxy using Relation.TransGen.head_induction_on with
      | single hab => exact fun hx => .single ⟨ha _ hab.1, hx⟩
      | head hab _ ih => exact fun hx => .head ⟨ha _ hab.1, hx⟩ (ih (hh _ hab.2))
    exact key ζ α₀ ht (hlive ζ hζ hz)

/-! ### `Env.CurHiddenPinned2V` across writes, wraps, blockers, and unfolds -/

theorem Env.CurHiddenPinned2V.writePush {Γ : BC.LftCtx} {Ω Ω'' : Env} {π : Path} {nt v : Value}
    (h : Env.CurHiddenPinned2V Γ Ω) (hw : EnvWrite Ω π nt Ω'')
    (hnt : ∀ (S : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
      (τ_p_0 τ_p : BC.Ty) (w : Value), ¬ Read nt S (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    (hh : ∀ a, a ∈ (Env.consAnon v Ω'').hidden ↔ a ∈ Ω.hidden)
    (ha : ∀ p, p ∈ (Env.consAnon v Ω'').anchors ↔ p ∈ Ω.anchors) :
    Env.CurHiddenPinned2V Γ (Env.consAnon v Ω'') := by
  obtain ⟨a, Q⟩ := π
  refine h.transport ?_ (fun b h' => (hh b).mp h')
    (Env.prot_congr_perm rfl fun p => (ha p).symm).subset
  rintro ⟨pos, P⟩ ℓ α₀ b τ_p_0 τ_p w ⟨hl, hrd⟩ hcur ⟨x, root, hb, hal⟩ -
  cases pos with
  | zero => simp at hb
  | succ k =>
  simp only [Env.bindings_consAnon, List.getElem?_cons_succ] at hb
  have hv₀ : _ = root := Option.some.inj (hl.symm.trans (by simp [Env.lookup, hb]))
  subst hv₀
  rw [Env.chain_congr_perm (Ω := Env.consAnon v Ω'') (Ω' := Ω) hh ha] at hal
  have hr'' : EnvRead Ω'' ⟨k, P⟩ (.mutBorrow ℓ α₀ (some b) τ_p_0 τ_p w) :=
    .base (by simp [Env.lookup, hb]) hrd
  obtain ⟨root₀, hb₀⟩ := hw.named_getElem? hb
  have hl₀ : Ω.lookup k = some root₀ := by simp [Env.lookup, hb₀]
  have hcur₀ : ¬ Ω.OutsideCurFrame ⟨k, P⟩ := by
    intro hout
    apply hcur
    unfold Env.OutsideCurFrame at hout ⊢
    simp only [Env.curFrame_consAnon, Env.bindings_consAnon, List.length_cons,
      hw.curFrame_bindings_length]
    exact Nat.succ_le_succ hout
  have hnotBelow : ∀ S : PathElems, k = a → P = Q ++ S → False := by
    intro S hk hP
    subst hk hP
    rcases EnvWrite.read_cases hw hr'' with ⟨hd, -⟩ | ⟨S', hS', hrS⟩ | ⟨S', hS', hne, -⟩
    · exact hd.1 ⟨rfl, ⟨S, rfl⟩⟩
    · exact hnt S' _ _ _ _ _ _ hrS
    · obtain ⟨-, h2⟩ := Path.mk_eq_append.mp hS'
      have := congrArg List.length h2
      simp only [List.length_append] at this
      exact hne (List.eq_nil_of_length_eq_zero (by omega))
  obtain ⟨w₁, hr₀⟩ : ∃ w₁, EnvRead Ω ⟨k, P⟩ (.mutBorrow ℓ α₀ (some b) τ_p_0 τ_p w₁) := by
    rcases EnvWrite.read_cases hw hr'' with ⟨-, hr⟩ | ⟨S', hS', -⟩ | ⟨S', -, hne, old, hold, hW⟩
    · exact ⟨w, hr⟩
    · obtain ⟨hk, hP⟩ := Path.mk_eq_append.mp hS'
      exact (hnotBelow S' hk hP).elim
    · obtain ⟨e, S'', rfl⟩ := List.exists_cons_of_ne_nil hne
      obtain ⟨w₁, rfl⟩ := (Write.head_cons hW).2 _ _ _ _ _ _ rfl
      exact ⟨w₁, hold⟩
  exact ⟨⟨k, P⟩, ℓ, α₀, τ_p_0, τ_p, w₁, hr₀, hcur₀, x, root₀, hb₀,
    hw.pinnableAlong_off (by simp [Env.lookup, hb]) hl₀ hnotBelow hrd hal⟩

theorem Env.CurHiddenPinned2V.wrapPush {Γ : BC.LftCtx} {Ω Ω'' : Env} {π : Path} {old nt v : Value}
    {E : PathElem} (h : Env.CurHiddenPinned2V Γ Ω) (hr : EnvRead Ω π old)
    (hw : EnvWrite Ω π nt Ω'')
    (hch : ∀ e d, nt.childAt e = some d → e = E ∧ d = old) (hE : nt.childAt E = some old)
    (hroot : ∀ ℓ α₀ α τ_p_0 τ_p w, nt ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w)
    (hh : ∀ a, a ∈ (Env.consAnon v Ω'').hidden ↔ a ∈ Ω.hidden)
    (ha : ∀ p, p ∈ (Env.consAnon v Ω'').anchors ↔ p ∈ Ω.anchors) :
    Env.CurHiddenPinned2V Γ (Env.consAnon v Ω'') := by
  obtain ⟨a, Q⟩ := π
  refine h.transport ?_ (fun b h' => (hh b).mp h')
    (Env.prot_congr_perm rfl fun p => (ha p).symm).subset
  rintro ⟨pos, P⟩ ℓ α₀ b τ_p_0 τ_p w hrE hcur ⟨x, root, hb, hal⟩ -
  cases pos with
  | zero => simp at hb
  | succ k =>
  simp only [Env.bindings_consAnon, List.getElem?_cons_succ] at hb
  have hrd : Read root P (.mutBorrow ℓ α₀ (some b) τ_p_0 τ_p w) := by
    obtain ⟨hl, hrd⟩ := hrE
    have hlk' : (Env.consAnon v Ω'').lookup (k + 1) = some root := by simp [Env.lookup, hb]
    rw [Option.some.inj (hl.symm.trans hlk')] at hrd
    exact hrd
  rw [Env.chain_congr_perm (Ω := Env.consAnon v Ω'') (Ω' := Ω) hh ha] at hal
  have hlk : Ω''.lookup k = some root := by simp [Env.lookup, hb]
  have hr'' : EnvRead Ω'' ⟨k, P⟩ (.mutBorrow ℓ α₀ (some b) τ_p_0 τ_p w) := .base hlk hrd
  obtain ⟨root₀, hb₀⟩ := hw.named_getElem? hb
  have hl₀ : Ω.lookup k = some root₀ := by simp [Env.lookup, hb₀]
  have hcur₀ : ∀ P', ¬ Ω.OutsideCurFrame ⟨k, P'⟩ := by
    intro P' hout
    apply hcur
    unfold Env.OutsideCurFrame at hout ⊢
    simp only [Env.curFrame_consAnon, Env.bindings_consAnon, List.length_cons,
      hw.curFrame_bindings_length]
    exact Nat.succ_le_succ hout
  rcases EnvWrite.read_cases hw hr'' with ⟨hd, hr₀⟩ | ⟨S, hS, hrS⟩ | ⟨S', hS', hne, old', hold, hW⟩
  · refine ⟨⟨k, P⟩, ℓ, α₀, τ_p_0, τ_p, w, hr₀, hcur₀ P, x, root₀, hb₀,
      hw.pinnableAlong_off hlk hl₀ ?_ hrd hal⟩
    intro S hk hP
    subst hk hP
    exact hd.1 ⟨rfl, ⟨S, rfl⟩⟩
  · obtain ⟨hk, hP⟩ := Path.mk_eq_append.mp hS
    subst hk hP
    cases S with
    | nil => exact (hroot _ _ _ _ _ _ (Read.det (.base rfl rfl) hrS)).elim
    | cons e S' =>
    obtain ⟨d, hd, hrd'⟩ := Read.cons_iff.mp hrS
    obtain ⟨he, hdo⟩ := hch e d hd
    rw [hdo] at hrd'
    have hEe : nt.childAt e = some old := by rw [he]; exact hE
    have hro : Read root₀ Q old := by
      obtain ⟨hlo, hro⟩ := hr
      rw [Option.some.inj (hlo.symm.trans hl₀)] at hro
      exact hro
    refine ⟨⟨k, Q ++ S'⟩, ℓ, α₀, τ_p_0, τ_p, w, .base hl₀ (Read.append hro hrd'), hcur₀ _,
      x, root₀, hb₀, ?_⟩
    have hnt : Read root Q nt := by
      obtain ⟨hl', hrd''⟩ := EnvWrite.read_written hw
      rw [hlk] at hl'
      cases hl'
      exact hrd''
    intro P₁ e₁ P₂ u hP hu
    rcases List.append_eq_append_iff.mp hP with ⟨a', h1, h2⟩ | ⟨c', h1, h2⟩
    · subst h1
      obtain ⟨o, ho, hou⟩ := Read.split hu
      rw [Read.det ho hro] at hou
      have hE' : Read nt [e] old := Read.cons_iff.mpr ⟨old, hEe, .base rfl rfl⟩
      refine hal (Q ++ e :: a') e₁ P₂ u ?_ ?_
      · rw [h2]; simp
      · have := Read.append (Read.append hnt hE') hou
        simpa using this
    · cases c' with
      | nil =>
          simp only [List.append_nil] at h1
          subst h1
          simp only [List.nil_append] at h2
          rw [Read.det hu hro]
          have hE' : Read nt [e] old := Read.cons_iff.mpr ⟨old, hEe, .base rfl rfl⟩
          refine hal (Q ++ [e]) e₁ P₂ old ?_ (Read.append hnt hE')
          rw [← h2]; simp
      | cons c₀ c'' =>
          subst h1
          obtain ⟨u'', hu'', -⟩ := Read.split (π₀ := P₁) (π₁ := c₀ :: (c'' ++ e :: S')) (by
            simpa using hrd)
          have hr₁ : EnvRead Ω'' ⟨k, P₁⟩ u'' := .base hlk hu''
          rcases EnvWrite.read_cases hw hr₁ with ⟨hd, -⟩ | ⟨S₁, hS₁, -⟩ |
              ⟨S₁, hS₁, hne₁, o₁, ho₁, hW₁⟩
          · exact (hd.2 ⟨rfl, ⟨c₀ :: c'', rfl⟩⟩).elim
          · obtain ⟨-, h3⟩ := Path.mk_eq_append.mp hS₁
            have := congrArg List.length h3
            simp at this
          · obtain ⟨-, h3⟩ := Path.mk_eq_append.mp hS₁
            have h4 : S₁ = c₀ :: c'' := List.append_cancel_left h3.symm
            subst h4
            rw [← EnvRead.det ho₁ (.base hl₀ hu), ← (Write.head_cons hW₁).1]
            exact hal P₁ c₀ (c'' ++ e :: S') u'' (by simp) hu''
  · obtain ⟨e, S'', rfl⟩ := List.exists_cons_of_ne_nil hne
    obtain ⟨w₁, rfl⟩ := (Write.head_cons hW).2 _ _ _ _ _ _ rfl
    refine ⟨⟨k, P⟩, ℓ, α₀, τ_p_0, τ_p, w₁, hold, hcur₀ P, x, root₀, hb₀,
      hw.pinnableAlong_off hlk hl₀ ?_ hrd hal⟩
    intro S hk hP
    obtain ⟨-, h2⟩ := Path.mk_eq_append.mp hS'
    have := congrArg List.length h2
    have hP' : P = Q ++ S := hP
    rw [hP'] at this
    simp at this

theorem Env.CurHiddenPinned2V.write {Γ : BC.LftCtx} {Ω Ω' : Env} {π : Path} {nt : Value}
    (h : Env.CurHiddenPinned2V Γ Ω) (hw : EnvWrite Ω π nt Ω')
    (hnt : ∀ (S : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
      (τ_p_0 τ_p : BC.Ty) (w : Value), ¬ Read nt S (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    (hh : ∀ a, a ∈ Ω'.hidden ↔ a ∈ Ω.hidden) (ha : ∀ p, p ∈ Ω'.anchors ↔ p ∈ Ω.anchors) :
    Env.CurHiddenPinned2V Γ Ω' := by
  obtain ⟨hh₀, ha₀⟩ := Env.hidden_anchors_consAnon_of_hidden_nil (v := .tuple []) Ω'
    (by simp [Value.hidden, Values.hidden])
  refine (h.writePush (v := .tuple []) hw hnt (fun a => by rw [hh₀]; exact hh a)
    (fun p => by rw [ha₀]; exact ha p)).of_consAnon
    (fun a ha' => by rwa [hh₀] at ha') (fun p hp' => by rwa [ha₀] at hp')

theorem Env.CurHiddenPinned2V.wrap {Γ : BC.LftCtx} {Ω Ω' : Env} {π : Path} {old nt : Value}
    {E : PathElem} (h : Env.CurHiddenPinned2V Γ Ω) (hr : EnvRead Ω π old)
    (hw : EnvWrite Ω π nt Ω')
    (hch : ∀ e d, nt.childAt e = some d → e = E ∧ d = old) (hE : nt.childAt E = some old)
    (hroot : ∀ ℓ α₀ α τ_p_0 τ_p w, nt ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w)
    (hh : ∀ a, a ∈ Ω'.hidden ↔ a ∈ Ω.hidden) (ha : ∀ p, p ∈ Ω'.anchors ↔ p ∈ Ω.anchors) :
    Env.CurHiddenPinned2V Γ Ω' := by
  obtain ⟨hh₀, ha₀⟩ := Env.hidden_anchors_consAnon_of_hidden_nil (v := .tuple []) Ω'
    (by simp [Value.hidden, Values.hidden])
  refine (h.wrapPush (v := .tuple []) hr hw hch hE hroot (fun a => by rw [hh₀]; exact hh a)
    (fun p => by rw [ha₀]; exact ha p)).of_consAnon
    (fun a ha' => by rwa [hh₀] at ha') (fun p hp' => by rwa [ha₀] at hp')

theorem Env.CurHiddenPinned2V.writeBlocker {Γ : BC.LftCtx} {Ω Ω' : Env} {π : Path} {nt : Value}
    (h : Env.CurHiddenPinned2V Γ Ω) (hw : EnvWrite Ω π nt Ω')
    (hblk : ∀ H, nt.PinBlocks H)
    (hroot : ∀ ℓ α₀ α τ_p_0 τ_p w, nt ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w)
    (hh : ∀ a, a ∈ Ω'.hidden ↔ a ∈ Ω.hidden) (ha : ∀ p, p ∈ Ω'.anchors ↔ p ∈ Ω.anchors) :
    Env.CurHiddenPinned2V Γ Ω' := by
  obtain ⟨a, Q⟩ := π
  refine h.transport ?_ (fun b h' => (hh b).mp h')
    (Env.prot_congr_perm rfl fun p => (ha p).symm).subset
  rintro ⟨k, P⟩ ℓ α₀ b τ_p_0 τ_p w ⟨hl, hrd⟩ hcur ⟨x, root, hb, hal⟩ -
  have hv₀ : _ = root := Option.some.inj (hl.symm.trans (by simp [Env.lookup, hb]))
  subst hv₀
  rw [Env.chain_congr_perm (Ω := Ω') (Ω' := Ω) hh ha] at hal
  have hr' : EnvRead Ω' ⟨k, P⟩ (.mutBorrow ℓ α₀ (some b) τ_p_0 τ_p w) := .base hl hrd
  obtain ⟨root₀, hb₀⟩ := hw.named_getElem? hb
  have hl₀ : Ω.lookup k = some root₀ := by simp [Env.lookup, hb₀]
  have hcur₀ : ¬ Ω.OutsideCurFrame ⟨k, P⟩ := by
    intro hout
    apply hcur
    unfold Env.OutsideCurFrame at hout ⊢
    rwa [hw.curFrame_bindings_length]
  have hnotBelow : ∀ S : PathElems, k = a → P = Q ++ S → False := by
    intro S hk hP
    subst hk hP
    rcases EnvWrite.read_cases hw hr' with ⟨hd, -⟩ | ⟨S', hS', hrS⟩ | ⟨S', hS', hne, -⟩
    · exact hd.1 ⟨rfl, ⟨S, rfl⟩⟩
    · obtain ⟨-, h2⟩ := Path.mk_eq_append.mp hS'
      have hS : S = S' := List.append_cancel_left h2
      subst hS
      cases S with
      | nil => exact hroot _ _ _ _ _ _ (Read.det hrS (.base rfl rfl)).symm
      | cons e S'' =>
          have hnt : EnvRead Ω' ⟨k, Q⟩ nt := hw.read_written
          cases hnt with
          | base hl' hrq =>
              rw [hl] at hl'
              cases hl'
              exact hal Q e S'' nt rfl hrq (hblk _)
    · obtain ⟨-, h2⟩ := Path.mk_eq_append.mp hS'
      have := congrArg List.length h2
      simp only [List.length_append] at this
      exact hne (List.eq_nil_of_length_eq_zero (by omega))
  obtain ⟨w₁, hr₀⟩ : ∃ w₁, EnvRead Ω ⟨k, P⟩ (.mutBorrow ℓ α₀ (some b) τ_p_0 τ_p w₁) := by
    rcases EnvWrite.read_cases hw hr' with ⟨-, hr⟩ | ⟨S', hS', -⟩ | ⟨S', -, hne, old, hold, hW⟩
    · exact ⟨w, hr⟩
    · obtain ⟨hk, hP⟩ := Path.mk_eq_append.mp hS'
      exact (hnotBelow S' hk hP).elim
    · obtain ⟨e, S'', rfl⟩ := List.exists_cons_of_ne_nil hne
      obtain ⟨w₁, rfl⟩ := (Write.head_cons hW).2 _ _ _ _ _ _ rfl
      exact ⟨w₁, hold⟩
  exact ⟨⟨k, P⟩, ℓ, α₀, τ_p_0, τ_p, w₁, hr₀, hcur₀, x, root₀, hb₀,
    hw.pinnableAlong_off hl hl₀ hnotBelow hrd hal⟩

theorem Env.CurHiddenPinned2V.unfold {Γ : BC.LftCtx} {Ω Ω' : Env} {π : Path} {old new : Value}
    {γs : List Lifetime} (h : Env.CurHiddenPinned2V Γ Ω) (hrπ : EnvRead Ω π old)
    (hw : EnvWrite Ω π new Ω') (hc : ∀ e, old.childAt e = new.childAt e)
    (hold : ∀ H, old.PinBlocks H → ∃ η ∈ γs, H η)
    (hnew : ∀ ℓ α₀ α τ_p_0 τ_p w, new ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w)
    (hA : ∀ p, p ∈ Ω'.anchors ↔ p ∈ Ω.anchors)
    (hmemH : ∀ a, a ∈ Ω.hidden ↔ a ∈ Ω'.hidden ∨ a ∈ γs)
    (hγnh : ∀ a ∈ γs, a ∉ Ω'.hidden)
    (hch : ∀ a η, η ∈ Env.chain Ω a → η ∈ Ω'.hidden → η ∈ Env.chain Ω' a) :
    Env.CurHiddenPinned2V (Γ.extend γs []) Ω' := by
  rintro ⟨k, P⟩ ℓ α₀ b τ_p_0 τ_p w hr hcur ⟨x, root', hb', hal'⟩ hb
  have hlive : ∀ z, z ∈ γs → z ∈ (Γ.extend γs []).live := fun z hz =>
    (BC.LftCtx.extend_nil_live Γ γs z).mpr (.inr hz)
  by_cases hcase : ∃ η ∈ γs, η ∈ Ω.chain b
  · obtain ⟨η, hηγ, hηc⟩ := hcase
    refine Env.mem_prot_of_chain_live hηc (hlive η hηγ) (fun p hp => (hA p).mpr hp)
      (fun z hz => ?_) hb
    obtain ⟨c, hzc, -⟩ := Relation.TransGen.head'_iff.mp hz
    exact ((hmemH z).mp hzc.2).imp_right (hlive z)
  have hcase' : ∀ η ∈ γs, η ∉ Ω.chain b := fun η hη hc' => hcase ⟨η, hη, hc'⟩
  have hHsub : ∀ η, (η = b ∨ η ∈ Ω.chain b) → (η = b ∨ η ∈ Ω'.chain b) := by
    rintro η (rfl | hη)
    · exact .inl rfl
    · have hηh : η ∈ Ω.hidden := List.mem_toFinset.mp (Env.chain_subset_hidden Ω b hη)
      exact .inr (hch b η hη (((hmemH η).mp hηh).resolve_right fun hγ => hcase' η hγ hη))
  have hP : Env.prot Γ Ω ⊆ Env.prot (Γ.extend γs []) Ω' :=
    Env.prot_mono_of_anchors (fun z hz => (BC.LftCtx.extend_nil_live Γ γs z).mpr (.inl hz))
      (fun p hp => (hA p).mpr hp)
  have hl' : Ω'.lookup k = some root' := by simp [Env.lookup, hb']
  have hrd : Read root' P (.mutBorrow ℓ α₀ (some b) τ_p_0 τ_p w) := by
    cases hr with
    | base hl hrd =>
        rw [hl'] at hl
        cases hl
        exact hrd
  obtain ⟨root₀, hb₀⟩ := hw.named_getElem? hb'
  have hl₀ : Ω.lookup k = some root₀ := by simp [Env.lookup, hb₀]
  have hcur₀ : ¬ Ω.OutsideCurFrame ⟨k, P⟩ := by
    intro hout
    apply hcur
    unfold Env.OutsideCurFrame at hout ⊢
    rwa [hw.curFrame_bindings_length]
  obtain ⟨a, Q⟩ := π
  have hsrc : ∃ w₁, EnvRead Ω ⟨k, P⟩ (.mutBorrow ℓ α₀ (some b) τ_p_0 τ_p w₁) := by
    rcases EnvWrite.read_cases hw hr with ⟨-, hr0⟩ | ⟨S, hS, hRS⟩ | ⟨S, -, hne, old', hold', hW⟩
    · exact ⟨w, hr0⟩
    · cases S with
      | nil => exact absurd (Read.det hRS (.base rfl rfl)).symm (hnew _ _ _ _ _ _)
      | cons e S' =>
          obtain ⟨d, hd, hdS⟩ := Read.cons_iff.mp hRS
          rw [← hc] at hd
          refine ⟨w, ?_⟩
          rw [hS]
          exact hrπ.append (Read.cons_iff.mpr ⟨d, hd, hdS⟩)
    · obtain ⟨e, S'', rfl⟩ := List.exists_cons_of_ne_nil hne
      obtain ⟨w₁, rfl⟩ := (Write.head_cons hW).2 _ _ _ _ _ _ rfl
      exact ⟨w₁, hold'⟩
  obtain ⟨w₁, hr₀⟩ := hsrc
  refine hP (h ⟨k, P⟩ ℓ α₀ b τ_p_0 τ_p w₁ hr₀ hcur₀ ⟨x, root₀, hb₀, ?_⟩ ((hmemH b).mpr (.inl hb)))
  intro P₁ e P₂ u hP hu hblk
  obtain ⟨u'', hu'', -⟩ := Read.split (π₀ := P₁) (π₁ := e :: P₂)
    ((show P = P₁ ++ e :: P₂ from hP) ▸ hrd)
  have hr₁ : EnvRead Ω' ⟨k, P₁⟩ u'' := .base hl' hu''
  have hu₀ : EnvRead Ω ⟨k, P₁⟩ u := .base hl₀ hu
  have hblk' : u.PinBlocks (fun η => η = b ∨ η ∈ Ω'.chain b) := hblk.of_imp hHsub
  rcases EnvWrite.read_cases hw hr₁ with ⟨-, hr⟩ | ⟨S, hS, hRS⟩ | ⟨S, -, hne, old', hold', hW⟩
  · rw [EnvRead.det hr hu₀] at hu''
    exact hal' P₁ e P₂ u hP hu'' hblk'
  · cases S with
    | nil =>
        have hu0 : u = old := by
          have hS' : (⟨k, P₁⟩ : Path) = ⟨a, Q⟩ := by
            obtain ⟨h1, h2⟩ := Path.mk_eq_append.mp hS
            simp [h1, h2]
          rw [hS'] at hu₀
          exact EnvRead.det hu₀ hrπ
        subst hu0
        obtain ⟨η, hηγ, hη⟩ := hold _ hblk
        rcases hη with rfl | hη
        · exact hγnh _ hηγ hb
        · exact hcase' η hηγ hη
    | cons e' S' =>
        obtain ⟨d, hd, hdS⟩ := Read.cons_iff.mp hRS
        rw [← hc] at hd
        have hsrc' : EnvRead Ω ⟨k, P₁⟩ u'' := by
          rw [hS]
          exact hrπ.append (Read.cons_iff.mpr ⟨d, hd, hdS⟩)
        rw [EnvRead.det hsrc' hu₀] at hu''
        exact hal' P₁ e P₂ u hP hu'' hblk'
  · obtain ⟨e', S'', rfl⟩ := List.exists_cons_of_ne_nil hne
    rw [← EnvRead.det hold' hu₀] at hblk'
    exact hal' P₁ e P₂ u'' hP hu'' ((Write.head_cons hW).1 _ |>.mpr hblk')

end BorrowCheck.LLBCA

end
