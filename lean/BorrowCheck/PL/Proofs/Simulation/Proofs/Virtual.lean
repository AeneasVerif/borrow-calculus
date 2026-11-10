module

public import BorrowCheck.PL.Proofs.Simulation.Proofs.Region
public import BorrowCheck.PL.Proofs.Determinism.Closure

@[expose] public section

namespace BorrowCheck.PL.Sim

/-! # Virtual states

Pending rvalue results are anonymous LLBC bindings. In proofs they are renamed to
a named binder `tmp` that is not a variable of the actual environment, and given
fresh PL blocks. This file transfers place evaluations between the actual and the
virtual states. -/

variable {D : BC.DeclCtx}

/-! ## LLBC: renaming anonymous bindings -/

/-- `Ω'` is `Ω` with some anonymous bindings renamed to `named tmp`. -/
def Ren (tmp : String) (Ω Ω' : LLBC.Env) : Prop :=
  List.Forall₂ (fun e e' => e = e' ∨ ∃ v, e = .binding .anon v ∧ e' = .binding (.named tmp) v)
    Ω.elems Ω'.elems

theorem Ren.refl (tmp : String) (Ω : LLBC.Env) : Ren tmp Ω Ω :=
  List.forall₂_same.mpr fun _ _ => .inl rfl

theorem Ren.cons {tmp : String} {Ω Ω' : LLBC.Env} (h : Ren tmp Ω Ω') (b : LLBC.Binder)
    (v : LLBC.Value) : Ren tmp (Ω.cons b v) (Ω'.cons b v) :=
  List.Forall₂.cons (.inl rfl) h

theorem Ren.consAnon {tmp : String} {Ω Ω' : LLBC.Env} (h : Ren tmp Ω Ω') (v : LLBC.Value) :
    Ren tmp (LLBC.Env.consAnon v Ω) (Ω'.cons (.named tmp) v) :=
  List.Forall₂.cons (.inr ⟨v, rfl, rfl⟩) h

theorem Ren.getElem? {tmp : String} {es es' : List LLBC.EnvElem}
    (h : List.Forall₂ (fun e e' => e = e' ∨
      ∃ v, e = .binding .anon v ∧ e' = .binding (.named tmp) v) es es') (i : Nat) :
    (es[i]? = none ∧ es'[i]? = none) ∨ ∃ e e', es[i]? = some e ∧ es'[i]? = some e' ∧
      (e = e' ∨ ∃ v, e = .binding .anon v ∧ e' = .binding (.named tmp) v) := by
  induction h generalizing i with
  | nil => exact .inl ⟨rfl, rfl⟩
  | cons hxy _ ih =>
      cases i with
      | zero => exact .inr ⟨_, _, rfl, rfl, hxy⟩
      | succ i => exact ih i

theorem Ren.lookup {tmp : String} {Ω Ω' : LLBC.Env} (h : Ren tmp Ω Ω') (i : Nat) :
    Ω'.lookup i = Ω.lookup i := by
  unfold LLBC.Env.lookup
  rcases Ren.getElem? h i with ⟨h1, h2⟩ | ⟨e, e', h1, h2, he⟩
  · rw [h1, h2]
  · rw [h1, h2]
    rcases he with rfl | ⟨v, rfl, rfl⟩
    · rfl
    · rfl

theorem Ren.envRead {tmp : String} {Ω Ω' : LLBC.Env} (h : Ren tmp Ω Ω') {ρ : LLBC.Path}
    {u : LLBC.Value} : LLBC.EnvRead Ω' ρ u ↔ LLBC.EnvRead Ω ρ u := by
  constructor
  · intro hr
    cases hr with
    | base hl hr' => exact .base (by rw [← h.lookup]; exact hl) hr'
  · intro hr
    cases hr with
    | base hl hr' => exact .base (by rw [h.lookup]; exact hl) hr'

theorem Ren.findVarPos {tmp : String} {Ω Ω' : LLBC.Env} (h : Ren tmp Ω Ω') {x : String}
    (hx : x ≠ tmp) : Ω'.findVarPos x = Ω.findVarPos x := by
  unfold Ren at h
  unfold LLBC.Env.findVarPos LLBC.Env.curFrame
  obtain ⟨es⟩ := Ω
  obtain ⟨es'⟩ := Ω'
  simp only at h ⊢
  induction h with
  | nil => rfl
  | @cons e e' es es' hxy _ ih =>
      rcases hxy with rfl | ⟨v, rfl, rfl⟩
      · cases e with
        | frame => simp
        | binding b v =>
            simp [List.findIdx?_cons, ih]
      · have hne : (BC.Binder.named tmp == BC.Binder.named x) = false := by
          simp [Ne.symm hx]
        have hne' : (BC.Binder.anon == BC.Binder.named x) = false := by simp
        simp [List.findIdx?_cons, hne, hne', ih]

theorem PlaceEval.ren {tmp : String} {Ω Ω' : LLBC.Env} (h : Ren tmp Ω Ω') {π π' : LLBC.Path}
    {v w : LLBC.Value} {P : BC.Projs} {k : LLBC.Capa} (hp : LLBC.PlaceEval Ω π v P k w π') :
    LLBC.PlaceEval Ω' π v P k w π' := by
  induction hp with
  | base hP hw hπ => exact .base hP hw hπ
  | derefBox hv hP _ ih => exact .derefBox hv hP ih
  | derefMutBorrow hv hP _ ih => exact .derefMutBorrow hv hP ih
  | derefShrBorrow hv hP hk hl _ ih => exact .derefShrBorrow hv hP hk (h.envRead.mpr hl) ih
  | enterSharedLoan hv hk _ ih => exact .enterSharedLoan hv hk ih
  | cyclicMutLoan hv hb _ ih => exact .cyclicMutLoan hv (h.envRead.mpr hb) ih
  | cyclicResBorrow hv hP hl _ ih => exact .cyclicResBorrow hv hP (h.envRead.mpr hl) ih
  | enterReservedLoan hv _ ih => exact .enterReservedLoan hv ih
  | fieldTuple hv hf hP _ ih => exact .fieldTuple hv hf hP ih
  | fieldAdt hv hf hP _ ih => exact .fieldAdt hv hf hP ih

theorem Place.ren {tmp : String} {Ω Ω' : LLBC.Env} (h : Ren tmp Ω Ω') {p : BC.Place}
    {k : LLBC.Capa} {w : LLBC.Value} {π : LLBC.Path} (hx : p.var ≠ tmp)
    (hp : LLBC.Place Ω p k w π) : LLBC.Place Ω' p k w π := by
  cases hp with
  | base hf hl he =>
      exact .base (by rw [h.findVarPos hx]; exact hf) (by rw [h.lookup]; exact hl)
        (PlaceEval.ren h he)

/-! ## LLBC: a binding pushed in front -/

theorem PlaceEval.shift {b : LLBC.Binder} {u : LLBC.Value} {Ω : LLBC.Env}
    {π π' : LLBC.Path} {v w : LLBC.Value} {P : BC.Projs} {k : LLBC.Capa}
    (hp : LLBC.PlaceEval Ω π v P k w π') :
    LLBC.PlaceEval (Ω.cons b u) (Sim.shift π) v P k w (Sim.shift π') := by
  induction hp with
  | base hP hw hπ =>
      subst hπ
      exact .base hP hw rfl
  | derefBox hv hP _ ih => exact .derefBox hv hP ih
  | derefMutBorrow hv hP _ ih => exact .derefMutBorrow hv hP ih
  | derefShrBorrow hv hP hk hl _ ih => exact .derefShrBorrow hv hP hk hl.shift ih
  | enterSharedLoan hv hk _ ih => exact .enterSharedLoan hv hk ih
  | cyclicMutLoan hv hb _ ih => exact .cyclicMutLoan hv hb.shift ih
  | cyclicResBorrow hv hP hl _ ih => exact .cyclicResBorrow hv hP hl.shift ih
  | enterReservedLoan hv _ ih => exact .enterReservedLoan hv ih
  | fieldTuple hv hf hP _ ih => exact .fieldTuple hv hf hP ih
  | fieldAdt hv hf hP _ ih => exact .fieldAdt hv hf hP ih

theorem Place.shift {b : LLBC.Binder} {u : LLBC.Value} {Ω : LLBC.Env} {p : BC.Place}
    {k : LLBC.Capa} {w : LLBC.Value} {π : LLBC.Path} (hb : b ≠ .named p.var)
    (hp : LLBC.Place Ω p k w π) : LLBC.Place (Ω.cons b u) p k w (Sim.shift π) := by
  cases hp with
  | base hf hl he =>
      refine .base (by rw [findVarPos_cons_of_ne _ _ _ _ hb, hf]; rfl)
        (by rw [lookup_cons_succ]; exact hl) ?_
      exact PlaceEval.shift he

/-! ## PL: extended heaps and environments -/

/-- `H'` agrees with `H` on the blocks of `H`. -/
def HeapExt (H H' : Heap) : Prop := ∀ i, i ∈ H.dom → H'.lookup i = H.lookup i

theorem HeapExt.update {H : Heap} {φ : BlockId} (hφ : φ ∉ H.dom) (blk : Block) :
    HeapExt H (H.update φ blk) :=
  fun _ hi => Heap.lookup_update_ne _ _ (fun he => hφ (he ▸ hi))

theorem HeapRead.ofExt {H H' : Heap} {π : Path} {w : Value} (hext : HeapExt H H')
    (hπ : π.id_block ∈ H.dom) (h : HeapRead H' π w) : HeapRead H π w := by
  cases h with
  | base hπ' hl hr =>
      subst hπ'
      exact .base rfl (by rw [← hext _ hπ]; exact hl) hr

theorem PlaceEval.unvirt {S S' : State} (hS : S.Closed) (hext : HeapExt S.heap S'.heap)
    {π π' : Path} {v w : Value} {P : BC.Projs} (h : PL.PlaceEval D S' π v P w π') :
    v.ids ⊆ S.heap.dom → π.id_block ∈ S.heap.dom → PL.PlaceEval D S π v P w π' := by
  induction h with
  | base hP hw hπ' =>
      intro _ _
      exact .base hP hw hπ'
  | @deref _ π_b _ _ v_b _ _ _ _ _ hv hP hread hptr hcompat _ ih =>
      intro hvids _
      subst hv
      have hb : π_b.id_block ∈ S.heap.dom := by
        apply hvids
        rw [Value.ids_ptr]
        exact Finset.mem_singleton_self _
      have hread' : StateRead S π_b v_b := HeapRead.ofExt hext hb hread
      exact .deref rfl hP hread' hptr hcompat (ih (StateRead.ids_subset hS hread') hb)
  | fieldTuple hv hi hP _ ih =>
      intro hvids hπ
      subst hv
      rw [Value.ids_tuple] at hvids
      exact .fieldTuple rfl hi hP (ih ((Values.ids_subset_of_mem (List.getElem_mem hi)).trans hvids) hπ)
  | fieldAdt hv hi hP _ ih =>
      intro hvids hπ
      subst hv
      rw [Value.ids_adt] at hvids
      exact .fieldAdt rfl hi hP (ih ((Values.ids_subset_of_mem (List.getElem_mem hi)).trans hvids) hπ)

/-- A place evaluated in a virtual state whose extra bindings are not the place's
    variable is evaluated identically in the actual state. -/
theorem Place.unvirt {S S' : State} (hS : S.Closed) (hext : HeapExt S.heap S'.heap)
    {p : BC.Place} {w : Value} {π : Path} (henv : S'.env.lookup p.var = S.env.lookup p.var)
    (h : PL.Place D S' p w π) : PL.Place D S p w π := by
  cases h with
  | base hp hlookup hread heval =>
      rename_i x P id_block v
      subst hp
      rw [show S'.env.lookup x = S.env.lookup x from henv] at hlookup
      have hmem : id_block ∈ S.heap.dom := hS.1 x id_block (Env.mem_of_lookup hlookup)
      have hread' : StateRead S ⟨id_block, []⟩ v := HeapRead.ofExt hext hmem hread
      exact .base rfl hlookup hread'
        (PlaceEval.unvirt hS hext heval (StateRead.ids_subset hS hread') hmem)

theorem Env.lookup_cons_ne {Ω_l : Env} {x y : String} {φ : BlockId} (h : x ≠ y) :
    Env.lookup (.binding y φ :: Ω_l) x = Env.lookup Ω_l x := by
  simp [Env.lookup, h]

end BorrowCheck.PL.Sim

end
