module

public import BorrowCheck.PL.Proofs.Simulation.Proofs.StoreRel
public import BorrowCheck.PL.Proofs.Simulation.Proofs.Reorg

@[expose] public section

namespace BorrowCheck.PL.Sim

/-! # Virtual states

While an rvalue (or the operands of a call) is evaluated, PL keeps its state `S`
while LLBC stores the pending results in anonymous bindings. A *virtual state*
names these bindings `tmp` and gives each a fresh PL block: the PL environment is
`Ω_p ++ S.env` where `Ω_p` holds the pending bindings, and the virtual heap `Hv`
extends `S.heap` with the pending blocks. No PL pointer targets a pending block. -/

variable {D : BC.DeclCtx}

theorem fresh_block (s : Finset BlockId) : ∃ φ : BlockId, φ ∉ s := by
  refine ⟨⟨s.sup BlockId.id + 1⟩, fun h => ?_⟩
  have hle := Finset.le_sup (f := BlockId.id) h
  change s.sup BlockId.id + 1 ≤ s.sup BlockId.id at hle
  omega

/-- A virtual state over the actual PL state `S`. -/
structure VInv (D : BC.DeclCtx) (S : State) (tmp : String) (Hv : Heap) (Ω_p : Env)
    (Ω : LLBC.Env) : Prop where
  closed : S.Closed
  ext : HeapExt S.heap Hv
  pend : ∀ x i, EnvElem.binding x i ∈ Ω_p → x = tmp ∧ i ∉ S.heap.dom ∧ i ∈ Hv.dom
  noFrame : EnvElem.frame ∉ Ω_p
  dom : ∀ i, i ∈ Hv.dom → i ∈ S.heap.dom ∨ ∃ x, EnvElem.binding x i ∈ Ω_p
  vals : ∀ i w, Hv.lookup i = some (.value w) → w.ids ⊆ S.heap.dom
  env : EnvInv D Ω
  rel : ∃ σ, Separated (Ω_p ++ S.env) Ω σ ∧ ∀ n, EnvRel D Hv Ω σ n (Ω_p ++ S.env) Ω

theorem Aligned.matched_of_mem {Ω_l : Env} {es : List LLBC.EnvElem} (h : Aligned Ω_l es)
    {x : String} {i : BlockId} (hm : EnvElem.binding x i ∈ Ω_l) :
    ∃ j, MatchedBinder x i Ω_l es j := by
  induction h with
  | nil hl _ =>
      subst hl
      cases hm
  | frame _ hl he ih =>
      subst hl he
      rcases List.mem_cons.mp hm with hm | hm
      · cases hm
      · obtain ⟨j, hj⟩ := ih hm
        exact ⟨j + 1, .frame rfl rfl hj rfl⟩
  | @binder _ _ _ _ y k v _ hl he ih =>
      subst hl he
      by_cases hxy : x = y ∧ i = k
      · obtain ⟨rfl, rfl⟩ := hxy
        exact ⟨0, .here rfl rfl rfl⟩
      · rcases List.mem_cons.mp hm with hm | hm
        · cases hm
          exact absurd ⟨rfl, rfl⟩ hxy
        · obtain ⟨j, hj⟩ := ih hm
          exact ⟨j + 1, .binder rfl rfl hj rfl⟩
  | anon _ he ih =>
      subst he
      obtain ⟨j, hj⟩ := ih hm
      exact ⟨j + 1, .anon rfl hj rfl⟩

namespace VInv

variable {S : State} {tmp : String} {Hv : Heap} {Ω_p : Env} {Ω : LLBC.Env}

theorem init (hinv : EnvInv D Ω ∧ S.Closed ∧ ∃ σ : IdSubst, Separated S.env Ω σ ∧
    ∀ n, EnvRel D S.heap Ω σ n S.env Ω) : VInv D S tmp S.heap [] Ω where
  closed := hinv.2.1
  ext _ _ := rfl
  pend _ _ h := by cases h
  noFrame h := by cases h
  dom _ h := .inl h
  vals := hinv.2.1.2
  env := hinv.1
  rel := hinv.2.2

theorem mem_dom (h : VInv D S tmp Hv Ω_p Ω) {i : BlockId} (hi : i ∈ S.heap.dom) : i ∈ Hv.dom := by
  have := h.ext i hi
  obtain ⟨blk, hb⟩ := Heap.mem_dom_iff_lookup.mp hi
  exact Heap.mem_dom_of_lookup (this.trans hb)

theorem bind (h : VInv D S tmp Hv Ω_p Ω) : ∀ x i, EnvElem.binding x i ∈ Ω_p ++ S.env → i ∈ Hv.dom := by
  intro x i hm
  rcases List.mem_append.mp hm with hm | hm
  · exact (h.pend x i hm).2.2
  · exact h.mem_dom (h.closed.1 x i hm)

theorem nInv (h : VInv D S tmp Hv Ω_p Ω) : ∃ σ, NInv D Hv (Ω_p ++ S.env) Ω σ := by
  obtain ⟨σ₀, hsep, hrel⟩ := h.rel
  exact ⟨_, NInv.of h.env hsep hrel h.bind⟩

theorem lookup_ne (h : VInv D S tmp Hv Ω_p Ω) {y : String} (hy : y ≠ tmp) :
    (Ω_p ++ S.env).lookup y = S.env.lookup y := by
  have hpend := h.pend
  have hnf := h.noFrame
  clear h
  induction Ω_p with
  | nil => rfl
  | cons e Ω_p ih =>
      cases e with
      | frame => exact absurd (List.mem_cons_self ..) hnf
      | binding x i =>
          have hx := (hpend x i (List.mem_cons_self ..)).1
          subst hx
          rw [List.cons_append, Env.lookup_cons_ne hy]
          exact ih (fun x' i' hm => hpend x' i' (List.mem_cons_of_mem _ hm))
            (fun hm => hnf (List.mem_cons_of_mem _ hm))

/-- No PL value of the virtual heap points to a pending block. -/
theorem ptr_dom (h : VInv D S tmp Hv Ω_p Ω) {q π' : Path} {τ : BC.Value}
    (hr : HeapRead Hv q (.ptr π' τ)) : π'.id_block ∈ S.heap.dom := by
  cases hr with
  | base hq hl hr' =>
      have hsub := Read.ids_subset hr'
      have hm : π'.id_block ∈ (Value.ptr π' τ).ids := by simp
      exact h.vals _ _ hl (hsub hm)

/-- A place of the virtual state whose variable is not `tmp` is evaluated by PL
    in the actual state, at the storage location of the LLBC place. -/
theorem place (h : VInv D S tmp Hv Ω_p Ω) {σ : IdSubst} (hn : NInv D Hv (Ω_p ++ S.env) Ω σ)
    {p : BC.Place} {k : LLBC.Capa} {w : LLBC.Value} {ρ : LLBC.Path} (hx : p.var ≠ tmp)
    (hp : LLBC.Place Ω p k w ρ) :
    ∃ w_l π, PL.Place D S p w_l π ∧ (∀ n, Rel D Hv Ω σ n π w_l w) ∧
      Loc (Ω_p ++ S.env) Ω σ ρ π := by
  obtain ⟨w_l, π, hpl, hw, hloc⟩ := Place.simLoc (S := ⟨Hv, Ω_p ++ S.env⟩) hn.env hn.rel hp
  exact ⟨w_l, π, Place.unvirt (S := S) (S' := ⟨Hv, Ω_p ++ S.env⟩) h.closed h.ext
    (h.lookup_ne hx) hpl, hw, hloc⟩

/-- With a single pending binding, the virtual heap is the actual heap extended by
    the pending block. -/
theorem single {φ : BlockId} (h : VInv D S tmp Hv [.binding tmp φ] Ω) :
    ∃ v_l, Hv = S.heap.update φ (.value v_l) := by
  obtain ⟨σ, _, hrel⟩ := h.rel
  obtain ⟨j, hm⟩ := ((hrel 1).aligned).matched_of_mem (x := tmp) (i := φ) (List.mem_cons_self ..)
  obtain ⟨_, _, _, hread, _⟩ := (hrel 1).matched_rel (n := 0) hm
  obtain ⟨v_l, hlk⟩ : ∃ v_l, Hv.lookup φ = some (.value v_l) := by
    cases hread with
    | base hq hlk _ =>
        cases hq
        exact ⟨_, hlk⟩
  refine ⟨v_l, Finmap.ext_lookup fun j => ?_⟩
  change Hv.lookup j = (S.heap.update φ (.value v_l)).lookup j
  by_cases hj : j = φ
  · subst hj
    rw [hlk, Heap.lookup_update_self]
  · rw [Heap.lookup_update_ne _ _ hj]
    by_cases hjs : j ∈ S.heap.dom
    · exact h.ext j hjs
    · have hnv : j ∉ Hv.dom := fun hjv => by
        rcases h.dom j hjv with hs | ⟨x, hx⟩
        · exact hjs hs
        · simp only [List.mem_cons, EnvElem.binding.injEq, List.not_mem_nil, or_false] at hx
          exact hj hx.2
      rw [Heap.lookup_eq_none_of_notMem_dom hnv, Heap.lookup_eq_none_of_notMem_dom hjs]

/-- Pushing a root holding a plain value, with a fresh pending block. -/
theorem push (h : VInv D S tmp Hv Ω_p Ω) {σ : IdSubst} (hn : NInv D Hv (Ω_p ++ S.env) Ω σ)
    {w : LLBC.Value} {v_l : Value} (hpl : Plain w) (hwf : LayoutWf D w)
    (hw : ∀ φ, Rel D Hv Ω σ 1 ⟨φ, []⟩ v_l w)
    (hsbc : ∀ X ℓ τ, LLBC.Read w X (.shrBorrow ℓ τ) → ∀ ρ_l v, LLBC.EnvRead Ω ρ_l v →
      loan v = some ℓ → ∃ u, v = .shrLoan ℓ u ∧ u.Compatible D τ)
    (hreach : ∀ X ℓ τ, LLBC.Read w X (.shrBorrow ℓ τ) → ∀ ρ_l u,
      LLBC.EnvRead Ω ρ_l (.shrLoan ℓ u) → Reach Ω (ρ_l ++ [LLBC.PathElem.loan]))
    (hids : v_l.ids ⊆ S.heap.dom) :
    ∃ φ, φ ∉ Hv.dom ∧
      VInv D S tmp (Hv.update φ (.value v_l)) (.binding tmp φ :: Ω_p) (Ω.cons (.named tmp) w) := by
  obtain ⟨φ, hφ⟩ := fresh_block Hv.dom
  obtain ⟨henv, hsep, hrel⟩ := NInv.push (tmp := tmp) hn hφ hpl hwf (hw φ) hsbc hreach
  have hφS : φ ∉ S.heap.dom := fun hm => hφ (h.mem_dom hm)
  refine ⟨φ, hφ, ⟨h.closed, fun i hi => ?_, fun x i hm => ?_, fun hm => ?_, fun i hi => ?_,
    fun i w' hw' => ?_, henv, σ, hsep, hrel⟩⟩
  · rw [Heap.lookup_update_ne _ _ (fun he : i = φ => hφS (he ▸ hi))]
    exact h.ext i hi
  · rcases List.mem_cons.mp hm with he | hm
    · cases he
      exact ⟨rfl, hφS, Heap.mem_dom_update.mpr (.inl rfl)⟩
    · obtain ⟨hx, hi, hd⟩ := h.pend x i hm
      exact ⟨hx, hi, Heap.mem_dom_update.mpr (.inr hd)⟩
  · rcases List.mem_cons.mp hm with he | hm
    · cases he
    · exact h.noFrame hm
  · rcases Heap.mem_dom_update.mp hi with rfl | hi
    · exact .inr ⟨tmp, List.mem_cons_self ..⟩
    · rcases h.dom i hi with hs | ⟨x, hx⟩
      · exact .inl hs
      · exact .inr ⟨x, List.mem_cons_of_mem _ hx⟩
  · by_cases hi : i = φ
    · subst hi
      rw [Heap.lookup_update_self] at hw'
      cases hw'
      exact hids
    · rw [Heap.lookup_update_ne _ _ hi] at hw'
      exact h.vals i w' hw'

/-- A reorganization of the virtual LLBC environment keeps the virtual state. -/
theorem reorg (h : VInv D S tmp Hv Ω_p Ω) {Ω' : LLBC.Env} (hr : LLBC.Reorg D Ω Ω') :
    VInv D S tmp Hv Ω_p Ω' := by
  obtain ⟨henv', _, hrel'⟩ := Reorg.sim (S := ⟨Hv, Ω_p ++ S.env⟩) hr
    ⟨h.env, ⟨fun x i hm => h.bind x i hm, fun i w hw => (h.vals i w hw).trans
      (fun j hj => h.mem_dom hj)⟩, h.rel⟩
  exact ⟨h.closed, h.ext, h.pend, h.noFrame, h.dom, h.vals, henv', hrel'⟩

end VInv

/-! ## Place evaluations: reads and reachability -/

theorem _root_.BorrowCheck.PL.PlaceEval.read {S : State} {π π' : Path} {v w : Value}
    {P : BC.Projs} (h : PL.PlaceEval D S π v P w π') (hv : StateRead S π v) :
    StateRead S π' w := by
  induction h with
  | base _ hw hπ =>
      subst hw hπ
      exact hv
  | deref _ _ hread _ _ _ ih => exact ih hread
  | fieldTuple hv' hi _ _ ih =>
      subst hv'
      exact ih (HeapRead.append hv (.fieldTuple rfl hi rfl (.empty rfl rfl)))
  | fieldAdt hv' hi _ _ ih =>
      subst hv'
      exact ih (HeapRead.append hv (.fieldAdt rfl hi rfl (.empty rfl rfl)))

theorem _root_.BorrowCheck.PL.Place.read {S : State} {p : BC.Place} {w : Value} {π : Path}
    (h : PL.Place D S p w π) : StateRead S π w := by
  cases h with
  | base _ hread heval => exact heval.read hread

theorem PlaceEval.reach {Ω : LLBC.Env} {ρ ρ' : LLBC.Path} {v w : LLBC.Value} {P : BC.Projs}
    {k : LLBC.Capa} (h : LLBC.PlaceEval Ω ρ v P k w ρ') (hr : Reach Ω ρ)
    (hv : LLBC.EnvRead Ω ρ v) : Reach Ω ρ' := by
  induction h with
  | base _ _ hπ =>
      subst hπ
      exact hr
  | derefBox hv' _ _ ih =>
      subst hv'
      obtain ⟨hv₁, hr₁⟩ := Reach.step hr hv (.derefBox rfl rfl (.base rfl rfl)) (by simp)
      exact ih hr₁ hv₁
  | derefMutBorrow hv' _ _ ih =>
      subst hv'
      obtain ⟨hv₁, hr₁⟩ := Reach.step hr hv (.mutBorrow rfl rfl (.base rfl rfl)) (by simp)
      exact ih hr₁ hv₁
  | derefShrBorrow hv' _ _ hl _ ih =>
      subst hv'
      exact ih (.shrBorrow hr hv hl rfl) (hl.append (.shrLoan rfl rfl (.base rfl rfl)))
  | enterSharedLoan hv' _ _ ih =>
      subst hv'
      obtain ⟨hv₁, hr₁⟩ := Reach.step hr hv (.shrLoan rfl rfl (.base rfl rfl)) (by simp)
      exact ih hr₁ hv₁
  | cyclicMutLoan hv' hb _ ih =>
      subst hv'
      exact ih (.cyclicMutLoan hr hv hb rfl) (hb.append (.cyclicMutBorrow rfl rfl (.base rfl rfl)))
  | cyclicResBorrow hv' _ hl _ ih =>
      subst hv'
      exact ih (.cyclicResBorrow hr hv hl rfl)
        (hl.append (.cyclicResLoan rfl rfl (.base rfl rfl)))
  | enterReservedLoan hv' _ ih =>
      subst hv'
      obtain ⟨hv₁, hr₁⟩ := Reach.step hr hv (.resLoan rfl rfl (.base rfl rfl)) (by simp)
      exact ih hr₁ hv₁
  | fieldTuple hv' hf _ _ ih =>
      subst hv'
      obtain ⟨hv₁, hr₁⟩ := Reach.step hr hv (.fieldTuple rfl hf rfl (.base rfl rfl)) (by simp)
      exact ih hr₁ hv₁
  | fieldAdt hv' hf _ _ ih =>
      subst hv'
      obtain ⟨hv₁, hr₁⟩ := Reach.step hr hv (.fieldAdt rfl hf rfl (.base rfl rfl)) (by simp)
      exact ih hr₁ hv₁

theorem Place.reach {H : Heap} {Ω : LLBC.Env} {σ : IdSubst} {n : Nat} {Ω_l : Env}
    (hrel : EnvRel D H Ω σ (n + 1) Ω_l Ω) {p : BC.Place} {k : LLBC.Capa} {w : LLBC.Value}
    {ρ : LLBC.Path} (h : LLBC.Place Ω p k w ρ) : Reach Ω ρ := by
  cases h with
  | base hpos hl heval =>
      obtain ⟨_, _, hm⟩ := hrel.lookupVar_matched (Nat.succ_pos n) hpos
      obtain ⟨v_r, _, hget, _, _⟩ := hrel.matched_rel hm
      exact PlaceEval.reach heval (.root hget rfl) (.base hl (.base rfl rfl))

/-! ## Renaming pending bindings -/

section Ren

variable {tmp : String}

/-- Elementwise form of `Env.update`. -/
def setv (v : LLBC.Value) : LLBC.EnvElem → LLBC.EnvElem
  | .binding b _ => .binding b v
  | .frame => .frame

theorem update_elems (Ω : LLBC.Env) (i : Nat) (v : LLBC.Value) :
    (Ω.update i v).elems = Ω.elems.modify i (setv v) := by
  obtain ⟨es⟩ := Ω
  unfold LLBC.Env.update
  cases he : es[i]? with
  | none =>
      simp only
      exact (List.modify_eq_self (by simpa using he)).symm
  | some e =>
      have hi : i < es.length := (List.getElem?_eq_some_iff.mp he).1
      have hget : es[i] = e := (List.getElem?_eq_some_iff.mp he).2
      cases e with
      | frame =>
          simp only
          apply List.ext_getElem (by simp)
          intro j hj hj'
          rw [List.getElem_modify]
          by_cases hij : i = j
          · subst hij
            rw [if_pos rfl, hget]
            rfl
          · rw [if_neg hij]
      | binding b u =>
          simp only
          apply List.ext_getElem (by simp)
          intro j hj hj'
          rw [List.getElem_modify, List.getElem_set]
          by_cases hij : i = j
          · subst hij
            rw [if_pos rfl, if_pos rfl, hget]
            rfl
          · rw [if_neg hij, if_neg hij]

theorem Ren.update {Ω Ω' : LLBC.Env} (h : Ren tmp Ω Ω') (i : Nat) (v : LLBC.Value) :
    Ren tmp (Ω.update i v) (Ω'.update i v) := by
  unfold Ren
  rw [update_elems, update_elems]
  unfold Ren at h
  generalize Ω.elems = es at h
  generalize Ω'.elems = es' at h
  induction h generalizing i with
  | nil =>
      simp only [List.modify_nil]
      exact .nil
  | @cons e e' es es' hxy hrest ih =>
      cases i with
      | zero =>
          simp only [List.modify_zero_cons]
          refine .cons ?_ hrest
          rcases hxy with rfl | ⟨u, rfl, rfl⟩
          · exact .inl rfl
          · exact .inr ⟨v, rfl, rfl⟩
      | succ i =>
          simp only [List.modify_succ_cons]
          exact .cons hxy (ih i)

theorem Ren.envWrite {Ω Ω' Ω₁ : LLBC.Env} (h : Ren tmp Ω Ω') {π : LLBC.Path} {w : LLBC.Value}
    (hw : LLBC.EnvWrite Ω π w Ω₁) : ∃ Ω₁', LLBC.EnvWrite Ω' π w Ω₁' ∧ Ren tmp Ω₁ Ω₁' := by
  cases hw with
  | base hl hwr he =>
      subst he
      exact ⟨_, .base (by rw [h.lookup]; exact hl) hwr rfl, h.update _ _⟩

theorem Ren.noShrBorrow {Ω Ω' : LLBC.Env} (h : Ren tmp Ω Ω') {ℓ : LLBC.LoanId}
    (hno : Ω.NoSharedBorrowFor ℓ) : Ω'.NoSharedBorrowFor ℓ :=
  fun π τ hr => hno π τ (h.envRead.mp hr)

theorem Ren.moveable {Ω : LLBC.Env} {v : LLBC.Value} (hm : LLBC.Moveable Ω v) :
    ∀ {Ω'}, Ren tmp Ω Ω' → LLBC.Moveable Ω' v := by
  induction hm with
  | lit hv => exact fun _ => .lit hv
  | fnPtr hv => exact fun _ => .fnPtr hv
  | tuple hv _ ih => exact fun h => .tuple hv fun w hw => ih w hw h
  | adt hv _ ih => exact fun h => .adt hv fun w hw => ih w hw h
  | mutBorrow hv => exact fun _ => .mutBorrow hv
  | cyclicMutBorrow hv => exact fun _ => .cyclicMutBorrow hv
  | resBorrow hv => exact fun _ => .resBorrow hv
  | cyclicResBorrow hv => exact fun _ => .cyclicResBorrow hv
  | shrBorrow hv => exact fun _ => .shrBorrow hv
  | box hv => exact fun _ => .box hv
  | bot hv => exact fun _ => .bot hv
  | shrLoan hv hno _ ih => exact fun h => .shrLoan hv (h.noShrBorrow hno) (ih h)
  | cyclicMutLoan hv hl hw hb _ ih =>
      intro Ω' h
      obtain ⟨Ω₁', hw', h₁⟩ := h.envWrite hw
      exact .cyclicMutLoan hv (h.envRead.mpr hl) hw' (h₁.envRead.mpr hb) (ih h₁)

theorem Ren.overwritable {Ω : LLBC.Env} {v : LLBC.Value} (hm : LLBC.Overwritable Ω v) :
    ∀ {Ω'}, Ren tmp Ω Ω' → LLBC.Overwritable Ω' v := by
  induction hm with
  | lit hv => exact fun _ => .lit hv
  | fnPtr hv => exact fun _ => .fnPtr hv
  | bot hv => exact fun _ => .bot hv
  | tuple hv _ ih => exact fun h => .tuple hv fun w hw => ih w hw h
  | adt hv _ ih => exact fun h => .adt hv fun w hw => ih w hw h
  | box hv => exact fun _ => .box hv
  | mutBorrow hv => exact fun _ => .mutBorrow hv
  | shrBorrow hv => exact fun _ => .shrBorrow hv
  | cyclicMutBorrow hv => exact fun _ => .cyclicMutBorrow hv
  | resBorrow hv => exact fun _ => .resBorrow hv
  | cyclicResBorrow hv => exact fun _ => .cyclicResBorrow hv
  | shrLoan hv hno _ ih => exact fun h => .shrLoan hv (h.noShrBorrow hno) (ih h)

/-- Pending values pushed as named `tmp` bindings (the virtual counterpart of
    `Env.consAnonList`). -/
def consNamedList (tmp : String) : List LLBC.Value → LLBC.Env → LLBC.Env
  | [], Ω => Ω
  | v :: vs, Ω => (consNamedList tmp vs Ω).cons (.named tmp) v

theorem Ren.consAnonList {Ω Ω' : LLBC.Env} (h : Ren tmp Ω Ω') (vs : List LLBC.Value) :
    Ren tmp (LLBC.Env.consAnonList vs Ω) (consNamedList tmp vs Ω') := by
  induction vs with
  | nil => exact h
  | cons v vs ih => exact ih.consAnon v

/-- The top `m` bindings renamed: anonymous ones become `named tmp`. -/
def renTop (tmp : String) : Nat → List LLBC.EnvElem → List LLBC.EnvElem
  | 0, es => es
  | _ + 1, [] => []
  | m + 1, .binding .anon v :: es => .binding (.named tmp) v :: renTop tmp m es
  | m + 1, e :: es => e :: renTop tmp m es

/-- The virtual LLBC environment: the top `m` anonymous bindings named `tmp`. -/
def vEnv (tmp : String) (m : Nat) (Ω : LLBC.Env) : LLBC.Env := ⟨renTop tmp m Ω.elems⟩

theorem vEnv_zero (Ω : LLBC.Env) : vEnv tmp 0 Ω = Ω := rfl

theorem vEnv_consAnon (m : Nat) (v : LLBC.Value) (Ω : LLBC.Env) :
    vEnv tmp (m + 1) (LLBC.Env.consAnon v Ω) = (vEnv tmp m Ω).cons (.named tmp) v := rfl

theorem vEnv_consAnonList (m : Nat) (L : List LLBC.Value) (Ω : LLBC.Env) :
    vEnv tmp (m + L.length) (LLBC.Env.consAnonList L Ω) = consNamedList tmp L (vEnv tmp m Ω) := by
  induction L with
  | nil => rfl
  | cons v L ih =>
      rw [List.length_cons, ← Nat.add_assoc]
      change vEnv tmp (m + L.length + 1) (LLBC.Env.consAnon v (LLBC.Env.consAnonList L Ω)) = _
      rw [vEnv_consAnon, ih]
      rfl

theorem ren_vEnv (m : Nat) (Ω : LLBC.Env) : Ren tmp Ω (vEnv tmp m Ω) := by
  unfold Ren vEnv
  simp only
  generalize Ω.elems = es
  induction m generalizing es with
  | zero => exact List.forall₂_same.mpr fun _ _ => .inl rfl
  | succ m ih =>
      cases es with
      | nil => exact .nil
      | cons e es =>
          cases e with
          | frame => exact .cons (.inl rfl) (ih es)
          | binding b v =>
              cases b with
              | anon => exact .cons (.inr ⟨v, rfl, rfl⟩) (ih es)
              | named x => exact .cons (.inl rfl) (ih es)

theorem renTop_modify (m : Nat) (es : List LLBC.EnvElem) (i : Nat) (v : LLBC.Value) :
    renTop tmp m (es.modify i (setv v)) = (renTop tmp m es).modify i (setv v) := by
  induction m generalizing es i with
  | zero => rfl
  | succ m ih =>
      cases es with
      | nil => simp [renTop]
      | cons e es =>
          cases i with
          | zero =>
              cases e with
              | frame => simp [renTop, setv]
              | binding b u =>
                  cases b with
                  | anon => simp [renTop, setv]
                  | named x => simp [renTop, setv]
          | succ i =>
              cases e with
              | frame => simp [renTop, ih]
              | binding b u =>
                  cases b with
                  | anon => simp [renTop, ih]
                  | named x => simp [renTop, ih]

theorem vEnv_update (m : Nat) (Ω : LLBC.Env) (i : Nat) (v : LLBC.Value) :
    vEnv tmp m (Ω.update i v) = (vEnv tmp m Ω).update i v := by
  have h1 : (vEnv tmp m (Ω.update i v)).elems = ((vEnv tmp m Ω).update i v).elems := by
    rw [update_elems]
    unfold vEnv
    simp only
    rw [update_elems, renTop_modify]
  cases h₁ : vEnv tmp m (Ω.update i v)
  cases h₂ : (vEnv tmp m Ω).update i v
  rw [h₁, h₂] at h1
  cases h1
  rfl

theorem vEnv_envWrite (m : Nat) {Ω Ω₁ : LLBC.Env} {π : LLBC.Path} {w : LLBC.Value}
    (hw : LLBC.EnvWrite Ω π w Ω₁) : LLBC.EnvWrite (vEnv tmp m Ω) π w (vEnv tmp m Ω₁) := by
  cases hw with
  | base hl hwr he =>
      subst he
      rw [vEnv_update]
      exact .base (by rw [(ren_vEnv m Ω).lookup]; exact hl) hwr rfl

end Ren

end BorrowCheck.PL.Sim

end
