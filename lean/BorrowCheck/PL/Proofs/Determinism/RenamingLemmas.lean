module

public import BorrowCheck.PL.Proofs.Renaming

@[expose] public section

namespace BorrowCheck.PL

open BorrowCheck

/-! # Algebra of block renamings

Basic laws for `Path.rename`, `Value.rename`, `Block.rename`, `Heap.rename`,
`Env.rename`, `State.rename` and `Outcome.rename`: identity, composition,
dependence only on the identifiers actually occurring in a value, and the
interaction with heap lookup, update and domain. -/

/-- Strong induction principle for `Value`, exposing the nested list. -/
@[elab_as_elim]
theorem Value.ind {motive : Value → Prop}
    (lit : ∀ lv, motive (.lit lv))
    (tuple : ∀ vs : List Value, (∀ v ∈ vs, motive v) → motive (.tuple vs))
    (adt : ∀ (T : String) (n : Nat) (τs : List BC.Value) (vs : List Value),
      (∀ v ∈ vs, motive v) → motive (.adt T n τs vs))
    (bot : ∀ τ, motive (.bot τ))
    (ptr : ∀ π τ, motive (.ptr π τ))
    (fnPtr : ∀ f τs, motive (.fnPtr f τs))
    (v : Value) : motive v := by
  induction v using Value.rec (motive_2 := fun vs => ∀ v ∈ vs, motive v) with
  | lit lv => exact lit lv
  | tuple vs ih => exact tuple vs ih
  | adt T n τs vs ih => exact adt T n τs vs ih
  | bot τ => exact bot τ
  | ptr π τ => exact ptr π τ
  | fnPtr f τs => exact fnPtr f τs
  | nil =>
      rename_i w hw
      simp at hw
  | cons hd tl ih iht =>
      rename_i w hw
      rcases List.mem_cons.mp hw with h | h
      · exact h ▸ ih
      · exact iht w h

/-! ## Identifiers occurring in a value -/

@[simp] theorem Value.ids_lit (lv : Literal) : (Value.lit lv).ids = ∅ := rfl

@[simp] theorem Value.ids_bot (τ : BC.Value) : (Value.bot τ).ids = ∅ := rfl

@[simp] theorem Value.ids_ptr (π : Path) (τ : BC.Value) :
    (Value.ptr π τ).ids = {π.id_block} := rfl

@[simp] theorem Value.ids_fnPtr (f : String) (τs : List BC.Value) :
    (Value.fnPtr f τs).ids = ∅ := rfl

@[simp] theorem Value.ids_tuple (vs : List Value) :
    (Value.tuple vs).ids = Values.ids vs := rfl

@[simp] theorem Value.ids_adt (T : String) (n : Nat) (τs : List BC.Value)
    (vs : List Value) : (Value.adt T n τs vs).ids = Values.ids vs := rfl

@[simp] theorem Values.ids_nil : Values.ids [] = ∅ := rfl

@[simp] theorem Values.ids_cons (v : Value) (vs : List Value) :
    Values.ids (v :: vs) = v.ids ∪ Values.ids vs := rfl

theorem Values.mem_ids_iff {vs : List Value} {id_block : BlockId} :
    id_block ∈ Values.ids vs ↔ ∃ v ∈ vs, id_block ∈ v.ids := by
  induction vs with
  | nil => simp
  | cons v vs ih => simp [ih]

theorem Values.ids_subset_of_mem {vs : List Value} {v : Value} (h : v ∈ vs) :
    v.ids ⊆ Values.ids vs := by
  intro id_block hid
  exact Values.mem_ids_iff.mpr ⟨v, h, hid⟩

/-! ## Paths -/

@[simp] theorem Path.rename_id_block (σ : BlockRenaming) (π : Path) :
    (π.rename σ).id_block = σ π.id_block := rfl

@[simp] theorem Path.rename_projs (σ : BlockRenaming) (π : Path) :
    (π.rename σ).projs = π.projs := rfl

@[simp] theorem Path.rename_one (π : Path) :
    π.rename (1 : BlockRenaming) = π := rfl

theorem Path.rename_rename (σ τ : BlockRenaming) (π : Path) :
    (π.rename τ).rename σ = π.rename (σ * τ) := rfl

theorem Path.rename_append (σ : BlockRenaming) (π : Path) (Pi : PathElems) :
    (π ++ Pi).rename σ = (π.rename σ) ++ Pi := rfl

theorem Path.rename_mk (σ : BlockRenaming) (id_block : BlockId)
    (Pi : PathElems) :
    (Path.mk id_block Pi).rename σ = Path.mk (σ id_block) Pi := rfl

/-! ## Values -/

@[simp] theorem Value.rename_lit (σ : BlockRenaming) (lv : Literal) :
    (Value.lit lv).rename σ = .lit lv := by
  simp only [Value.rename]

@[simp] theorem Value.rename_bot (σ : BlockRenaming) (τ : BC.Value) :
    (Value.bot τ).rename σ = .bot τ := by
  simp only [Value.rename]

@[simp] theorem Value.rename_ptr (σ : BlockRenaming) (π : Path) (τ : BC.Value) :
    (Value.ptr π τ).rename σ = .ptr (π.rename σ) τ := by
  simp only [Value.rename]

@[simp] theorem Value.rename_fnPtr (σ : BlockRenaming) (f : String) (τs : List BC.Value) :
    (Value.fnPtr f τs).rename σ = .fnPtr f τs := by
  simp only [Value.rename]

@[simp] theorem Value.rename_tuple (σ : BlockRenaming) (vs : List Value) :
    (Value.tuple vs).rename σ = .tuple (vs.map (Value.rename σ)) := by
  simp only [Value.rename]

@[simp] theorem Value.rename_adt (σ : BlockRenaming) (T : String) (n : Nat)
    (τs : List BC.Value) (vs : List Value) :
    (Value.adt T n τs vs).rename σ = .adt T n τs (vs.map (Value.rename σ)) := by
  simp only [Value.rename]

theorem Value.rename_congr {σ τ : BlockRenaming} (v : Value)
    (h : ∀ id_block ∈ v.ids, σ id_block = τ id_block) :
    v.rename σ = v.rename τ := by
  induction v using Value.ind with
  | lit lv => simp
  | bot t => simp
  | fnPtr f τs => simp
  | ptr π t =>
      simp only [Value.rename_ptr, Path.rename, Value.ids_ptr] at *
      change Value.ptr ⟨σ π.id_block, π.projs⟩ t =
        Value.ptr ⟨τ π.id_block, π.projs⟩ t
      rw [h π.id_block (Finset.mem_singleton_self _)]
  | tuple vs ih =>
      simp only [Value.rename_tuple, Value.ids_tuple] at *
      refine congrArg _ (List.map_congr_left ?_)
      intro w hw
      exact ih w hw (fun id_block hid => h id_block (Values.ids_subset_of_mem hw hid))
  | adt T n τs vs ih =>
      simp only [Value.rename_adt, Value.ids_adt] at *
      refine congrArg _ (List.map_congr_left ?_)
      intro w hw
      exact ih w hw (fun id_block hid => h id_block (Values.ids_subset_of_mem hw hid))

@[simp] theorem Value.rename_one (v : Value) :
    v.rename (1 : BlockRenaming) = v := by
  induction v using Value.ind with
  | lit lv => simp
  | bot t => simp
  | fnPtr f τs => simp
  | ptr π t => simp
  | tuple vs ih =>
      have h : ∀ w ∈ vs, Value.rename (1 : BlockRenaming) w = id w := ih
      simp only [Value.rename_tuple]
      rw [List.map_congr_left h, List.map_id]
  | adt T n τs vs ih =>
      have h : ∀ w ∈ vs, Value.rename (1 : BlockRenaming) w = id w := ih
      simp only [Value.rename_adt]
      rw [List.map_congr_left h, List.map_id]

theorem Value.rename_eq_self {σ : BlockRenaming} (v : Value)
    (h : ∀ id_block ∈ v.ids, σ id_block = id_block) : v.rename σ = v := by
  rw [Value.rename_congr (τ := 1) v (by simpa using h), Value.rename_one]

theorem Value.rename_rename (σ τ : BlockRenaming) (v : Value) :
    (v.rename τ).rename σ = v.rename (σ * τ) := by
  induction v using Value.ind with
  | lit lv => simp
  | bot t => simp
  | fnPtr f τs => simp
  | ptr π t => simp [Path.rename_rename]
  | tuple vs ih =>
      simp only [Value.rename_tuple, List.map_map]
      exact congrArg _ (List.map_congr_left ih)
  | adt T n τs vs ih =>
      simp only [Value.rename_adt, List.map_map]
      exact congrArg _ (List.map_congr_left ih)

theorem Value.ids_rename (σ : BlockRenaming) (v : Value) :
    (v.rename σ).ids = v.ids.image σ := by
  induction v using Value.ind with
  | lit lv => simp
  | bot t => simp
  | fnPtr f τs => simp
  | ptr π t => simp
  | tuple vs ih =>
      simp only [Value.rename_tuple, Value.ids_tuple]
      induction vs with
      | nil => simp
      | cons w ws iht =>
          simp only [List.map_cons, Values.ids_cons, Finset.image_union]
          rw [ih w (by simp), iht (fun x hx => ih x (by simp [hx]))]
  | adt T n τs vs ih =>
      simp only [Value.rename_adt, Value.ids_adt]
      induction vs with
      | nil => simp
      | cons w ws iht =>
          simp only [List.map_cons, Values.ids_cons, Finset.image_union]
          rw [ih w (by simp), iht (fun x hx => ih x (by simp [hx]))]

/-! ## Layout is renaming-invariant -/

theorem Values.layout_rename_mapM (D : BC.DeclCtx) (σ : BlockRenaming) :
    ∀ vs : List Value, (∀ v ∈ vs, (v.rename σ).layout D = v.layout D) →
      (vs.map (Value.rename σ)).mapM (Value.layout D)
        = vs.mapM (Value.layout D) := by
  intro vs
  induction vs with
  | nil => intro _; rfl
  | cons w ws iht =>
      intro hws
      simp only [List.map_cons, List.mapM_cons, hws w (by simp),
        iht (fun x hx => hws x (by simp [hx]))]

theorem Value.layout_rename (D : BC.DeclCtx) (σ : BlockRenaming) (v : Value) :
    (v.rename σ).layout D = v.layout D := by
  induction v using Value.ind with
  | lit lv => simp [Value.layout]
  | bot t => simp [Value.layout]
  | fnPtr f τs => simp
  | ptr π t => simp [Value.layout]
  | tuple vs ih =>
      simp only [Value.rename_tuple, Value.layout]
      rw [Values.layout_rename_mapM D σ vs ih]
  | adt T n τs vs _ => simp [Value.layout]

theorem Value.hasLayout_rename {D : BC.DeclCtx} {σ : BlockRenaming} {v : Value}
    {τ : BC.Value} (h : v.HasLayout D τ) : (v.rename σ).HasLayout D τ := by
  unfold Value.HasLayout at *
  rw [Value.layout_rename]
  exact h

theorem Value.compatible_rename {D : BC.DeclCtx} {σ : BlockRenaming} {v : Value}
    {τ : BC.Value} (h : v.Compatible D τ) : (v.rename σ).Compatible D τ := by
  obtain ⟨τ', hl, hc⟩ := h
  exact ⟨τ', Value.hasLayout_rename hl, hc⟩

theorem ValuesCompatible.rename {D : BC.DeclCtx} {σ : BlockRenaming}
    {v w : Value} (h : ValuesCompatible D v w) :
    ValuesCompatible D (v.rename σ) (w.rename σ) := by
  obtain ⟨τ_v, τ_w, hv, hw, hc⟩ := h
  exact ⟨τ_v, τ_w, Value.hasLayout_rename hv, Value.hasLayout_rename hw, hc⟩

/-! ## Blocks -/

@[simp] theorem Block.rename_value (σ : BlockRenaming) (v : Value) :
    (Block.value v).rename σ = .value (v.rename σ) := rfl

@[simp] theorem Block.rename_freed (σ : BlockRenaming) :
    Block.freed.rename σ = .freed := rfl

@[simp] theorem Block.rename_one (blk : Block) :
    blk.rename (1 : BlockRenaming) = blk := by
  cases blk with
  | value v => simp
  | freed => simp

theorem Block.rename_rename (σ τ : BlockRenaming) (blk : Block) :
    (blk.rename τ).rename σ = blk.rename (σ * τ) := by
  cases blk with
  | value v => simp [Value.rename_rename]
  | freed => simp

/-! ## Heaps -/

theorem Heap.ext_lookup {H H' : Heap}
    (h : ∀ id_block, H.lookup id_block = H'.lookup id_block) : H = H' :=
  Finmap.ext_lookup (fun x => h x)

@[simp] theorem Heap.entries_rename (σ : BlockRenaming) (H : Heap) :
    (H.rename σ).entries =
      H.entries.map (fun e => ⟨σ e.1, e.2.rename σ⟩) := rfl

theorem Heap.keys_entries_rename (σ : BlockRenaming) (H : Heap) :
    (H.rename σ).entries.keys = H.entries.keys.map σ := by
  simp only [Heap.entries_rename, Multiset.keys, Multiset.map_map,
    Function.comp_def]

theorem Heap.mem_rename_iff (σ : BlockRenaming) (H : Heap)
    (id_block : BlockId) : σ id_block ∈ H.rename σ ↔ id_block ∈ H := by
  simp only [Finmap.mem_def, Heap.keys_entries_rename, Multiset.mem_map]
  constructor
  · rintro ⟨a, ha, hEq⟩
    exact σ.injective hEq ▸ ha
  · intro h
    exact ⟨id_block, h, rfl⟩

theorem Heap.lookup_rename (σ : BlockRenaming) (H : Heap) (id_block : BlockId) :
    (H.rename σ).lookup (σ id_block)
      = (H.lookup id_block).map (Block.rename σ) := by
  unfold Heap.lookup
  cases hl : Finmap.lookup id_block H with
  | none =>
      simp only [Option.map_none]
      rw [Finmap.lookup_eq_none]
      rw [Heap.mem_rename_iff]
      exact Finmap.lookup_eq_none.mp hl
  | some blk =>
      simp only [Option.map_some]
      rw [Finmap.lookup_eq_some_iff] at hl ⊢
      have := Multiset.mem_map_of_mem
        (fun e : Sigma (fun _ : BlockId => Block) => (⟨σ e.1, e.2.rename σ⟩ :
          Sigma (fun _ : BlockId => Block))) hl
      simpa only [Heap.entries_rename] using this

theorem Heap.lookup_rename' (σ : BlockRenaming) (H : Heap)
    (id_block : BlockId) :
    (H.rename σ).lookup id_block
      = (H.lookup (σ.symm id_block)).map (Block.rename σ) := by
  have := Heap.lookup_rename σ H (σ.symm id_block)
  rwa [Equiv.apply_symm_apply] at this

theorem Heap.mem_dom_rename (σ : BlockRenaming) (H : Heap)
    (id_block : BlockId) :
    σ id_block ∈ (H.rename σ).dom ↔ id_block ∈ H.dom := by
  simp only [Heap.dom, Finmap.mem_keys]
  exact Heap.mem_rename_iff σ H id_block

theorem Heap.mem_dom_rename' (σ : BlockRenaming) (H : Heap)
    (id_block : BlockId) :
    id_block ∈ (H.rename σ).dom ↔ σ.symm id_block ∈ H.dom := by
  have := Heap.mem_dom_rename σ H (σ.symm id_block)
  rwa [Equiv.apply_symm_apply] at this

theorem Heap.dom_rename (σ : BlockRenaming) (H : Heap) :
    (H.rename σ).dom = H.dom.image σ := by
  ext k
  rw [Heap.mem_dom_rename' σ H k, Finset.mem_image]
  constructor
  · intro h
    exact ⟨σ.symm k, h, by simp⟩
  · rintro ⟨a, ha, rfl⟩
    simpa using ha

@[simp] theorem Heap.rename_one (H : Heap) :
    H.rename (1 : BlockRenaming) = H := by
  apply Heap.ext_lookup
  intro id_block
  have h := Heap.lookup_rename 1 H id_block
  simp only [Equiv.Perm.coe_one, id_eq] at h
  rw [h]
  cases H.lookup id_block with
  | none => rfl
  | some blk => simp

theorem Heap.rename_rename (σ τ : BlockRenaming) (H : Heap) :
    (H.rename τ).rename σ = H.rename (σ * τ) := by
  apply Heap.ext_lookup
  intro k
  obtain ⟨j, rfl⟩ : ∃ j, k = (σ * τ) j := ⟨(σ * τ).symm k, by simp⟩
  rw [Heap.lookup_rename, Equiv.Perm.mul_apply, Heap.lookup_rename,
    Heap.lookup_rename, Option.map_map]
  cases H.lookup j with
  | none => rfl
  | some blk => simp [Block.rename_rename]

theorem Heap.rename_update (σ : BlockRenaming) (H : Heap)
    (id_block : BlockId) (blk : Block) :
    (H.update id_block blk).rename σ
      = (H.rename σ).update (σ id_block) (blk.rename σ) := by
  apply Heap.ext_lookup
  intro k
  obtain ⟨j, rfl⟩ : ∃ j, k = σ j := ⟨σ.symm k, by simp⟩
  rw [Heap.lookup_rename]
  by_cases hj : j = id_block
  · subst hj
    show Option.map (Block.rename σ) (Finmap.lookup j (Finmap.insert j blk H))
      = Finmap.lookup (σ j) (Finmap.insert (σ j) (blk.rename σ) (H.rename σ))
    rw [Finmap.lookup_insert, Finmap.lookup_insert, Option.map_some]
  · have hne : σ j ≠ σ id_block := fun hEq => hj (σ.injective hEq)
    show Option.map (Block.rename σ)
        (Finmap.lookup j (Finmap.insert id_block blk H))
      = Finmap.lookup (σ j)
        (Finmap.insert (σ id_block) (blk.rename σ) (H.rename σ))
    rw [Finmap.lookup_insert_of_ne _ hj, Finmap.lookup_insert_of_ne _ hne]
    exact (Heap.lookup_rename σ H j).symm

/-! ## Environments -/

@[simp] theorem EnvElem.rename_binding (σ : BlockRenaming) (x : String)
    (id_block : BlockId) :
    (EnvElem.binding x id_block).rename σ = .binding x (σ id_block) := rfl

@[simp] theorem EnvElem.rename_frame (σ : BlockRenaming) :
    EnvElem.frame.rename σ = .frame := rfl

@[simp] theorem Env.rename_nil (σ : BlockRenaming) :
    Env.rename σ [] = [] := rfl

@[simp] theorem Env.rename_cons (σ : BlockRenaming) (e : EnvElem) (Ω : Env) :
    Env.rename σ (e :: Ω) = e.rename σ :: Env.rename σ Ω := rfl

theorem Env.lookup_rename (σ : BlockRenaming) (Ω : Env) (x : String) :
    (Ω.rename σ).lookup x = (Ω.lookup x).map σ := by
  induction Ω with
  | nil => rfl
  | cons e Ω ih =>
      cases e with
      | frame => rfl
      | binding y id_block =>
          simp only [Env.rename_cons, EnvElem.rename_binding, Env.lookup]
          by_cases hx : x = y
          · simp [hx]
          · simp [hx, ih]

theorem Env.mem_rename_iff (σ : BlockRenaming) (Ω : Env) (x : String)
    (id_block : BlockId) :
    EnvElem.binding x (σ id_block) ∈ Ω.rename σ
      ↔ EnvElem.binding x id_block ∈ Ω := by
  induction Ω with
  | nil => simp
  | cons e Ω ih =>
      cases e with
      | frame => simp [ih]
      | binding y j =>
          simp only [Env.rename_cons, EnvElem.rename_binding, List.mem_cons,
            EnvElem.binding.injEq, ih]
          constructor
          · rintro (⟨rfl, hEq⟩ | h)
            · exact Or.inl ⟨rfl, (σ.injective hEq)⟩
            · exact Or.inr h
          · rintro (⟨rfl, rfl⟩ | h)
            · exact Or.inl ⟨rfl, rfl⟩
            · exact Or.inr h

@[simp] theorem Env.rename_one (Ω : Env) :
    Ω.rename (1 : BlockRenaming) = Ω := by
  induction Ω with
  | nil => rfl
  | cons e Ω ih =>
      cases e with
      | frame => simp [ih]
      | binding y j => simp [ih]

theorem Env.rename_rename (σ τ : BlockRenaming) (Ω : Env) :
    (Ω.rename τ).rename σ = Ω.rename (σ * τ) := by
  induction Ω with
  | nil => rfl
  | cons e Ω ih =>
      cases e with
      | frame => simp [ih]
      | binding y j => simp [ih]

/-! ## States -/

@[simp] theorem State.rename_heap (σ : BlockRenaming) (S : State) :
    (S.rename σ).heap = S.heap.rename σ := rfl

@[simp] theorem State.rename_env (σ : BlockRenaming) (S : State) :
    (S.rename σ).env = S.env.rename σ := rfl

@[simp] theorem State.rename_mk (σ : BlockRenaming) (H : Heap) (Ω : Env) :
    (State.mk H Ω).rename σ = ⟨H.rename σ, Ω.rename σ⟩ := rfl

@[simp] theorem State.rename_one (S : State) :
    S.rename (1 : BlockRenaming) = S := by
  cases S with
  | mk H Ω => simp

theorem State.rename_rename (σ τ : BlockRenaming) (S : State) :
    (S.rename τ).rename σ = S.rename (σ * τ) := by
  cases S with
  | mk H Ω => simp [State.rename, Heap.rename_rename, Env.rename_rename]

/-! ## Outcomes -/

@[simp] theorem Outcome.rename_abort (σ : BlockRenaming) :
    Outcome.abort.rename σ = .abort := rfl

@[simp] theorem Outcome.rename_outOfFuel (σ : BlockRenaming) :
    Outcome.outOfFuel.rename σ = .outOfFuel := rfl

@[simp] theorem Outcome.rename_state (σ : BlockRenaming) (r : BC.Result)
    (S : State) : (Outcome.state r S).rename σ = .state r (S.rename σ) := rfl

@[simp] theorem Outcome.rename_one (o : Outcome) :
    o.rename (1 : BlockRenaming) = o := by
  cases o with
  | abort => rfl
  | outOfFuel => rfl
  | state r S => simp

theorem Outcome.rename_rename (σ τ : BlockRenaming) (o : Outcome) :
    (o.rename τ).rename σ = o.rename (σ * τ) := by
  cases o with
  | abort => rfl
  | outOfFuel => rfl
  | state r S => simp [State.rename_rename]

theorem Outcome.isUnit_rename (σ : BlockRenaming) (o : Outcome) :
    (o.rename σ).isUnit ↔ o.isUnit := by
  cases o with
  | abort => simp [Outcome.isUnit]
  | outOfFuel => simp [Outcome.isUnit]
  | state r S =>
      cases r with
      | unit => exact ⟨fun _ => ⟨S, rfl⟩, fun _ => ⟨S.rename σ, rfl⟩⟩
      | «return» => simp [Outcome.isUnit]
      | «break» m => simp [Outcome.isUnit]
      | «continue» m => simp [Outcome.isUnit]

theorem Outcome.lift_rename (σ : BlockRenaming) (o : Outcome) :
    (o.rename σ).lift = o.lift.map (Outcome.rename σ) := by
  cases o with
  | abort => rfl
  | outOfFuel => rfl
  | state r S =>
      cases r with
      | unit => rfl
      | «return» => rfl
      | «break» m => cases m with
        | zero => rfl
        | succ m => rfl
      | «continue» m => cases m with
        | zero => rfl
        | succ m => rfl

end BorrowCheck.PL

end
