module

public import BorrowCheck.BC.EvalStatement

@[expose] public section

/-!
# Helper lemmas for the borrow-checking tactics

Splitting lemmas for the quantifiers over concrete lists that appear in the
premises of the BC rules, and a sufficient condition for the *absence* of a
lifetime ordering (used to compute `kill(Γ, Α)` on concrete contexts).
-/

namespace BorrowCheck.BC.Tactics

open BorrowCheck.BC

/-! ### Quantifiers over concrete lists -/

theorem forall_mem_nil_intro {α : Type} {P : α → Prop} : ∀ x ∈ ([] : List α), P x := by
  intro x hx
  exact absurd hx List.not_mem_nil

theorem forall_mem_cons_intro {α : Type} {P : α → Prop} {a : α} {l : List α}
    (ha : P a) (hl : ∀ x ∈ l, P x) : ∀ x ∈ a :: l, P x := by
  intro x hx
  rcases List.mem_cons.mp hx with h | h
  · exact h ▸ ha
  · exact hl x h

theorem forall_lt_zero_intro {P : (i : Nat) → i < 0 → Prop} : ∀ i (h : i < 0), P i h := by
  intro i h
  exact absurd h (Nat.not_lt_zero i)

theorem forall_lt_succ_intro {n : Nat} {P : (i : Nat) → i < n + 1 → Prop}
    (h0 : P 0 (Nat.succ_pos n))
    (hs : ∀ i (h : i < n), P (i + 1) (Nat.succ_lt_succ h)) :
    ∀ i (h : i < n + 1), P i h := by
  intro i h
  cases i with
  | zero => exact h0
  | succ i => exact hs i (Nat.lt_of_succ_lt_succ h)

/-- `∀ i < n, P i` for a non-dependent bound (`∀ k < m, …` premises). -/
theorem forall_lt_succ_intro' {n : Nat} {P : Nat → Prop}
    (h0 : P 0) (hs : ∀ i < n, P (i + 1)) : ∀ i < n + 1, P i := by
  intro i h
  cases i with
  | zero => exact h0
  | succ i => exact hs i (Nat.lt_of_succ_lt_succ h)

theorem forall_lt_zero_intro' {P : Nat → Prop} : ∀ i < 0, P i := by
  intro i h
  exact absurd h (Nat.not_lt_zero i)

/-- `∀ j x, l[j]? = some x → P j x` over a concrete list. -/
theorem forall_getElem?_nil_intro {α : Type} {P : Nat → α → Prop} :
    ∀ j x, ([] : List α)[j]? = some x → P j x := by
  intro j x h
  simp at h

theorem forall_getElem?_cons_intro {α : Type} {P : Nat → α → Prop} {a : α} {l : List α}
    (h0 : P 0 a) (hs : ∀ j x, l[j]? = some x → P (j + 1) x) :
    ∀ j x, (a :: l)[j]? = some x → P j x := by
  intro j x h
  cases j with
  | zero =>
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    exact h ▸ h0
  | succ j =>
    simp only [List.getElem?_cons_succ] at h
    exact hs j x h

theorem forall_pair_mem_nil_intro {α β : Type} {P : α → β → Prop} :
    ∀ x y, (x, y) ∈ ([] : List (α × β)) → P x y := by
  intro x y h
  exact absurd h List.not_mem_nil

theorem forall_pair_mem_cons_intro {α β : Type} {P : α → β → Prop} {a : α} {b : β}
    {l : List (α × β)} (h0 : P a b) (hl : ∀ x y, (x, y) ∈ l → P x y) :
    ∀ x y, (x, y) ∈ (a, b) :: l → P x y := by
  intro x y h
  rcases List.mem_cons.mp h with h | h
  · cases h
    exact h0
  · exact hl x y h

/-! ### Inclusion of lifetime contexts -/

theorem lftCtx_le_refl (Γ : LftCtx) : Γ.Le Γ :=
  ⟨fun _ h => h, fun _ h => h, fun _ _ h => h⟩

/-- `Γ ≤ Γ'` when they have the same live lifetimes and `Γ'` has more frozen
    lifetimes and more constraints. -/
theorem lftCtx_le_of_subsets {Γ Γ' : LftCtx} (hlive : Γ.live = Γ'.live)
    (hfrozen : Γ.frozen ⊆ Γ'.frozen) (hcs : Γ.constraints ⊆ Γ'.constraints) :
    Γ.Le Γ' := by
  refine ⟨fun α h => ?_, fun α h => hfrozen h, fun α β h => ?_⟩
  · simp only [LftLive] at h ⊢
    exact hlive ▸ h
  · induction h with
    | refl heq => exact LftLe.refl heq
    | assum hc => exact LftLe.assum (hcs hc)
    | trans _ _ ih₁ ih₂ => exact LftLe.trans ih₁ ih₂
    | deadLe hd =>
      apply LftLe.deadLe
      cases hd with
      | mem hn => exact LftDead.mem (hlive ▸ hn)
      | empty => exact LftDead.empty

/-- `Γ ≤ Γ'` when they have the same live lifetimes, `Γ'` has more frozen
    lifetimes, and every constraint of `Γ` is derivable in `Γ'`. -/
theorem lftCtx_le_of_implied {Γ Γ' : LftCtx} (hlive : Γ.live = Γ'.live)
    (hfrozen : Γ.frozen ⊆ Γ'.frozen)
    (hcs : ∀ c ∈ Γ.constraints, LftLe Γ' (some c.shorter) (some c.longer)) :
    Γ.Le Γ' := by
  refine ⟨fun α h => ?_, fun α h => hfrozen h, fun α β h => ?_⟩
  · simp only [LftLive] at h ⊢
    exact hlive ▸ h
  · induction h with
    | refl heq => exact LftLe.refl heq
    | assum hc => exact hcs _ hc
    | trans _ _ ih₁ ih₂ => exact LftLe.trans ih₁ ih₂
    | deadLe hd =>
      apply LftLe.deadLe
      cases hd with
      | mem hn => exact LftDead.mem (hlive ▸ hn)
      | empty => exact LftDead.empty

/-! ### Compatibility with the wrapper on the right -/

theorem compat_bot_right {D : DeclCtx} {τ τ' v : Value} (hv : v = .bot τ')
    (h : Compat D τ τ') : Compat D τ v :=
  Compat.symm (Compat.bot hv (Compat.symm h))

theorem compat_mutLoan_right {D : DeclCtx} {τ τ' v : Value} {α : Option Lifetime}
    (hv : v = .mutLoan α τ') (h : Compat D τ τ') : Compat D τ v :=
  Compat.symm (Compat.mutLoan hv (Compat.symm h))

theorem compat_shrLoan_right {D : DeclCtx} {τ τ' v : Value} {α : Option Lifetime}
    (hv : v = .shrLoan α τ') (h : Compat D τ τ') : Compat D τ v :=
  Compat.symm (Compat.shrLoan hv (Compat.symm h))

theorem compat_symbolic_right {D : DeclCtx} {τ v : Value} {s : SymbolId}
    {τ_lit : Literal.Ty} (hv : v = .symbolic s τ_lit) (h : Compat D τ (.lit τ_lit)) :
    Compat D τ v :=
  Compat.symm (Compat.symbolic hv (Compat.symm h))

theorem compat_literalValue_right {D : DeclCtx} {v₀ v₁ : Value} {lit : Literal.Val}
    (h₀ : v₀ = lit.toType) (h₁ : v₁ = .lit (.val lit)) : Compat D v₀ v₁ :=
  Compat.symm (Compat.literalValue h₁ h₀)

theorem compat_consAdt_right {D : DeclCtx} {v₀ v₁ : Value} (h : Compat D v₁ v₀) :
    Compat D v₀ v₁ :=
  Compat.symm h

/-- `Compat-Cons-Adt` with the instantiated field types written out. -/
theorem compat_consAdt' {D : DeclCtx} {v₀ v₁ : Value} {T : String} {T_d : TypeDecl} {n : Nat}
    {αs' : List (Option Lifetime)} {τs τs' υs : List Value}
    (h₀ : v₀ = .cons T n τs υs)
    (h₁ : v₁ = .adt T (αs'.map LftVar.ofOpt) τs')
    (hdecl : D.HasTypeDecl T T_d)
    (hαs : αs'.length = T_d.lifetimes.length)
    (hlenτ : τs.length = τs'.length)
    (hτs : ∀ j (hj : j < τs.length), Compat D τs[j] τs'[j])
    (hn : n < T_d.constructors.length)
    (hlenυ : υs.length = (T_d.fieldTypes n αs' τs').length)
    (hυs : ∀ k (hk : k < υs.length), Compat D υs[k] (T_d.fieldTypes n αs' τs')[k]) :
    Compat D v₀ v₁ :=
  Compat.consAdt h₀ h₁ hdecl hαs hlenτ hτs hn rfl hlenυ hυs

/-- `Compat-Cons-Adt` with the constructor on the right. -/
theorem compat_consAdt_right' {D : DeclCtx} {v₀ v₁ : Value} {T : String} {T_d : TypeDecl}
    {n : Nat} {αs' : List (Option Lifetime)} {τs τs' υs : List Value}
    (h₀ : v₀ = .adt T (αs'.map LftVar.ofOpt) τs')
    (h₁ : v₁ = .cons T n τs υs)
    (hdecl : D.HasTypeDecl T T_d)
    (hαs : αs'.length = T_d.lifetimes.length)
    (hlenτ : τs.length = τs'.length)
    (hτs : ∀ j (hj : j < τs.length), Compat D τs[j] τs'[j])
    (hn : n < T_d.constructors.length)
    (hlenυ : υs.length = (T_d.fieldTypes n αs' τs').length)
    (hυs : ∀ k (hk : k < υs.length), Compat D υs[k] (T_d.fieldTypes n αs' τs')[k]) :
    Compat D v₀ v₁ :=
  Compat.symm (compat_consAdt' h₁ h₀ hdecl hαs hlenτ hτs hn hlenυ hυs)

/-! ### Implications with a false hypothesis -/

theorem imp_of_not {P Q : Prop} (h : ¬ P) : P → Q :=
  fun hp => absurd hp h

/-! ### Pending lifetimes of an ADT -/

theorem not_adtLftPending_of {Γ : LftCtx} {αs : List (Option Lifetime)}
    (h : ∀ α ∈ αs, ¬ LftDead Γ α) : ¬ AdtLftPending Γ αs := by
  rintro ⟨i, hi, hd⟩
  exact h _ (List.getElem_mem hi) hd

/-! ### Tuples and constructors of operands, element by element -/

theorem evalOp_tuple_inv {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω Ω' : Env}
    {ops : List Operand} {τs : List Value}
    (h : EvalOp D Δ Γ Ω (.tuple ops) (.tuple τs) Ω') :
    ∃ (Ωs : List Env) (henvs : Ωs.length = ops.length + 1), Ωs[0] = Ω ∧
      Ωs[ops.length] = Ω' ∧ ∃ (htypes : τs.length = ops.length),
        ∀ i (hi : i < ops.length), EvalOp D Δ Γ Ωs[i] ops[i] τs[i] Ωs[i + 1] := by
  cases h with
  | move hop => cases hop
  | copy hop => cases hop
  | lit hop => cases hop
  | literalValue hop => cases hop
  | cons hop => cases hop
  | tuple hop hτ henvs h0 hlast htypes hall =>
    cases hop
    cases hτ
    exact ⟨_, henvs, h0, hlast, htypes, hall⟩

/-- `Op-Tuple` for the empty tuple. -/
theorem evalOp_tuple_nil {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω Ω' : Env}
    {op : Operand} {τ : Value} (hop : op = .tuple []) (hτ : τ = .tuple []) (hΩ : Ω' = Ω) :
    EvalOp D Δ Γ Ω op τ Ω' :=
  EvalOp.tuple (Ωs := [Ω]) hop hτ rfl rfl hΩ.symm rfl (fun _ hi => absurd hi (Nat.not_lt_zero _))

/-- `Op-Tuple`, evaluating the first operand and then the rest of the tuple. -/
theorem evalOp_tuple_cons {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω Ω₁ Ω' : Env}
    {op op₀ : Operand} {ops : List Operand} {τ τ₀ : Value} {τs : List Value}
    (hop : op = .tuple (op₀ :: ops)) (hτ : τ = .tuple (τ₀ :: τs))
    (h₀ : EvalOp D Δ Γ Ω op₀ τ₀ Ω₁) (h₁ : EvalOp D Δ Γ Ω₁ (.tuple ops) (.tuple τs) Ω') :
    EvalOp D Δ Γ Ω op τ Ω' := by
  obtain ⟨Ωs, henvs, h0, hlast, htypes, hall⟩ := evalOp_tuple_inv h₁
  subst hop hτ
  refine EvalOp.tuple (Ωs := Ω :: Ωs) rfl rfl (by simp [henvs]) rfl ?_
    (by simp [htypes]) ?_
  · simpa using hlast
  · intro i hi
    cases i with
    | zero =>
      simp only [List.getElem_cons_zero, List.getElem_cons_succ]
      rw [h0]
      exact h₀
    | succ i =>
      simp only [List.getElem_cons_succ]
      exact hall i (by simpa using hi)

/-- `Op-Cons`, with the operands evaluated as a tuple. -/
theorem evalOp_cons' {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω Ω' : Env}
    {op : Operand} {τ : Value} {T : String} {n : Nat} {αs : List Lifetime}
    {τargs : List Value} {ops : List Operand} {υs : List Value} {T_d : TypeDecl}
    (hop : op = .cons T n αs τargs ops)
    (hτ : τ = .cons T n τargs υs)
    (hdecl : D.HasTypeDecl T T_d)
    (hn : n < T_d.constructors.length)
    (hlfts : T_d.lifetimes.length = αs.length)
    (htys : T_d.typeVars.length = τargs.length)
    (hlive : ∀ α ∈ αs, LftLive Γ α)
    (hwf : ∀ τ ∈ τargs, Value.WellFormed D Δ τ)
    (hops : EvalOp D Δ Γ Ω (.tuple ops) (.tuple υs) Ω')
    (hlenf : υs.length = (T_d.fieldTypes n (αs.map Option.some) τargs).length)
    (hcompat : ∀ k (hk : k < υs.length),
      Compat D (T_d.fieldTypes n (αs.map Option.some) τargs)[k] υs[k]) :
    EvalOp D Δ Γ Ω op τ Ω' := by
  obtain ⟨Ωs, henvs, h0, hlast, htypes, hall⟩ := evalOp_tuple_inv hops
  exact EvalOp.cons hop hτ hdecl hn hlfts htys hlive hwf henvs h0 hlast htypes hall rfl hlenf
    hcompat

/-! ### Lifetime ordering -/

/-- A set of live lifetimes closed under the constraints of `Γ` contains every
    lifetime that one of its elements is shorter than. -/
theorem lftLe_closed {Γ : LftCtx} {S : Finset Lifetime}
    (hclosed : ∀ c ∈ Γ.constraints, c.shorter ∈ S → c.longer ∈ S) :
    ∀ {x y : Option Lifetime}, LftLe Γ x y →
      ∀ b, x = some b → b ∈ S → b ∈ Γ.live → ∃ c, y = some c ∧ c ∈ S ∧ c ∈ Γ.live := by
  intro x y h
  induction h with
  | refl heq =>
    intro b hx hb hlive
    exact ⟨b, heq ▸ hx, hb, hlive⟩
  | @assum α β hc =>
    intro b hx hb _
    have hαb : α = b := Option.some.inj hx
    subst hαb
    exact ⟨β, rfl, hclosed _ hc hb, (Γ.liveValid _ hc).2⟩
  | trans _ _ ih₁ ih₂ =>
    intro b hx hb hlive
    obtain ⟨c, hc, hcS, hclive⟩ := ih₁ b hx hb hlive
    exact ih₂ c hc hcS hclive
  | deadLe hdead =>
    intro b hx _ hlive
    subst hx
    cases hdead with
    | mem hn => exact absurd hlive hn

/-- `Γ ⊬ β ≤ α` when `β` is live and some set containing `β` but not `α` is
    closed under the constraints of `Γ`. -/
theorem not_lftLe_of_closed {Γ : LftCtx} {α β : Lifetime} (S : Finset Lifetime)
    (hβ : β ∈ S) (hα : α ∉ S) (hlive : β ∈ Γ.live)
    (hclosed : ∀ c ∈ Γ.constraints, c.shorter ∈ S → c.longer ∈ S) :
    ¬ LftLe Γ (some β) (some α) := by
  intro h
  obtain ⟨c, hc, hcS, _⟩ := lftLe_closed hclosed h β rfl hβ hlive
  have : c = α := (Option.some.inj hc).symm
  exact hα (this ▸ hcS)

/-- `Γ ⊬ β ≤ ∅` when `β` is live. -/
theorem not_lftLe_none {Γ : LftCtx} {β : Lifetime} (hlive : β ∈ Γ.live) :
    ¬ LftLe Γ (some β) none := by
  intro h
  obtain ⟨c, hc, _, _⟩ := lftLe_closed (S := Γ.live) (Γ := Γ)
    (fun c hc _ => (Γ.liveValid c hc).2) h β rfl hlive hlive
  exact absurd hc (by simp)

/-! ### Branches of a `switch` or a `match` -/

theorem mem_of_lookup_eq_some' {K V : Type} [DecidableEq K] {k : K} {v : V} :
    ∀ {l : List (K × V)}, l.lookup k = some v → (k, v) ∈ l
  | [], h => by simp at h
  | (k', v') :: l, h => by
    by_cases hk : k = k'
    · subst hk
      simp only [List.lookup, beq_self_eq_true, Option.some.injEq] at h
      subst h
      exact List.mem_cons_self
    · have hk' : (k == k') = false := by simpa using hk
      simp only [List.lookup, hk'] at h
      exact List.mem_cons_of_mem _ (mem_of_lookup_eq_some' h)

theorem lookup_eq_some_of_mem {K V : Type} [DecidableEq K] :
    ∀ {l : List (K × V)} {k : K} {v : V}, (l.map Prod.fst).Nodup → (k, v) ∈ l →
      l.lookup k = some v
  | [], _, _, _, h => absurd h List.not_mem_nil
  | (k', v') :: l, k, v, hnd, h => by
    rw [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp h with hh | hh
    · cases hh
      simp [List.lookup]
    · have hk : k ≠ k' := by
        intro heq
        rw [heq] at hh
        exact hnd.1 (List.mem_map.mpr ⟨(k', v), hh, rfl⟩)
      have hk' : (k == k') = false := by simpa using hk
      simp only [List.lookup, hk']
      exact lookup_eq_some_of_mem hnd.2 hh

theorem mem_foldr_union {α β : Type} [DecidableEq β] (f : α → Finset β) (b : β) :
    ∀ l : List α, b ∈ (l.map f).foldr (· ∪ ·) ∅ ↔ ∃ x ∈ l, b ∈ f x := by
  intro l
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.map_cons, List.foldr_cons, Finset.mem_union, ih, List.mem_cons,
      exists_eq_or_imp]

/-- The union over the branches of a partial map built from a list without
    duplicate keys is the union over the list. -/
theorem attach_sup_ofList {K V β : Type} [DecidableEq K] [DecidableEq β]
    (F : V → Finset β) (l : List (K × V)) (hl : (l.map Prod.fst).Nodup) :
    (PartialMap.ofList l).dom.attach.sup
        (fun k => F ((PartialMap.ofList l).get k.1 k.2)) =
      (l.map (fun kv => F kv.2)).foldr (· ∪ ·) ∅ := by
  ext b
  rw [mem_foldr_union (fun kv => F kv.2) b l, Finset.mem_sup]
  constructor
  · rintro ⟨⟨k, hk⟩, _, hb⟩
    have hsome : l.lookup k = some ((PartialMap.ofList l).get k hk) := by
      simp [PartialMap.ofList]
    exact ⟨(k, _), mem_of_lookup_eq_some' hsome, hb⟩
  · rintro ⟨⟨k, v⟩, hkv, hb⟩
    have hk : k ∈ (PartialMap.ofList l).dom := by
      simp only [PartialMap.ofList, List.mem_toFinset, List.mem_map]
      exact ⟨(k, v), hkv, rfl⟩
    refine ⟨⟨k, hk⟩, Finset.mem_attach _ _, ?_⟩
    have hget : (PartialMap.ofList l).get k hk = v := by
      have h1 : l.lookup k = some ((PartialMap.ofList l).get k hk) := by
        simp [PartialMap.ofList]
      rw [lookup_eq_some_of_mem hl hkv] at h1
      exact (Option.some.inj h1).symm
    simpa [hget] using hb

theorem typeVarsLitBranches_ofList (l : List (Literal.Val × Block))
    (hl : (l.map Prod.fst).Nodup) :
    Statement.typeVarsLitBranches (PartialMap.ofList l) =
      (l.map (fun kv => Block.typeVars kv.2)).foldr (· ∪ ·) ∅ :=
  attach_sup_ofList _ l hl

theorem typeVarsCtorBranches_ofList (l : List (Nat × Block))
    (hl : (l.map Prod.fst).Nodup) :
    Statement.typeVarsCtorBranches (PartialMap.ofList l) =
      (l.map (fun kv => Block.typeVars kv.2)).foldr (· ∪ ·) ∅ :=
  attach_sup_ofList _ l hl

theorem symbolsLitBranches_ofList (l : List (Literal.Val × Block))
    (hl : (l.map Prod.fst).Nodup) :
    Statement.symbolsLitBranches (PartialMap.ofList l) =
      (l.map (fun kv => Block.symbols kv.2)).foldr (· ∪ ·) ∅ :=
  attach_sup_ofList _ l hl

theorem symbolsCtorBranches_ofList (l : List (Nat × Block))
    (hl : (l.map Prod.fst).Nodup) :
    Statement.symbolsCtorBranches (PartialMap.ofList l) =
      (l.map (fun kv => Block.symbols kv.2)).foldr (· ∪ ·) ∅ :=
  attach_sup_ofList _ l hl

/-! ### Variances -/

theorem variance_le_iff (v v' : Variance) : v ≤ v' ↔ v' = .invariant ∨ v = v' := by
  show Variance.Le v v' ↔ _
  cases v' with
  | invariant => simp [Variance.Le]
  | covariant =>
    cases v with
    | invariant => simp [Variance.Le]
    | covariant => simp [Variance.Le]
    | contravariant => simp [Variance.Le]
  | contravariant =>
    cases v with
    | invariant => simp [Variance.Le]
    | covariant => simp [Variance.Le]
    | contravariant => simp [Variance.Le]

/-! ### Callability conditions -/

theorem mem_foldl_union {α β : Type} [DecidableEq β] (f : α → Finset β) (b : β) :
    ∀ (l : List α) (acc : Finset β),
      b ∈ l.foldl (fun acc x => acc ∪ f x) acc ↔ b ∈ acc ∨ ∃ x ∈ l, b ∈ f x := by
  intro l
  induction l with
  | nil => intro acc; simp
  | cons x l ih =>
    intro acc
    rw [List.foldl_cons, ih]
    simp only [Finset.mem_union, List.mem_cons, exists_eq_or_imp]
    tauto

/-- The type variables compared in the `fnptr` mode occur in the type. -/
theorem inFnVars_mem_tyvars {D : DeclCtx} {τ : Value} {a : String}
    (h : Value.InFnVars D τ a) : a ∈ τ.tyvars := by
  induction h with
  | tuple hv hi _ ih =>
    subst hv
    simp only [Value.tyvars]
    exact (mem_foldl_union _ _ _ _).mpr (Or.inr ⟨_, List.getElem_mem hi, ih⟩)
  | box hv _ ih => subst hv; simpa [Value.tyvars] using ih
  | shrBorrow hv _ ih => subst hv; simpa [Value.tyvars] using ih
  | mutLoan hv _ ih => subst hv; simpa [Value.tyvars] using ih
  | shrLoan hv _ ih => subst hv; simpa [Value.tyvars] using ih
  | mutBorrowPromised hv _ ih => subst hv; simp [Value.tyvars, ih]
  | mutBorrowCurrent hv _ ih => subst hv; simp [Value.tyvars, ih]
  | resBorrowPromised hv _ ih => subst hv; simp [Value.tyvars, ih]
  | resBorrowFuture hv _ ih => subst hv; simp [Value.tyvars, ih]
  | resLoanPromised hv _ ih => subst hv; simp [Value.tyvars, ih]
  | resLoanCurrent hv _ ih => subst hv; simp [Value.tyvars, ih]
  | resLoanFuture hv _ ih => subst hv; simp [Value.tyvars, ih]
  | ifThenElseLeft hv _ ih => subst hv; simp [Value.tyvars, ih]
  | ifThenElseRight hv _ ih => subst hv; simp [Value.tyvars, ih]
  | adtCall hv _ hj _ ha =>
    subst hv
    simp only [Value.tyvars]
    exact (mem_foldl_union _ _ _ _).mpr (Or.inr ⟨_, List.getElem_mem hj, ha⟩)
  | adtNotCall hv _ hj _ _ ih =>
    subst hv
    simp only [Value.tyvars]
    exact (mem_foldl_union _ _ _ _).mpr (Or.inr ⟨_, List.getElem_mem hj, ih⟩)
  | cons hv hk _ ih =>
    subst hv
    simp only [Value.tyvars]
    exact (mem_foldl_union _ _ _ _).mpr (Or.inr ⟨_, List.getElem_mem hk, ih⟩)
  | fnPtr hv ha => subst hv; exact ha

/-- The callability conditions hold when every type variable of every field is
    selected by the call clause. -/
theorem wfCall_of_tyvars {D : DeclCtx} {T_d : TypeDecl}
    (h : ∀ C ∈ T_d.constructors, ∀ τ ∈ C.types, ∀ a ∈ τ.tyvars,
      ∃ j < T_d.typeVars.length,
        (T_d.typeVars[j]?).map TyVarBinder.name = some a ∧ T_d.call[j]? = some true) :
    T_d.WfCall D := by
  intro n hn k hk a ha
  have hC : T_d.constructors[n] ∈ T_d.constructors := List.getElem_mem hn
  have hτ : T_d.constructors[n].fields[k].type ∈ T_d.constructors[n].types := by
    simp only [Constructor.types]
    exact List.mem_map.mpr ⟨_, List.getElem_mem hk, rfl⟩
  obtain ⟨j, hj, hname, hcall⟩ := h _ hC _ hτ a (inFnVars_mem_tyvars ha)
  refine ⟨j, hj, ?_, hcall⟩
  rw [List.getElem?_eq_getElem hj] at hname
  exact Option.some.inj hname

end BorrowCheck.BC.Tactics

end
