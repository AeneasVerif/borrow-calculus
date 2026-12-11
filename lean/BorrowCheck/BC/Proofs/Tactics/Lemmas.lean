module

public import BorrowCheck.BC.EvalStatement
public import BorrowCheck.BC.Proofs.HR.Ctx
public import BorrowCheck.BC.Proofs.Tactics.LftDecide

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

/-- A statement about the content of a present option. -/
theorem forall_some_eq_intro {α : Type} {P : α → Prop} {c : α} (h : P c) :
    ∀ C, some c = some C → P C := by
  intro C hC
  cases hC
  exact h

/-- A statement about the content of an absent option. -/
theorem forall_none_eq_intro {α : Type} {P : α → Prop} : ∀ C, (none : Option α) = some C → P C := by
  intro C hC
  cases hC

/-- The variance of a lifetime binder of known name (`LftVariance`), in the
    decidable form of its fields. -/
theorem exists_lftBinder_eq_iff {b : LftBinder} {a : Lifetime} {P : Variance → Prop} :
    (∃ variance : Variance, b = ⟨a, variance⟩ ∧ P variance) ↔ b.name = a ∧ P b.variance := by
  constructor
  · rintro ⟨v, rfl, hP⟩
    exact ⟨rfl, hP⟩
  · rintro ⟨rfl, hP⟩
    exact ⟨b.variance, rfl, hP⟩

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
  have hgen : ∀ {x y : Option Lifetime}, LftLe Γ x y → LftLe Γ' x y := by
    intro x y h
    induction h with
    | refl heq =>
      subst heq
      exact LftLe.refl
    | assum hc => exact LftLe.assum (hcs hc)
    | trans _ _ ih₁ ih₂ => exact LftLe.trans ih₁ ih₂
    | deadLe hd =>
      apply LftLe.deadLe
      cases hd with
      | dead hα hn => exact LftDead.dead hα (hlive ▸ hn)
      | emptyDead hα => exact LftDead.emptyDead hα
  refine ⟨fun α h => ?_, fun α h => hfrozen h, fun α β h => hgen h⟩
  simp only [LftLive] at h ⊢
  exact hlive ▸ h

/-- `Γ ≤ Γ'` when they have the same live lifetimes, `Γ'` has more frozen
    lifetimes, and every constraint of `Γ` is derivable in `Γ'`. -/
theorem lftCtx_le_of_implied {Γ Γ' : LftCtx} (hlive : Γ.live = Γ'.live)
    (hfrozen : Γ.frozen ⊆ Γ'.frozen)
    (hcs : ∀ c ∈ Γ.constraints, LftLe Γ' (some c.shorter) (some c.longer)) :
    Γ.Le Γ' := by
  have hgen : ∀ {x y : Option Lifetime}, LftLe Γ x y → LftLe Γ' x y := by
    intro x y h
    induction h with
    | refl heq =>
      subst heq
      exact LftLe.refl
    | assum hc => exact hcs _ hc
    | trans _ _ ih₁ ih₂ => exact LftLe.trans ih₁ ih₂
    | deadLe hd =>
      apply LftLe.deadLe
      cases hd with
      | dead hα hn => exact LftDead.dead hα (hlive ▸ hn)
      | emptyDead hα => exact LftDead.emptyDead hα
  refine ⟨fun α h => ?_, fun α h => hfrozen h, fun α β h => hgen h⟩
  simp only [LftLive] at h ⊢
  exact hlive ▸ h

/-! ### Compatibility with the wrapper on the right -/

theorem compat_bot_right {D : DeclCtx} {τ τ' v : Ty} (hv : v = .bot τ')
    (h : Compat D τ τ') : Compat D τ v :=
  Compat.symm (Compat.bot hv (Compat.symm h))

theorem compat_mutLoan_right {D : DeclCtx} {τ τ' v : Ty} {α : Option Lifetime}
    (hv : v = .mutLoan α τ') (h : Compat D τ τ') : Compat D τ v :=
  Compat.symm (Compat.mutLoan hv (Compat.symm h))

theorem compat_shrLoan_right {D : DeclCtx} {τ τ' v : Ty} {α : Option Lifetime}
    (hv : v = .shrLoan α τ') (h : Compat D τ τ') : Compat D τ v :=
  Compat.symm (Compat.shrLoan hv (Compat.symm h))

theorem compat_symbolic_right {D : DeclCtx} {τ v : Ty} {s : SymbolicId}
    {τ_lit : Literal.Ty} (hv : v = .symbolic s τ_lit) (h : Compat D τ (.lit τ_lit)) :
    Compat D τ v :=
  Compat.symm (Compat.symbolic hv (Compat.symm h))

theorem compat_literalValue_right {D : DeclCtx} {v₀ v₁ : Ty} {lit : Literal.Val}
    (h₀ : v₀ = lit.toType) (h₁ : v₁ = .lit (.val lit)) : Compat D v₀ v₁ :=
  Compat.symm (Compat.literalValue h₁ h₀)

theorem compat_consAdt_right {D : DeclCtx} {v₀ v₁ : Ty} (h : Compat D v₁ v₀) :
    Compat D v₀ v₁ :=
  Compat.symm h

/-- `Compat-Cons-Adt` with the instantiated field types written out. -/
theorem compat_consAdt' {D : DeclCtx} {v₀ v₁ : Ty} {T : String} {T_d : TypeDecl} {n : Nat}
    {αs' : List (Option Lifetime)} {τs τs' υs : List Ty}
    (h₀ : v₀ = .cons T n τs υs)
    (h₁ : v₁ = .adt T (αs'.map LftVar.ofOpt) τs')
    (hdecl : D.HasTypeDecl T T_d)
    (hαs : αs'.length = T_d.lifetimes.length)
    (hlenτ : τs.length = τs'.length)
    (hτs : ∀ j (hj : j < τs.length), Compat D τs[j] τs'[j])
    (hn : n < T_d.constructors.length)
    (hlenυ : υs.length = (T_d.fieldTypes n αs' τs').length)
    (hυs : ∀ k (hk : k < υs.length), Compat D υs[k] (T_d.fieldTypes n αs' τs')[k])
    (harity : τs'.length = T_d.typeVars.length) :
    Compat D v₀ v₁ :=
  Compat.consAdtOld h₀ h₁ hdecl hαs hlenτ hτs hn rfl hlenυ hυs harity

/-- `Compat-Cons-Adt` with the constructor on the right. -/
theorem compat_consAdt_right' {D : DeclCtx} {v₀ v₁ : Ty} {T : String} {T_d : TypeDecl}
    {n : Nat} {αs' : List (Option Lifetime)} {τs τs' υs : List Ty}
    (h₀ : v₀ = .adt T (αs'.map LftVar.ofOpt) τs')
    (h₁ : v₁ = .cons T n τs υs)
    (hdecl : D.HasTypeDecl T T_d)
    (hαs : αs'.length = T_d.lifetimes.length)
    (hlenτ : τs.length = τs'.length)
    (hτs : ∀ j (hj : j < τs.length), Compat D τs[j] τs'[j])
    (hn : n < T_d.constructors.length)
    (hlenυ : υs.length = (T_d.fieldTypes n αs' τs').length)
    (hυs : ∀ k (hk : k < υs.length), Compat D υs[k] (T_d.fieldTypes n αs' τs')[k])
    (harity : τs'.length = T_d.typeVars.length) :
    Compat D v₀ v₁ :=
  Compat.symm (compat_consAdt' h₁ h₀ hdecl hαs hlenτ hτs hn hlenυ hυs harity)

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
    {ops : List Operand} {τs : List Ty}
    (h : EvalOp D Δ Γ Ω (.tuple ops) (.tuple τs) Ω') :
    ∃ (Ωs : List Env) (henvs : Ωs.length = ops.length + 1), Ωs[0] = Ω ∧
      Ωs[ops.length] = Ω' ∧ ∃ (htypes : τs.length = ops.length),
        ∀ i (hi : i < ops.length), EvalOp D Δ Γ Ωs[i] ops[i] τs[i] Ωs[i + 1] := by
  cases h with
  | move hop => cases hop
  | copy hop => cases hop
  | literal hop => cases hop
  | literalValue hop => cases hop
  | cons hop => cases hop
  | tuple hop hτ hops hτs henvs h0 hlast hall =>
    cases hop
    cases hτ
    subst hops
    exact ⟨_, henvs, h0, hlast, hτs, hall⟩

/-- `Op-Tuple` for the empty tuple. -/
theorem evalOp_tuple_nil {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω Ω' : Env}
    {op : Operand} {τ : Ty} (hop : op = .tuple []) (hτ : τ = .tuple []) (hΩ : Ω' = Ω) :
    EvalOp D Δ Γ Ω op τ Ω' :=
  EvalOp.tuple (Ωs := [Ω]) hop hτ rfl rfl rfl rfl hΩ.symm
    (fun _ hi => absurd hi (Nat.not_lt_zero _))

/-- `Op-Tuple`, evaluating the first operand and then the rest of the tuple. -/
theorem evalOp_tuple_cons {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω Ω₁ Ω' : Env}
    {op op₀ : Operand} {ops : List Operand} {τ τ₀ : Ty} {τs : List Ty}
    (hop : op = .tuple (op₀ :: ops)) (hτ : τ = .tuple (τ₀ :: τs))
    (h₀ : EvalOp D Δ Γ Ω op₀ τ₀ Ω₁) (h₁ : EvalOp D Δ Γ Ω₁ (.tuple ops) (.tuple τs) Ω') :
    EvalOp D Δ Γ Ω op τ Ω' := by
  obtain ⟨Ωs, henvs, h0, hlast, htypes, hall⟩ := evalOp_tuple_inv h₁
  subst hop hτ
  refine EvalOp.tuple (Ωs := Ω :: Ωs) (n := ops.length + 1) rfl rfl (by simp)
    (by simp [htypes]) (by simp [henvs]) rfl ?_ ?_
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
    {op : Operand} {τ : Ty} {T : String} {n : Nat}
    {τargs : List Ty} {ops : List Operand} {υs : List Ty} {T_d : TypeDecl}
    (hop : op = .cons T n τargs ops)
    (hτ : τ = .cons T n τargs υs)
    (hdecl : D.HasTypeDecl T T_d)
    (hn : n < T_d.constructors.length)
    (htys : T_d.typeVars.length = τargs.length)
    (hwf : ∀ τ ∈ τargs, Ty.WellFormed D Δ τ)
    (hops : EvalOp D Δ Γ Ω (.tuple ops) (.tuple υs) Ω')
    (hlenf : υs.length = (T_d.fieldTypes n T_d.emptyLftArgs τargs).length)
    (hcompat : ∀ k (hk : k < υs.length),
      Compat D (T_d.fieldTypes n T_d.emptyLftArgs τargs)[k] υs[k]) :
    EvalOp D Δ Γ Ω op τ Ω' := by
  obtain ⟨Ωs, henvs, h0, hlast, htypes, hall⟩ := evalOp_tuple_inv hops
  have hm : υs.length = (T_d.ctor n).fields.length := by
    simpa [TypeDecl.fieldTypes, Constructor.types] using hlenf
  have hops' : ops.length = (T_d.ctor n).fields.length := by omega
  refine EvalOp.cons (m := (T_d.ctor n).fields.length) (Ωs := Ωs) hop hτ hdecl hn htys
    (fun j hj => hwf _ (List.getElem_mem hj)) rfl hops' hm (by omega) h0 ?_
    (fun k hk => hall k (by omega)) rfl (fun k hk => ?_)
  · convert hlast using 2
    exact hops'.symm
  · simpa [TypeDecl.fieldTypes, Constructor.types] using hcompat k (by omega)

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
    | emptyDead hdeq => cases hdeq
    | dead hdeq hn =>
        cases hdeq
        exact absurd hlive hn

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

theorem allTypeVarsLitBranches_ofList (l : List (Literal.Val × Block))
    (hl : (l.map Prod.fst).Nodup) :
    Statement.allTypeVarsLitBranches (PartialMap.ofList l) =
      (l.map (fun kv => Block.allTypeVars kv.2)).foldr (· ∪ ·) ∅ :=
  attach_sup_ofList _ l hl

theorem allTypeVarsCtorBranches_ofList (l : List (Nat × Block))
    (hl : (l.map Prod.fst).Nodup) :
    Statement.allTypeVarsCtorBranches (PartialMap.ofList l) =
      (l.map (fun kv => Block.allTypeVars kv.2)).foldr (· ∪ ·) ∅ :=
  attach_sup_ofList _ l hl

theorem symbolicIdsLitBranches_ofList (l : List (Literal.Val × Block))
    (hl : (l.map Prod.fst).Nodup) :
    Statement.symbolicIdsLitBranches (PartialMap.ofList l) =
      (l.map (fun kv => Block.symbolicIds kv.2)).foldr (· ∪ ·) ∅ :=
  attach_sup_ofList _ l hl

theorem symbolicIdsCtorBranches_ofList (l : List (Nat × Block))
    (hl : (l.map Prod.fst).Nodup) :
    Statement.symbolicIdsCtorBranches (PartialMap.ofList l) =
      (l.map (fun kv => Block.symbolicIds kv.2)).foldr (· ∪ ·) ∅ :=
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
theorem inFnVars_mem_tyvars {D : DeclCtx} {τ : Ty} {a : String}
    (h : Ty.InFnVars D τ a) : a ∈ τ.typeVars := by
  induction h with
  | tuple hv hi _ ih =>
    subst hv
    simp only [Ty.typeVars]
    exact (mem_foldl_union _ _ _ _).mpr (Or.inr ⟨_, List.getElem_mem hi, ih⟩)
  | box hv _ ih => subst hv; simpa [Ty.typeVars] using ih
  | shrBorrow hv _ ih => subst hv; simpa [Ty.typeVars] using ih
  | mutLoan hv _ ih => subst hv; simpa [Ty.typeVars] using ih
  | shrLoan hv _ ih => subst hv; simpa [Ty.typeVars] using ih
  | mutBorrowPromised hv _ ih => subst hv; simp [Ty.typeVars, ih]
  | mutBorrowCurrent hv _ ih => subst hv; simp [Ty.typeVars, ih]
  | resBorrowPromised hv _ ih => subst hv; simp [Ty.typeVars, ih]
  | resBorrowFuture hv _ ih => subst hv; simp [Ty.typeVars, ih]
  | resLoanPromised hv _ ih => subst hv; simp [Ty.typeVars, ih]
  | resLoanCurrent hv _ ih => subst hv; simp [Ty.typeVars, ih]
  | resLoanFuture hv _ ih => subst hv; simp [Ty.typeVars, ih]
  | ifThenElseLeft hv _ ih => subst hv; simp [Ty.typeVars, ih]
  | ifThenElseRight hv _ ih => subst hv; simp [Ty.typeVars, ih]
  | adtCall hv _ hj _ ha =>
    subst hv
    simp only [Ty.typeVars]
    exact (mem_foldl_union _ _ _ _).mpr (Or.inr ⟨_, List.getElem_mem hj, ha⟩)
  | adtNotCall hv _ hj _ _ ih =>
    subst hv
    simp only [Ty.typeVars]
    exact (mem_foldl_union _ _ _ _).mpr (Or.inr ⟨_, List.getElem_mem hj, ih⟩)
  | cons hv hk _ ih =>
    subst hv
    simp only [Ty.typeVars]
    exact (mem_foldl_union _ _ _ _).mpr (Or.inr ⟨_, List.getElem_mem hk, ih⟩)
  | fnPtr hv ha => subst hv; exact ha
  | variants hv hn hk _ ih =>
    subst hv
    exact Ty.mem_typeVars_variants.mpr ⟨_, Variants.lookup_mem hn, _, List.getElem_mem hk, ih⟩

/-- The type variables compared in the `fnptr` mode occur in the type. -/
theorem fnVars_subset_tyvars {D : DeclCtx} {τ : Ty} {A : Set String}
    (h : Ty.FnVars D τ A) : A ⊆ (τ.typeVars : Set String) := by
  induction h with
  | lit hv hA => subst hA; exact Set.empty_subset _
  | var hv hA => subst hA; exact Set.empty_subset _
  | bot hv hA => subst hA; exact Set.empty_subset _
  | symbolic hv hA => subst hA; exact Set.empty_subset _
  | tuple hv hlen _ hA ih =>
    subst hv hA
    intro a ha
    obtain ⟨i, hai⟩ := Set.mem_iUnion.mp ha
    have hi := Nat.lt_of_lt_of_eq i.isLt hlen
    have := ih i hi hai
    simp only [Ty.typeVars, Finset.mem_coe]
    exact (mem_foldl_union _ _ _ _).mpr (Or.inr ⟨_, List.getElem_mem hi, this⟩)
  | box hv _ ih => subst hv; simpa [Ty.typeVars] using ih
  | shrBorrow hv _ ih => subst hv; simpa [Ty.typeVars] using ih
  | mutLoan hv _ ih => subst hv; simpa [Ty.typeVars] using ih
  | shrLoan hv _ ih => subst hv; simpa [Ty.typeVars] using ih
  | mutBorrow hv _ _ hA ihp ihc =>
    subst hv hA
    intro a ha
    simp only [Ty.typeVars, Finset.coe_union, Set.mem_union] at ha ⊢
    exact ha.imp (fun h => ihp h) (fun h => ihc h)
  | resBorrow hv _ _ hA ihp ihf =>
    subst hv hA
    intro a ha
    simp only [Ty.typeVars, Finset.coe_union, Set.mem_union] at ha ⊢
    exact ha.imp (fun h => ihp h) (fun h => ihf h)
  | resLoan hv _ _ _ hA ihp ihc ihf =>
    subst hv hA
    intro a ha
    simp only [Ty.typeVars, Finset.coe_union, Set.mem_union] at ha ⊢
    rcases ha with (h | h) | h
    · exact Or.inl (Or.inl (ihp h))
    · exact Or.inl (Or.inr (ihc h))
    · exact Or.inr (ihf h)
  | ifThenElse hv _ _ hA ih₀ ih₁ =>
    subst hv hA
    intro a ha
    simp only [Ty.typeVars, Finset.coe_union, Set.mem_union] at ha ⊢
    exact ha.imp (fun h => ih₀ h) (fun h => ih₁ h)
  | @adt v A T T_d αs τs As hv _ hlen hcall _ hA ih =>
    subst hv hA
    intro a ha
    obtain ⟨j, haj⟩ := Set.mem_iUnion.mp ha
    have hj := Nat.lt_of_lt_of_eq j.isLt hlen
    change a ∈ As[(j : Nat)] at haj
    have hmem : a ∈ τs[(j : Nat)].typeVars := by
      by_cases hc : T_d.varIsCall j = true
      · have := hcall j hj hc
        rw [this] at haj
        exact haj
      · exact ih j hj hc haj
    simp only [Ty.typeVars, Finset.mem_coe]
    exact (mem_foldl_union _ _ _ _).mpr (Or.inr ⟨_, List.getElem_mem hj, hmem⟩)
  | cons hv hlen _ hA ih =>
    subst hv hA
    intro a ha
    obtain ⟨k, hak⟩ := Set.mem_iUnion.mp ha
    have hk := Nat.lt_of_lt_of_eq k.isLt hlen
    have := ih k hk hak
    simp only [Ty.typeVars, Finset.mem_coe]
    exact (mem_foldl_union _ _ _ _).mpr (Or.inr ⟨_, List.getElem_mem hk, this⟩)
  | fnPtr hv hA => subst hv hA; exact subset_rfl
  | variants hv hlen _ hA ih =>
    subst hv hA
    intro a ha
    simp only [Set.mem_iUnion] at ha
    obtain ⟨n, υs, h, k, hak⟩ := ha
    have hk := Nat.lt_of_lt_of_eq k.isLt (hlen n υs h)
    have := ih n υs h k hk k.isLt hak
    simp only [Finset.mem_coe] at this ⊢
    exact Ty.mem_typeVars_variants.mpr ⟨υs, Variants.lookup_mem h, _, List.getElem_mem hk, this⟩

/-- *Well-formed existential lifetimes*, constructor by constructor and field by
    field (the form `bc_wf` checks, splitting the concrete lists). -/
theorem wfExists_of_forall {T_d : TypeDecl}
    (h : ∀ C ∈ T_d.constructors, ∀ f ∈ C.fields,
      C.exists.toFinset ∩ f.type.restrictedLfts = ∅) :
    T_d.WfExists := by
  intro n hn k hk
  have hmem : T_d.ctor n ∈ T_d.constructors := by
    simp only [TypeDecl.ctor, List.getElem?_eq_getElem hn, Option.getD_some]
    exact List.getElem_mem hn
  exact h _ hmem _ (List.getElem_mem hk)

/-- The callability conditions hold when every type variable of every field is
    selected by the call clause. -/
theorem wfCall_of_tyvars {D : DeclCtx} {T_d : TypeDecl}
    (h : ∀ C ∈ T_d.constructors, ∀ τ ∈ C.types, ∀ a ∈ τ.typeVars,
      ∃ j < T_d.typeVars.length,
        (T_d.typeVars[j]?).map TyVarBinder.name = some a ∧ T_d.varIsCall j = true) :
    T_d.WfCall D := by
  intro n hn k hk A hA a ha
  have hτ : ((T_d.ctor n).fields[k]).type ∈ (T_d.ctor n).types := by
    simp only [Constructor.types]
    exact List.mem_map.mpr ⟨_, List.getElem_mem hk, rfl⟩
  obtain ⟨j, hj, hname, hcall⟩ :=
    h _ (by
      simp only [TypeDecl.ctor, List.getElem?_eq_getElem hn, Option.getD_some]
      exact List.getElem_mem hn) _ hτ a (fnVars_subset_tyvars hA ha)
  refine ⟨j, hj, ?_, hcall⟩
  rw [List.getElem?_eq_getElem hj] at hname
  exact Option.some.inj hname

/-- The live lifetimes of `Γ ∪ {β⃗}` (`LftCtx.addLives`, the context in which a
    function pointer is created): those of `Γ` and `β⃗`. -/
theorem addLives_live {Γ : LftCtx} {βs : List Lifetime} :
    (Γ.addLives βs).live = Γ.live ∪ βs.toFinset := by
  have hk : Γ.extendKilled βs [] = ∅ := by
    ext x
    simp [LftCtx.mem_extendKilled]
  ext α
  unfold LftCtx.addLives
  rw [LftCtx.extend_eq_killSet, hk, Finset.mem_union, List.mem_toFinset,
    ← LftCtx.mem_extendPre_live (C := [])]
  simp [LftCtx.kill]

/-- `closed_in(A, C)` and `closed(C)` are decidable (see
    `LftVar.ClosedIn.decidable`). -/
instance LftVarConstraint.ClosedIn.decidable (A : List Nat) (C : List LftVarConstraint) :
    Decidable (LftVarConstraint.ClosedIn A C) := by
  unfold LftVarConstraint.ClosedIn
  infer_instance

instance LftVarConstraint.Closed.decidable (C : List LftVarConstraint) :
    Decidable (LftVarConstraint.Closed C) := by
  unfold LftVarConstraint.Closed
  infer_instance

/-- `replace_dead(Γ, γ, α?)` with a computable test of deadness. -/
def substDeadB (Γ : LftCtx) (γ : Lifetime) : Option Lifetime → Option Lifetime
  | none => some γ
  | some α => if α ∈ Γ.live then some α else some γ

theorem substDead_eq_substDeadB (Γ : LftCtx) (γ : Lifetime) :
    Γ.replaceDead γ = substDeadB Γ γ := by
  funext x
  unfold LftCtx.replaceDead
  cases x with
  | none => simp [substDeadB, LftDead.emptyDead]
  | some α =>
    by_cases h : α ∈ Γ.live
    · have hd : ¬ LftDead Γ (some α) := by
        rw [lftDead_iff]
        exact not_not.mpr h
      simp [substDeadB, h, hd]
    · have hd : LftDead Γ (some α) := LftDead.dead rfl h
      simp [substDeadB, h, hd]

/-! ### The lifetimes of the contexts opened by Subtype-FnPtr -/

theorem lifetimes_killSet_subset (Γ : LftCtx) (Alpha : Finset Lifetime) :
    (Γ.kill Alpha).lifetimes ⊆ Γ.lifetimes := by
  intro x hx
  simp only [LftCtx.lifetimes, LftCtx.kill, Finset.mem_union, Finset.mem_filter] at hx ⊢
  rcases hx with ⟨h, -⟩ | ⟨h, -⟩
  · exact Or.inl h
  · exact Or.inr h

theorem lifetimes_extend_subset (Γ : LftCtx) (βs : List Lifetime) (C : List LftOptConstraint) :
    (Γ.extend βs C).lifetimes ⊆ Γ.lifetimes ∪ βs.toFinset := by
  rw [LftCtx.extend_eq_killSet]
  refine (lifetimes_killSet_subset _ _).trans ?_
  intro x hx
  have hlive : ∀ y, y ∈ (Γ.extendPre βs C).live → y ∈ Γ.lifetimes ∪ βs.toFinset := by
    intro y hy
    rcases LftCtx.mem_extendPre_live.mp hy with h | h
    · exact Finset.mem_union_left _ (by simp [LftCtx.lifetimes, h])
    · exact Finset.mem_union_right _ (List.mem_toFinset.mpr h)
  simp only [LftCtx.lifetimes, Finset.mem_union] at hx
  rcases hx with h | h
  · exact hlive _ h
  · exact hlive _ ((Γ.extendPre βs C).frozenLive h)

theorem lifetimes_freshBelow_subset (Γ : LftCtx) (γ : Lifetime) :
    (Γ.freshBelow γ).lifetimes ⊆ insert γ Γ.lifetimes := by
  intro x hx
  simp only [LftCtx.lifetimes, LftCtx.freshBelow, Finset.mem_union, Finset.mem_insert] at hx ⊢
  rcases hx with (h | h) | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

/-- The freshness of `δ` in Subtype-FnPtr, `δ ∉ Γ''.lifetimes ∪ A ∪ B` with
    `Γ'' = (Γ.freshBelow γ).extend βs C`, from a bound computable on `Γ`. -/
theorem not_mem_extend_freshBelow {Γ : LftCtx} {γ δ : Lifetime} {βs : List Lifetime}
    {C : List LftOptConstraint} {A B : Finset Lifetime}
    (h : δ ∉ insert γ Γ.lifetimes ∪ βs.toFinset ∪ A ∪ B) :
    δ ∉ ((Γ.freshBelow γ).extend βs C).lifetimes ∪ A ∪ B := by
  intro hm
  apply h
  simp only [Finset.mem_union] at hm ⊢
  rcases hm with (hm | hm) | hm
  · rcases Finset.mem_union.mp (lifetimes_extend_subset _ _ _ hm) with h' | h'
    · exact Or.inl (Or.inl (Or.inl (lifetimes_freshBelow_subset _ _ h')))
    · exact Or.inl (Or.inl (Or.inr h'))
  · exact Or.inl (Or.inr hm)
  · exact Or.inr hm

/-- A lifetime of `Γ'`, one of `β⃗`, or `δ` is live in `(Γ' ∪ {β⃗, C}).freshBelow δ`
    (the innermost context of Subtype-FnPtr) when every constraint of `C` has a
    live longer endpoint. -/
theorem lftLive_freshBelow_extend {Γ' : LftCtx} {βs : List Lifetime}
    {C : List LftOptConstraint} {δ ι : Lifetime}
    (hC : ∀ c ∈ C, ∃ y, c.longer = some y ∧ (y ∈ Γ'.live ∨ y ∈ βs))
    (h : ι = δ ∨ ι ∈ Γ'.live ∨ ι ∈ βs) :
    LftLive ((Γ'.extend βs C).freshBelow δ) ι := by
  unfold LftLive LftCtx.freshBelow
  rcases h with rfl | h
  · exact Finset.mem_insert_self _ _
  · refine Finset.mem_insert_of_mem ?_
    rw [LftCtx.extend_eq_killSet]
    simp only [LftCtx.kill, Finset.mem_filter]
    refine ⟨LftCtx.mem_extendPre_live.mpr h, ?_⟩
    rintro ⟨α, hα, -⟩
    obtain ⟨-, c, hc, -, hd⟩ := LftCtx.mem_extendKilled.mp hα
    obtain ⟨y, hy, hyl⟩ := hC c hc
    rw [hy] at hd
    exact LftDead.some_iff.mp hd (LftCtx.mem_extendPre_live.mpr hyl)

/-- An extension whose constraints all have a live longer endpoint kills nothing. -/
theorem extendKilled_eq_empty {Γ' : LftCtx} {βs : List Lifetime} {C : List LftOptConstraint}
    (hC : ∀ c ∈ C, ∃ y, c.longer = some y ∧ (y ∈ Γ'.live ∨ y ∈ βs)) :
    Γ'.extendKilled βs C = ∅ := by
  ext α
  simp only [Finset.notMem_empty, iff_false]
  intro hα
  obtain ⟨-, c, hc, -, hd⟩ := LftCtx.mem_extendKilled.mp hα
  obtain ⟨y, hy, hyl⟩ := hC c hc
  rw [hy] at hd
  exact LftDead.some_iff.mp hd (LftCtx.mem_extendPre_live.mpr hyl)

/-- A constraint `a ≤ b` of `C` between live lifetimes holds in
    `(Γ' ∪ {β⃗, C}).freshBelow δ` (the innermost context of Subtype-FnPtr) when the
    extension kills nothing. -/
theorem lftLe_freshBelow_extend_of_mem {Γ' : LftCtx} {βs : List Lifetime}
    {C : List LftOptConstraint} {δ a b : Lifetime}
    (hC : ∀ c ∈ C, ∃ y, c.longer = some y ∧ (y ∈ Γ'.live ∨ y ∈ βs))
    (hab : (⟨some a, some b⟩ : LftOptConstraint) ∈ C)
    (ha : a ∈ Γ'.live ∨ a ∈ βs) (hb : b ∈ Γ'.live ∨ b ∈ βs) :
    LftLe ((Γ'.extend βs C).freshBelow δ) (some a) (some b) := by
  apply LftLe.assum
  unfold LftCtx.freshBelow
  refine Finset.mem_union_left _ ?_
  rw [LftCtx.extend_eq_killSet, extendKilled_eq_empty hC]
  simp only [LftCtx.kill, Finset.mem_filter, Finset.notMem_empty, false_and, exists_false,
    not_false_eq_true, and_true]
  simp only [LftCtx.extendPre, Finset.mem_union, Finset.mem_filter, List.mem_toFinset,
    List.mem_filterMap]
  exact Or.inr ⟨⟨_, hab, rfl⟩, ha, hb⟩

end BorrowCheck.BC.Tactics

end
