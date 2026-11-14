module

public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.RefinementViews
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.EnvLemmas
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.WrapWalkEnv

/-!
# Folded fields typed at the empty index

`reports/bc3-hcs-design-v17.md` R10.3: every folded ADT value reachable in a binding has its fields
typed at the empty index (BC Fold's own index), in the context `Γ^Ω.kill ζ` of its well-formedness
clause. A proof-layer carried fact (not a `sim_inv` field), consumed by the NORM re-check of the
pin pass at a nonempty `alphaAt` (R9.1 (b)). Here: the definitions, the node-wise form, and
preservation across a write whose ancestors either keep their BC view or are not folded.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

/-- **`folded_fields_at_empty` of a value** (R10.3): every folded ADT reachable in `v` has its
    fields typed at the empty set. -/
def Value.FoldedFieldsAtEmpty (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (v : Value) :
    Prop :=
  ∀ (P : PathElems) (T : String) (n : Nat) (αs : List (Option Lifetime)) (θ₀ : BC.Ty)
    (τs : List BC.Ty) (vs : List Value) (ηs : List Lifetime) (ζ : Option Lifetime) (φ : Bool)
    (T_d : BC.TypeDecl),
    Read v P (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ) → D.HasTypeDecl T T_d →
    ∀ k (hk : k < vs.length) (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
      HasType D Δ (Γ.killOpt ζ) ∅ vs[k] (T_d.fieldTypesExists n αs τs (ηs.map some))[k]

/-- **`folded_fields_at_empty` of an environment** (R10.3): carried beside the sim carry, not a
    `sim_inv` field. -/
def Env.FoldedFieldsAtEmpty (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (held : List Value)
    (Ω : Env) : Prop :=
  ∀ p ∈ (Env.consAnonList held Ω).bindings,
    p.2.FoldedFieldsAtEmpty D Δ (Env.hctx Γ (Env.consAnonList held Ω))

/-- The folded-field typing at one node. -/
def Value.FoldedFieldsLocal (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (u : Value) : Prop :=
  ∀ (T : String) (n : Nat) (αs : List (Option Lifetime)) (θ₀ : BC.Ty) (τs : List BC.Ty)
    (vs : List Value) (ηs : List Lifetime) (ζ : Option Lifetime) (φ : Bool) (T_d : BC.TypeDecl),
    u = .adt T n false (some (αs, θ₀)) τs vs ηs ζ φ → D.HasTypeDecl T T_d →
    ∀ k (hk : k < vs.length) (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
      HasType D Δ (Γ.killOpt ζ) ∅ vs[k] (T_d.fieldTypesExists n αs τs (ηs.map some))[k]

section
variable {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}

/-- `folded_fields_at_empty` is the folded-field typing at every reachable node. -/
theorem Value.foldedFieldsAtEmpty_iff {v : Value} :
    v.FoldedFieldsAtEmpty D Δ Γ ↔ ∀ P u, Read v P u → u.FoldedFieldsLocal D Δ Γ := by
  constructor
  · intro h P u hu T n αs θ₀ τs vs ηs ζ φ T_d hu' hT k hk hk'
    subst hu'
    exact h P T n αs θ₀ τs vs ηs ζ φ T_d hu hT k hk hk'
  · intro h P T n αs θ₀ τs vs ηs ζ φ T_d hr hT k hk hk'
    exact h P _ hr T n αs θ₀ τs vs ηs ζ φ T_d rfl hT k hk hk'

/-- `folded_fields_at_empty` passes to a reachable node. -/
theorem Value.FoldedFieldsAtEmpty.read {v u : Value} {P : PathElems}
    (h : v.FoldedFieldsAtEmpty D Δ Γ) (hr : Read v P u) : u.FoldedFieldsAtEmpty D Δ Γ :=
  Value.foldedFieldsAtEmpty_iff.mpr fun _ _ hu =>
    Value.foldedFieldsAtEmpty_iff.mp h _ _ (hr.append hu)

/-- `folded_fields_at_empty` holds at the root. -/
theorem Value.FoldedFieldsAtEmpty.root {v : Value} (h : v.FoldedFieldsAtEmpty D Δ Γ) :
    v.FoldedFieldsLocal D Δ Γ :=
  Value.foldedFieldsAtEmpty_iff.mp h [] v (.base rfl rfl)

/-- **`folded_fields_at_empty` across a write** of a value satisfying it, given the folded-field
    typing of every rewritten ancestor. -/
theorem Value.FoldedFieldsAtEmpty.write {v v' nv : Value} {P : PathElems}
    (h : v.FoldedFieldsAtEmpty D Δ Γ) (hw : Write v P nv v') (hnv : nv.FoldedFieldsAtEmpty D Δ Γ)
    (hanc : ∀ Q e T x x', P = Q ++ e :: T → Read v Q x → Write x (e :: T) nv x' →
      x.FoldedFieldsLocal D Δ Γ → x'.FoldedFieldsLocal D Δ Γ) :
    v'.FoldedFieldsAtEmpty D Δ Γ := by
  refine Value.foldedFieldsAtEmpty_iff.mpr fun Q u hu => ?_
  by_cases h1 : P <+: Q
  · obtain ⟨S, rfl⟩ := h1
    obtain ⟨m, hm, hmS⟩ := hu.split
    obtain rfl := Read.det hm hw.readback
    exact Value.foldedFieldsAtEmpty_iff.mp hnv S u hmS
  · by_cases h2 : Q <+: P
    · obtain ⟨T, hT⟩ := h2
      cases T with
      | nil => exact absurd ⟨[], by simp [← hT]⟩ h1
      | cons e T =>
          subst hT
          obtain ⟨v₁, v₁', hv₁, hw₁, hw₀⟩ := Write.split hw
          obtain rfl := Read.det hw₀.readback hu
          exact hanc Q e T v₁ v₁' rfl hv₁ hw₁ (Value.foldedFieldsAtEmpty_iff.mp h Q v₁ hv₁)
    · exact Value.foldedFieldsAtEmpty_iff.mp h Q u
        ((Write.read_disjoint_value hw ⟨h1, h2⟩).mp hu)

/-- **`folded_fields_at_empty` across a write keeping the BC view**: a rewritten folded ancestor
    keeps the BC view of the rewritten field (`Write.toBC_congr`), hence its typing. -/
theorem Value.FoldedFieldsAtEmpty.write_toBC {v v' nv old : Value} {P : PathElems}
    (h : v.FoldedFieldsAtEmpty D Δ Γ) (hw : Write v P nv v') (hr : Read v P old)
    (hnv : nv.FoldedFieldsAtEmpty D Δ Γ) (hto : nv.toBC = old.toBC) :
    v'.FoldedFieldsAtEmpty D Δ Γ := by
  refine h.write hw hnv fun Q e T x x' hP hx hwx hloc => ?_
  subst hP
  obtain ⟨x₁, hx₁, hxo⟩ := hr.split
  obtain rfl := Read.det hx₁ hx
  intro T' n αs θ₀ τs vs ηs ζ φ T_d hx' hT k hk hk'
  subst hx'
  cases hwx with
  | base hp _ => exact absurd hp (by simp)
  | fieldAdt hv hf hp ho hw' =>
      rename_i υ_f υ' T₀ n₀ cons₀ h₀ τs₀ υs ηs₀ ζ₀ φ₀ f Pi
      subst hv
      simp only [Value.adt.injEq] at ho
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := ho
      simp only [List.cons.injEq] at hp
      obtain ⟨rfl, rfl⟩ := hp
      have hk₀ : k < υs.length := by simpa using hk
      obtain ⟨c, hc, hco⟩ := Read.cons_iff.mp hxo
      simp only [Value.childAt, hf, Option.some.injEq] at hc
      subst hc
      by_cases hkf : k = f
      · subst hkf
        have hto' : υ'.toBC = υ_f.toBC := Write.toBC_congr hw' hco hto
        have hloc' := hloc T' n αs θ₀ τs υs ηs ζ φ T_d rfl hT k hk₀ hk'
        unfold HasType at hloc' ⊢
        simp only [List.getElem_set_self]
        rw [hto']
        have hυ : υs[k] = υ_f := by
          have := List.getElem?_eq_getElem hk₀
          rw [hf] at this
          exact (Option.some.inj this).symm
        rw [← hυ]
        exact hloc'
      · simp only [List.getElem_set_ne (Ne.symm hkf)]
        exact hloc T' n αs θ₀ τs υs ηs ζ φ T_d rfl hT k hk₀ hk'
  | _ =>
      subst_vars
      simp only [reduceCtorEq] at *

/-- A node that is not a folded ADT value with a header. -/
def Value.NotFoldedHd (x : Value) : Prop :=
  ∀ (T : String) (n : Nat) (αs : List (Option Lifetime)) (θ₀ : BC.Ty) (τs : List BC.Ty)
    (vs : List Value) (ηs : List Lifetime) (ζ : Option Lifetime) (φ : Bool),
    x ≠ .adt T n false (some (αs, θ₀)) τs vs ηs ζ φ

/-- A write strictly below a node keeps its folded header. -/
theorem Write.adtFalse_inv {x x' nv : Value} {e : PathElem} {P : PathElems} {T : String}
    {n : Nat} {hd : Option AdtHeader} {τs : List BC.Ty} {vs : List Value}
    {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool}
    (hw : Write x (e :: P) nv x') (hx' : x' = .adt T n false hd τs vs ηs ζ φ) :
    ∃ vs₀, x = .adt T n false hd τs vs₀ ηs ζ φ := by
  subst hx'
  cases hw with
  | base hp _ => exact absurd hp (by simp)
  | fieldAdt hv _ _ ho _ =>
      subst hv
      simp only [Value.adt.injEq] at ho
      obtain ⟨rfl, rfl, rfl, rfl, rfl, -, rfl, rfl, rfl⟩ := ho
      exact ⟨_, rfl⟩
  | _ =>
      subst_vars
      simp only [reduceCtorEq] at *

/-- Below a node that is not folded, a write leaves a node with no folded-field obligation. -/
theorem Write.foldedFieldsLocal_of_notFolded {x x' nv : Value} {e : PathElem} {P : PathElems}
    (hw : Write x (e :: P) nv x') (hx : x.NotFoldedHd) : x'.FoldedFieldsLocal D Δ Γ := by
  intro T n αs θ₀ τs vs ηs ζ φ T_d hx' _ k _ _
  obtain ⟨vs₀, rfl⟩ := hw.adtFalse_inv hx'
  exact absurd rfl (hx T n αs θ₀ τs vs₀ ηs ζ φ)

/-- One step down a loan spine: the child continues the spine, and the node is not folded. -/
theorem Value.LoanSpineAlong.child {act : Bool} {v c : Value} {e : PathElem} {P : PathElems}
    (h : v.LoanSpineAlong act (e :: P)) (hc : v.childAt e = some c) :
    c.LoanSpineAlong act P ∧ v.NotFoldedHd := by
  cases v with
  | box w =>
      cases e with
      | deref =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          exact ⟨h, fun _ _ _ _ _ _ _ _ _ => by simp⟩
      | _ => exact h.elim
  | mutBorrow _ _ _ _ _ w =>
      cases e with
      | deref =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          exact ⟨h, fun _ _ _ _ _ _ _ _ _ => by simp⟩
      | _ => exact h.elim
  | tuple vs =>
      cases e with
      | field i =>
          obtain ⟨w, hw, hP⟩ := h
          simp only [Value.childAt] at hc
          rw [hc] at hw
          cases hw
          exact ⟨hP, fun _ _ _ _ _ _ _ _ _ => by simp⟩
      | _ => exact h.elim
  | adt T n cons αs τs vs ηs ζ φ =>
      cases cons with
      | true =>
          cases e with
          | field i =>
              obtain ⟨w, hw, hP⟩ := h
              simp only [Value.childAt] at hc
              rw [hc] at hw
              cases hw
              exact ⟨hP, fun _ _ _ _ _ _ _ _ _ => by simp⟩
          | _ => exact h.elim
      | false =>
          cases e with
          | _ => exact h.elim
  | fakeMutLoan _ w =>
      cases e with
      | loan =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          exact ⟨h, fun _ _ _ _ _ _ _ _ _ => by simp⟩
      | _ => exact h.elim
  | shrLoan _ _ _ w =>
      cases e with
      | loan =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          exact ⟨h, fun _ _ _ _ _ _ _ _ _ => by simp⟩
      | _ => exact h.elim
  | resLoan res _ _ _ _ w _ _ _ _ _ =>
      cases res with
      | true =>
          cases e with
          | loan =>
              simp only [Value.childAt, Option.some.injEq] at hc
              subst hc
              exact ⟨h, fun _ _ _ _ _ _ _ _ _ => by simp⟩
          | _ => exact h.elim
      | false =>
          cases e with
          | _ => exact h.elim
  | ifThenElse _ _ w _ _ =>
      cases e with
      | ifThenElse =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          exact ⟨h, fun _ _ _ _ _ _ _ _ _ => by simp⟩
      | _ => exact h.elim
  | activatedResBorrow _ _ _ _ w =>
      cases e with
      | loan =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          exact ⟨h.2, fun _ _ _ _ _ _ _ _ _ => by simp⟩
      | _ => exact h.elim
  | activatedResLoan _ _ _ _ _ w =>
      cases e with
      | loan =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          exact ⟨h.2, fun _ _ _ _ _ _ _ _ _ => by simp⟩
      | _ => exact h.elim
  | _ =>
      cases e with
      | _ => exact h.elim

/-- A loan spine does not start at a folded value. -/
theorem Value.LoanSpineAlong.notFolded {act : Bool} {v : Value} {e : PathElem} {P : PathElems}
    (h : v.LoanSpineAlong act (e :: P)) : v.NotFoldedHd := by
  rintro T n αs θ₀ τs vs ηs ζ φ rfl
  cases e with
  | _ => exact h.elim

/-- The strict prefixes of a loan spine read no folded value. -/
theorem Value.LoanSpineAlong.notFolded_prefix {act : Bool} :
    ∀ (Q : PathElems) {v x : Value} {e : PathElem} {T : PathElems},
      v.LoanSpineAlong act (Q ++ e :: T) → Read v Q x → x.NotFoldedHd
  | [], v, x, e, T, h, hr => by
      cases Read.det hr (.base rfl rfl)
      exact Value.LoanSpineAlong.notFolded h
  | e' :: Q, v, x, e, T, h, hr => by
      obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hr
      exact Value.LoanSpineAlong.notFolded_prefix Q (Value.LoanSpineAlong.child h hc).1 hcr

/-- **`folded_fields_at_empty` across a write along a loan spine** (no folded ancestor). -/
theorem Value.FoldedFieldsAtEmpty.write_spine {act : Bool} {v v' nv : Value} {P : PathElems}
    (h : v.FoldedFieldsAtEmpty D Δ Γ) (hP : v.LoanSpineAlong act P) (hw : Write v P nv v')
    (hnv : nv.FoldedFieldsAtEmpty D Δ Γ) : v'.FoldedFieldsAtEmpty D Δ Γ :=
  h.write hw hnv fun Q _ _ _ _ hPQ hx hwx _ =>
    hwx.foldedFieldsLocal_of_notFolded (Value.LoanSpineAlong.notFolded_prefix Q (hPQ ▸ hP) hx)

/-- A folded value whose field `k` is replaced by a value typed at the empty set keeps the
    folded-field typing. -/
theorem Value.FoldedFieldsLocal.set {T : String} {n : Nat} {αs : List (Option Lifetime)}
    {θ₀ : BC.Ty} {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime}
    {ζ : Option Lifetime} {φ : Bool} {j : Nat} {f' : Value}
    (h : (Value.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ).FoldedFieldsLocal D Δ Γ)
    (hf : ∀ T_d, D.HasTypeDecl T T_d →
      ∀ (hj : j < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
        HasType D Δ (Γ.killOpt ζ) ∅ f' (T_d.fieldTypesExists n αs τs (ηs.map some))[j]) :
    (Value.adt T n false (some (αs, θ₀)) τs (vs.set j f') ηs ζ φ).FoldedFieldsLocal D Δ Γ := by
  intro T' n' αs' θ₀' τs' vs' ηs' ζ' φ' T_d he hT k hk hk'
  cases he
  have hk₀ : k < vs.length := by simpa using hk
  by_cases hkj : k = j
  · subst hkj
    simp only [List.getElem_set_self]
    exact hf T_d hT hk'
  · simp only [List.getElem_set_ne (Ne.symm hkj)]
    exact h T n αs θ₀ τs vs ηs ζ φ T_d rfl hT k hk₀ hk'

/-- **`folded_fields_at_empty` of an environment across a one-binding update** with the same
    well-formedness context. -/
theorem Env.FoldedFieldsAtEmpty.update {Ω : Env} {i : Nat} {b : Binder} {root out : Value}
    (h : Env.FoldedFieldsAtEmpty D Δ Γ [] Ω) (hget : Ω.bindings[i]? = some (b, root))
    (hctx : Env.hctx Γ (Ω.update i out) = Env.hctx Γ Ω)
    (hout : out.FoldedFieldsAtEmpty D Δ (Env.hctx Γ Ω)) :
    Env.FoldedFieldsAtEmpty D Δ Γ [] (Ω.update i out) := by
  intro p hp
  simp only [Env.consAnonList_nil] at hp ⊢
  rw [hctx]
  rw [Env.bindings_update Ω i out hget] at hp
  rcases List.mem_or_eq_of_mem_set hp with hp | rfl
  · exact h p (by simpa only [Env.consAnonList_nil] using hp)
  · exact hout

/-- `folded_fields_at_empty` of a binding of the environment. -/
theorem Env.FoldedFieldsAtEmpty.binding {Ω : Env} {i : Nat} {b : Binder} {root : Value}
    (h : Env.FoldedFieldsAtEmpty D Δ Γ [] Ω) (hget : Ω.bindings[i]? = some (b, root)) :
    root.FoldedFieldsAtEmpty D Δ (Env.hctx Γ Ω) := by
  have h' := h (b, root) (by simpa only [Env.consAnonList_nil] using List.mem_of_getElem? hget)
  simpa only [Env.consAnonList_nil] using h'

/-- A folded value well formed at the empty index has its fields typed at the empty index
    (R9.1 (a)). -/
theorem Value.WellFormed.foldedFieldsLocal {ad : Bool} {T : String} {n : Nat}
    {αs : List (Option Lifetime)} {θ₀ : BC.Ty} {τs : List BC.Ty} {vs : List Value}
    {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool}
    (hwf : (Value.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ).WellFormed D Δ Γ ∅ ad) :
    (Value.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ).FoldedFieldsLocal D Δ Γ := by
  intro T' n' αs' θ₀' τs' vs' ηs' ζ' φ' T_d he hT k hk hk'
  cases he
  exact ((hwf.foldedField hk).2 T_d hT hk').2

/-- `folded_fields_at_empty` of a node that is not folded, from its children. -/
theorem Value.FoldedFieldsAtEmpty.of_children {v : Value} (hv : v.NotFoldedHd)
    (hc : ∀ e c, v.childAt e = some c → c.FoldedFieldsAtEmpty D Δ Γ) :
    v.FoldedFieldsAtEmpty D Δ Γ := by
  refine Value.foldedFieldsAtEmpty_iff.mpr fun P u hu => ?_
  cases P with
  | nil =>
      cases Read.det hu (.base rfl rfl)
      intro T n αs θ₀ τs vs ηs ζ φ T_d he
      exact absurd he (hv T n αs θ₀ τs vs ηs ζ φ)
  | cons e P =>
      obtain ⟨c, hce, hcu⟩ := Read.cons_iff.mp hu
      exact Value.foldedFieldsAtEmpty_iff.mp (hc e c hce) P u hcu

/-- **`folded_fields_at_empty` across the rewrite of a folded value's field** (R10.3, the
    `.congr` row for WRAP / NORM / LOWER): the folded value at `Q₀` gets its field `k` replaced
    by a value satisfying `folded_fields_at_empty` and typed at the empty set against the field
    type. The BC view of the folded value is unchanged, so the enclosing folds keep their typing. -/
theorem Value.FoldedFieldsAtEmpty.writeField {root out f' : Value} {Q₀ : PathElems} {T : String}
    {n : Nat} {αs : List (Option Lifetime)} {θ₀ : BC.Ty} {τs : List BC.Ty}
    {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool} {k : Nat}
    (h : root.FoldedFieldsAtEmpty D Δ Γ)
    (hK : Read root Q₀ (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ))
    (hwK : Write root Q₀ (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ) out)
    (hk : k < vs.length) (hf' : f'.FoldedFieldsAtEmpty D Δ Γ)
    (hty : ∀ T_d, D.HasTypeDecl T T_d →
      ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
        HasType D Δ (Γ.killOpt ζ) ∅ f' (T_d.fieldTypesExists n αs τs (ηs.map some))[k]) :
    out.FoldedFieldsAtEmpty D Δ Γ := by
  have hKf := h.read hK
  have hwf : Write (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ) [.field k] f'
      (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ) :=
    .fieldAdt rfl (List.getElem?_eq_getElem hk) rfl rfl (.base rfl rfl)
  have hK' : (Value.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ).FoldedFieldsAtEmpty
      D Δ Γ := by
    refine hKf.write hwf hf' fun Q e S x x' hQ hx hwx _ => ?_
    have hQ' : Q = [] := by
      cases Q with
      | nil => rfl
      | cons q Q => simp at hQ
    subst hQ'
    simp only [List.nil_append, List.cons.injEq] at hQ
    obtain ⟨rfl, rfl⟩ := hQ
    cases Read.det hx (.base rfl rfl)
    cases Write.det hwx hwf
    exact hKf.root.set hty
  exact h.write_toBC hwK hK hK' (by simp [Value.toBC])

/-- **NORM's new field keeps `folded_fields_at_empty`**: the borrow's current lifetime changes,
    along a loan spine (no folded ancestor). -/
theorem Value.FoldedFieldsAtEmpty.norm_field {act : Bool} {f f' w : Value} {P : PathElems}
    {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty}
    (h : f.FoldedFieldsAtEmpty D Δ Γ) (hP : f.LoanSpineAlong act P)
    (hr : Read f P (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    (hw : Write f P (.mutBorrow ℓ α₀ none τ_p_0 τ_p w) f') : f'.FoldedFieldsAtEmpty D Δ Γ := by
  have hb := h.read hr
  refine h.write_spine hP hw (Value.FoldedFieldsAtEmpty.of_children
    (fun _ _ _ _ _ _ _ _ _ => by simp) fun e c hc => ?_)
  cases e with
  | deref =>
      simp only [Value.childAt, Option.some.injEq] at hc
      subst hc
      exact hb.read (Read.cons_iff.mpr ⟨_, (by simp [Value.childAt] :
        (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p w).childAt .deref = some w), .base rfl rfl⟩)
  | _ => simp [Value.childAt] at hc

/-- **WRAP's new field keeps `folded_fields_at_empty`**: the wrapped node moves below a `⊥`,
    along a structural path (no folded ancestor). -/
theorem Value.FoldedFieldsAtEmpty.wrap_field {f f' c : Value} {P : PathElems} {τ_b : BC.Ty}
    (h : f.FoldedFieldsAtEmpty D Δ Γ) (hP : f.StructAlong P) (hr : Read f P c)
    (hw : Write f P (.bot (some c) τ_b) f') : f'.FoldedFieldsAtEmpty D Δ Γ := by
  refine h.write_spine (Value.StructAlong.loanSpine (act := false) P hP) hw
    (Value.FoldedFieldsAtEmpty.of_children (fun _ _ _ _ _ _ _ _ _ => by simp) fun e c' hc => ?_)
  cases e with
  | bot =>
      simp only [Value.childAt, Option.some.injEq] at hc
      subst hc
      exact h.read hr
  | _ => simp [Value.childAt] at hc

end

end BorrowCheck.LLBCA

end
