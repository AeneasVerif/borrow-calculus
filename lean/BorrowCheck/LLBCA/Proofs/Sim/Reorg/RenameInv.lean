module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.Substitution
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.Rename
public import BorrowCheck.LLBCA.Proofs.Sim.Core.NamespacePermutation
public import BorrowCheck.BC.Proofs.LftMapTransport
public import BorrowCheck.LLBCA.Proofs.Sim.Move.Moveable
public import BorrowCheck.LLBCA.Proofs.Sim.Paths.Place
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HiddenExtP6
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.StructAtDMaps
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.OuterMbSynKit367B
import all BorrowCheck.LLBCA.Proofs.Sim.Reorg.Substitution


/-!
# Reveals through Reorg-SubstLifetimes (P3)

A reveal (Reorg-Unfold, Eval-Match on a declaration with existential lifetimes) renames the
hidden lifetimes `η⃗` of the matched value to fresh names `γ⃗` in the whole environment
(`ρ · Ω`, which keeps the layout annotations). Rather than proving `sim_inv` equivariant under
`ρ · Ω` (whose layout annotations differ from `ρ(Ω)`), the simulation first applies
Reorg-SubstLifetimes with a permutation mapping `η⃗` to `γ⃗` and fixing `lifetimes(Γ)`
(`Env.SimInvariant.substLifetimes_of_injective`): the matched value then hides `γ⃗` itself,
and the reveal is the instance of the rule with `η⃗ = γ⃗`, whose renaming
`{γ⃗ ↦ γ⃗}` is the identity (`renameMap_self`, `Env.rename_id`).
-/

@[expose] public section

namespace BorrowCheck.LLBCA

open private PlaceEval.substLifetimes Env.lookup_substLifetimes EnvRead.substLifetimes
  Read.substLifetimes Env.bindings_substLifetimes Env.outFrames_substLifetimes'
  Env.curFrame_bindings_substLifetimes
  from BorrowCheck.LLBCA.Proofs.Sim.Reorg.Substitution

/-! ### The renaming map -/

theorem renameMap_of_not_mem {a : Lifetime} :
    ∀ {ηs γs : List Lifetime}, a ∉ ηs → renameMap ηs γs a = a
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | η :: ηs, γ :: γs, h => by
      simp only [List.mem_cons, not_or] at h
      have ih := renameMap_of_not_mem (ηs := ηs) (γs := γs) h.2
      unfold renameMap at ih ⊢
      simp only [List.zip_cons_cons, List.lookup_cons]
      have hne : (a == η) = false := by simpa using h.1
      simp only [hne]
      exact ih

theorem renameMap_getElem :
    ∀ {ηs γs : List Lifetime}, ηs.Nodup → ηs.length = γs.length →
      ∀ k (hk : k < ηs.length) (hk' : k < γs.length), renameMap ηs γs ηs[k] = γs[k]
  | [], _, _, _, k, hk, _ => by simp at hk
  | _ :: _, [], _, hlen, _, _, _ => by simp at hlen
  | η :: ηs, γ :: γs, hnd, hlen, k, hk, hk' => by
      unfold renameMap
      simp only [List.zip_cons_cons, List.lookup_cons]
      cases k with
      | zero => simp
      | succ k =>
          have hnd' := List.nodup_cons.mp hnd
          have hne : (ηs[k]'(by simpa using hk) == η) = false := by
            simp only [beq_eq_false_iff_ne, ne_eq]
            intro he
            exact hnd'.1 (he ▸ List.getElem_mem _)
          simp only [List.getElem_cons_succ, hne]
          have ih := renameMap_getElem hnd'.2 (by simpa using hlen) k (by simpa using hk)
            (by simpa using hk')
          unfold renameMap at ih
          exact ih

theorem renameMap_self (γs : List Lifetime) : renameMap γs γs = id := by
  funext a
  induction γs with
  | nil => rfl
  | cons γ γs ih =>
      unfold renameMap at ih ⊢
      simp only [List.zip_cons_cons, List.lookup_cons, id]
      by_cases h : a = γ
      · subst h
        simp
      · have hne : (a == γ) = false := by simpa using h
        simp only [hne]
        exact ih

/-! ### The identity renaming -/

theorem optMap_id (o : Option Lifetime) : Option.map id o = o := by
  cases o with
  | none => rfl
  | some _ => rfl

theorem optMap_id_fun : (Option.map (id : Lifetime → Lifetime)) = id := funext optMap_id

theorem renameBC_id (τ : BC.Ty) : renameBC id τ = τ := by
  unfold renameBC
  have h : (Option.map (id : Lifetime → Lifetime)) = fun α => α := funext optMap_id
  rw [h]
  exact BC.Ty.mapOptLifetimesNoLayout_id τ

theorem renameBCs_id (τs : List BC.Ty) : τs.map (renameBC id) = τs := by
  have h : renameBC id = fun τ => τ := funext renameBC_id
  rw [h, List.map_id']

mutual
theorem Value.rename_id : ∀ v : Value, v.rename id = v
  | .lit _ _ => by simp only [Value.rename]
  | .var _ v => by simp only [Value.rename, Value.rename_id v]
  | .tuple vs => by simp only [Value.rename, Values.rename_id vs]
  | .mutLoan .. => by simp only [Value.rename, renameBC_id, renameBCs_id, id]
  | .mutBorrow _ _ _ _ _ v => by
      simp only [Value.rename, renameBC_id, Value.rename_id v, optMap_id, id]
  | .deadMutBorrow _ _ _ _ _ none => by simp only [Value.rename, renameBC_id, optMap_id]
  | .deadMutBorrow _ _ _ _ _ (some v) => by
      simp only [Value.rename, renameBC_id, optMap_id, Value.rename_id v]
  | .cyclicMutLoan .. => by
      simp only [Value.rename, renameBC_id, renameBCs_id, optMap_id, optMap_id_fun,
        Finset.image_id]
  | .cyclicMutBorrow _ _ _ _ _ _ _ v => by
      simp only [Value.rename, renameBC_id, Value.rename_id v, optMap_id, optMap_id_fun,
        Finset.image_id]
  | .pinnedMutBorrow _ _ _ _ _ _ v => by
      simp only [Value.rename, renameBC_id, Value.rename_id v, optMap_id, id]
  | .virtualMutLoan _ _ v _ _ => by
      simp only [Value.rename, renameBC_id, renameBCs_id, Value.rename_id v, id]
  | .fakeMutLoan _ v => by simp only [Value.rename, Value.rename_id v, optMap_id]
  | .shrLoan _ _ _ v => by simp only [Value.rename, Value.rename_id v, optMap_id]
  | .shrBorrow .. => by simp only [Value.rename, renameBC_id, optMap_id, id]
  | .deadShrBorrow _ _ _ none => by simp only [Value.rename, renameBC_id, optMap_id]
  | .deadShrBorrow _ _ _ (some v) => by
      simp only [Value.rename, renameBC_id, optMap_id, Value.rename_id v]
  | .resBorrow .. => by simp only [Value.rename, renameBC_id, renameBCs_id, optMap_id, id]
  | .activatedResBorrow _ _ _ _ v => by
      simp only [Value.rename, renameBC_id, Value.rename_id v, optMap_id]
  | .cyclicResBorrow .. => by
      simp only [Value.rename, renameBC_id, renameBCs_id, optMap_id, optMap_id_fun,
        Finset.image_id, id]
  | .resLoan _ _ _ _ _ v _ _ _ _ _ => by
      simp only [Value.rename, renameBC_id, renameBCs_id, Value.rename_id v, optMap_id, id]
  | .activatedResLoan _ _ _ _ _ v => by
      simp only [Value.rename, renameBC_id, Value.rename_id v, optMap_id]
  | .cyclicResLoan _ _ _ _ _ _ _ v => by
      simp only [Value.rename, renameBC_id, renameBCs_id, Value.rename_id v,
        optMap_id_fun, Finset.image_id, id]
  | .box v => by simp only [Value.rename, Value.rename_id v]
  | .adt _ _ true none _ vs _ _ _ => by
      simp [Value.rename, Values.rename_id vs]
  | .adt _ _ true (some (_, _)) _ vs _ _ _ => by
      simp [Value.rename, Values.rename_id vs, renameBCs_id, renameBC_id, optMap_id]
  | .adt _ _ false none _ vs _ _ _ => by
      simp [Value.rename, Values.rename_id vs, renameBCs_id, optMap_id]
  | .adt _ _ false (some (_, _)) _ vs _ _ _ => by
      simp [Value.rename, Values.rename_id vs, renameBCs_id, renameBC_id, optMap_id]
  | .bot none _ => by simp only [Value.rename]
  | .bot (some v) _ => by simp only [Value.rename, Value.rename_id v]
  | .fnPtr .. => by simp only [Value.rename, renameBC_id, renameBCs_id]
  | .ifThenElse _ _ v _ _ => by simp only [Value.rename, renameBC_id, Value.rename_id v]
  | .variants _ _ _ vs V => by
      simp only [Value.rename, Values.rename_id vs, Value.variants.injEq, true_and]
      conv => rhs; rw [← List.map_id V]
      apply List.map_congr_left
      intro o _
      cases o with
      | none => rfl
      | some υs => simp only [renameBCs_id, id]

theorem Values.rename_id : ∀ vs : List Value, vs.map (Value.rename id) = vs
  | [] => rfl
  | v :: vs => by rw [List.map_cons, Value.rename_id v, Values.rename_id vs]
end

theorem Env.rename_id (Ω : Env) : Ω.rename id = Ω := by
  obtain ⟨elems, U⟩ := Ω
  simp only [Env.rename, Env.mk.injEq]
  refine ⟨?_, ?_⟩
  · conv => rhs; rw [← List.map_id elems]
    apply List.map_congr_left
    intro e _
    cases e with
    | binding b v => simp [Value.rename_id]
    | frame => rfl
  · simp [show BC.LftConstraint.substLifetimes id = id from funext fun ⟨_, _⟩ => rfl]

theorem Env.rename_renameMap_self (γs : List Lifetime) (Ω : Env) :
    Ω.rename (renameMap γs γs) = Ω := by
  rw [renameMap_self]
  exact Env.rename_id Ω

theorem Values.rename_renameMap_self (γs : List Lifetime) (vs : List Value) :
    vs.map (Value.rename (renameMap γs γs)) = vs := by
  rw [renameMap_self]
  exact Values.rename_id vs

/-- The freshness premise of the reveal at `η⃗ = γ⃗`. -/
theorem fresh_self {Γ : BC.LftCtx} {L : Finset Lifetime} {γs : List Lifetime}
    (hnd : γs.Nodup) (hΓ : ∀ γ ∈ γs, γ ∉ Γ.lifetimes) :
    BC.Fresh γs.length γs (Γ.lifetimes ∪ (L \ γs.toFinset)) := by
  refine ⟨rfl, hnd, ?_⟩
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro a ha
  obtain ⟨ha₁, ha₂⟩ := Finset.mem_inter.mp ha
  rcases Finset.mem_union.mp ha₂ with h | h
  · exact hΓ a (List.mem_toFinset.mp ha₁) h
  · exact (Finset.mem_sdiff.mp h).2 ha₁

/-! ### Transport of places along an injective substitution -/

theorem Env.findVarPos_substLifetimes (σ : Lifetime → Lifetime) (Ω : Env) (x : String) :
    (Ω.substLifetimes σ).findVarPos x = Ω.findVarPos x := by
  obtain ⟨elems⟩ := Ω
  simp only [Env.findVarPos, Env.curFrame, Env.substLifetimes, Env.bindings]
  induction elems with
  | nil => rfl
  | cons e es ih =>
      cases e with
      | frame => simp
      | binding b v =>
          simp only [List.map_cons, List.takeWhile_cons]
          simp only [if_true, List.filterMap_cons, List.findIdx?_cons, ih]

/-- A place evaluation survives an injective lifetime substitution fixing `lifetimes(Γ)`. -/
theorem Place.substLifetimes_of_injective {Γ : BC.LftCtx} {Ω : Env} {p : BC.Place}
    {k : Capa} {v : Value} {π : Path} (ρ : Lifetime → Lifetime) (hinj : Function.Injective ρ)
    (hΓ : BC.LftCtx.substLifetimes ρ Γ = Γ) (h : Place Γ Ω p k v π) :
    Place Γ (Ω.substLifetimes ρ) p (k.substLifetimes ρ) (v.substLifetimes ρ) π := by
  obtain ⟨hpos, hl, hev⟩ := h
  have hc₀ : LftSubstCompat ρ Γ := LftSubstCompat.of_injective hinj
  have hc : LftSubstCompat ρ (Env.hctx Γ Ω) := LftSubstCompat.of_injective hinj
  have hev' := PlaceEval.substLifetimes ρ hev
  have hle := Env.hctx_tight_le hc hc₀ fun c _ _ hnh hm => by
    rw [Env.hidden_substLifetimes] at hm
    obtain ⟨η, hη, he⟩ := List.mem_map.mp hm
    exact hnh (hinj he ▸ hη)
  rw [hc₀.tight_eq, hΓ] at hle
  refine .base (by rw [Env.findVarPos_substLifetimes]; exact hpos)
    (by rw [Env.lookup_substLifetimes, hl]; rfl) (hev'.mono hle)

/-! ### Transport of mutable and unfolded paths along a lifetime substitution -/

theorem MutRead.substLifetimes (σ : Lifetime → Lifetime) {v v' : Value} {P : PathElems}
    (h : MutRead v P v') : MutRead (v.substLifetimes σ) P (v'.substLifetimes σ) := by
  induction h with
  | base hP hv =>
      subst_vars
      exact .base rfl rfl
  | derefBox hv hP _ ih =>
      subst_vars
      simp only [Value.substLifetimes]
      exact .derefBox rfl rfl ih
  | derefMutBorrow hv hP _ ih =>
      subst_vars
      simp only [Value.substLifetimes]
      exact .derefMutBorrow rfl rfl ih
  | fakeMutLoan hv hP _ ih =>
      subst_vars
      simp only [Value.substLifetimes]
      exact .fakeMutLoan rfl rfl ih
  | resLoan hv hP _ ih =>
      subst_vars
      simp only [Value.substLifetimes]
      exact .resLoan rfl rfl ih
  | virtualBottom hv hP _ ih =>
      subst_vars
      simp only [Value.substLifetimes]
      exact .virtualBottom rfl rfl ih
  | fieldTuple hv hlookup hP _ ih =>
      subst_vars
      simp only [Value.substLifetimes]
      exact .fieldTuple rfl (by simp [List.getElem?_map, hlookup]) rfl ih
  | fieldAdt hv hlookup hP _ ih =>
      subst_vars
      simp only [Value.substLifetimes]
      exact .fieldAdt rfl (by simp [List.getElem?_map, hlookup]) rfl ih

theorem Value.childAt_substLifetimes_some (σ : Lifetime → Lifetime) {v c : Value} {e : PathElem}
    (h : v.childAt e = some c) : (v.substLifetimes σ).childAt e = some (c.substLifetimes σ) := by
  have hr : Read v [e] c := Read.cons_iff.mpr ⟨c, h, .base rfl rfl⟩
  obtain ⟨c', hc', hr'⟩ := Read.cons_iff.mp (Read.substLifetimes σ hr)
  rw [hc', Read.det hr' (.base rfl rfl)]

theorem Value.UnfoldedPath.substLifetimes (σ : Lifetime → Lifetime) {v : Value}
    {P : PathElems} (h : v.UnfoldedPath P) : (v.substLifetimes σ).UnfoldedPath P := by
  induction h with
  | nil hP => exact .nil hP
  | @step v c e Pi Q hP hc hcons _ ih =>
      refine .step hP (Value.childAt_substLifetimes_some σ hc) ?_ ih
      intro T n cons αs τs υs f ηs ζ φ hv he
      subst he
      cases v with
      | adt T' n' cons' αs' τs' υs' ηs' ζ' φ' =>
          simp only [Value.substLifetimes, Value.adt.injEq] at hv
          obtain ⟨-, -, rfl, -⟩ := hv
          exact hcons rfl rfl
      | tuple vs =>
          simp [Value.substLifetimes] at hv
      | variants =>
          simp [Value.substLifetimes] at hv
      | _ => simp [Value.childAt] at hc

theorem Env.mutablePath_substLifetimes (σ : Lifetime → Lifetime) {Ω : Env} {π : Path}
    {v : Value} (h : Ω.MutablePath π v) :
    (Ω.substLifetimes σ).MutablePath π (v.substLifetimes σ) := by
  intro root hl
  rw [Env.lookup_substLifetimes] at hl
  obtain ⟨root₀, hl₀, rfl⟩ := Option.map_eq_some_iff.mp hl
  exact MutRead.substLifetimes σ (h root₀ hl₀)

theorem Env.unfoldedPath_substLifetimes (σ : Lifetime → Lifetime) {Ω : Env} {π : Path}
    (h : Ω.UnfoldedPath π) : (Ω.substLifetimes σ).UnfoldedPath π := by
  intro root hl
  rw [Env.lookup_substLifetimes] at hl
  obtain ⟨root₀, hl₀, rfl⟩ := Option.map_eq_some_iff.mp hl
  exact (h root₀ hl₀).substLifetimes σ

/-! ### `tracked_uncrossable` and `loans_landed` across a lifetime substitution -/

/-- `outFrames` commutes with a lifetime substitution, at every depth. -/
theorem Env.iterate_outFrames_substLifetimes_ri (σ : Lifetime → Lifetime) (k : Nat) (Ω : Env) :
    Env.outFrames^[k] (Ω.substLifetimes σ) = (Env.outFrames^[k] Ω).substLifetimes σ := by
  induction k generalizing Ω with
  | zero => rfl
  | succ k ih =>
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Env.outFrames_substLifetimes',
        ih]

/-- **`tracked_uncrossable` across a lifetime substitution** whose tracked lifetimes come from
    tracked ones (`htr`): a crossable borrow of the image is the image of a crossable borrow
    (`Value.CrossableD.map_back_tuD`, the `StructAtD` kit). -/
theorem Env.TrackedUncrossableD.substLifetimes {D : BC.DeclCtx} {L Φ L' Φ' : Nat → Finset Lifetime}
    {Ω : Env} (σ : Lifetime → Lifetime) (h : Env.TrackedUncrossableD D L Φ Ω)
    (htr : ∀ k a, σ a ∈ L' k → σ a ∉ Φ' k → a ∈ L k ∧ a ∉ Φ k) :
    Env.TrackedUncrossableD D L' Φ' (Ω.substLifetimes σ) := by
  intro k π x root' ℓ α₀ α τ_p_0 τ_p w ho hb hr htr' hcr
  rw [Env.iterate_outFrames_substLifetimes_ri] at ho hb
  rw [Env.bindings_substLifetimes, List.getElem?_map] at hb
  obtain ⟨⟨b, root⟩, hb₀, he⟩ := Option.map_eq_some_iff.mp hb
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  have hM := Value.nodeMap_substLifetimes_tuD (D := D) σ
  have hH := Value.nodeHeads_substLifetimes_tuD σ
  obtain ⟨n, hrn, hn⟩ := hM.read_back hr
  obtain ⟨ℓ₁, α₀₁, α₁, p0, p, w₁, rfl⟩ := hM.mbB n ℓ α₀ α τ_p_0 τ_p w hn
  obtain ⟨ℓ', p0', p', he⟩ := hH.mbHead ℓ₁ α₀₁ α₁ p0 p w₁
  rw [he] at hn
  simp only [Value.mutBorrow.injEq] at hn
  obtain ⟨-, rfl, rfl, -⟩ := hn
  refine h k π x root ℓ₁ α₀₁ α₁ p0 p w₁ ((Env.outsideCurFrame_substLifetimes σ _ π).mp ho) hb₀
    hrn ?_ (hcr.map_back_tuD hM hH)
  rcases htr' with ⟨hl, hn⟩ | ⟨a, ha, hl, hn⟩
  · exact .inl (htr k α₀₁ hl hn)
  · cases α₁ with
    | none => cases ha
    | some a' =>
        simp only [Option.map_some, Option.some.injEq] at ha
        subst ha
        exact .inr ⟨a', rfl, htr k a' hl hn⟩

/-- A live reservation of a renamed value is the renaming of a live reservation. -/
theorem Value.substLifetimes_eq_liveRes_ri {σ : Lifetime → Lifetime} {v : Value} {ℓ : LoanId}
    {α₀ β₀ : Lifetime} {α β : Option Lifetime} {τ_p τ_f : BC.Ty} {τs : List BC.Ty}
    {w : Value} {vis : Bool}
    (h : v.substLifetimes σ = .resLoan true ℓ α₀ α τ_p w vis β₀ β τ_f τs) :
    ∃ α₀' α' τ_p' w₀ β₀' β' τ_f' τs',
      v = .resLoan true ℓ α₀' α' τ_p' w₀ vis β₀' β' τ_f' τs' ∧ σ α₀' = α₀ ∧ σ β₀' = β₀ := by
  cases v with
  | resLoan res' ℓ' α₀' α' τ_p' w₀ vis' β₀' β' τ_f' τs' =>
      simp only [Value.substLifetimes, Value.resLoan.injEq] at h
      obtain ⟨rfl, rfl, hα₀, -, -, -, rfl, hβ₀, -⟩ := h
      exact ⟨α₀', α', τ_p', w₀, β₀', β', τ_f', τs', rfl, hα₀, hβ₀⟩
  | deadMutBorrow _ _ _ _ _ o | deadShrBorrow _ _ _ o =>
      cases o with
      | none => simp only [Value.substLifetimes, reduceCtorEq] at h
      | some => simp only [Value.substLifetimes, reduceCtorEq] at h
  | bot opt p =>
      cases opt with
      | none => simp only [Value.substLifetimes, reduceCtorEq] at h
      | some => simp only [Value.substLifetimes, reduceCtorEq] at h
  | lit | var | tuple | mutLoan | mutBorrow | cyclicMutLoan | cyclicMutBorrow | pinnedMutBorrow
  | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | resBorrow | activatedResLoan
  | activatedResBorrow | cyclicResLoan | cyclicResBorrow | box | adt | ifThenElse | fnPtr
  | variants =>
      simp only [Value.substLifetimes, reduceCtorEq] at h

/-- A soft node of a renamed value is the renaming of a soft node (K11″ D5). -/
theorem Value.softNode_substLifetimes_back {σ : Lifetime → Lifetime} {n : Value} {a : Lifetime}
    (h : (n.substLifetimes σ).SoftNode a) : ∃ a', n.SoftNode a' ∧ a = σ a' := by
  cases n with
  | resLoan res ℓ α₀ =>
      cases res with
      | false =>
          simp only [Value.substLifetimes, Value.SoftNode] at h
          exact ⟨α₀, rfl, h.symm⟩
      | true => simp [Value.substLifetimes, Value.SoftNode] at h
  | cyclicResLoan vis ℓ Α_c β₀ =>
      simp only [Value.substLifetimes, Value.SoftNode] at h
      exact ⟨β₀, rfl, h.symm⟩
  | bot o =>
      cases o with
      | none => simp [Value.substLifetimes, Value.SoftNode] at h
      | some => simp [Value.substLifetimes, Value.SoftNode] at h
  | _ => simp [Value.substLifetimes, Value.SoftNode] at h

/-- **`loans_landed` across a lifetime substitution** whose hidden and non-frozen lifetimes come
    from hidden and non-frozen ones: a hard loan of the image is the image of a hard loan (a live
    reservation renames to a live reservation), and landing maps
    forward (`Value.LandedAt.map_tuD`; the anchor chains map, `Env.chain_substLifetimes_of`). -/
theorem Env.LoansLanded.substLifetimes {D : BC.DeclCtx} {Γ Γ' : BC.LftCtx} {Ω : Env}
    (σ : Lifetime → Lifetime) (h : Env.LoansLanded D Γ Ω)
    (hhid : ∀ a, σ a ∈ (Ω.substLifetimes σ).hidden → a ∈ Ω.hidden)
    (hfz : ∀ a, σ a ∉ Γ'.frozen → a ∉ Γ.frozen) :
    Env.LoansLanded D Γ' (Ω.substLifetimes σ) := by
  intro i x root' P α₀ hb hl hc
  rw [Env.bindings_substLifetimes, List.getElem?_map] at hb
  obtain ⟨⟨b, root⟩, hb₀, he⟩ := Option.map_eq_some_iff.mp hb
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  have hM := Value.nodeMap_substLifetimes_tuD (D := D) σ
  have hH := Value.nodeHeads_substLifetimes_tuD σ
  obtain ⟨P₀, α₀', hl₀, rfl, rfl⟩ : ∃ P₀ α₀', root.LandSubjectAt P₀ α₀' ∧ α₀ = σ α₀' ∧ P₀ = P := by
    obtain ⟨m, hrm, hm⟩ := Value.LandSubjectAt.split_tuD hl
    obtain ⟨n, hrn, rfl⟩ := hM.read_back hrm
    rcases hm with hm | hm
    · obtain ⟨α₀', hn, rfl⟩ := hH.loanB n α₀ hm
      exact ⟨P, α₀', .inl (Value.HardLoanAt.of_read_tuD hrn hn), rfl, rfl⟩
    · obtain ⟨m', hm', hs⟩ := Value.softLoanAt_iff.mp hm
      obtain rfl := Read.det hm' (.base rfl rfl)
      obtain ⟨α₀', hn, rfl⟩ := Value.softNode_substLifetimes_back hs
      exact ⟨P, α₀', .inr (Value.softLoanAt_iff.mpr ⟨n, hrn, hn⟩), rfl, rfl⟩
  have hc₀ : α₀' ∈ Ω.hidden ∨ (Ω.curFrame.bindings.length ≤ i ∧ α₀' ∉ Γ.frozen) := by
    rcases hc with hh | ⟨hlen, hf⟩
    · exact .inl (hhid α₀' hh)
    · refine .inr ⟨?_, hfz α₀' hf⟩
      rwa [Env.curFrame_bindings_substLifetimes, List.length_map] at hlen
  exact (h i x root P₀ α₀' hb₀ hl₀ hc₀).map_tuD hM hH
    fun _ _ hη => Env.chain_substLifetimes_of hη

/-- **The stored `loans_landed` across a lifetime substitution** (round m98I; stored-clause twin of
    `Env.LoansLanded.substLifetimes`). -/
theorem Env.LoansLandedOuter.substLifetimes_m98I {D : BC.DeclCtx} {Γ Γ' : BC.LftCtx} {Ω : Env}
    (σ : Lifetime → Lifetime) (h : Env.LoansLandedOuter D Γ Ω)
    (hhid : ∀ a, σ a ∈ (Ω.substLifetimes σ).hidden → a ∈ Ω.hidden)
    (hfz : ∀ a, σ a ∉ Γ'.frozen → a ∉ Γ.frozen) :
    Env.LoansLandedOuter D Γ' (Ω.substLifetimes σ) := by
  intro i x root' P α₀ hb hl hle hc
  rw [Env.bindings_substLifetimes, List.getElem?_map] at hb
  obtain ⟨⟨b, root⟩, hb₀, he⟩ := Option.map_eq_some_iff.mp hb
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  have hM := Value.nodeMap_substLifetimes_tuD (D := D) σ
  have hH := Value.nodeHeads_substLifetimes_tuD σ
  obtain ⟨P₀, α₀', hl₀, rfl, rfl⟩ : ∃ P₀ α₀', root.LandSubjectAt P₀ α₀' ∧ α₀ = σ α₀' ∧ P₀ = P := by
    obtain ⟨m, hrm, hm⟩ := Value.LandSubjectAt.split_tuD hl
    obtain ⟨n, hrn, rfl⟩ := hM.read_back hrm
    rcases hm with hm | hm
    · obtain ⟨α₀', hn, rfl⟩ := hH.loanB n α₀ hm
      exact ⟨P, α₀', .inl (Value.HardLoanAt.of_read_tuD hrn hn), rfl, rfl⟩
    · obtain ⟨m', hm', hs⟩ := Value.softLoanAt_iff.mp hm
      obtain rfl := Read.det hm' (.base rfl rfl)
      obtain ⟨α₀', hn, rfl⟩ := Value.softNode_substLifetimes_back hs
      exact ⟨P, α₀', .inr (Value.softLoanAt_iff.mpr ⟨n, hrn, hn⟩), rfl, rfl⟩
  have hle₀ : Ω.curFrame.bindings.length ≤ i := by
    rwa [Env.curFrame_bindings_substLifetimes, List.length_map] at hle
  have hc₀ : α₀' ∈ Ω.hidden ∨ α₀' ∉ Γ.frozen := by
    rcases hc with hh | hf
    · exact .inl (hhid α₀' hh)
    · exact .inr (hfz α₀' hf)
  exact (h i x root P₀ α₀' hb₀ hl₀ hle₀ hc₀).map_tuD hM hH
    fun _ _ hη => Env.chain_substLifetimes_of hη

/-- **`promise_landed` across a lifetime substitution** (round m16) whose hidden, live and
    non-frozen image lifetimes come from hidden, live and non-frozen ones: a borrow subject of the
    image is the image of one (a hidden or tracked head maps back), its exposure pulls back (deep ⊥
    and activated contents map forward), its content's landing subject is the image of one, and
    the promise landing maps forward (`Value.StructAtD.map_tuD`, the anchor chains map). -/
theorem Env.PromiseLandedInv.substLifetimes_m16 {D : BC.DeclCtx} {Γ Γ' : BC.LftCtx} {Ω : Env}
    (σ : Lifetime → Lifetime) (h : Env.PromiseLandedInv D Γ Ω)
    (hhid : ∀ a, σ a ∈ (Ω.substLifetimes σ).hidden → a ∈ Ω.hidden)
    (hlive : ∀ a, σ a ∈ Γ'.live → a ∈ Γ.live)
    (hfz : ∀ a, σ a ∉ Γ'.frozen → a ∉ Γ.frozen) :
    Env.PromiseLandedInv D Γ' (Ω.substLifetimes σ) := by
  intro i x root' S ℓ α₀' α' τ0' τp' w' X a' hb hr hsub hexp hl hc
  rw [Env.bindings_substLifetimes, List.getElem?_map] at hb
  obtain ⟨⟨b, root⟩, hb₀, he⟩ := Option.map_eq_some_iff.mp hb
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  have hM := Value.nodeMap_substLifetimes_tuD (D := D) σ
  have hH := Value.nodeHeads_substLifetimes_tuD σ
  obtain ⟨m, hrm, hm⟩ := hM.read_back hr
  obtain ⟨ℓ₀, α₀, α, τ0, τp, w, rfl⟩ : ∃ ℓ₀ α₀ α τ0 τp w, m = .mutBorrow ℓ₀ α₀ α τ0 τp w := by
    cases m with
    | mutBorrow => exact ⟨_, _, _, _, _, _, rfl⟩
    | bot o τ => cases o <;> simp [Value.substLifetimes] at hm
    | _ => simp [Value.substLifetimes] at hm
  simp only [Value.substLifetimes, Value.mutBorrow.injEq] at hm
  obtain ⟨-, rfl, rfl, -, rfl, rfl⟩ := hm
  have hlen : (Ω.substLifetimes σ).curFrame.bindings.length = Ω.curFrame.bindings.length := by
    rw [Env.curFrame_bindings_substLifetimes, List.length_map]
  have hsub₀ : Env.PromiseSubject Γ Ω i α₀ α := by
    rcases hsub with (hh | ⟨b', hb', hh⟩) | ⟨hi, (⟨hl', hf⟩ | ⟨b', hb', hl', hf⟩)⟩
    · exact .inl (.inl (hhid α₀ hh))
    · obtain ⟨b₀, rfl, rfl⟩ := Option.map_eq_some_iff.mp hb'
      exact .inl (.inr ⟨b₀, rfl, hhid b₀ hh⟩)
    · exact .inr ⟨hlen ▸ hi, .inl ⟨hlive α₀ hl', hfz α₀ hf⟩⟩
    · obtain ⟨b₀, rfl, rfl⟩ := Option.map_eq_some_iff.mp hb'
      exact .inr ⟨hlen ▸ hi, .inr ⟨b₀, rfl, hlive b₀ hl', hfz b₀ hf⟩⟩
  have hexp₀ : root.ExposedMB D S :=
    ⟨(hM.spine_iff).mp hexp.1, fun hbb => hexp.2.1 (hbb.map_tuD hM hH),
      fun ha => hexp.2.2 (ha.map_tuD hM hH)⟩
  obtain ⟨X₀, a, hl₀, rfl, rfl⟩ : ∃ X₀ a, w.LandSubjectAt X₀ a ∧ a' = σ a ∧ X₀ = X := by
    obtain ⟨m', hrm', hm'⟩ := Value.LandSubjectAt.split_tuD hl
    obtain ⟨n, hrn, rfl⟩ := hM.read_back hrm'
    rcases hm' with hm' | hm'
    · obtain ⟨a, hn, rfl⟩ := hH.loanB n a' hm'
      exact ⟨X, a, .inl (Value.HardLoanAt.of_read_tuD hrn hn), rfl, rfl⟩
    · obtain ⟨m'', hm'', hs⟩ := Value.softLoanAt_iff.mp hm'
      obtain rfl := Read.det hm'' (.base rfl rfl)
      obtain ⟨a, hn, rfl⟩ := Value.softNode_substLifetimes_back hs
      exact ⟨X, a, .inr (Value.softLoanAt_iff.mpr ⟨n, hrn, hn⟩), rfl, rfl⟩
  have hc₀ : a ∈ Ω.hidden ∨ (Ω.curFrame.bindings.length ≤ i ∧ a ∉ Γ.frozen) := by
    rcases hc with hh | ⟨hi, hf⟩
    · exact .inl (hhid a hh)
    · exact .inr ⟨hlen ▸ hi, hfz a hf⟩
  rcases h i x root S ℓ₀ α₀ α τ0 τp w X₀ a hb₀ hrm hsub₀ hexp₀ hl₀ hc₀ with
    ⟨S₁, S₂, B, rfl, hst⟩ | hns | hbb | harl | hfc
  · obtain ⟨B', hB'⟩ := hM.tBot B
    have h' := hst.map_tuD hM
    rw [hB'] at h'
    exact .inl ⟨S₁, S₂, B', rfl, h'⟩
  · exact .inr (.inl fun hs => hns ((hM.spine_iff).mp hs))
  · exact .inr (.inr (.inl (hbb.map_tuD hM hH)))
  · exact .inr (.inr (.inr (.inl (harl.map_tuD hM hH))))
  · exact .inr (.inr (.inr (.inr (hfc.map_tuD hM hH fun _ _ hη => Env.chain_substLifetimes_of hη))))

/-- **The stored `promise_landed` across a lifetime substitution** (round m98I; stored-clause
    twin of `Env.PromiseLandedInv.substLifetimes_m16`). -/
theorem Env.PromiseLandedOuter.substLifetimes_m98I {D : BC.DeclCtx} {Γ Γ' : BC.LftCtx} {Ω : Env}
    (σ : Lifetime → Lifetime) (h : Env.PromiseLandedOuter D Γ Ω)
    (hhid : ∀ a, σ a ∈ (Ω.substLifetimes σ).hidden → a ∈ Ω.hidden)
    (hlive : ∀ a, σ a ∈ Γ'.live → a ∈ Γ.live)
    (hfz : ∀ a, σ a ∉ Γ'.frozen → a ∉ Γ.frozen) :
    Env.PromiseLandedOuter D Γ' (Ω.substLifetimes σ) := by
  intro i x root' S ℓ α₀' α' τ0' τp' w' X a' hb hr hle hsub hexp hl hc
  rw [Env.bindings_substLifetimes, List.getElem?_map] at hb
  obtain ⟨⟨b, root⟩, hb₀, he⟩ := Option.map_eq_some_iff.mp hb
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  have hM := Value.nodeMap_substLifetimes_tuD (D := D) σ
  have hH := Value.nodeHeads_substLifetimes_tuD σ
  obtain ⟨m, hrm, hm⟩ := hM.read_back hr
  obtain ⟨ℓ₀, α₀, α, τ0, τp, w, rfl⟩ : ∃ ℓ₀ α₀ α τ0 τp w, m = .mutBorrow ℓ₀ α₀ α τ0 τp w := by
    cases m with
    | mutBorrow => exact ⟨_, _, _, _, _, _, rfl⟩
    | bot o τ => cases o <;> simp [Value.substLifetimes] at hm
    | _ => simp [Value.substLifetimes] at hm
  simp only [Value.substLifetimes, Value.mutBorrow.injEq] at hm
  obtain ⟨-, rfl, rfl, -, rfl, rfl⟩ := hm
  have hlen : (Ω.substLifetimes σ).curFrame.bindings.length = Ω.curFrame.bindings.length := by
    rw [Env.curFrame_bindings_substLifetimes, List.length_map]
  have hsub₀ : Env.PromiseSubject Γ Ω i α₀ α := by
    rcases hsub with (hh | ⟨b', hb', hh⟩) | ⟨hi, (⟨hl', hf⟩ | ⟨b', hb', hl', hf⟩)⟩
    · exact .inl (.inl (hhid α₀ hh))
    · obtain ⟨b₀, rfl, rfl⟩ := Option.map_eq_some_iff.mp hb'
      exact .inl (.inr ⟨b₀, rfl, hhid b₀ hh⟩)
    · exact .inr ⟨hlen ▸ hi, .inl ⟨hlive α₀ hl', hfz α₀ hf⟩⟩
    · obtain ⟨b₀, rfl, rfl⟩ := Option.map_eq_some_iff.mp hb'
      exact .inr ⟨hlen ▸ hi, .inr ⟨b₀, rfl, hlive b₀ hl', hfz b₀ hf⟩⟩
  have hexp₀ : root.ExposedMB D S :=
    ⟨(hM.spine_iff).mp hexp.1, fun hbb => hexp.2.1 (hbb.map_tuD hM hH),
      fun ha => hexp.2.2 (ha.map_tuD hM hH)⟩
  obtain ⟨X₀, a, hl₀, rfl, rfl⟩ : ∃ X₀ a, w.LandSubjectAt X₀ a ∧ a' = σ a ∧ X₀ = X := by
    obtain ⟨m', hrm', hm'⟩ := Value.LandSubjectAt.split_tuD hl
    obtain ⟨n, hrn, rfl⟩ := hM.read_back hrm'
    rcases hm' with hm' | hm'
    · obtain ⟨a, hn, rfl⟩ := hH.loanB n a' hm'
      exact ⟨X, a, .inl (Value.HardLoanAt.of_read_tuD hrn hn), rfl, rfl⟩
    · obtain ⟨m'', hm'', hs⟩ := Value.softLoanAt_iff.mp hm'
      obtain rfl := Read.det hm'' (.base rfl rfl)
      obtain ⟨a, hn, rfl⟩ := Value.softNode_substLifetimes_back hs
      exact ⟨X, a, .inr (Value.softLoanAt_iff.mpr ⟨n, hrn, hn⟩), rfl, rfl⟩
  have hc₀ : a ∈ Ω.hidden ∨ a ∉ Γ.frozen := by
    rcases hc with hh | hf
    · exact .inl (hhid a hh)
    · exact .inr (hfz a hf)
  rcases h i x root S ℓ₀ α₀ α τ0 τp w X₀ a hb₀ hrm (hlen ▸ hle) hsub₀ hexp₀ hl₀ hc₀ with
    ⟨S₁, S₂, B, rfl, hst⟩ | hns | hbb | harl | hfc
  · obtain ⟨B', hB'⟩ := hM.tBot B
    have h' := hst.map_tuD hM
    rw [hB'] at h'
    exact .inl ⟨S₁, S₂, B', rfl, h'⟩
  · exact .inr (.inl fun hs => hns ((hM.spine_iff).mp hs))
  · exact .inr (.inr (.inl (hbb.map_tuD hM hH)))
  · exact .inr (.inr (.inr (.inl (harl.map_tuD hM hH))))
  · exact .inr (.inr (.inr (.inr (hfc.map_tuD hM hH fun _ _ hη => Env.chain_substLifetimes_of hη))))

/-- **The stored landing clauses across a lifetime substitution compatible with `Γ`** separating
    the hidden lifetimes (round m98I; replaces the deleted old kits `Env.SimKitP3.substLifetimes` /
    `Env.SimKitPL.substLifetimes`, which read the old clauses through the temporary bridge, at the
    `hp3f` / `hplf` arguments of `Env.SimInvariant.substLifetimes` and its instances). -/
theorem Env.SimInvariant.outerSubstLifetimes_m98I {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} (σ : Lifetime → Lifetime) (hcompat : LftSubstCompat σ Γ)
    (hinv : Env.SimInvariant D Δ Γ [] Ω) (hsepH : LftSubstSep σ Ω.hidden) :
    Env.LoansLandedOuter D (BC.LftCtx.substLifetimes σ Γ) (Env.consAnonList [] (Ω.substLifetimes σ)) ∧
      Env.PromiseLandedOuter D (BC.LftCtx.substLifetimes σ Γ)
        (Env.consAnonList [] (Ω.substLifetimes σ)) := by
  rw [← BC.LftCtx.substLifetimesTight_eq hcompat Γ.frozenLive]
  have hfz : ∀ a ∈ Γ.frozen, σ a ∈ (BC.LftCtx.substLifetimesTight σ Γ).frozen := fun a ha =>
    Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨a, ha, rfl⟩,
      (BC.LftCtx.mem_substSet _ _ _).mpr ⟨⟨a, Γ.frozenLive ha, rfl⟩,
        fun γ hγ => hcompat.live γ a hγ (Γ.frozenLive ha)⟩⟩
  have hhid : ∀ a, σ a ∈ (Ω.substLifetimes σ).hidden → a ∈ Ω.hidden := fun a ha => by
    rw [Env.hidden_substLifetimes, List.mem_map] at ha
    obtain ⟨η, hη, he⟩ := ha
    rw [hsepH η hη a he.symm]
    exact hη
  have hlo : Env.LoansLandedOuter D Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.loansLandedOuter
  have hplo : Env.PromiseLandedOuter D Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.promiseLandedOuter
  refine ⟨by simpa only [Env.consAnonList_nil] using
      hlo.substLifetimes_m98I σ hhid fun a hn hf => hn (hfz a hf),
    by simpa only [Env.consAnonList_nil] using
      hplo.substLifetimes_m98I σ hhid (fun a ha => ((BC.LftCtx.mem_substSet _ _ _).mp ha).2 a rfl)
        (fun a hn hf => hn (hfz a hf))⟩

/-- The loan half of `Env.SimInvariant.outerSubstLifetimes_m98I` (same arguments as the former
    `Env.SimKitP3.substLifetimes`). -/
theorem Env.SimInvariant.outerSubstLoans_m98I {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} (σ : Lifetime → Lifetime) (hcompat : LftSubstCompat σ Γ)
    (hinv : Env.SimInvariant D Δ Γ [] Ω) (hsepH : LftSubstSep σ Ω.hidden) :
    Env.LoansLandedOuter D (BC.LftCtx.substLifetimes σ Γ) (Env.consAnonList [] (Ω.substLifetimes σ)) :=
  (Env.SimInvariant.outerSubstLifetimes_m98I σ hcompat hinv hsepH).1

/-- The promise half of `Env.SimInvariant.outerSubstLifetimes_m98I` (same arguments as the former
    `Env.SimKitPL.substLifetimes`). -/
theorem Env.SimInvariant.outerSubstPromise_m98I {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} (σ : Lifetime → Lifetime) (hcompat : LftSubstCompat σ Γ)
    (hinv : Env.SimInvariant D Δ Γ [] Ω) (hsepH : LftSubstSep σ Ω.hidden) :
    Env.PromiseLandedOuter D (BC.LftCtx.substLifetimes σ Γ)
      (Env.consAnonList [] (Ω.substLifetimes σ)) :=
  (Env.SimInvariant.outerSubstLifetimes_m98I σ hcompat hinv hsepH).2

/-- **A V1 subject of the image of a lifetime substitution is the image of a subject** (round
    m402A): hard and soft loans by the node heads, an RB with a different initial lifetime by its
    image. -/
theorem Value.SubjA_m402A.substBack_m402A (σ : Lifetime → Lifetime) {root : Value}
    {P : PathElems} {α₀ : Lifetime} (hl : (root.substLifetimes σ).SubjA_m402A P α₀) :
    ∃ α₀', root.SubjA_m402A P α₀' ∧ α₀ = σ α₀' := by
  have hM := Value.nodeMap_substLifetimes_tuD (D := BC.DeclCtx.empty) σ
  have hH := Value.nodeHeads_substLifetimes_tuD σ
  rcases hl with hl | hl
  · obtain ⟨m, hrm, hm⟩ := Value.LandSubjectAt.split_tuD hl
    obtain ⟨n, hrn, rfl⟩ := hM.read_back hrm
    rcases hm with hm | hm
    · obtain ⟨α₀', hn, rfl⟩ := hH.loanB n α₀ hm
      exact ⟨α₀', .inl (.inl (Value.HardLoanAt.of_read_tuD hrn hn)), rfl⟩
    · obtain ⟨m', hm', hs⟩ := Value.softLoanAt_iff.mp hm
      obtain rfl := Read.det hm' (.base rfl rfl)
      obtain ⟨α₀', hn, rfl⟩ := Value.softNode_substLifetimes_back hs
      exact ⟨α₀', .inl (.inr (Value.softLoanAt_iff.mpr ⟨n, hrn, hn⟩)), rfl⟩
  · obtain ⟨m, hrm, hm⟩ := hl.split
    obtain ⟨n, hrn, rfl⟩ := hM.read_back hrm
    obtain ⟨res, ℓ, α, τ_p, τs, β₀, β, τ_f_0, τ_f, hn, hne⟩ := hm.nil_cases
    cases n with
    | resBorrow res' ℓ' α₀' α' τ_p' τs' β₀' β' τ_f_0' τ_f' =>
        simp only [Value.substLifetimes, Value.resBorrow.injEq] at hn
        obtain ⟨-, -, rfl, -, -, -, rfl, -, -, -⟩ := hn
        refine ⟨α₀', .inr ⟨res', ℓ', α', τ_p', τs', β₀', β', τ_f_0', τ_f', hrn,
          fun he => hne (by rw [he])⟩, rfl⟩
    | bot o τ => cases o with | none | some => simp [Value.substLifetimes] at hn
    | lit | var | tuple | mutLoan | mutBorrow | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow
    | pinnedMutBorrow | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow
    | activatedResBorrow | cyclicResBorrow | resLoan | activatedResLoan
    | cyclicResLoan | box | adt | fnPtr | ifThenElse | variants => simp [Value.substLifetimes] at hn

/-- **`outer_nf_syn` across a lifetime substitution** (round m354A; the syntactic twin of
    `Env.LoansLandedOuter.substLifetimes_m98I`) whose non-frozen image lifetimes come from
    non-frozen ones: a subject of the image is the image of one, and the substitution keeps folded
    spines, activated contents and maps the hiding-chain folds (the anchor chains map). -/
theorem Env.OuterNFSyn_m349I.substLifetimes_m354A {Γ Γ' : BC.LftCtx} {Ω : Env}
    (σ : Lifetime → Lifetime) (h : Env.OuterNFSyn_m349I Γ Ω)
    (hfz : ∀ a, σ a ∉ Γ'.frozen → a ∉ Γ.frozen) :
    Env.OuterNFSyn_m349I Γ' (Ω.substLifetimes σ) := by
  intro i x root' P α₀ hle hb hsub
  rw [Env.bindings_substLifetimes, List.getElem?_map] at hb
  obtain ⟨⟨b, root⟩, hb₀, he⟩ := Option.map_eq_some_iff.mp hb
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  have hM := Value.nodeMap_substLifetimes_tuD (D := BC.DeclCtx.empty) σ
  have hH := Value.nodeHeads_substLifetimes_tuD σ
  have hle₀ : Ω.curFrame.bindings.length ≤ i := by
    rwa [Env.curFrame_bindings_substLifetimes, List.length_map] at hle
  have hsub₀ : ∃ α₀', α₀ = σ α₀' ∧
      ((root.LandSubjectAt P α₀' ∧ α₀' ∉ Γ.frozen) ∨
        (root.RbNeAt_m402A P α₀' ∧ α₀' ∉ Γ.frozen ∧ α₀' ∉ Env.frz Γ Ω)) := by
    rcases hsub with ⟨hl, hf⟩ | ⟨hrb, hf, hfrz⟩
    · obtain ⟨m, hrm, hm⟩ := Value.LandSubjectAt.split_tuD hl
      obtain ⟨n, hrn, rfl⟩ := hM.read_back hrm
      rcases hm with hm | hm
      · obtain ⟨α₀', hn, rfl⟩ := hH.loanB n α₀ hm
        exact ⟨α₀', rfl, .inl ⟨.inl (Value.HardLoanAt.of_read_tuD hrn hn), hfz α₀' hf⟩⟩
      · obtain ⟨m', hm', hs⟩ := Value.softLoanAt_iff.mp hm
        obtain rfl := Read.det hm' (.base rfl rfl)
        obtain ⟨α₀', hn, rfl⟩ := Value.softNode_substLifetimes_back hs
        exact ⟨α₀', rfl, .inl ⟨.inr (Value.softLoanAt_iff.mpr ⟨n, hrn, hn⟩), hfz α₀' hf⟩⟩
    · obtain ⟨m, hrm, hm⟩ := hrb.split
      obtain ⟨n, hrn, rfl⟩ := hM.read_back hrm
      obtain ⟨res, ℓ, α, τ_p, τs, β₀, β, τ_f_0, τ_f, hn, hne⟩ := hm.nil_cases
      cases n with
      | resBorrow res' ℓ' α₀' α' τ_p' τs' β₀' β' τ_f_0' τ_f' =>
          simp only [Value.substLifetimes, Value.resBorrow.injEq] at hn
          obtain ⟨-, -, rfl, -, -, -, rfl, -, -, -⟩ := hn
          refine ⟨α₀', rfl, .inr ⟨⟨res', ℓ', α', τ_p', τs', β₀', β', τ_f_0', τ_f', hrn,
            fun he => hne (by rw [he])⟩, hfz α₀' hf, fun hfr => hfrz ?_⟩⟩
          exact Env.reach_substLifetimes_of
            (fun b hb => by by_contra h'; exact hfz b h' hb) hfr
      | bot o τ => cases o with | none | some => simp [Value.substLifetimes] at hn
      | lit | var | tuple | mutLoan | mutBorrow | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow
      | pinnedMutBorrow | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow
      | activatedResBorrow | cyclicResBorrow | resLoan | activatedResLoan
      | cyclicResLoan | box | adt | fnPtr | ifThenElse | variants => simp [Value.substLifetimes] at hn
  obtain ⟨α₀', rfl, hsub₀⟩ := hsub₀
  rcases h i x root P α₀' hle₀ hb₀ hsub₀ with hns | hfc
  · exact .inl fun hs => hns (hM.spine_iff.mp hs)
  · exact .inr (hfc.map_tuD hM hH fun _ _ hη => Env.chain_substLifetimes_of hη)

/-- **`outer_nf_syn` at the image of a lifetime substitution** (round m354A; same arguments as
    `Env.SimInvariant.outerSubstLoans_m98I` but the separation of the hidden lifetimes, which the
    syntactic clause does not need). -/
theorem Env.SimInvariant.outerNFSynSubst_m354A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} (σ : Lifetime → Lifetime) (hcompat : LftSubstCompat σ Γ)
    (hinv : Env.SimInvariant D Δ Γ [] Ω) :
    Env.OuterNFSyn_m349I (BC.LftCtx.substLifetimes σ Γ)
      (Env.consAnonList [] (Ω.substLifetimes σ)) := by
  rw [← BC.LftCtx.substLifetimesTight_eq hcompat Γ.frozenLive, Env.consAnonList_nil]
  have hfz : ∀ a ∈ Γ.frozen, σ a ∈ (BC.LftCtx.substLifetimesTight σ Γ).frozen := fun a ha =>
    Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨a, ha, rfl⟩,
      (BC.LftCtx.mem_substSet _ _ _).mpr ⟨⟨a, Γ.frozenLive ha, rfl⟩,
        fun γ hγ => hcompat.live γ a hγ (Γ.frozenLive ha)⟩⟩
  exact hinv.outerNFSyn_nil_m354A.substLifetimes_m354A σ fun a hn hf => hn (hfz a hf)

/-- **`outer_mb_syn` at the image of a lifetime substitution** (round m367B; the borrow twin of
    `Env.OuterNFSyn_m349I.substLifetimes_m354A`): a subject of the image is the image of a subject
    (`Value.NodeMapTuD.mbB`, `Value.NodeHeadsTuD.mbHead`); its class pulls back by `hfz` (frozen)
    and `hfzz` (frozen-reached). -/
theorem Env.OuterMbSyn_m353I.substLifetimes_m367B {Γ Γ' : BC.LftCtx} {Ω : Env}
    (σ : Lifetime → Lifetime) (h : Env.OuterMbSyn_m353I Γ Ω)
    (hfz : ∀ a, σ a ∉ Γ'.frozen → a ∉ Γ.frozen)
    (hfzz : ∀ a, σ a ∉ Env.frz Γ' (Ω.substLifetimes σ) → a ∉ Env.frz Γ Ω) :
    Env.OuterMbSyn_m353I Γ' (Ω.substLifetimes σ) := by
  intro i x root' P ℓ α₀ α τ_p_0 τ_p w hle hb hr
  rw [Env.bindings_substLifetimes, List.getElem?_map] at hb
  obtain ⟨⟨b, root⟩, hb₀, he⟩ := Option.map_eq_some_iff.mp hb
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  have hM := Value.nodeMap_substLifetimes_tuD (D := BC.DeclCtx.empty) σ
  have hH := Value.nodeHeads_substLifetimes_tuD σ
  obtain ⟨n, hrn, hn⟩ := hM.read_back hr
  obtain ⟨ℓ', α₀', α', p0', p', w', rfl⟩ := hM.mbB n ℓ α₀ α τ_p_0 τ_p w hn
  obtain ⟨ℓ'', p0'', p'', he⟩ := hH.mbHead ℓ' α₀' α' p0' p' w'
  rw [he] at hn
  simp only [Value.mutBorrow.injEq] at hn
  have hα : α₀ = σ α₀' := hn.2.1.symm
  have hαv : α = α'.map σ := hn.2.2.1.symm
  subst hα
  have hle₀ : Ω.curFrame.bindings.length ≤ i := by
    rwa [Env.curFrame_bindings_substLifetimes, List.length_map] at hle
  have h' := h i x root P ℓ' α₀' α' p0' p' w' hle₀ hb₀ hrn
  refine ⟨fun hf hfrz => ?_, fun a ha hf hfrz => ?_⟩
  · rcases h'.1 (hfz α₀' hf) (hfzz α₀' hfrz) with hns | hfc
    · exact .inl fun hs => hns (hM.spine_iff.mp hs)
    · exact .inr (hfc.map_tuD hM hH fun _ _ hη => Env.chain_substLifetimes_of hη)
  · rw [hαv] at ha
    obtain ⟨a', ha', rfl⟩ := Option.map_eq_some_iff.mp ha
    rcases h'.2 a' ha' (hfz a' hf) (hfzz a' hfrz) with hns | hfc
    · exact .inl fun hs => hns (hM.spine_iff.mp hs)
    · exact .inr (hfc.map_tuD hM hH fun _ _ hη => Env.chain_substLifetimes_of hη)

/-- **`outer_mb_syn` at the image of a lifetime substitution** (round m367B; the borrow twin of
    `Env.SimInvariant.outerNFSynSubst_m354A`): the frozen lifetimes and the frozen-reached ones map
    into their images (`Env.frz_substLifetimes_of`). -/
theorem Env.SimInvariant.outerMbSynSubst_m367B {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} (σ : Lifetime → Lifetime) (hcompat : LftSubstCompat σ Γ)
    (hinv : Env.SimInvariant D Δ Γ [] Ω) :
    Env.OuterMbSyn_m353I (BC.LftCtx.substLifetimes σ Γ)
      (Env.consAnonList [] (Ω.substLifetimes σ)) := by
  rw [← BC.LftCtx.substLifetimesTight_eq hcompat Γ.frozenLive, Env.consAnonList_nil]
  have hfz : ∀ a ∈ Γ.frozen, σ a ∈ (BC.LftCtx.substLifetimesTight σ Γ).frozen := fun a ha =>
    Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨a, ha, rfl⟩,
      (BC.LftCtx.mem_substSet _ _ _).mpr ⟨⟨a, Γ.frozenLive ha, rfl⟩,
        fun γ hγ => hcompat.live γ a hγ (Γ.frozenLive ha)⟩⟩
  exact hinv.outerMbSyn_nil_m367B.substLifetimes_m367B σ (fun a hn hf => hn (hfz a hf))
    fun a hn hz => hn (Env.frz_substLifetimes_of hfz hz)

/-! ### Normalizing a reveal -/

/-- **Reveal normalization.** Before revealing the hidden lifetimes `η⃗` of a value read at
    `π` under BC's fresh names `γ⃗`, Reorg-SubstLifetimes with a permutation `ρ` mapping `η⃗`
    to `γ⃗` and fixing `lifetimes(Γ)` keeps the context and `sim_inv`; the value then hides
    `γ⃗`, so the reveal is the instance `η⃗ = γ⃗` of its rule, whose renaming is the identity
    (`Env.rename_renameMap_self`). The BC view only changes in its layout annotations, since
    the lifetimes BC sees are valid in `Γ`. -/
theorem reveal_normalize {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    {π : Path} {T : String} {n : Nat} {cons : Bool} {αs : Option AdtHeader}
    {τs : List BC.Ty} {vs : List Value} {ηs γs : List Lifetime} {ζ : Option Lifetime}
    {φ : Bool}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hr : EnvRead Ω π (.adt T n cons αs τs vs ηs ζ φ)) (hηnd : ηs.Nodup)
    (hfresh : BC.Fresh ηs.length γs Γ.lifetimes) (hxb : Env.ExposedSubstBack_m258B D) :
    ∃ ρ : Equiv.Perm Lifetime, Function.Injective ρ ∧ (∀ a ∈ Γ.lifetimes, ρ a = a) ∧
      BC.LftCtx.substLifetimes ρ Γ = Γ ∧ ηs.map ρ = γs ∧
      Reorg D Δ Γ Ω Γ (Ω.substLifetimes ρ) ∧
      Env.SimInvariant D Δ Γ [] (Ω.substLifetimes ρ) ∧
      EnvRead (Ω.substLifetimes ρ) π
        ((Value.adt T n cons αs τs vs ηs ζ φ).substLifetimes ρ) := by
  classical
  obtain ⟨hlenγ, hγnd, hγΓ⟩ := hfresh
  have hcons : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
  have hhw : Env.HiddenWf Γ Ω := hcons ▸ hinv.hiddenWf
  have hηΓ : ∀ η ∈ ηs, η ∉ Γ.lifetimes := by
    intro η hη hΓ
    have hh : η ∈ Ω.hidden := hr.hidden_subset η (by simp [Value.hidden, hη])
    have hm : η ∈ Ω.hidden.toFinset ∩ Γ.lifetimes :=
      Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hh, hΓ⟩
    rw [hhw.2.1] at hm
    exact Finset.notMem_empty η hm
  have hγΓ' : ∀ γ ∈ γs, γ ∉ Γ.lifetimes := by
    intro γ hγ hΓ
    have hm : γ ∈ γs.toFinset ∩ Γ.lifetimes :=
      Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hγ, hΓ⟩
    rw [hγΓ] at hm
    exact Finset.notMem_empty γ hm
  have hlen : ηs.length = γs.length := hlenγ.symm
  let S : Finset Lifetime := ηs.toFinset ∪ Γ.lifetimes
  have himg : ∀ x ∈ ηs, ∃ k, ∃ hk : k < ηs.length, ηs[k] = x ∧
      renameMap ηs γs x = γs[k]'(hlen ▸ hk) := by
    intro x hx
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
    exact ⟨k, hk, rfl, renameMap_getElem hηnd hlen k hk (hlen ▸ hk)⟩
  have hinjS : Function.Injective (fun s : {s // s ∈ S} => renameMap ηs γs s.val) := by
    rintro ⟨x, hxS⟩ ⟨y, hyS⟩ hxy
    simp only at hxy
    apply Subtype.ext
    simp only
    by_cases hx : x ∈ ηs
    · obtain ⟨i, hi, rfl, hxi⟩ := himg x hx
      by_cases hy : y ∈ ηs
      · obtain ⟨j, hj, rfl, hyj⟩ := himg y hy
        rw [hxi, hyj] at hxy
        have := (List.Nodup.getElem_inj_iff hγnd).mp hxy
        subst this
        rfl
      · rw [hxi, renameMap_of_not_mem hy] at hxy
        have hyΓ : y ∈ Γ.lifetimes := by
          rcases Finset.mem_union.mp hyS with h | h
          · exact (hy (List.mem_toFinset.mp h)).elim
          · exact h
        exact (hγΓ' _ (List.getElem_mem _) (hxy ▸ hyΓ)).elim
    · by_cases hy : y ∈ ηs
      · obtain ⟨j, hj, rfl, hyj⟩ := himg y hy
        rw [hyj, renameMap_of_not_mem hx] at hxy
        have hxΓ : x ∈ Γ.lifetimes := by
          rcases Finset.mem_union.mp hxS with h | h
          · exact (hx (List.mem_toFinset.mp h)).elim
          · exact h
        exact (hγΓ' _ (List.getElem_mem _) (hxy ▸ hxΓ)).elim
      · rwa [renameMap_of_not_mem hx, renameMap_of_not_mem hy] at hxy
  obtain ⟨ρ, hρ⟩ := Equiv.Perm.exists_extending_pair
    (fun s : {s // s ∈ S} => (s : Lifetime)) (fun s => renameMap ηs γs s.val)
    Subtype.val_injective hinjS
  have hρS : ∀ x ∈ S, ρ x = renameMap ηs γs x := fun x hx => hρ ⟨x, hx⟩
  have hΓfix : ∀ a ∈ Γ.lifetimes, ρ a = a := by
    intro a ha
    rw [hρS a (Finset.mem_union_right _ ha)]
    exact renameMap_of_not_mem (fun h => hηΓ a h ha)
  have hfrozen : ∀ a ∈ Γ.frozen, ρ a = a := fun a ha =>
    hΓfix a (by simp [BC.LftCtx.lifetimes, ha])
  have hΓ : BC.LftCtx.substLifetimes ρ Γ = Γ := BC.LftCtx.substLifetimes_eq_self ρ hΓfix
  /- The stored landing clauses: a hidden image lifetime comes from a hidden one (`ρ` injective). -/
  have hkits := Env.SimInvariant.outerSubstLifetimes_m98I ρ (.of_injective ρ.injective) hinv
    (.of_injective ρ.injective _)
  have hinv₁ := hinv.substLifetimes_of_injective ρ ρ.injective hfrozen hxb (hp3f := fun _ => hkits.1)
    (hplf := fun _ => hkits.2)
    (hnff := fun _ => Env.SimInvariant.outerNFSynSubst_m354A ρ (.of_injective ρ.injective) hinv)
    (hmbf := fun _ => Env.SimInvariant.outerMbSynSubst_m367B ρ (.of_injective ρ.injective) hinv)
  rw [hΓ] at hinv₁
  have hmap : ηs.map ρ = γs := by
    apply List.ext_getElem (by simp [hlen])
    intro k hk hk'
    rw [List.getElem_map, hρS _ (Finset.mem_union_left _ (List.mem_toFinset.mpr
      (List.getElem_mem _)))]
    exact renameMap_getElem hηnd hlen k (by simpa using hk) hk'
  exact ⟨ρ, ρ.injective, hΓfix, hΓ, hmap,
    .single (DirectReorg.substLifetimes ρ.injective hfrozen hΓ rfl), hinv₁,
    EnvRead.substLifetimes ρ hr⟩

/-- **Reorg-Unfold with identity renaming.** A folded structure that hides lifetimes `γ⃗` unknown
    to `Γ` (after the normalization of `reveal_normalize`) is unfolded by LLBCα Reorg-Unfold with
    `η⃗ = γ⃗`, whose renaming is the identity: the write of the constructor application with the
    same fields, at the same path, in the context `Γ ∪ {γ⃗, ∅}`. -/
theorem unfold_step {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    {p : BC.Place} {π : Path} {T : String} {T_d : BC.TypeDecl}
    {αs : List (Option Lifetime)} {θ₀ : BC.Ty} {τs : List BC.Ty} {υs : List Value}
    {γs : List Lifetime} {φ : Bool}
    (hpl : Place Γ Ω p .mut (.adt T 0 false (some (αs, θ₀)) τs υs γs none φ) π)
    (hT : D.HasTypeDecl T T_d) (hone : T_d.constructors.length = 1) (hnd : γs.Nodup)
    (hγΓ : ∀ γ ∈ γs, γ ∉ Γ.lifetimes)
    (hw : EnvWrite Ω π (.adt T 0 true none τs υs [] none false) Ω') :
    DirectReorg D Δ Γ Ω
      (extendUp Γ γs (Ω.upConstraints.filter (fun c => c.shorter ∈ γs.toFinset)))
      (Ω'.withUp (Ω.upConstraints \ Ω.upConstraints.filter (fun c => c.shorter ∈ γs.toFinset))) := by
  have hw' : EnvWrite (Ω.rename (renameMap γs γs)) π
      (.adt T 0 true none τs (υs.map (Value.rename (renameMap γs γs))) [] none false) Ω' := by
    rw [Env.rename_renameMap_self, Values.rename_renameMap_self]
    exact hw
  have hUeq : (Ω.rename (renameMap γs γs)).upConstraints = Ω.upConstraints := by
    rw [Env.rename_renameMap_self]
  exact .unfold hpl (.emptyDead rfl) hT hone (fresh_self hnd hγΓ) rfl
    (by rw [hUeq]) rfl hw' (by rw [hUeq])

end BorrowCheck.LLBCA
