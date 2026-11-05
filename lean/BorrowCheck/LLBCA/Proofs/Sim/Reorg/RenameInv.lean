module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.Substitution
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.Rename
public import BorrowCheck.LLBCA.Proofs.Sim.Core.NamespacePermutation
public import BorrowCheck.BC.Proofs.LftMapTransport
public import BorrowCheck.LLBCA.Proofs.Sim.Move.Moveable
public import BorrowCheck.LLBCA.Proofs.Sim.Paths.Place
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
  Env.bindings_substLifetimes from BorrowCheck.LLBCA.Proofs.Sim.Reorg.Substitution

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

theorem renameBC_id (τ : BC.Value) : renameBC id τ = τ := by
  unfold renameBC
  have h : (Option.map (id : Lifetime → Lifetime)) = fun α => α := funext optMap_id
  rw [h]
  exact BC.Value.mapOptLifetimesNoLayout_id τ

theorem renameBCs_id (τs : List BC.Value) : τs.map (renameBC id) = τs := by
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
  | .deadMutBorrow .. => by simp only [Value.rename, renameBC_id, optMap_id]
  | .cyclicMutLoan .. => by
      simp only [Value.rename, renameBC_id, renameBCs_id, optMap_id, optMap_id_fun,
        Finset.image_id]
  | .cyclicMutBorrow _ _ _ _ _ _ _ v => by
      simp only [Value.rename, renameBC_id, Value.rename_id v, optMap_id, optMap_id_fun,
        Finset.image_id]
  | .pinnedMutBorrow _ _ _ _ _ v => by
      simp only [Value.rename, renameBC_id, Value.rename_id v, id]
  | .virtualMutLoan _ _ v _ _ => by
      simp only [Value.rename, renameBC_id, renameBCs_id, Value.rename_id v, id]
  | .fakeMutLoan _ v => by simp only [Value.rename, Value.rename_id v, optMap_id]
  | .shrLoan _ _ _ v => by simp only [Value.rename, Value.rename_id v, optMap_id]
  | .shrBorrow .. => by simp only [Value.rename, renameBC_id, optMap_id, id]
  | .deadShrBorrow .. => by simp only [Value.rename, renameBC_id, optMap_id]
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
  | .adt _ _ true (some _) _ vs _ _ _ => by
      simp [Value.rename, Values.rename_id vs, renameBCs_id, optMap_id]
  | .adt _ _ false _ _ vs _ _ _ => by
      simp [Value.rename, Values.rename_id vs, renameBCs_id, optMap_id]
  | .bot none _ => by simp only [Value.rename]
  | .bot (some v) _ => by simp only [Value.rename, Value.rename_id v]
  | .fnPtr .. => by simp only [Value.rename, renameBC_id, renameBCs_id]
  | .ifThenElse _ _ v _ _ => by simp only [Value.rename, renameBC_id, Value.rename_id v]

theorem Values.rename_id : ∀ vs : List Value, vs.map (Value.rename id) = vs
  | [] => rfl
  | v :: vs => by rw [List.map_cons, Value.rename_id v, Values.rename_id vs]
end

theorem Env.rename_id (Ω : Env) : Ω.rename id = Ω := by
  obtain ⟨elems⟩ := Ω
  simp only [Env.rename, Env.mk.injEq]
  conv => rhs; rw [← List.map_id elems]
  apply List.map_congr_left
  intro e _
  cases e with
  | binding b v => simp [Value.rename_id]
  | frame => rfl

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
  have hc : LftSubstCompat ρ (Γ.extend Ω.hidden []) := LftSubstCompat.of_injective hinj
  have hev' := PlaceEval.substLifetimes ρ hev
  have hctx : BC.LftCtx.substLifetimesTight ρ (Γ.extend Ω.hidden []) =
      Γ.extend (Ω.substLifetimes ρ).hidden [] := by
    rw [LftSubstCompat.tight_extend_sep (fun c hc => by simp at hc)
      (fun η _ y hy => hinj hy), hc₀.tight_eq, hΓ, Env.hidden_substLifetimes]
    rfl
  rw [hctx] at hev'
  refine .base (by rw [Env.findVarPos_substLifetimes]; exact hpos)
    (by rw [Env.lookup_substLifetimes, hl]; rfl) hev'

/-! ### Normalizing a reveal -/

/-- **Reveal normalization.** Before revealing the hidden lifetimes `η⃗` of a value read at
    `π` under BC's fresh names `γ⃗`, Reorg-SubstLifetimes with a permutation `ρ` mapping `η⃗`
    to `γ⃗` and fixing `lifetimes(Γ)` keeps the context and `sim_inv`; the value then hides
    `γ⃗`, so the reveal is the instance `η⃗ = γ⃗` of its rule, whose renaming is the identity
    (`Env.rename_renameMap_self`). The BC view only changes in its layout annotations, since
    the lifetimes BC sees are valid in `Γ`. -/
theorem reveal_normalize {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    {π : Path} {T : String} {n : Nat} {cons : Bool} {αs : Option (List (Option Lifetime))}
    {τs : List BC.Value} {vs : List Value} {ηs γs : List Lifetime} {ζ : Option Lifetime}
    {φ : Bool}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hr : EnvRead Ω π (.adt T n cons αs τs vs ηs ζ φ)) (hηnd : ηs.Nodup)
    (hfresh : BC.Fresh ηs.length γs Γ.lifetimes) :
    ∃ ρ : Lifetime → Lifetime, Function.Injective ρ ∧ (∀ a ∈ Γ.lifetimes, ρ a = a) ∧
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
  have hinv₁ := hinv.substLifetimes_of_injective ρ ρ.injective hfrozen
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

/-- **Reorg-Unfold with a reveal, reduced to a plain unfold.** After the normalization of
    `reveal_normalize`, LLBCα Reorg-Unfold applies with `η⃗ = γ⃗` (identity renaming): the
    reveal is Reorg-SubstLifetimes followed by the write of the constructor application, with
    the fields of the normalized value, at the same path, in the context `Γ ∪ {γ⃗, ∅}`. -/
theorem unfold_reveal_reduce {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    {p : BC.Place} {π : Path} {T : String} {T_d : BC.TypeDecl}
    {αs : List (Option Lifetime)} {τs : List BC.Value} {υs : List Value}
    {ηs γs : List Lifetime} {φ : Bool}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hpl : Place Γ Ω p .mut (.adt T 0 false (some αs) τs υs ηs none φ) π)
    (hT : D.HasTypeDecl T T_d) (hone : T_d.constructors.length = 1) (hηnd : ηs.Nodup)
    (hfresh : BC.Fresh ηs.length γs Γ.lifetimes) :
    ∃ (ρ : Lifetime → Lifetime) (Ω' : Env),
      Function.Injective ρ ∧ (∀ a ∈ Γ.lifetimes, ρ a = a) ∧ ηs.map ρ = γs ∧
      Env.SimInvariant D Δ Γ [] (Ω.substLifetimes ρ) ∧
      Place Γ (Ω.substLifetimes ρ) p .mut
        (.adt T 0 false (some (αs.map fun α => α.map ρ)) (τs.map (BC.Value.substLifetimes ρ))
          (υs.map (Value.substLifetimes ρ)) γs none φ) π ∧
      EnvWrite (Ω.substLifetimes ρ) π
        (.adt T 0 true none (τs.map (BC.Value.substLifetimes ρ))
          (υs.map (Value.substLifetimes ρ)) [] none false) Ω' ∧
      Reorg D Δ Γ Ω (Γ.extend γs []) Ω' := by
  obtain ⟨ρ, hinj, hΓfix, hΓ, hmap, hr₁, hinv₁, -⟩ :=
    reveal_normalize hinv (place_envRead hpl) hηnd hfresh
  have hpl₁ := Place.substLifetimes_of_injective ρ hinj hΓ hpl
  simp only [Value.substLifetimes, Option.map_some, Option.map_none, hmap] at hpl₁
  have hγΓ : ∀ γ ∈ γs, γ ∉ Γ.lifetimes := by
    intro γ hγ hΓm
    have hm : γ ∈ γs.toFinset ∩ Γ.lifetimes :=
      Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hγ, hΓm⟩
    rw [hfresh.2.2] at hm
    exact Finset.notMem_empty γ hm
  obtain ⟨i, P⟩ := π
  obtain ⟨root, hl, hrd⟩ : ∃ root, (Ω.substLifetimes ρ).lookup i = some root ∧
      Read root P (.adt T 0 false (some (αs.map fun α => α.map ρ))
        (τs.map (BC.Value.substLifetimes ρ)) (υs.map (Value.substLifetimes ρ)) γs none φ) := by
    cases place_envRead hpl₁ with
    | base hl hrd => exact ⟨_, hl, hrd⟩
  obtain ⟨out, hwv⟩ := read_write_exists hrd (.adt T 0 true none
    (τs.map (BC.Value.substLifetimes ρ)) (υs.map (Value.substLifetimes ρ)) [] none false)
  have hw : EnvWrite (Ω.substLifetimes ρ) ⟨i, P⟩ (.adt T 0 true none
      (τs.map (BC.Value.substLifetimes ρ)) (υs.map (Value.substLifetimes ρ)) [] none false)
      ((Ω.substLifetimes ρ).update i out) := .base hl hwv rfl
  have hw' : EnvWrite ((Ω.substLifetimes ρ).rename (renameMap γs γs)) ⟨i, P⟩
      (.adt T 0 true none (τs.map (BC.Value.substLifetimes ρ))
        ((υs.map (Value.substLifetimes ρ)).map (Value.rename (renameMap γs γs))) [] none false)
      ((Ω.substLifetimes ρ).update i out) := by
    rw [Env.rename_renameMap_self, Values.rename_renameMap_self]
    exact hw
  have hun : DirectReorg D Δ Γ (Ω.substLifetimes ρ) (Γ.extend γs [])
      ((Ω.substLifetimes ρ).update i out) :=
    .unfold hpl₁ .empty hT hone (fresh_self hfresh.2.1 hγΓ) rfl rfl hw'
  exact ⟨ρ, _, hinj, hΓfix, hmap, hinv₁, hpl₁, hw, hr₁.tail hun⟩

end BorrowCheck.LLBCA
