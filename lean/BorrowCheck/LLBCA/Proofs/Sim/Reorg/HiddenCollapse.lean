module

public import BorrowCheck.BC.Proofs.SubtypingCollapse
public import BorrowCheck.BC.Proofs.LayoutEquivalentSubtyping
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.RevealCoverHctx
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.UnfoldSubtype

/-!
# Collapsing the hidden lifetimes of `Γ^Ω` onto their anchor roots

Proof-only (`reports/bc3-assess-reflect.md`, Q1 and Q3 step 6). When the hidden list of `Ω` is
duplicate-free, every hidden lifetime has at most one kept anchor pair in `Γ^Ω`
(`Env.fold_unique`). Sending each lifetime to the root of its anchor chain (`anchorRoot`) is
then a collapse morphism `Γ^Ω → Γ ∪ {γ⃗, ∅}` for any hidden `γ⃗` that no kept pair enters
(`Env.hctx_collapse_lftMorph`). Through `BC.SubtypeM.collapse` it reflects BC subtyping between
values whose non-layout lifetimes are fixed by the collapse (`BC.Subtype.hctx_reflect_extend`).
That is the `Γ^Ω` twin of `BC.Subtype.hctx_reflect_extend`, which `Reorg/Step` uses to move
the field typing of a revealed fold to BC's context.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftMorph)

namespace HiddenCollapse

open Classical in
/-- The eventual fixed point of the `p`-orbit of `x`, or `x₀` when the orbit has none. -/
noncomputable def root {α : Type} (p : α → α) (x₀ : α) (x : α) : α :=
  if h : ∃ k, p (p^[k] x) = p^[k] x then p^[Classical.choose h] x else x₀

theorem fixed_iterate {α : Type} {p : α → α} {y : α} (h : p y = y) : ∀ n, p^[n] y = y
  | 0 => rfl
  | n + 1 => by rw [Function.iterate_succ_apply, h, fixed_iterate h n]

theorem orbit_fixed_unique {α : Type} {p : α → α} {x : α} {a b : Nat}
    (ha : p (p^[a] x) = p^[a] x) (hb : p (p^[b] x) = p^[b] x) : p^[a] x = p^[b] x := by
  rcases Nat.le_total a b with hab | hab
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    rw [Nat.add_comm, Function.iterate_add_apply, fixed_iterate ha]
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    rw [Nat.add_comm, Function.iterate_add_apply, fixed_iterate hb]

theorem root_of_fixed {α : Type} {p : α → α} {x₀ x : α} (h : p x = x) : root p x₀ x = x := by
  have hex : ∃ k, p (p^[k] x) = p^[k] x := ⟨0, h⟩
  rw [root, dif_pos hex]
  exact orbit_fixed_unique (Classical.choose_spec hex) (b := 0) h

theorem root_edge {α : Type} {p : α → α} {x₀ η : α} : root p x₀ (p η) = root p x₀ η := by
  by_cases hη : ∃ k, p (p^[k] η) = p^[k] η
  · have hζ : ∃ k, p (p^[k] (p η)) = p^[k] (p η) := by
      obtain ⟨k, hk⟩ := hη
      refine ⟨k, ?_⟩
      rw [← Function.iterate_succ_apply, Function.iterate_succ_apply', hk]
      exact hk
    rw [root, dif_pos hζ, root, dif_pos hη, ← Function.iterate_succ_apply]
    exact orbit_fixed_unique
      (by rw [Function.iterate_succ_apply]; exact Classical.choose_spec hζ)
      (Classical.choose_spec hη)
  · have hζ : ¬ ∃ k, p (p^[k] (p η)) = p^[k] (p η) := by
      rintro ⟨k, hk⟩
      exact hη ⟨k + 1, by rw [Function.iterate_succ_apply]; exact hk⟩
    rw [root, dif_neg hζ, root, dif_neg hη]

end HiddenCollapse

open HiddenCollapse

/-- Renaming symbols does not change the non-layout lifetimes of a value. -/
theorem BC.Ty.lifetimes_substSymbols (σ : SymbolicId → SymbolicId) (v : BC.Ty) :
    (v.substSymbolicIds σ).lifetimes = v.lifetimes := by
  have hlist : ∀ τs : List BC.Ty,
      (∀ τ ∈ τs, (τ.substSymbolicIds σ).lifetimes = τ.lifetimes) →
      (τs.map (BC.Ty.substSymbolicIds σ)).foldl (fun acc τ => acc ∪ τ.lifetimes) ∅ =
        τs.foldl (fun acc τ => acc ∪ τ.lifetimes) ∅ := by
    intro τs ih
    rw [List.foldl_map]
    exact List.foldl_ext _ _ _ (fun acc τ hτ => by rw [ih τ hτ])
  induction v using BC.Ty.induct with
  | lit => simp only [BC.Ty.substSymbolicIds]
  | var => simp only [BC.Ty.substSymbolicIds]
  | tuple vs ih => simp only [BC.Ty.substSymbolicIds, BC.Ty.lifetimes, hlist vs ih]
  | mutBorrow α p c ihp ihc => simp only [BC.Ty.substSymbolicIds, BC.Ty.lifetimes, ihp, ihc]
  | shrBorrow α v ih => simp only [BC.Ty.substSymbolicIds, BC.Ty.lifetimes, ih]
  | mutLoan α v ih => simp only [BC.Ty.substSymbolicIds, BC.Ty.lifetimes, ih]
  | shrLoan α v ih => simp only [BC.Ty.substSymbolicIds, BC.Ty.lifetimes, ih]
  | resBorrow α p β f ihp ihf =>
      simp only [BC.Ty.substSymbolicIds, BC.Ty.lifetimes, ihp, ihf]
  | resLoan α p c β f ihp ihc ihf =>
      simp only [BC.Ty.substSymbolicIds, BC.Ty.lifetimes, ihp, ihc, ihf]
  | box v ih => simp only [BC.Ty.substSymbolicIds, BC.Ty.lifetimes, ih]
  | adt T αs vs ih => simp only [BC.Ty.substSymbolicIds, BC.Ty.lifetimes, hlist vs ih]
  | cons T n ts vs iht ihv =>
      simp only [BC.Ty.substSymbolicIds, BC.Ty.lifetimes, hlist vs ihv]
  | bot v _ => simp only [BC.Ty.substSymbolicIds, BC.Ty.lifetimes]
  | fnPtr n C τs τ ihs ih =>
      simp only [BC.Ty.substSymbolicIds, BC.Ty.lifetimes, hlist τs ihs, ih]
  | symbolic s l => simp only [BC.Ty.substSymbolicIds, BC.Ty.lifetimes]
  | ifThenElse s a b iha ihb =>
      simp only [BC.Ty.substSymbolicIds, BC.Ty.lifetimes, iha, ihb]
  | variants T τs V _ ihV =>
      rw [BC.Ty.substSymbolicIds_variants, BC.Ty.lifetimes_variants, BC.Ty.lifetimes_variants,
        BC.Variants.unionMap_map_optMap]
      exact BC.Variants.unionMap_congr fun υs hυs => hlist υs (ihV υs hυs)

open Classical in
/-- The kept anchor of `η` in `Γ^Ω`, or `η` itself. -/
noncomputable def Env.anchorParent (Γ : BC.LftCtx) (Ω : Env) (η : Lifetime) : Lifetime :=
  if h : ∃ c ∈ Env.hctxAnchors Γ Ω, c.longer = η then (Classical.choose h).shorter else η

theorem Env.anchorParent_unique {Γ : BC.LftCtx} {Ω : Env} (hnd : Ω.hidden.Nodup)
    {c c' : BC.LftConstraint} (hc : c ∈ Env.hctxAnchors Γ Ω) (hc' : c' ∈ Env.hctxAnchors Γ Ω)
    (he : c.longer = c'.longer) : c.shorter = c'.shorter := by
  obtain ⟨ηs, hf, hη⟩ := Env.mem_anchors.mp (Env.mem_hctxAnchors.mp hc).1
  obtain ⟨ηs', hf', hη'⟩ := Env.mem_anchors.mp (Env.mem_hctxAnchors.mp hc').1
  rw [he] at hη
  have := Env.fold_unique hnd hf hf' hη hη'
  simp only [Prod.mk.injEq, Option.some.injEq] at this
  exact this.2

theorem Env.anchorParent_edge {Γ : BC.LftCtx} {Ω : Env} (hnd : Ω.hidden.Nodup)
    {c : BC.LftConstraint} (hc : c ∈ Env.hctxAnchors Γ Ω) :
    Env.anchorParent Γ Ω c.longer = c.shorter := by
  have h : ∃ c' ∈ Env.hctxAnchors Γ Ω, c'.longer = c.longer := ⟨c, hc, rfl⟩
  rw [Env.anchorParent, dif_pos h]
  obtain ⟨hc', he⟩ := Classical.choose_spec h
  exact Env.anchorParent_unique hnd hc' hc he

/-- A lifetime that no kept anchor pair enters is its own parent. -/
theorem Env.anchorParent_of_not_longer {Γ : BC.LftCtx} {Ω : Env} {x : Lifetime}
    (hx : ∀ c ∈ Env.hctxAnchors Γ Ω, c.longer ≠ x) : Env.anchorParent Γ Ω x = x := by
  have h : ¬ ∃ c ∈ Env.hctxAnchors Γ Ω, c.longer = x := fun ⟨c, hc, he⟩ => hx c hc he
  rw [Env.anchorParent, dif_neg h]

theorem Env.anchorParent_fix {Γ : BC.LftCtx} {Ω : Env} {x : Lifetime} (hx : x ∉ Ω.hidden) :
    Env.anchorParent Γ Ω x = x :=
  Env.anchorParent_of_not_longer fun _ hc he =>
    hx (he ▸ Env.mem_hidden_of_mem_anchors (Env.mem_hctxAnchors.mp hc).1)

/-- The anchor-root collapse: every lifetime to the root of its kept anchor chain. -/
noncomputable def Env.anchorRoot (Γ : BC.LftCtx) (Ω : Env) (x₀ : Lifetime) :
    Lifetime → Lifetime :=
  root (Env.anchorParent Γ Ω) x₀

/-- A lifetime outside `Γ.live` (used as the cycle fallback of `Env.anchorRoot`). -/
def Env.freshOut (Γ : BC.LftCtx) : Lifetime :=
  ⟨String.ofList (List.replicate (Γ.live.sup (fun l => l.name.length) + 1) '#')⟩

theorem Env.freshOut_not_mem (Γ : BC.LftCtx) : Env.freshOut Γ ∉ Γ.live := by
  intro hm
  have hle : (Env.freshOut Γ).name.length ≤ Γ.live.sup (fun l => l.name.length) :=
    Finset.le_sup (f := fun l => l.name.length) hm
  simp only [Env.freshOut, String.length_ofList, List.length_replicate] at hle
  omega

/-- Iterating `Env.anchorParent` either stays at `x` or reaches `x` in `Ω.reach` from the iterate. -/
theorem Env.anchorParent_iterate_mem_reach {Γ : BC.LftCtx} {Ω : Env} :
    ∀ (k : Nat) (x : Lifetime),
      (Env.anchorParent Γ Ω)^[k] x = x ∨ x ∈ Env.reach Ω {(Env.anchorParent Γ Ω)^[k] x}
  | 0, _ => .inl rfl
  | k + 1, x => by
      rw [Function.iterate_succ_apply]
      rcases Env.anchorParent_iterate_mem_reach k (Env.anchorParent Γ Ω x) with he | hr
      · rw [he]
        by_cases h : ∃ c ∈ Env.hctxAnchors Γ Ω, c.longer = x
        · right
          let c := Classical.choose h
          have hc : c ∈ Env.hctxAnchors Γ Ω := (Classical.choose_spec h).1
          have hcl : c.longer = x := (Classical.choose_spec h).2
          have hp : Env.anchorParent Γ Ω x = c.shorter := by
            rw [Env.anchorParent, dif_pos h]
          rw [hp]
          have ha : (c.shorter, x) ∈ Ω.anchors := by
            rw [← hcl]; exact (Env.mem_hctxAnchors.mp hc).1
          exact Env.mem_reach.mpr ⟨c.shorter, Finset.mem_singleton_self _,
            .single ⟨ha, Env.mem_hidden_of_mem_anchors ha⟩⟩
        · left
          rw [Env.anchorParent, dif_neg h]
      · by_cases h : ∃ c ∈ Env.hctxAnchors Γ Ω, c.longer = x
        · right
          let c := Classical.choose h
          have hc : c ∈ Env.hctxAnchors Γ Ω := (Classical.choose_spec h).1
          have hcl : c.longer = x := (Classical.choose_spec h).2
          have hp : Env.anchorParent Γ Ω x = c.shorter := by
            rw [Env.anchorParent, dif_pos h]
          have ha : (c.shorter, x) ∈ Ω.anchors := by
            rw [← hcl]; exact (Env.mem_hctxAnchors.mp hc).1
          obtain ⟨ζ, hζ, ht⟩ := Env.mem_reach.mp hr
          rw [Finset.mem_singleton.mp hζ] at ht
          exact Env.mem_reach.mpr ⟨_, Finset.mem_singleton_self _,
            ht.tail ⟨by rw [hp]; exact ha, Env.mem_hidden_of_mem_anchors ha⟩⟩
        · have hp : Env.anchorParent Γ Ω x = x := by rw [Env.anchorParent, dif_neg h]
          rw [hp] at hr ⊢
          exact .inr hr

/-- If `Env.anchorRoot Γ Ω (Env.freshOut Γ) x ∈ Γ.live` for a hidden `x` (not live in `Γ`),
    then `x` is reachable from that root along anchor edges. -/
theorem Env.anchorRoot_mem_reach {Γ : BC.LftCtx} {Ω : Env}
    (hX : ∀ y ∈ Ω.hidden, y ∉ Γ.live) {x : Lifetime} (hx : x ∈ Ω.hidden)
    (hl : Env.anchorRoot Γ Ω (Env.freshOut Γ) x ∈ Γ.live) :
    x ∈ Env.reach Ω {Env.anchorRoot Γ Ω (Env.freshOut Γ) x} := by
  unfold Env.anchorRoot root at hl ⊢
  by_cases hex : ∃ k, Env.anchorParent Γ Ω ((Env.anchorParent Γ Ω)^[k] x) =
      (Env.anchorParent Γ Ω)^[k] x
  · rw [dif_pos hex] at hl ⊢
    rcases Env.anchorParent_iterate_mem_reach (Γ := Γ) (Ω := Ω) (Classical.choose hex) x with
        he | hr
    · exfalso
      rw [he] at hl
      exact hX x hx hl
    · exact hr
  · rw [dif_neg hex] at hl
    exact absurd hl (Env.freshOut_not_mem Γ)

/-- **The collapse morphism.** A map that fixes the non-hidden lifetimes and identifies the two
    ends of every kept anchor pair sends `Γ^Ω` into any context `Ξ'` with the constraints of `Γ`
    and no live lifetime outside `Γ` and the hidden ones, provided every kept upward constraint
    holds under the map in `Ξ'`. -/
theorem Env.hctx_collapse_lftMorph {Γ Ξ' : BC.LftCtx} {Ω : Env} (ρ : Lifetime → Lifetime)
    (hX : ∀ x ∈ Ω.hidden, x ∉ Γ.live)
    (hc : ∀ k ∈ Γ.constraints, k ∈ Ξ'.constraints)
    (hl : ∀ x, x ∉ Γ.live → x ∉ Ω.hidden → x ∉ Ξ'.live)
    (hfix : ∀ x, x ∉ Ω.hidden → ρ x = x)
    (hedge : ∀ c ∈ Env.hctxAnchors Γ Ω, ρ c.shorter = ρ c.longer)
    (hup : ∀ c ∈ Env.hctxUp Γ Ω, BC.LftLe Ξ' (some (ρ c.shorter)) (some (ρ c.longer))) :
    LftMorph (Option.map ρ) (Env.hctx Γ Ω) Ξ' := by
  refine ⟨fun k hk => ?_, fun x hx => ?_, rfl, ?_⟩
  · rcases Env.mem_hctx_constraints.mp hk with hk | ⟨hk, hs⟩ | ⟨hk, hs, hl', hnh⟩
    · have hs : ρ k.shorter = k.shorter := hfix _ fun hm => hX _ hm (Γ.liveValid k hk).1
      have hl : ρ k.longer = k.longer := hfix _ fun hm => hX _ hm (Γ.liveValid k hk).2
      simp only [Option.map_some, hs, hl]
      exact .assum (hc k hk)
    · simp only [Option.map_some]
      rw [hedge k (Env.mem_hctxAnchors.mpr ⟨hk, hs⟩)]
      exact .reflOld rfl
    · simp only [Option.map_some]
      exact hup k (Env.mem_hctxUp.mpr ⟨hk, hs, hl', hnh⟩)
  · have hxΓ : x ∉ Γ.live := fun h => hx (Finset.mem_union_left _ h)
    have hxH : x ∉ Ω.hidden := fun h => hx (Finset.mem_union_right _ (List.mem_toFinset.mpr h))
    simp only [Option.map_some, hfix x hxH]
    exact .dead rfl (hl x hxΓ hxH)
  · refine ⟨Ω.hidden.toFinset ∪ Ω.hidden.toFinset.image ρ, fun x hx => ⟨?_, ?_⟩⟩
    · have hxH : x ∉ Ω.hidden := fun h => hx (Finset.mem_union_left _ (List.mem_toFinset.mpr h))
      simp only [Option.map_some, hfix x hxH]
    · intro a ha
      rcases a with _ | y
      · simp at ha
      · simp only [Option.map_some, Option.some.injEq] at ha
        by_cases hy : y ∈ Ω.hidden
        · exact absurd (Finset.mem_union_right _ (Finset.mem_image.mpr
            ⟨y, List.mem_toFinset.mpr hy, ha⟩)) hx
        · rw [hfix y hy] at ha; rw [ha]

/-- **The `Γ^Ω` reflection to `Γ ∪ {γ⃗, ∅}`**.
    With a duplicate-free hidden list, a regular subtyping in `Γ^Ω` between well-formed values
    whose hidden non-layout lifetimes lie in `γ⃗` holds in `Γ ∪ {γ⃗, ∅}`, when `γ⃗` is hidden and no
    kept anchor pair enters it: collapse onto the anchor roots (`BC.SubtypeM.collapse`), which
    fixes `γ⃗` and the endpoints' non-layout lifetimes, then undo the collapse on the layout
    annotations (`BC.Ty.layoutEquivalent_substLifetimes_agree`). -/
theorem BC.Subtype.hctx_reflect_extend {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} {γs : List Lifetime} (hD : D.WellFormed) (hnd : Ω.hidden.Nodup)
    (hX : ∀ x ∈ Ω.hidden, x ∉ Γ.live) (hγh : ∀ a ∈ γs, a ∈ Ω.hidden)
    (hγ : ∀ c ∈ Env.hctxAnchors Γ Ω, c.longer ∉ γs)
    (hup : ∀ c ∈ Env.hctxUp Γ Ω,
      BC.LftLe (Γ.extend γs [])
        (some (Env.anchorRoot Γ Ω (Env.freshOut Γ) c.shorter))
        (some (Env.anchorRoot Γ Ω (Env.freshOut Γ) c.longer)))
    {τ₀ τ₁ : BC.Ty}
    (h₀ : ∀ x ∈ τ₀.lifetimes, x ∈ Ω.hidden → x ∈ γs)
    (h₁ : ∀ x ∈ τ₁.lifetimes, x ∈ Ω.hidden → x ∈ γs)
    (hw₀ : τ₀.WellFormed D Δ) (hw₁ : τ₁.WellFormed D Δ)
    (h : BC.Subtype D Δ (Env.hctx Γ Ω) ∅ τ₀ τ₁) :
    BC.Subtype D Δ (Γ.extend γs []) ∅ τ₀ τ₁ := by
  set ρ := Env.anchorRoot Γ Ω (Env.freshOut Γ)
  have hfix : ∀ x, x ∉ Ω.hidden → ρ x = x := fun x hx =>
    root_of_fixed (Env.anchorParent_fix hx)
  have hfixγ : ∀ x ∈ γs, ρ x = x := fun x hx =>
    root_of_fixed (Env.anchorParent_of_not_longer fun c hc he => hγ c hc (he ▸ hx))
  have hedge : ∀ c ∈ Env.hctxAnchors Γ Ω, ρ c.shorter = ρ c.longer := fun c hc => by
    change root _ _ _ = root _ _ _
    rw [← Env.anchorParent_edge hnd hc, root_edge]
  have hm : LftMorph (Option.map ρ) (Env.hctx Γ Ω) (Γ.extend γs []) :=
    Env.hctx_collapse_lftMorph ρ hX
      (fun k hk => BC.LftCtx.mem_extend_nil_constraints.mpr hk)
      (fun x hxΓ hxH hl => by
        rcases (BC.LftCtx.extend_nil_live Γ γs x).1 hl with h | h
        · exact hxΓ h
        · exact hxH (hγh x h))
      hfix hedge hup
  have hfix₀ : ∀ a ∈ τ₀.lifetimes, ρ a = id a := fun a ha => by
    by_cases hH : a ∈ Ω.hidden
    · exact hfixγ a (h₀ a ha hH)
    · exact hfix a hH
  have hfix₁ : ∀ a ∈ τ₁.lifetimes, ρ a = id a := fun a ha => by
    by_cases hH : a ∈ Ω.hidden
    · exact hfixγ a (h₁ a ha hH)
    · exact hfix a hH
  have hL₀ := BC.Ty.layoutEquivalent_substLifetimes_agree hD (τ₀.size + 1) τ₀
    (Nat.lt_succ_self _) hw₀.toLayout ρ id hfix₀
  have hL₁ := BC.Ty.layoutEquivalent_substLifetimes_agree hD (τ₁.size + 1) τ₁
    (Nat.lt_succ_self _) hw₁.toLayout ρ id hfix₁
  rw [BC.Ty.substLifetimes_id] at hL₀ hL₁
  have hρw₀ := hw₀.substLifetimes ρ
  have hρw₁ := hw₁.substLifetimes ρ
  have hc := h.collapse hm
  rw [Finset.image_empty] at hc
  have h₀' := (hL₀.subtypeRecCS hD .regular Δ (Γ.extend γs []) ∅ hρw₀.closed hw₀.closed
    hρw₀.toL hw₀.toL).2
  have h₁' := (hL₁.subtypeRecCS hD .regular Δ (Γ.extend γs []) ∅ hρw₁.closed hw₁.closed
    hρw₁.toL hw₁.toL).1
  exact BC.SubtypeM.trans h₀' (BC.SubtypeM.trans hc h₁')

end BorrowCheck.LLBCA

end
