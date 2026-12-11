module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.RevealCoverBC
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.PinnedTransport

/-!
# `outer_revealed_covered` from the current state (`reports/bc3-assess-outer-bot.md` §2)

A hard initial lifetime `a` hidden by a binding other than an outer root is live and unconstrained
in `Ξ = Γ ∪ {hidden(Ω), ∅}`. Below a typed container at a visible path of the root, the container's
stored type does not mention `a` (`hidden_wf`), and its content is typed against it; the covered
heads of `RevealCoverBC.lean` descend along the path of a node `u` with hard initial lifetime `a`,
and stop at a forgettable ancestor-or-self of `u`: `u`'s own head mentions `a`.

The descent is stated for a reveal-free set `U` headed by `a` (`BC.LftCtx.RevealFree`,
`reports/bc3-hcs-design-v16.md` §5.11): `Value.headCover_child` and `Value.reveal_descend` need
only that `U` is live and closed upwards, and that no fold on the path hides a member of `U`;
`Value.not_unpacked_of_hard` also needs that no constraint ends at `a`. In
`Γ ∪ {hidden(Ω), ∅}` the set is `{a}` (`BC.LftCtx.LiveFree.revealFree`).
-/

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (HeadCover Cover)

/-- A hidden lifetime is live and unconstrained in `Γ ∪ {hidden(Ω), ∅}`. -/
theorem Env.HiddenWf.liveFree {Γ : BC.LftCtx} {Ω : Env} (hhw : Env.HiddenWf Γ Ω) {a : Lifetime}
    (ha : a ∈ Ω.hidden) : (Γ.extend Ω.hidden []).LiveFree a := by
  refine ⟨(BC.LftCtx.extend_nil_live Γ Ω.hidden a).2 (.inr ha), fun c hc => ?_⟩
  have hc' := BC.LftCtx.mem_extend_nil_constraints.mp hc
  have hv := Γ.liveValid c hc'
  have hn := hhw.not_live a ha
  exact ⟨fun h => hn (h ▸ hv.1), fun h => hn (h ▸ hv.2)⟩

theorem toFree?_coe_list (αs : List (Option Lifetime)) :
    List.map BC.LftVar.toFree?
      (do let a ← αs; pure (BC.LftVar.ofOpt a) : List (Option BC.LftVar)) = αs := by
  induction αs with
  | nil => rfl
  | cons α αs ih => simp_all [List.bind_eq_flatMap]

/-- Proof-only: the existential lifetimes of a fold itself (not those of the folds below it). -/
def Value.foldHidden : Value → List Lifetime
  | .adt _ _ _ _ _ _ ηs _ _ => ηs
  | _ => []

theorem Value.foldHidden_subset {v : Value} {a : Lifetime} (h : a ∈ v.foldHidden) :
    a ∈ v.hidden := by
  cases v with
  | lit | var | tuple | mutLoan | mutBorrow | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow
    | pinnedMutBorrow | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow
    | resBorrow | activatedResBorrow | cyclicResBorrow | resLoan | activatedResLoan
    | cyclicResLoan | box | adt | bot | fnPtr | ifThenElse | variants =>
    simp_all [Value.foldHidden, Value.hidden]

/-- Proof-only: no fold on the path `P` from `v` (the last node excepted) has a member of `U`
    among its own existential lifetimes. -/
def Value.FoldsAvoidAlong (U : Finset Lifetime) : Value → PathElems → Prop
  | _, [] => True
  | v, e :: P => (∀ u ∈ U, u ∉ v.foldHidden) ∧
      ∀ c, v.childAt e = some c → c.FoldsAvoidAlong U P

/-- A value that hides no `a` has no fold hiding `a` on any path. -/
theorem Value.foldsAvoidAlong_of_not_hidden {a : Lifetime} :
    ∀ {v : Value} (P : PathElems), a ∉ v.hidden → v.FoldsAvoidAlong {a} P
  | _, [], _ => trivial
  | v, e :: P, h => by
      refine ⟨fun u hu hm => h ?_, fun c hc => Value.foldsAvoidAlong_of_not_hidden P fun hc' => ?_⟩
      · rw [Finset.mem_singleton.mp hu] at hm
        exact Value.foldHidden_subset hm
      · exact h (Read.hidden_subset (Read.cons_iff.mpr ⟨c, hc, .base rfl rfl⟩) a hc')

/-- The actual constructor of a well-formed set of variants has an entry. -/
private theorem variants_lt_length_rc {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {a : Bool} {T : String} {n : Nat} {τs : List BC.Ty} {vs : List Value}
    {V : List (Option (List BC.Ty))}
    (hw : (Value.variants T n τs vs V).WellFormed D Δ Γ Α a) : n < V.length := by
  obtain ⟨-, ⟨T_d, hd, hn, hVwf, -⟩, -⟩ := hw
  obtain ⟨-, ⟨T_d', hd', -, hlenV, -⟩, -⟩ := BC.Ty.WellFormedL.variants_iff.mp hVwf.toL
  obtain rfl := hd.unique hd'
  rw [List.length_set] at hlenV
  omega

/-- The child of a value whose BC view has a covered head, through a position that is not a
    forgettability source: its BC view has a covered head, unless the value is an opaque
    payload. -/
theorem Value.headCover_child {D : BC.DeclCtx} {Δ : TyVarCtx} {Ξ : BC.LftCtx}
    {U : Finset Lifetime} (hD : D.WellFormed) (hfree : Ξ.UpLive U) {x x' : Value} {e : PathElem}
    {Α : BC.LftSet} {ad : Bool} (hwf : x.WellFormed D Δ Ξ Α ad) (hah : x.AnchorsHidden)
    (hhid : ∀ u ∈ U, u ∉ x.foldHidden)
    (hfs : x.forgetSourceAt e = none) (hc : x.childAt e = some x')
    (hH : HeadCover D Δ.toBC Ξ U x.toBC) (hU : HeadCover.Unpacked D Δ.toBC Ξ U x.toBC) :
    HeadCover D Δ.toBC Ξ U x'.toBC ∨ ∃ n, x = .var n x' := by
  have bw : ∀ {v : Value} {Α : BC.LftSet} {ad : Bool}, v.WellFormed D Δ Ξ Α ad →
      v.toBC.WellFormed D Δ.toBC := fun h => h.toBC.toWF h.toBC_closed
  cases x with
  | lit | mutLoan | cyclicMutLoan | shrBorrow | resBorrow
    | cyclicResBorrow | fnPtr =>
      cases e with
      | deref | loan | bot | var | cycle | field | ifThenElse =>
          simp only [Value.childAt, reduceCtorEq] at hc
  | deadMutBorrow | deadShrBorrow =>
      cases e with
      | deref | loan | var | cycle | field | ifThenElse =>
          simp only [Value.childAt, reduceCtorEq] at hc
      | bot =>
          simp only [Value.childAt] at hc
          rename_i o
          cases o
          · simp at hc
          · simp [Value.forgetSourceAt] at hfs
  | var =>
      cases e with
      | deref | loan | bot | cycle | field | ifThenElse =>
          simp only [Value.childAt, reduceCtorEq] at hc
      | var =>
          simp only [Value.childAt, Option.some.injEq] at hc
          rename_i n v
          subst hc
          exact .inr ⟨n, rfl⟩
  | tuple =>
      cases e with
      | deref | loan | bot | var | cycle | ifThenElse =>
          simp only [Value.childAt, reduceCtorEq] at hc
      | field =>
          simp only [Value.childAt] at hc
          rename_i vs i
          simp only [Value.toBC, HeadCover.Unpacked] at hU
          exact .inl (Cover.headCover hD hfree (hU _ (List.mem_map_of_mem (List.mem_of_getElem? hc))))
  | mutBorrow =>
      cases e with
      | loan | bot | var | cycle | field | ifThenElse =>
          simp only [Value.childAt, reduceCtorEq] at hc
      | deref =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          simp only [Value.toBC, HeadCover.Unpacked] at hU
          exact .inl (Cover.headCover hD hfree hU)
  | variants T n τs vs V =>
      cases e with
      | deref | loan | bot | var | cycle | ifThenElse =>
          simp only [Value.childAt, reduceCtorEq] at hc
      | field =>
          simp only [Value.childAt] at hc
          have hn : n < V.length := variants_lt_length_rc hwf
          simp only [Value.toBC, HeadCover.Unpacked] at hU
          exact .inl (Cover.headCover hD hfree (hU _
            (List.mem_of_getElem? (List.getElem?_set_self hn)) _
            (List.mem_map_of_mem (List.mem_of_getElem? hc))))
  | cyclicMutBorrow =>
      cases e with
      | deref | loan | bot | var | field | ifThenElse =>
          simp only [Value.childAt, reduceCtorEq] at hc
      | cycle =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          simp only [Value.toBC, HeadCover.Unpacked] at hU
          obtain ⟨-, -, hty, hwv, -⟩ := hwf
          exact .inl (Cover.headCover hD hfree (.sub hty (bw hwv) hU))
  | pinnedMutBorrow =>
      cases e with
      | loan | bot | var | cycle | field | ifThenElse =>
          simp only [Value.childAt, reduceCtorEq] at hc
      | deref =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          simp only [Value.toBC, HeadCover.Unpacked] at hU
          obtain ⟨-, -, hty, hwv, -⟩ := hwf
          exact .inl (Cover.headCover hD hfree (.sub hty (bw hwv) hU))
  | virtualMutLoan =>
      cases e with
      | deref | bot | var | cycle | field | ifThenElse =>
          simp only [Value.childAt, reduceCtorEq] at hc
      | loan =>
          simp only [Value.childAt, Option.some.injEq] at hc
          simp [Value.forgetSourceAt] at hfs
  | fakeMutLoan =>
      cases e with
      | deref | bot | var | cycle | field | ifThenElse =>
          simp only [Value.childAt, reduceCtorEq] at hc
      | loan =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          simp only [Value.toBC, HeadCover.Unpacked] at hU
          exact .inl hU.2
  | shrLoan =>
      cases e with
      | deref | bot | var | cycle | field | ifThenElse =>
          simp only [Value.childAt, reduceCtorEq] at hc
      | loan =>
          simp only [Value.childAt, Option.some.injEq] at hc
          rename_i vis _ _ _
          subst hc
          cases vis
          · simp only [Value.toBC] at hH
            exact .inl hH
          · simp only [Value.toBC, HeadCover.Unpacked] at hU
            exact .inl hU
  | activatedResBorrow =>
      cases e with
      | deref | bot | var | cycle | field | ifThenElse =>
          simp only [Value.childAt, reduceCtorEq] at hc
      | loan =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          simp only [Value.toBC, HeadCover.Unpacked] at hU
          obtain ⟨-, hwv, hty⟩ := hwf
          exact .inl (Cover.headCover hD hfree (.sub hty (bw hwv) (.head (.mutBorrow hU.2))))
  | resLoan =>
      cases e with
      | deref | bot | var | cycle | field | ifThenElse =>
          simp only [Value.childAt, reduceCtorEq] at hc
      | loan =>
          simp only [Value.childAt, Option.some.injEq] at hc
          rename_i res _ _ _ _ _ _ _ _ _ _
          subst hc
          cases res
          · simp [Value.forgetSourceAt] at hfs
          · simp only [Value.toBC, HeadCover.Unpacked] at hU
            exact .inl (Cover.headCover hD hfree hU.2.1)
  | activatedResLoan =>
      cases e with
      | deref | bot | var | cycle | field | ifThenElse =>
          simp only [Value.childAt, reduceCtorEq] at hc
      | loan =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          simp only [Value.toBC, HeadCover.Unpacked] at hU
          obtain ⟨-, -, hwv, hty⟩ := hwf
          exact .inl (Cover.headCover hD hfree (.sub hty (bw hwv) (.head (.mutLoan hU.1 hU.2.2))))
  | cyclicResLoan =>
      cases e with
      | deref | bot | var | cycle | field | ifThenElse =>
          simp only [Value.childAt, reduceCtorEq] at hc
      | loan =>
          simp only [Value.childAt, Option.some.injEq] at hc
          simp [Value.forgetSourceAt] at hfs
  | box =>
      cases e with
      | loan | bot | var | cycle | field | ifThenElse =>
          simp only [Value.childAt, reduceCtorEq] at hc
      | deref =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          simp only [Value.toBC, HeadCover.Unpacked] at hU
          exact .inl (Cover.headCover hD hfree hU)
  | adt =>
      cases e with
      | deref | loan | bot | var | cycle | ifThenElse =>
          simp only [Value.childAt, reduceCtorEq] at hc
      | field =>
          simp only [Value.childAt] at hc
          rename_i T n cons αs τs vs ηs ζ φ f
          have hmem : x' ∈ vs := List.mem_of_getElem? hc
          obtain ⟨T_d, hd, hcons, -, -, -, -, -, hrest⟩ := hwf
          cases cons with
          | true =>
              simp only [Value.toBC, HeadCover.Unpacked] at hU
              exact .inl (Cover.headCover hD hfree (hU _ (List.mem_map_of_mem hmem)))
          | false =>
              cases αs with
              | none => simp at hcons
              | some hdr =>
                  obtain ⟨αs, θ₀⟩ := hdr
                  simp only [Bool.false_eq_true, if_false, Option.map_some, Option.getD_some] at hrest
                  obtain ⟨hlen, -, hty, hvs, -⟩ := hrest
                  obtain ⟨hζ, -⟩ := hah
                  subst hζ
                  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hmem
                  simp only [Value.toBC, HeadCover.Unpacked] at hU
                  have hγ : ∀ u ∈ U, some u ∉ ηs.map some := by
                    simp only [List.mem_map, Option.some.injEq, exists_eq_right]
                    exact fun u hu h => hhid u hu (by simpa [Value.foldHidden] using h)
                  have hkf : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length := hlen ▸ hk
                  exact .inl (Cover.headCover hD hfree (.sub (hty trivial k hk hkf) (bw (hvs.get k hk))
                    (hU T_d hd n _ hγ _ (by
                      convert List.getElem_mem hkf using 2
                      exact toFree?_coe_list αs))))
  | bot =>
      cases e with
      | deref | loan | var | cycle | field | ifThenElse =>
          simp only [Value.childAt, reduceCtorEq] at hc
      | bot =>
          simp only [Value.childAt] at hc
          rename_i o _
          cases o
          · simp at hc
          · simp [Value.forgetSourceAt] at hfs
  | ifThenElse =>
      cases e with
      | deref | loan | bot | var | cycle | field => simp only [Value.childAt, reduceCtorEq] at hc
      | ifThenElse =>
          simp only [Value.childAt, Option.some.injEq] at hc
          rename_i b _ _ _
          subst hc
          cases b
          · simp only [Value.toBC, Bool.false_eq_true, if_false, HeadCover.Unpacked] at hU
            exact .inl (Cover.headCover hD hfree hU.2)
          · simp only [Value.toBC, if_true, HeadCover.Unpacked] at hU
            exact .inl (Cover.headCover hD hfree hU.1)

theorem Values.AnchorsHidden.of_getElem? :
    ∀ {vs : List Value} {i : Nat} {x : Value}, Values.AnchorsHidden vs → vs[i]? = some x →
      x.AnchorsHidden
  | [], _, _, _, hx => by simp at hx
  | v :: vs, 0, x, h, hx => by
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hx
      subst hx
      simp only [Values.AnchorsHidden] at h
      exact h.1
  | v :: vs, i + 1, x, h, hx => by
      simp only [Values.AnchorsHidden] at h
      exact Values.AnchorsHidden.of_getElem? h.2 (by simpa using hx)

/-- Anchors stay hidden at a child that is not a forgettability source. -/
theorem Value.AnchorsHidden.child {x x' : Value} {e : PathElem} (h : x.AnchorsHidden)
    (hfs : x.forgetSourceAt e = none) (hc : x.childAt e = some x') : x'.AnchorsHidden := by
  cases x with
  | lit | mutLoan | cyclicMutLoan | shrBorrow | resBorrow
    | cyclicResBorrow | fnPtr =>
      cases e with
      | deref | loan | bot | var | cycle | field | ifThenElse =>
          simp only [Value.childAt, reduceCtorEq] at hc
  | deadMutBorrow | deadShrBorrow =>
      cases e with
      | deref | loan | var | cycle | field | ifThenElse =>
          simp only [Value.childAt, reduceCtorEq] at hc
      | bot =>
          simp only [Value.childAt] at hc
          rename_i o
          cases o
          · simp at hc
          · simp [Value.forgetSourceAt] at hfs
  | var =>
      cases e with
      | deref | loan | bot | cycle | field | ifThenElse =>
          simp only [Value.childAt, reduceCtorEq] at hc
      | var =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          simpa only [Value.AnchorsHidden] using h
  | tuple =>
      cases e with
      | deref | loan | bot | var | cycle | ifThenElse =>
          simp only [Value.childAt, reduceCtorEq] at hc
      | field =>
          simp only [Value.childAt] at hc
          simp only [Value.AnchorsHidden] at h
          exact Values.AnchorsHidden.of_getElem? h hc
  | mutBorrow =>
      cases e with
      | loan | bot | var | cycle | field | ifThenElse =>
          simp only [Value.childAt, reduceCtorEq] at hc
      | deref =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          simpa only [Value.AnchorsHidden] using h
  | variants =>
      cases e with
      | deref | loan | bot | var | cycle | ifThenElse =>
          simp only [Value.childAt, reduceCtorEq] at hc
      | field =>
          simp only [Value.childAt] at hc
          simp only [Value.AnchorsHidden] at h
          exact Values.AnchorsHidden.of_getElem? h hc
  | cyclicMutBorrow =>
      cases e with
      | deref | loan | bot | var | field | ifThenElse =>
          simp only [Value.childAt, reduceCtorEq] at hc
      | cycle =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          simpa only [Value.AnchorsHidden] using h
  | pinnedMutBorrow =>
      cases e with
      | loan | bot | var | cycle | field | ifThenElse =>
          simp only [Value.childAt, reduceCtorEq] at hc
      | deref =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          simpa only [Value.AnchorsHidden] using h
  | virtualMutLoan =>
      cases e with
      | deref | bot | var | cycle | field | ifThenElse =>
          simp only [Value.childAt, reduceCtorEq] at hc
      | loan =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          simpa only [Value.AnchorsHidden] using h
  | fakeMutLoan =>
      cases e with
      | deref | bot | var | cycle | field | ifThenElse =>
          simp only [Value.childAt, reduceCtorEq] at hc
      | loan =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          simpa only [Value.AnchorsHidden] using h
  | shrLoan =>
      cases e with
      | deref | bot | var | cycle | field | ifThenElse =>
          simp only [Value.childAt, reduceCtorEq] at hc
      | loan =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          simpa only [Value.AnchorsHidden] using h
  | activatedResBorrow =>
      cases e with
      | deref | bot | var | cycle | field | ifThenElse =>
          simp only [Value.childAt, reduceCtorEq] at hc
      | loan =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          simpa only [Value.AnchorsHidden] using h
  | resLoan =>
      cases e with
      | deref | bot | var | cycle | field | ifThenElse =>
          simp only [Value.childAt, reduceCtorEq] at hc
      | loan =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          simpa only [Value.AnchorsHidden] using h
  | activatedResLoan =>
      cases e with
      | deref | bot | var | cycle | field | ifThenElse =>
          simp only [Value.childAt, reduceCtorEq] at hc
      | loan =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          simpa only [Value.AnchorsHidden] using h
  | cyclicResLoan =>
      cases e with
      | deref | bot | var | cycle | field | ifThenElse =>
          simp only [Value.childAt, reduceCtorEq] at hc
      | loan =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          simpa only [Value.AnchorsHidden] using h
  | box =>
      cases e with
      | loan | bot | var | cycle | field | ifThenElse =>
          simp only [Value.childAt, reduceCtorEq] at hc
      | deref =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          simpa only [Value.AnchorsHidden] using h
  | adt =>
      cases e with
      | deref | loan | bot | var | cycle | ifThenElse =>
          simp only [Value.childAt, reduceCtorEq] at hc
      | field =>
          simp only [Value.childAt] at hc
          simp only [Value.AnchorsHidden] at h
          exact Values.AnchorsHidden.of_getElem? h.2 hc
  | bot =>
      cases e with
      | deref | loan | var | cycle | field | ifThenElse =>
          simp only [Value.childAt, reduceCtorEq] at hc
      | bot =>
          simp only [Value.childAt] at hc
          rename_i o _
          cases o
          · simp at hc
          · simp [Value.forgetSourceAt] at hfs
  | ifThenElse =>
      cases e with
      | deref | loan | bot | var | cycle | field => simp only [Value.childAt, reduceCtorEq] at hc
      | ifThenElse =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          simpa only [Value.AnchorsHidden] using h

/-- The hard initial lifetimes of a node with frozen lifetimes are frozen. -/
theorem Value.hardInitLfts_frozen {Γ : BC.LftCtx} {u : Value} (h : u.Frozen Γ) :
    ∀ a ∈ u.hardInitLfts, a ∈ Γ.frozen := by
  intro a ha
  cases u with
  | mutLoan =>
      simp only [Value.hardInitLfts, Finset.mem_singleton] at ha
      exact ha ▸ h.1
  | resLoan res =>
      cases res with
      | true =>
          simp only [Value.hardInitLfts, if_true, Finset.mem_insert, Finset.mem_singleton] at ha
          rcases ha with rfl | rfl
          · exact h.1
          · exact h.2.2.1
      | false =>
          simp only [Value.hardInitLfts, Bool.false_eq_true, if_false,
            Finset.mem_singleton] at ha
          exact ha ▸ h.2.2.1
  | resBorrow =>
      simp only [Value.hardInitLfts, Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl
      · exact h.1
      · exact h.2.2.1
  | cyclicResLoan =>
      simp only [Value.hardInitLfts, Finset.mem_singleton] at ha
      exact ha ▸ h.1
  | cyclicResBorrow =>
      simp only [Value.hardInitLfts, Finset.mem_singleton] at ha
      exact ha ▸ h.1
  | virtualMutLoan =>
      simp only [Value.hardInitLfts, Finset.mem_singleton] at ha
      exact ha ▸ h.1
  | bot o => cases o with | _ => simp [Value.hardInitLfts] at ha
  | _ => simp [Value.hardInitLfts] at ha

/-- **The head of a hard node mentions the reveal-free set of its hard initial lifetime**
    (`reports/bc3-assess-outer-bot.md` §2, step 1; `reports/bc3-hcs-design-v16.md` §5.11, step
    (2)): local well-formedness puts the current lifetime above `a`, hence in the live set `U`, so
    the node is visible to BC and its head mentions `U`. A cyclic reserved borrow is excluded: its
    head is a mutable borrow. -/
theorem Value.not_unpacked_of_hard {D : BC.DeclCtx} {Δ : TyVarCtx} {Ξ : BC.LftCtx}
    {a : Lifetime} {U : Finset Lifetime} (hfree : Ξ.RevealFree a U) {u : Value} {Α : BC.LftSet}
    {ad : Bool} (hwf : u.WellFormed D Δ Ξ Α ad) (hval : u.AllValidLifetimes Ξ)
    (ha : a ∈ u.hardInitLfts)
    (hcrb : ∀ ℓ Α_c β₀ β τ_f_0 τ_f τ_p τs,
      u ≠ .cyclicResBorrow ℓ Α_c β₀ β τ_f_0 τ_f τ_p τs) :
    ¬ HeadCover.Unpacked D Δ.toBC Ξ U u.toBC := by
  have hup := hfree.toUpLive
  have above : ∀ {α : Option Lifetime}, BC.LftLe Ξ (some a) α → ∃ u' ∈ U, α = some u' :=
    fun hle => hup.le_mem hle a hfree.mem rfl
  have live : ∀ {α : Option Lifetime}, BC.LftDead Ξ α → ∀ {u'}, u' ∈ U → α ≠ some u' :=
    fun hd _ hu' => hup.not_dead hd _ hu'
  cases u with
  | mutLoan vis ℓ α₀ α τ_f τs =>
      simp only [Value.hardInitLfts, Finset.mem_singleton] at ha
      subst ha
      obtain ⟨hle, hvis, -⟩ := hwf
      obtain ⟨u', hu', hα⟩ := above hle
      cases vis with
      | false => exact absurd hα (live (hvis rfl) hu')
      | true =>
          simp only [Value.toBC, HeadCover.Unpacked]
          intro h
          apply h.1 u' hu'
          simpa [BC.LftVar.toFree?] using hα
  | resLoan res ℓ α₀ α τ_p v_c vis β₀ β τ_f τs =>
      obtain ⟨-, hβ₀β, hα₀β₀, -, -, -, -, -, hvisβ, -⟩ := hwf
      have hβ₀ : ∃ u' ∈ U, some β₀ = some u' := by
        cases res with
        | true =>
            simp only [Value.hardInitLfts, if_true, Finset.mem_insert,
              Finset.mem_singleton] at ha
            rcases ha with rfl | rfl
            · exact above hα₀β₀
            · exact ⟨_, hfree.mem, rfl⟩
        | false =>
            simp only [Value.hardInitLfts, Bool.false_eq_true, if_false,
              Finset.mem_singleton] at ha
            exact ⟨_, hfree.mem, by rw [ha]⟩
      obtain ⟨u₀, hu₀, hβ₀⟩ := hβ₀
      obtain ⟨u', hu', hβ⟩ := hup.le_mem hβ₀β u₀ hu₀ hβ₀
      cases vis with
      | false => exact absurd hβ (live (hvisβ rfl) hu')
      | true =>
          cases res with
          | true =>
              simp only [Value.toBC, HeadCover.Unpacked]
              intro h
              apply h.1 u' hu'
              simpa [BC.LftVar.toFree?_ofOpt] using hβ
          | false =>
              simp only [Value.toBC, HeadCover.Unpacked]
              intro h
              apply h.1 u' hu'
              simpa [BC.LftVar.toFree?_ofOpt] using hβ
  | resBorrow res vis α₀ α τ_p τs β₀ β τ_f_0 τ_f =>
      obtain ⟨hα₀α, -, hα₀β₀, hres, -⟩ := hwf
      have hα₀ : some α₀ = some a := by
        simp only [Value.hardInitLfts, Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with rfl | rfl
        · rfl
        · rcases hfree.le_eq' hα₀β₀ rfl with h | h
          · exact h
          · cases h with
            | dead hdeq hn => cases hdeq; exact absurd hval.1 hn
            | emptyDead hdeq => cases hdeq
      obtain ⟨u', hu', hα⟩ := hup.le_mem hα₀α a hfree.mem hα₀
      cases res with
      | false => exact absurd hα (live (hres rfl) hu')
      | true =>
          simp only [Value.toBC, HeadCover.Unpacked]
          intro h
          apply h.1 u' hu'
          simpa [BC.LftVar.toFree?] using hα
  | cyclicResLoan vis ℓ Α_c β₀ β τ_f τs v_c =>
      simp only [Value.hardInitLfts, Finset.mem_singleton] at ha
      subst ha
      obtain ⟨hle, hvis, -⟩ := hwf
      obtain ⟨u', hu', hβ⟩ := above hle
      cases vis with
      | false => exact absurd hβ (live (hvis rfl) hu')
      | true =>
          simp only [Value.toBC, HeadCover.Unpacked]
          intro h
          apply h.1 u' hu'
          simpa [BC.LftVar.toFree?] using hβ
  | cyclicResBorrow ℓ Α_c β₀ β τ_f_0 τ_f τ_p τs => exact absurd rfl (hcrb ℓ Α_c β₀ β τ_f_0 τ_f τ_p τs)
  | virtualMutLoan α₀ α v τ_f τs =>
      simp only [Value.hardInitLfts, Finset.mem_singleton] at ha
      subst ha
      obtain ⟨u', hu', hα⟩ := above hwf.2.1
      simp only [Value.toBC, HeadCover.Unpacked]
      intro h
      apply h.1 u' hu'
      simpa [BC.LftVar.toFree?] using hα
  | bot o => cases o with | _ => simp [Value.hardInitLfts] at ha
  | _ => simp [Value.hardInitLfts] at ha

/-- **Descent to a forgettable ancestor-or-self.** From a value whose BC view has a covered head,
    along a path crossing no forgettability source, to a node whose head is not covered by its
    rule and whose lifetimes are not all frozen, no fold on the path hiding a member of `U`. -/
theorem Value.reveal_descend {D : BC.DeclCtx} {Δ : TyVarCtx} {Ξ : BC.LftCtx}
    {U : Finset Lifetime} (hD : D.WellFormed) (hfree : Ξ.UpLive U) {u : Value}
    (hnu : ¬ HeadCover.Unpacked D Δ.toBC Ξ U u.toBC) (hnf : ¬ u.Frozen Ξ) :
    ∀ (R : PathElems) {x : Value} {Α : BC.LftSet} {ad : Bool}, x.WellFormed D Δ Ξ Α ad →
      x.AnchorsHidden → x.FoldsAvoidAlong U R → HeadCover D Δ.toBC Ξ U x.toBC → Read x R u →
      x.ForgetFreeAlong R →
      ∃ R₁ R₂ w, R = R₁ ++ R₂ ∧ Read x R₁ w ∧
        ∃ Α' inside, BC.Forgettable D Δ.toBC Ξ Α' inside w.toBC
  | [], x, _, _, _, _, _, hH, hr, _ => by
      obtain rfl : u = x := Read.det hr (.base rfl rfl)
      rcases hH.unpack with hf | hU
      · exact ⟨[], [], u, rfl, .base rfl rfl, ∅, true, hf⟩
      · exact absurd hU hnu
  | e :: R, x, _, _, hwf, hah, hhid, hH, hr, hff => by
      rcases hH.unpack with hf | hU
      · exact ⟨[], e :: R, x, rfl, .base rfl rfl, ∅, true, hf⟩
      obtain ⟨x', hx', hr'⟩ := Read.cons_iff.mp hr
      have hr₁ : Read x [e] x' := Read.cons_iff.mpr ⟨x', hx', .base rfl rfl⟩
      rcases Value.headCover_child hD hfree hwf hah hhid.1 hff.1 hx' hH hU with hH' | ⟨n, rfl⟩
      · obtain ⟨Α', hwf'⟩ := hwf.read hr₁
        obtain ⟨R₁, R₂, w, hR, hw, hf⟩ := Value.reveal_descend hD hfree hnu hnf R hwf'
          (hah.child hff.1 hx') (hhid.2 x' hx') hH' hr' (hff.2 x' hx')
        exact ⟨e :: R₁, R₂, w, by rw [hR]; rfl, Read.cons_iff.mpr ⟨x', hx', hw⟩, hf⟩
      · obtain ⟨τ, -, -, -, hfz, -⟩ := hwf
        exact absurd (Value.Frozen.read hfz hr') hnf

theorem Value.ForgetFreeAlong.left_of_append {v : Value} {A B : PathElems}
    (h : v.ForgetFreeAlong (A ++ B)) : v.ForgetFreeAlong A := by
  induction A generalizing v with
  | nil => trivial
  | cons e A ih => exact ⟨h.1, fun c hc => ih (h.2 c hc)⟩

theorem Value.ForgetFreeAlong.right_of_read {v w : Value} {A B : PathElems}
    (h : v.ForgetFreeAlong (A ++ B)) (hr : Read v A w) : w.ForgetFreeAlong B := by
  induction A generalizing v with
  | nil =>
      obtain rfl : w = v := Read.det hr (.base rfl rfl)
      simpa using h
  | cons e A ih =>
      obtain ⟨c, hc, hr'⟩ := Read.cons_iff.mp hr
      exact ih (h.2 c hc) hr'

/-- Anchors stay hidden along a path crossing no forgettability source. -/
theorem Value.AnchorsHidden.read_forgetFree {x y : Value} {P : PathElems} (h : x.AnchorsHidden)
    (hff : x.ForgetFreeAlong P) (hr : Read x P y) : y.AnchorsHidden := by
  induction P generalizing x with
  | nil =>
      obtain rfl : y = x := Read.det hr (.base rfl rfl)
      exact h
  | cons e P ih =>
      obtain ⟨c, hc, hr'⟩ := Read.cons_iff.mp hr
      exact ih (h.child hff.1 hc) (hff.2 c hc) hr'

/-- A cyclic reserved borrow lies inside the content of its loan (`closed_cycles`), a
    forgettability source: it is on no path crossing none. -/
theorem Env.ClosedCycles.not_cyclicResBorrow_forgetFree {Ω : Env} (hcc : Env.ClosedCycles Ω)
    {p : Nat} {b : Binder} {root u : Value} {P : PathElems}
    (hget : Ω.bindings[p]? = some (b, root)) (hr : Read root P u)
    (hff : root.ForgetFreeAlong P) :
    ∀ ℓ Α_c β₀ β τ_f_0 τ_f τ_p τs, u ≠ .cyclicResBorrow ℓ Α_c β₀ β τ_f_0 τ_f τ_p τs := by
  rintro ℓ Α_c β₀ β τ_f_0 τ_f τ_p τs rfl
  have hl : Ω.lookup p = some root := by simp [Env.lookup, hget]
  obtain ⟨π_l, vis, β', τ_f', τs', v_c, hrl, hpos, rest, hrest⟩ :=
    hcc.2 (π_b := ⟨p, P⟩) (EnvRead.base hl hr)
  cases hrl with
  | base hl' hrd =>
      change π_l.pos = p at hpos
      rw [hpos, hl] at hl'
      cases hl'
      change π_l.projs ++ [PathElem.loan] ++ rest = P at hrest
      rw [← hrest, List.append_assoc] at hff
      have h := hff.right_of_read hrd
      simp [Value.ForgetFreeAlong, Value.forgetSourceAt] at h

/-- `reports/bc3-assess-outer-bot.md` §2. Below a typed container `y` at a visible path of a named
    outer binding `root`, a node `u` read along a path crossing no forgettability source, with a
    hard initial lifetime `a` hidden by a binding other than `root`, has an ancestor-or-self `w`
    below `y` whose BC view is forgettable in `Ξ = Γ ∪ {hidden(Ω), ∅}`:
    (1) `a` is live and unconstrained in `Ξ` (`hidden_wf`), so the head of `u` mentions `a`
        (`Value.not_unpacked_of_hard`; a cyclic reserved borrow lies inside its loan's content,
        `closed_cycles`);
    (2) the BC view of `y` does not mention `a` (`hidden_wf` for the named view of `root`), so
        its content, typed against the stored type of `y` (or the declared field types of a
        folded `y`, `a` not being among its hidden lifetimes), has a covered head
        (`Value.headCover_child`);
    (3) covered heads descend along the path of `u` (`Value.reveal_descend`) and stop at a
        forgettable node, since `u`'s head is not covered: Subtype-Bot. -/
theorem Env.OuterRevealedCovered.hidden_elsewhere_of_liveFree {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω : Env} (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hhw : Env.HiddenWf Γ Ω)
    (hcc : Env.ClosedCycles Ω) {x : String} {root : Value} {Q₀ : PathElems} {e : PathElem}
    {R : PathElems} {y c u : Value}
    (hmem : (BC.Binder.named x, root) ∈ Ω.outFrames.bindings)
    (hvis : root.VisibleAlong Q₀) (hy : Read root Q₀ y) (hct : y.IsContentContainer)
    (hyc : y.childAt e = some c) (hu : Read c R u) (hfree : root.ForgetFreeAlong (Q₀ ++ e :: R))
    {a : Lifetime} (ha : a ∈ u.hardInitLfts) (hah : a ∈ Ω.hidden) (hroot : a ∉ root.hidden)
    (hfreeW : (Env.hctx Γ Ω).LiveFree a) (hfzW : a ∉ (Env.hctx Γ Ω).frozen) :
    ∃ R₁ R₂ w, R = R₁ ++ R₂ ∧ Read c R₁ w ∧
      ∃ Α inside, BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Α inside w.toBC := by
  have hD : D.WellFormed := hwf.declsWf
  have hfreeΞ := hfreeW.revealFree
  have hbind := Env.mem_bindings_of_mem_outFrames hmem
  obtain ⟨p, hget⟩ := List.mem_iff_getElem?.mp hbind
  have hrwf := hwf.bindingsWf _ hbind
  have hclean : Disjoint {a} y.toBC.lifetimes := Finset.disjoint_singleton_left.mpr fun h => by
    have hm : a ∈ Ω.hidden.toFinset ∩ root.toBC.lifetimes :=
      Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hah, Read.toBC_lifetimes_subset hy hvis h⟩
    rw [hhw.2.2.1 x root hbind] at hm
    exact Finset.notMem_empty a hm
  have hy₁ : Read y [e] c := Read.cons_iff.mpr ⟨c, hyc, .base rfl rfl⟩
  have hyff := hfree.right_of_read hy
  have hywf := hrwf.read_at hy
  have hyah := (hhw.2.2.2 _ _ hbind).read_forgetFree (hfree.left_of_append) hy
  have hyhid : a ∉ y.hidden := fun h => hroot (Read.hidden_subset hy a h)
  have hHc : HeadCover D Δ.toBC (Env.hctx Γ Ω) {a} c.toBC := by
    rcases Value.headCover_child hD hfreeΞ.toUpLive hywf hyah
      (Value.foldsAvoidAlong_of_not_hidden [e] hyhid).1 hyff.1 hyc (.clean hclean)
      (HeadCover.unpacked_of_clean hclean) with h | ⟨n, rfl⟩
    · exact h
    · exact absurd hct (by simp [Value.IsContentContainer])
  have hcwf := hywf.read_at hy₁
  have hpath : Read root (Q₀ ++ e :: R) u := hy.append (Read.cons_iff.mpr ⟨c, hyc, hu⟩)
  have hnu := Value.not_unpacked_of_hard hfreeΞ (hrwf.read_at hpath)
    (Value.AllValidLifetimes.hctx_iff.mpr <| Value.AllValidLifetimes.hctx_iff.mp <|
      (hwf.allLive _ hbind).read hpath) ha
    (Env.ClosedCycles.not_cyclicResBorrow_forgetFree hcc hget hpath hfree)
  have hnf : ¬ u.Frozen (Env.hctx Γ Ω) := fun hf => hfzW (Value.hardInitLfts_frozen hf a ha)
  exact Value.reveal_descend hD hfreeΞ.toUpLive hnu hnf R hcwf (hyah.child hyff.1 hyc)
    (Value.foldsAvoidAlong_of_not_hidden R fun h => hyhid (Read.hidden_subset hy₁ a h)) hHc hu
    (hyff.2 c hyc)

end BorrowCheck.LLBCA

end
