module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.WriteLandingKit
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.SpineFixed
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.OuterNFSynWrite354
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.OuterMbSynKit367B

@[expose] public section

/-! # The landing kits across a spine-fixed rewrite (proof layer)

Round m21 (`reports/bc3-w1-m21.md`). The checked cyclic representation step
(`DirectRefine.cyclic`) carries the premise `Value.SpineFixed v v'`: along every folded spine the
new value keeps the old heads (an ADT keeps its fold flag, header and hidden lifetimes; an
activated reservation keeps its promise or future type), and a node no spine leaves is replaced by
one no spine leaves, keeping its mutable-loan and soft-subject heads. Every landing predicate
reads only node heads along a folded spine, or lies off it: the landing and promise kits transport
along the rewrite. In particular, `CyclicRepr`'s ADT exposure (`q : false → true`) never happens on
a folded spine, so it removes no typing anchor. -/

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx}

/-! ### Single steps -/

theorem List.spineFixed_back_m21 {cs ds : List Value} (hlen : cs.length = ds.length)
    (hrel : ∀ i (h₁ : i < cs.length) (h₂ : i < ds.length), Value.SpineFixed cs[i] ds[i])
    {i : Nat} {d : Value} (hd : ds[i]? = some d) :
    ∃ c, cs[i]? = some c ∧ Value.SpineFixed c d := by
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hd
  have hi' : i < cs.length := hlen ▸ hi
  exact ⟨cs[i], List.getElem?_eq_getElem hi', hrel i hi' hi⟩

theorem List.spineFixed_fwd_m21 {cs ds : List Value} (hlen : cs.length = ds.length)
    (hrel : ∀ i (h₁ : i < cs.length) (h₂ : i < ds.length), Value.SpineFixed cs[i] ds[i])
    {i : Nat} {c : Value} (hc : cs[i]? = some c) :
    ∃ d, ds[i]? = some d ∧ Value.SpineFixed c d := by
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hc
  have hi' : i < ds.length := hlen ▸ hi
  exact ⟨ds[i], List.getElem?_eq_getElem hi', hrel i hi hi'⟩

/-- **A spine step of the new value is one of the old value, with related children**
    (round m21). -/
theorem Value.SpineFixed.step_m21 {v v' : Value} {e : PathElem} (h : Value.SpineFixed v v')
    (hs : v'.FoldedSpineAlong [e]) :
    v.FoldedSpineAlong [e] ∧
      (∀ c', v'.childAt e = some c' → ∃ c, v.childAt e = some c ∧ Value.SpineFixed c c') ∧
      (∀ c, v.childAt e = some c → ∃ c', v'.childAt e = some c' ∧ Value.SpineFixed c c') := by
  cases h with
  | inert _ hx _ _ => exact absurd hs (hx e)
  | box hcd =>
      cases e with
      | deref =>
          refine ⟨trivial, fun c' hc' => ⟨_, rfl, ?_⟩, fun c hc => ⟨_, rfl, ?_⟩⟩
          · simp only [Value.childAt, Option.some.injEq] at hc'
            exact hc' ▸ hcd
          · simp only [Value.childAt, Option.some.injEq] at hc
            exact hc ▸ hcd
      | var | loan | cycle | bot | field | ifThenElse => simp [Value.FoldedSpineAlong] at hs
  | mutBorrow hcd =>
      cases e with
      | deref =>
          refine ⟨trivial, fun c' hc' => ⟨_, rfl, ?_⟩, fun c hc => ⟨_, rfl, ?_⟩⟩
          · simp only [Value.childAt, Option.some.injEq] at hc'
            exact hc' ▸ hcd
          · simp only [Value.childAt, Option.some.injEq] at hc
            exact hc ▸ hcd
      | var | loan | cycle | bot | field | ifThenElse => simp [Value.FoldedSpineAlong] at hs
  | fakeMutLoan hcd | shrLoan hcd | activatedResLoan hcd | activatedResBorrow hcd =>
      cases e with
      | loan =>
          refine ⟨trivial, fun c' hc' => ⟨_, rfl, ?_⟩, fun c hc => ⟨_, rfl, ?_⟩⟩
          · simp only [Value.childAt, Option.some.injEq] at hc'
            exact hc' ▸ hcd
          · simp only [Value.childAt, Option.some.injEq] at hc
            exact hc ▸ hcd
      | var | deref | cycle | bot | field | ifThenElse => simp [Value.FoldedSpineAlong] at hs
  | @resLoan res _ _ _ _ _ _ _ _ _ c d hcd =>
      cases e with
      | loan =>
          cases res with
          | false => simp [Value.FoldedSpineAlong] at hs
          | true =>
              refine ⟨trivial, fun c' hc' => ⟨_, rfl, ?_⟩, fun c hc => ⟨_, rfl, ?_⟩⟩
              · simp only [Value.childAt, Option.some.injEq] at hc'
                exact hc' ▸ hcd
              · simp only [Value.childAt, Option.some.injEq] at hc
                exact hc ▸ hcd
      | var | deref | cycle | bot | field | ifThenElse =>
          cases res with
          | false => simp [Value.FoldedSpineAlong] at hs
          | true => simp [Value.FoldedSpineAlong] at hs
  | ifThenElse hcd =>
      cases e with
      | ifThenElse =>
          refine ⟨trivial, fun c' hc' => ⟨_, rfl, ?_⟩, fun c hc => ⟨_, rfl, ?_⟩⟩
          · simp only [Value.childAt, Option.some.injEq] at hc'
            exact hc' ▸ hcd
          · simp only [Value.childAt, Option.some.injEq] at hc
            exact hc ▸ hcd
      | var | deref | loan | cycle | bot | field => simp [Value.FoldedSpineAlong] at hs
  | tuple hlen hrel =>
      cases e with
      | field i =>
          refine ⟨?_, fun c' hc' => ?_, fun c hc => ?_⟩
          · obtain ⟨d, hd, -⟩ := hs
            obtain ⟨c, hc, -⟩ := List.spineFixed_back_m21 hlen hrel hd
            exact ⟨c, hc, trivial⟩
          · exact List.spineFixed_back_m21 hlen hrel hc'
          · exact List.spineFixed_fwd_m21 hlen hrel hc
      | var | deref | loan | cycle | bot | ifThenElse => simp [Value.FoldedSpineAlong] at hs
  | adt hlen hrel | variants hlen hrel =>
      cases e with
      | field i =>
          refine ⟨?_, fun c' hc' => ?_, fun c hc => ?_⟩
          · obtain ⟨d, hd, -⟩ := hs
            obtain ⟨c, hc, -⟩ := List.spineFixed_back_m21 hlen hrel hd
            exact ⟨c, hc, trivial⟩
          · exact List.spineFixed_back_m21 hlen hrel hc'
          · exact List.spineFixed_fwd_m21 hlen hrel hc
      | var | deref | loan | cycle | bot | ifThenElse => simp [Value.FoldedSpineAlong] at hs


/-! ### Paths -/

/-- A prefix of a folded spine is a folded spine (round m21). -/
theorem Value.FoldedSpineAlong.of_append_m21 : ∀ {A B : PathElems} {v : Value},
    v.FoldedSpineAlong (A ++ B) → v.FoldedSpineAlong A
  | [], _, _, _ => trivial
  | e :: A, B, v, h => by
      obtain ⟨hs, c, hc, h'⟩ := Value.foldedSpineAlong_cons_iff.mp h
      exact Value.foldedSpineAlong_cons_iff.mpr ⟨hs, c, hc, Value.FoldedSpineAlong.of_append_m21 h'⟩

/-- **Along a folded spine of the new value, the two values read related nodes** (round m21). -/
theorem Value.SpineFixed.path_m21 : ∀ {P : PathElems} {v v' : Value}, Value.SpineFixed v v' →
    v'.FoldedSpineAlong P →
    v.FoldedSpineAlong P ∧
      (∀ y', Read v' P y' → ∃ y, Read v P y ∧ Value.SpineFixed y y') ∧
      (∀ y, Read v P y → ∃ y', Read v' P y' ∧ Value.SpineFixed y y')
  | [], v, v', h, _ =>
      ⟨trivial, fun y' hr => by
        obtain rfl := Read.det hr (.base rfl rfl)
        exact ⟨v, .base rfl rfl, h⟩, fun y hr => by
        obtain rfl := Read.det hr (.base rfl rfl)
        exact ⟨v', .base rfl rfl, h⟩⟩
  | e :: P, v, v', h, hs => by
      obtain ⟨hs1, c', hc', hsc'⟩ := Value.foldedSpineAlong_cons_iff.mp hs
      obtain ⟨hF1, hback, -⟩ := h.step_m21 hs1
      obtain ⟨c, hc, hcc⟩ := hback c' hc'
      obtain ⟨hF, hb, hf⟩ := Value.SpineFixed.path_m21 hcc hsc'
      refine ⟨Value.foldedSpineAlong_cons_iff.mpr ⟨hF1, c, hc, hF⟩, fun y' hr => ?_,
        fun y hr => ?_⟩
      · obtain ⟨c₁, hc₁, hr₁⟩ := Read.cons_iff.mp hr
        rw [hc'] at hc₁
        cases hc₁
        obtain ⟨y, hy, hyy⟩ := hb y' hr₁
        exact ⟨y, Read.cons_iff.mpr ⟨c, hc, hy⟩, hyy⟩
      · obtain ⟨c₁, hc₁, hr₁⟩ := Read.cons_iff.mp hr
        rw [hc] at hc₁
        cases hc₁
        obtain ⟨y', hy', hyy⟩ := hf y hr₁
        exact ⟨y', Read.cons_iff.mpr ⟨c', hc', hy'⟩, hyy⟩

/-! ### Heads -/

theorem Value.SpineInert.not_holdsLiveRes_m21 {n : Value} (h : n.SpineInert) :
    ¬ n.HoldsLiveRes := by
  intro hh
  cases n with
  | resLoan res =>
      cases res with
      | true => exact h .loan trivial
      | false => exact hh
  | shrLoan => exact h .loan trivial
  | fakeMutLoan => exact h .loan trivial
  | ifThenElse => exact h .ifThenElse trivial
  | _ => exact hh

theorem Value.SpineInert.not_isLiveRes_m21 {n : Value} (h : n.SpineInert) :
    ¬ n.IsLiveRes := by
  intro hh
  cases n with
  | resLoan res =>
      cases res with
      | true => exact h .loan trivial
      | false => exact hh
  | _ => exact hh

theorem Value.SpineInert.childAt_ite_m21 {n : Value} (h : n.SpineInert) :
    n.childAt .ifThenElse = none := by
  cases n with
  | ifThenElse => exact absurd trivial (h .ifThenElse)
  | deadMutBorrow _ _ _ _ _ o | deadShrBorrow _ _ _ o | bot o =>
      cases o with
      | none => rfl
      | some _ => rfl
  | _ => rfl

/-- Holding a live reservation is kept (round m21). -/
theorem Value.SpineFixed.holdsLiveRes_m21 {n n' : Value} (h : Value.SpineFixed n n') :
    n'.HoldsLiveRes ↔ n.HoldsLiveRes := by
  induction h with
  | inert hn hx _ _ => exact ⟨fun h' => absurd h' hx.not_holdsLiveRes_m21,
      fun h' => absurd h' hn.not_holdsLiveRes_m21⟩
  | fakeMutLoan _ ih => exact ih
  | shrLoan _ ih => exact ih
  | ifThenElse _ ih => exact ih
  | @resLoan res =>
      cases res with
      | true => exact Iff.rfl
      | false => exact Iff.rfl
  | box | mutBorrow | tuple | adt | variants | activatedResLoan | activatedResBorrow =>
      exact Iff.rfl

/-- Being a live reservation is kept (round m21). -/
theorem Value.SpineFixed.isLiveRes_m21 {n n' : Value} (h : Value.SpineFixed n n') :
    n'.IsLiveRes ↔ n.IsLiveRes := by
  cases h with
  | inert hn hx _ _ => exact ⟨fun h' => absurd h' hx.not_isLiveRes_m21,
      fun h' => absurd h' hn.not_isLiveRes_m21⟩
  | @resLoan res =>
      cases res with
      | true => exact Iff.rfl
      | false => exact Iff.rfl
  | box | mutBorrow | tuple | adt | variants | fakeMutLoan | shrLoan | activatedResLoan
  | activatedResBorrow | ifThenElse => exact Iff.rfl

/-- No conditional child is kept (round m21). -/
theorem Value.SpineFixed.childAt_ite_m21 {n n' : Value} (h : Value.SpineFixed n n')
    (hn : n.childAt .ifThenElse = none) : n'.childAt .ifThenElse = none := by
  cases h with
  | inert _ hx _ _ => exact hx.childAt_ite_m21
  | ifThenElse => simp [Value.childAt] at hn
  | box | mutBorrow | tuple | adt | variants | fakeMutLoan | shrLoan | resLoan | activatedResLoan
  | activatedResBorrow => rfl

/-- A landing subject node of the new value is one of the old value (round m21). -/
theorem Value.SpineFixed.subject_back_m21 {n n' : Value} {a : Lifetime}
    (h : Value.SpineFixed n n') (hs : n'.LandSubjectAt [] a) : n.LandSubjectAt [] a := by
  obtain ⟨m, hm, hmn⟩ := Value.LandSubjectAt.split_tuD hs
  obtain rfl := Read.det hm (.base rfl rfl)
  cases h with
  | @inert n n' hn hx hL hS =>
      rcases hmn with ((⟨vis, ℓ, α, τ_f, τs, hr⟩ | ⟨α, v, τ_f, τs, hr⟩) |
          ⟨ℓ, α₀, α, τ_p, v_c, vis, β₀, β, τ_f, τs, hr, -⟩) |
          (⟨ℓ, α, τ_p, v_c, vis, β₀, β, τ_f, τs, hr⟩ | ⟨vis, ℓ, Α_c, β, τ_f, τs, v_c, hr⟩)
      · obtain rfl := Read.det hr (.base rfl rfl)
        rcases (hL a).mpr (.inl ⟨vis, ℓ, α, τ_f, τs, rfl⟩) with
          ⟨vis', ℓ', α', τ_f', τs', rfl⟩ | ⟨α', w', τ_f', τs', rfl⟩
        · exact .inl (.inl (.inl ⟨vis', ℓ', α', τ_f', τs', .base rfl rfl⟩))
        · exact .inl (.inl (.inr ⟨α', w', τ_f', τs', .base rfl rfl⟩))
      · obtain rfl := Read.det hr (.base rfl rfl)
        rcases (hL a).mpr (.inr ⟨α, v, τ_f, τs, rfl⟩) with
          ⟨vis', ℓ', α', τ_f', τs', rfl⟩ | ⟨α', w', τ_f', τs', rfl⟩
        · exact .inl (.inl (.inl ⟨vis', ℓ', α', τ_f', τs', .base rfl rfl⟩))
        · exact .inl (.inl (.inr ⟨α', w', τ_f', τs', .base rfl rfl⟩))
      · obtain rfl := Read.det hr (.base rfl rfl)
        exact absurd trivial (hx .loan)
      · obtain rfl := Read.det hr (.base rfl rfl)
        have h' := (hS a).mpr rfl
        exact .inr (Value.softLoanAt_iff.mpr ⟨n, .base rfl rfl, h'⟩)
      · obtain rfl := Read.det hr (.base rfl rfl)
        have h' := (hS a).mpr rfl
        exact .inr (Value.softLoanAt_iff.mpr ⟨n, .base rfl rfl, h'⟩)
  | resLoan =>
      rcases hmn with ((⟨_, _, _, _, _, hr⟩ | ⟨_, _, _, _, hr⟩) |
          ⟨ℓ, α₀, α, τ_p, v_c, vis, β₀, β, τ_f, τs, hr, ha⟩) |
          (⟨ℓ, α, τ_p, v_c, vis, β₀, β, τ_f, τs, hr⟩ | ⟨_, _, _, _, _, _, _, hr⟩)
      · cases Read.det hr (.base rfl rfl)
      · cases Read.det hr (.base rfl rfl)
      · cases Read.det hr (.base rfl rfl)
        exact .inl (.inr ⟨_, _, _, _, _, _, _, _, _, _, .base rfl rfl, ha⟩)
      · cases Read.det hr (.base rfl rfl)
        exact .inr (.inl ⟨_, _, _, _, _, _, _, _, _, .base rfl rfl⟩)
      · cases Read.det hr (.base rfl rfl)
  | box | mutBorrow | tuple | adt | variants | fakeMutLoan | shrLoan | activatedResLoan
  | activatedResBorrow | ifThenElse =>
      rcases hmn with ((⟨_, _, _, _, _, hr⟩ | ⟨_, _, _, _, hr⟩) |
          ⟨_, _, _, _, _, _, _, _, _, _, hr, -⟩) |
          (⟨_, _, _, _, _, _, _, _, _, hr⟩ | ⟨_, _, _, _, _, _, _, hr⟩)
      · cases Read.det hr (.base rfl rfl)
      · cases Read.det hr (.base rfl rfl)
      · cases Read.det hr (.base rfl rfl)
      · cases Read.det hr (.base rfl rfl)
      · cases Read.det hr (.base rfl rfl)


/-! ### Walks and landing witnesses -/


/-- **A subject of `outer_nf_syn` reads back across a spine-fixed node** (round m402A): a landing
    subject by `Value.SpineFixed.subject_back_m21`; a reserved borrow with distinct lifetimes is a
    spine-inert node, related only by an inert pair, which keeps the reserved-borrow head. -/
theorem Value.SpineFixed.subjA_back_m402A {n n' : Value} {a : Lifetime}
    (h : Value.SpineFixed n n') (hs : n'.SubjA_m402A [] a) : n.SubjA_m402A [] a := by
  rcases hs with hs | hs
  · exact .inl (h.subject_back_m21 hs)
  · obtain ⟨res, ℓ, α, τ_p, τs, β₀, β, τ_f_0, τ_f, rfl, hne⟩ := hs.nil_cases
    cases h with
    | inert _ _ _ _ hrb =>
        have hh := (hrb a).mpr ⟨rfl, hne⟩
        cases n with
        | resBorrow res' ℓ' a' α' τ_p' τs' β₀' β' τ_f_0' τ_f' =>
            obtain ⟨rfl, hne'⟩ := hh
            exact .inr ⟨res', ℓ', α', τ_p', τs', β₀', β', τ_f_0', τ_f', .base rfl rfl, hne'⟩
        | _ => exact hh.elim
/-- **A structural walk along a folded spine of the new value is one of it** (round m21). -/
theorem Value.StructAtD.spineFixed_m21 {lt : Bool} {x : Value} {τ u : BC.Ty} {S : PathElems}
    (h : Value.StructAtD D lt x τ S u) :
    ∀ {x' : Value}, Value.SpineFixed x x' → x'.FoldedSpineAlong S →
      Value.StructAtD D lt x' τ S u := by
  induction h with
  | nil => exact fun _ _ => .nil
  | tyIte hlt _ _ ih₀ ih₁ => exact fun hsf hs => .tyIte hlt (ih₀ hsf hs) (ih₁ hsf hs)
  | botBelow hlt => exact fun _ _ => .botBelow hlt
  | tyMutLoan hlt _ ih => exact fun hsf hs => .tyMutLoan hlt (ih hsf hs)
  | tyShrLoan hlt _ ih => exact fun hsf hs => .tyShrLoan hlt (ih hsf hs)
  | tyMutLoanE _ ih => exact fun hsf hs => .tyMutLoanE (ih hsf hs)
  | tyShrLoanE _ ih => exact fun hsf hs => .tyShrLoanE (ih hsf hs)
  | tyResLoan hlt hres _ ih =>
      exact fun hsf hs => .tyResLoan hlt (fun h' => hres (hsf.holdsLiveRes_m21.mp h'))
        (ih hsf hs)
  | resLoanCur hlt _ ih =>
      intro x' hsf hs
      cases hsf with
      | inert _ hx _ _ => exact absurd (Value.foldedSpineAlong_cons_iff.mp hs).1 (hx _)
      | resLoan hcd =>
          exact .resLoanCur hlt (ih hcd (by simpa [Value.FoldedSpineAlong] using hs))
  | ite _ ih =>
      intro x' hsf hs
      cases hsf with
      | inert _ hx _ _ => exact absurd (Value.foldedSpineAlong_cons_iff.mp hs).1 (hx _)
      | ifThenElse hcd => exact .ite (ih hcd (by simpa [Value.FoldedSpineAlong] using hs))
  | vIte _ ih =>
      intro x' hsf hs
      cases hsf with
      | inert _ hx _ _ => exact absurd (Value.foldedSpineAlong_cons_iff.mp hs).1 (hx _)
      | ifThenElse hcd => exact .vIte (ih hcd (by simpa [Value.FoldedSpineAlong] using hs))
  | @vLoan v w τ u P hl hsp hres _ ih =>
      intro x' hsf hs
      obtain ⟨hs1, c', hc', hsc'⟩ := Value.foldedSpineAlong_cons_iff.mp hs
      obtain ⟨-, -, hfwd⟩ := hsf.step_m21 hs1
      obtain ⟨c'', hc'', hcc⟩ := hfwd w hl
      rw [hc'] at hc''
      cases hc''
      exact .vLoan hc' (fun _ => hs1) (fun h' => hres (hsf.isLiveRes_m21.mp h')) (ih hcc hsc')
  | box _ ih =>
      intro x' hsf hs
      cases hsf with
      | inert _ hx _ _ => exact absurd (Value.foldedSpineAlong_cons_iff.mp hs).1 (hx _)
      | box hcd => exact .box (ih hcd (by simpa [Value.FoldedSpineAlong] using hs))
  | mutBorrow _ ih =>
      intro x' hsf hs
      cases hsf with
      | inert _ hx _ _ => exact absurd (Value.foldedSpineAlong_cons_iff.mp hs).1 (hx _)
      | mutBorrow hcd => exact .mutBorrow (ih hcd (by simpa [Value.FoldedSpineAlong] using hs))
  | resBorrow hlt _ ih =>
      intro x' hsf hs
      cases hsf with
      | inert _ hx _ _ => exact absurd (Value.foldedSpineAlong_cons_iff.mp hs).1 (hx _)
      | mutBorrow hcd =>
          exact .resBorrow hlt (ih hcd (by simpa [Value.FoldedSpineAlong] using hs))
  | tuple hwi hτi _ ih =>
      intro x' hsf hs
      cases hsf with
      | inert _ hx _ _ => exact absurd (Value.foldedSpineAlong_cons_iff.mp hs).1 (hx _)
      | tuple hlen hrel =>
          obtain ⟨d, hd, hdd⟩ := List.spineFixed_fwd_m21 hlen hrel hwi
          obtain ⟨-, d', hd', hsd⟩ := Value.foldedSpineAlong_cons_iff.mp hs
          simp only [Value.childAt] at hd'
          rw [hd] at hd'
          cases hd'
          exact .tuple hd hτi (ih hdd hsd)
  | cons hwk hυ _ ih =>
      intro x' hsf hs
      cases hsf with
      | inert _ hx _ _ => exact absurd (Value.foldedSpineAlong_cons_iff.mp hs).1 (hx _)
      | adt hlen hrel =>
          obtain ⟨d, hd, hdd⟩ := List.spineFixed_fwd_m21 hlen hrel hwk
          obtain ⟨-, d', hd', hsd⟩ := Value.foldedSpineAlong_cons_iff.mp hs
          simp only [Value.childAt] at hd'
          rw [hd] at hd'
          cases hd'
          exact .cons hd hυ (ih hdd hsd)
  | variants hltV hnV hwk hυ _ ih =>
      intro x' hsf hs
      cases hsf with
      | inert _ hx _ _ => exact absurd (Value.foldedSpineAlong_cons_iff.mp hs).1 (hx _)
      | adt hlen hrel =>
          obtain ⟨d, hd, hdd⟩ := List.spineFixed_fwd_m21 hlen hrel hwk
          obtain ⟨-, d', hd', hsd⟩ := Value.foldedSpineAlong_cons_iff.mp hs
          simp only [Value.childAt] at hd'
          rw [hd] at hd'
          cases hd'
          exact .variants hltV hnV hd hυ (ih hdd hsd)
  | vField hltV hwk hυ _ ih =>
      intro x' hsf hs
      cases hsf with
      | inert _ hx _ _ => exact absurd (Value.foldedSpineAlong_cons_iff.mp hs).1 (hx _)
      | variants hlen hrel =>
          obtain ⟨d, hd, hdd⟩ := List.spineFixed_fwd_m21 hlen hrel hwk
          obtain ⟨-, d', hd', hsd⟩ := Value.foldedSpineAlong_cons_iff.mp hs
          simp only [Value.childAt] at hd'
          rw [hd] at hd'
          cases hd'
          exact .vField hltV hd hυ (ih hdd hsd)
  | adt hT hwk hτk _ ih =>
      intro x' hsf hs
      cases hsf with
      | inert _ hx _ _ => exact absurd (Value.foldedSpineAlong_cons_iff.mp hs).1 (hx _)
      | adt hlen hrel =>
          obtain ⟨d, hd, hdd⟩ := List.spineFixed_fwd_m21 hlen hrel hwk
          obtain ⟨-, d', hd', hsd⟩ := Value.foldedSpineAlong_cons_iff.mp hs
          simp only [Value.childAt] at hd'
          rw [hd] at hd'
          cases hd'
          exact .adt hT hd hτk (ih hdd hsd)

/-- The node read on a folded spine prefix of the new value (round m21). -/
theorem Value.SpineFixed.fwd_m21 {v v' n : Value} {Q R : PathElems} (h : Value.SpineFixed v v')
    (hs : v'.FoldedSpineAlong (Q ++ R)) (hr : Read v Q n) :
    ∃ n', Read v' Q n' ∧ Value.SpineFixed n n' ∧ n'.FoldedSpineAlong R := by
  obtain ⟨-, -, hf⟩ := h.path_m21 (Value.FoldedSpineAlong.of_append_m21 hs)
  obtain ⟨n', hr', hnn⟩ := hf n hr
  exact ⟨n', hr', hnn, ((Value.FoldedSpineAlong.append_iff_tuD hr').mp hs).2⟩

/-- **Activated content is kept along a folded spine** (round m21). -/
theorem Value.InArlArbContent.spineFixed_m21 {v v' : Value} {P : PathElems}
    (h : v.InArlArbContent P) (hsf : Value.SpineFixed v v') (hs : v'.FoldedSpineAlong P) :
    v'.InArlArbContent P := by
  obtain ⟨Q₀, R, u, rfl, hru, hu⟩ := h
  obtain ⟨u', hru', huu, hsu⟩ := hsf.fwd_m21 hs hru
  have hs1 := (Value.foldedSpineAlong_cons_iff.mp hsu).1
  refine ⟨Q₀, R, u', rfl, hru', ?_⟩
  rcases hu with ⟨α, τ_p, β, τ_f, c, rfl⟩ | ⟨α, τ_p, τ_c, β, τ_f, c, rfl⟩
  · cases huu with
    | inert _ hx _ _ => exact absurd hs1 (hx _)
    | activatedResBorrow => exact .inl ⟨_, _, _, _, _, rfl⟩
  · cases huu with
    | inert _ hx _ _ => exact absurd hs1 (hx _)
    | activatedResLoan => exact .inr ⟨_, _, _, _, _, _, rfl⟩

/-- **A hiding fold is kept along a folded spine** (round m21). -/
theorem Value.InsideFoldedHidingChainAlong.spineFixed_m21 {E : Env} {v v' : Value}
    {P : PathElems} {a : Lifetime} (h : v.InsideFoldedHidingChainAlong E P a)
    (hsf : Value.SpineFixed v v') (hs : v'.FoldedSpineAlong P) :
    v'.InsideFoldedHidingChainAlong E P a := by
  obtain ⟨Q, e, S, T, n, αs, τs, υs, ηs, ζ, φ, rfl, hr, hη⟩ := h
  obtain ⟨u', hru', huu, hsu⟩ := hsf.fwd_m21 hs hr
  have hs1 := (Value.foldedSpineAlong_cons_iff.mp hsu).1
  cases huu with
  | inert _ hx _ _ => exact absurd hs1 (hx _)
  | adt => exact ⟨Q, e, S, T, n, αs, τs, _, ηs, ζ, φ, rfl, hru', hη⟩

/-- **Deep below ⊥ is kept along a folded spine** (round m21): the anchor's node keeps its head,
    and the walk follows the spine. -/
theorem Value.BelowBotD.spineFixed_m21 {v v' : Value} {P : PathElems}
    (h : v.BelowBotD D P) (hsf : Value.SpineFixed v v') (hs : v'.FoldedSpineAlong P) :
    v'.BelowBotD D P := by
  obtain ⟨Q', x, τ, S₁, S₂, A, rfl, ⟨Q₀, hsp, hrQ, hcase⟩, hst⟩ := h
  obtain ⟨x', hrx', hxx, hsx⟩ := hsf.fwd_m21 (R := S₁ ++ S₂) (by simpa [List.append_assoc] using hs)
    hrQ
  have hst' := hst.spineFixed_m21 hxx (Value.FoldedSpineAlong.of_append_m21 hsx)
  refine ⟨Q', x', τ, S₁, S₂, A, rfl, ⟨Q₀, ?_, hrx', ?_⟩, hst'⟩
  · obtain ⟨K, rfl⟩ : Q₀ <+: Q' := by
      rcases hcase with ⟨_, _, _, _, _, _, _, _, _, _, _, rfl, -⟩ | ⟨_, _, _, _, _, rfl, -⟩ |
          ⟨_, _, _, _, _, _, rfl, -⟩
      · exact List.prefix_append _ _
      · exact List.prefix_append _ _
      · exact List.prefix_append _ _
    exact Value.FoldedSpineAlong.of_append_m21 (B := K ++ S₁ ++ S₂) (by simpa using hs)
  · rcases hcase with ⟨k, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, T_d, rfl, hr₀, hT, hk⟩ |
        ⟨α, τ_p, β, τ_f, c, rfl, hr₀, hτ⟩ | ⟨α, τ_p, τ_c, β, τ_f, c, rfl, hr₀, hc, hlr, hτ⟩
    · obtain ⟨u', hru', huu, hsu⟩ := hsf.fwd_m21 (R := .field k :: S₁ ++ S₂)
        (by simpa [List.append_assoc] using hs) hr₀
      have hs1 := (Value.foldedSpineAlong_cons_iff.mp hsu).1
      cases huu with
      | inert _ hx _ _ => exact absurd hs1 (hx _)
      | adt => exact .inl ⟨k, T, n, αs, θ₀, τs, _, ηs, ζ, φ, T_d, rfl, hru', hT, hk⟩
    · obtain ⟨u', hru', huu, hsu⟩ := hsf.fwd_m21 (R := .loan :: S₁ ++ S₂)
        (by simpa [List.append_assoc] using hs) hr₀
      have hs1 := (Value.foldedSpineAlong_cons_iff.mp hsu).1
      cases huu with
      | inert _ hx _ _ => exact absurd hs1 (hx _)
      | activatedResBorrow => exact .inr (.inl ⟨α, τ_p, β, τ_f, _, rfl, hru', hτ⟩)
    · obtain ⟨u', hru', huu, hsu⟩ := hsf.fwd_m21 (R := .loan :: .loan :: S₁ ++ S₂)
        (by simpa [List.append_assoc] using hs) hr₀
      have hs1 := (Value.foldedSpineAlong_cons_iff.mp hsu).1
      cases huu with
      | inert _ hx _ _ => exact absurd hs1 (hx _)
      | activatedResLoan hcd =>
          have hsc : _ := (Value.foldedSpineAlong_cons_iff.mp hsu).2
          obtain ⟨c', hc', hsc'⟩ := hsc
          simp only [Value.childAt, Option.some.injEq] at hc'
          subst hc'
          refine .inr (.inr ⟨α, τ_p, τ_c, β, τ_f, _, rfl, hru', ?_,
            fun h' => hlr (hcd.holdsLiveRes_m21.mp h'), hτ⟩)
          exact (Value.foldedSpineAlong_cons_iff.mp hsc').1

/-- **A landing is kept along a spine-fixed rewrite** (round m21). -/
theorem Value.LandedAt.spineFixed_m21 {E : Env} {v v' : Value} {P : PathElems}
    {a : Lifetime} (h : v.LandedAt D E P a) (hsf : Value.SpineFixed v v') :
    v'.LandedAt D E P a := by
  by_cases hs : v'.FoldedSpineAlong P
  · rcases h with hns | hbb | harl | hfc
    · exact absurd (hsf.path_m21 hs).1 hns
    · exact .inr (.inl (hbb.spineFixed_m21 hsf hs))
    · exact .inr (.inr (.inl (harl.spineFixed_m21 hsf hs)))
    · exact .inr (.inr (.inr (hfc.spineFixed_m21 hsf hs)))
  · exact .inl hs


/-- **A promise landing is kept along a spine-fixed rewrite of the root**, the borrow's content
    being rewritten spine-fixed (round m21). -/
theorem Value.PromiseLanded.spineFixed_m21 {E : Env} {v v' w w' : Value} {S X : PathElems}
    {τ_p : BC.Ty} {a : Lifetime} (h : Value.PromiseLanded D E v S w τ_p X a)
    (hsf : Value.SpineFixed v v') (hw : Value.SpineFixed w w')
    (hroot : v'.FoldedSpineAlong (S ++ .deref :: X) ∨ ¬ w'.FoldedSpineAlong X) :
    Value.PromiseLanded D E v' S w' τ_p X a := by
  by_cases hs : w'.FoldedSpineAlong X
  · have hsr : v'.FoldedSpineAlong (S ++ .deref :: X) := by
      rcases hroot with h' | h'
      · exact h'
      · exact absurd hs h'
    rcases h with ⟨S₁, S₂, B, rfl, hst⟩ | hns | hbb | harl | hfc
    · exact .inl ⟨S₁, S₂, B, rfl, hst.spineFixed_m21 hw (Value.FoldedSpineAlong.of_append_m21 hs)⟩
    · exact absurd (hw.path_m21 hs).1 hns
    · exact .inr (.inr (.inl (hbb.spineFixed_m21 hw hs)))
    · exact .inr (.inr (.inr (.inl (harl.spineFixed_m21 hw hs))))
    · exact .inr (.inr (.inr (.inr (hfc.spineFixed_m21 hsf hsr))))
  · exact .inr (.inl hs)

/-! ### The environment kits -/

/-- **`loans_landed` across a spine-fixed rewrite of a binding** keeping the hidden lifetimes and
    the anchors (round m21). -/
theorem Env.LoansLanded.spineFixed_m21 {Γ : BC.LftCtx} {Ω : Env} {i : Nat} {b : Binder}
    {v v' : Value} (h : Env.LoansLanded D Γ Ω) (hget : Ω.bindings[i]? = some (b, v))
    (hsf : Value.SpineFixed v v')
    (hH : ∀ a, a ∈ (Ω.update i v').hidden ↔ a ∈ Ω.hidden)
    (hA : ∀ p, p ∈ (Ω.update i v').anchors ↔ p ∈ Ω.anchors) :
    Env.LoansLanded D Γ (Ω.update i v') := by
  have hC : ∀ a, Env.chain Ω a ⊆ Env.chain (Ω.update i v') a := fun a =>
    (Env.chain_congr_perm hH hA a).symm.subset
  have hbind := Env.bindings_update Ω i v' hget
  have hlt : i < Ω.bindings.length := (List.getElem?_eq_some_iff.mp hget).1
  have hcur := Env.curFrame_bindings_length_update Ω i v'
  intro j x r P a hb hlP hc
  have hc₀ : a ∈ Ω.hidden ∨ (Ω.curFrame.bindings.length ≤ j ∧ a ∉ Γ.frozen) := by
    rcases hc with hc | ⟨hj, hf⟩
    · exact .inl ((hH a).mp hc)
    · exact .inr ⟨hcur ▸ hj, hf⟩
  by_cases hji : j = i
  · subst hji
    rw [hbind, List.getElem?_set_self hlt] at hb
    obtain ⟨hb', rfl⟩ := Prod.mk.inj (Option.some.inj hb)
    subst hb'
    by_cases hs : v'.FoldedSpineAlong P
    · obtain ⟨y', hry', hy'⟩ := Value.LandSubjectAt.split_tuD hlP
      obtain ⟨-, hback, -⟩ := hsf.path_m21 hs
      obtain ⟨y, hry, hyy⟩ := hback y' hry'
      have hl₀ := Value.LandSubjectAt.of_read_tuD hry (hyy.subject_back_m21 hy')
      exact ((h j x v P a hget hl₀ hc₀).spineFixed_m21 hsf).of_chain_kst (hC a)
    · exact .inl hs
  · rw [hbind, List.getElem?_set_ne (Ne.symm hji)] at hb
    exact (h j x r P a hb hlP hc₀).of_chain_kst (hC a)


/-- **The stored-clause twin of `Env.LoansLanded.spineFixed_m21`** (round m98I, LL-HS/EC: the same proof for the
    bindings below the current frame). -/
theorem Env.LoansLandedOuter.spineFixed_m98I {Γ : BC.LftCtx} {Ω : Env} {i : Nat} {b : Binder}
    {v v' : Value} (h : Env.LoansLandedOuter D Γ Ω) (hget : Ω.bindings[i]? = some (b, v))
    (hsf : Value.SpineFixed v v')
    (hH : ∀ a, a ∈ (Ω.update i v').hidden ↔ a ∈ Ω.hidden)
    (hA : ∀ p, p ∈ (Ω.update i v').anchors ↔ p ∈ Ω.anchors) :
    Env.LoansLandedOuter D Γ (Ω.update i v') := by
  have hC : ∀ a, Env.chain Ω a ⊆ Env.chain (Ω.update i v') a := fun a =>
    (Env.chain_congr_perm hH hA a).symm.subset
  have hbind := Env.bindings_update Ω i v' hget
  have hlt : i < Ω.bindings.length := (List.getElem?_eq_some_iff.mp hget).1
  have hcur := Env.curFrame_bindings_length_update Ω i v'
  intro j x r P a hb hlP hle hc
  have hle₀ : Ω.curFrame.bindings.length ≤ j := hcur ▸ hle
  have hc₀ : a ∈ Ω.hidden ∨ a ∉ Γ.frozen := by
    rcases hc with hc | hf
    · exact .inl ((hH a).mp hc)
    · exact .inr hf
  by_cases hji : j = i
  · subst hji
    rw [hbind, List.getElem?_set_self hlt] at hb
    obtain ⟨hb', rfl⟩ := Prod.mk.inj (Option.some.inj hb)
    subst hb'
    by_cases hs : v'.FoldedSpineAlong P
    · obtain ⟨y', hry', hy'⟩ := Value.LandSubjectAt.split_tuD hlP
      obtain ⟨-, hback, -⟩ := hsf.path_m21 hs
      obtain ⟨y, hry, hyy⟩ := hback y' hry'
      have hl₀ := Value.LandSubjectAt.of_read_tuD hry (hyy.subject_back_m21 hy')
      exact ((h j x v P a hget hl₀ hle₀ hc₀).spineFixed_m21 hsf).of_chain_kst (hC a)
    · exact .inl hs
  · rw [hbind, List.getElem?_set_ne (Ne.symm hji)] at hb
    exact (h j x r P a hb hlP hle₀ hc₀).of_chain_kst (hC a)

/-- **`promise_landed` across a spine-fixed rewrite of a binding** keeping the hidden lifetimes
    and the anchors (round m21). -/
theorem Env.PromiseLandedInv.spineFixed_m21 {Γ : BC.LftCtx} {Ω : Env} {i : Nat} {b : Binder}
    {v v' : Value} (h : Env.PromiseLandedInv D Γ Ω) (hget : Ω.bindings[i]? = some (b, v))
    (hsf : Value.SpineFixed v v')
    (hH : ∀ a, a ∈ (Ω.update i v').hidden ↔ a ∈ Ω.hidden)
    (hA : ∀ p, p ∈ (Ω.update i v').anchors ↔ p ∈ Ω.anchors) :
    Env.PromiseLandedInv D Γ (Ω.update i v') := by
  have hC : ∀ a, Env.chain Ω a ⊆ Env.chain (Ω.update i v') a := fun a =>
    (Env.chain_congr_perm hH hA a).symm.subset
  have hbind := Env.bindings_update Ω i v' hget
  have hlt : i < Ω.bindings.length := (List.getElem?_eq_some_iff.mp hget).1
  have hcur := Env.curFrame_bindings_length_update Ω i v'
  intro j x r S ℓ α₀ α τ_p_0 τ_p w X a hb hrS hsub hexp hlX ha
  have hsub₀ : Env.PromiseSubject Γ Ω j α₀ α := by
    rcases hsub with (hh₀ | ⟨c, hc, hch⟩) | ⟨hj, h'⟩
    · exact .inl (.inl ((hH _).mp hh₀))
    · exact .inl (.inr ⟨c, hc, (hH _).mp hch⟩)
    · exact .inr ⟨hcur ▸ hj, h'⟩
  have ha₀ : a ∈ Ω.hidden ∨ (Ω.curFrame.bindings.length ≤ j ∧ a ∉ Γ.frozen) := by
    rcases ha with ha | ⟨hj, hf⟩
    · exact .inl ((hH _).mp ha)
    · exact .inr ⟨hcur ▸ hj, hf⟩
  by_cases hji : j = i
  · subst hji
    rw [hbind, List.getElem?_set_self hlt] at hb
    obtain ⟨hb', rfl⟩ := Prod.mk.inj (Option.some.inj hb)
    subst hb'
    obtain ⟨hFS, hback, -⟩ := hsf.path_m21 hexp.1
    obtain ⟨y, hry, hyy⟩ := hback _ hrS
    cases hyy with
    | inert _ hx _ _ => exact (hx .deref (by simp [Value.FoldedSpineAlong])).elim
    | @mutBorrow _ _ _ _ _ w₀ _ hww =>
    have hexp₀ : v.ExposedMB D S :=
      ⟨hFS, fun hbb => hexp.2.1 (hbb.spineFixed_m21 hsf hexp.1),
        fun harl => hexp.2.2 (harl.spineFixed_m21 hsf hexp.1)⟩
    by_cases hsX : w.FoldedSpineAlong X
    · obtain ⟨y', hry', hy'⟩ := Value.LandSubjectAt.split_tuD hlX
      obtain ⟨-, hbw, -⟩ := hww.path_m21 hsX
      obtain ⟨z, hrz, hzz⟩ := hbw y' hry'
      have hl₀ := Value.LandSubjectAt.of_read_tuD hrz (hzz.subject_back_m21 hy')
      have hp := h j x v S ℓ α₀ α τ_p_0 τ_p w₀ X a hget hry hsub₀ hexp₀ hl₀ ha₀
      refine (hp.spineFixed_m21 hsf hww (.inl ?_)).of_chain (hC a)
      exact (Value.FoldedSpineAlong.append_iff_tuD hrS).mpr
        ⟨hexp.1, by simpa [Value.FoldedSpineAlong] using hsX⟩
    · exact .inr (.inl hsX)
  · rw [hbind, List.getElem?_set_ne (Ne.symm hji)] at hb
    exact (h j x r S ℓ α₀ α τ_p_0 τ_p w X a hb hrS hsub₀ hexp hlX ha₀).of_chain (hC a)


/-- **The stored-clause twin of `Env.PromiseLandedInv.spineFixed_m21`** (round m98I, LL-HS/EC: the same proof for the
    bindings below the current frame). -/
theorem Env.PromiseLandedOuter.spineFixed_m98I {Γ : BC.LftCtx} {Ω : Env} {i : Nat} {b : Binder}
    {v v' : Value} (h : Env.PromiseLandedOuter D Γ Ω) (hget : Ω.bindings[i]? = some (b, v))
    (hsf : Value.SpineFixed v v')
    (hH : ∀ a, a ∈ (Ω.update i v').hidden ↔ a ∈ Ω.hidden)
    (hA : ∀ p, p ∈ (Ω.update i v').anchors ↔ p ∈ Ω.anchors) :
    Env.PromiseLandedOuter D Γ (Ω.update i v') := by
  have hC : ∀ a, Env.chain Ω a ⊆ Env.chain (Ω.update i v') a := fun a =>
    (Env.chain_congr_perm hH hA a).symm.subset
  have hbind := Env.bindings_update Ω i v' hget
  have hlt : i < Ω.bindings.length := (List.getElem?_eq_some_iff.mp hget).1
  have hcur := Env.curFrame_bindings_length_update Ω i v'
  intro j x r S ℓ α₀ α τ_p_0 τ_p w X a hb hrS hle hsub hexp hlX ha
  have hsub₀ : Env.PromiseSubject Γ Ω j α₀ α := by
    rcases hsub with (hh₀ | ⟨c, hc, hch⟩) | ⟨hj, h'⟩
    · exact .inl (.inl ((hH _).mp hh₀))
    · exact .inl (.inr ⟨c, hc, (hH _).mp hch⟩)
    · exact .inr ⟨hcur ▸ hj, h'⟩
  have hle₀ : Ω.curFrame.bindings.length ≤ j := hcur ▸ hle
  have ha₀ : a ∈ Ω.hidden ∨ a ∉ Γ.frozen := by
    rcases ha with ha | hf
    · exact .inl ((hH _).mp ha)
    · exact .inr hf
  by_cases hji : j = i
  · subst hji
    rw [hbind, List.getElem?_set_self hlt] at hb
    obtain ⟨hb', rfl⟩ := Prod.mk.inj (Option.some.inj hb)
    subst hb'
    obtain ⟨hFS, hback, -⟩ := hsf.path_m21 hexp.1
    obtain ⟨y, hry, hyy⟩ := hback _ hrS
    cases hyy with
    | inert _ hx _ _ => exact (hx .deref (by simp [Value.FoldedSpineAlong])).elim
    | @mutBorrow _ _ _ _ _ w₀ _ hww =>
    have hexp₀ : v.ExposedMB D S :=
      ⟨hFS, fun hbb => hexp.2.1 (hbb.spineFixed_m21 hsf hexp.1),
        fun harl => hexp.2.2 (harl.spineFixed_m21 hsf hexp.1)⟩
    by_cases hsX : w.FoldedSpineAlong X
    · obtain ⟨y', hry', hy'⟩ := Value.LandSubjectAt.split_tuD hlX
      obtain ⟨-, hbw, -⟩ := hww.path_m21 hsX
      obtain ⟨z, hrz, hzz⟩ := hbw y' hry'
      have hl₀ := Value.LandSubjectAt.of_read_tuD hrz (hzz.subject_back_m21 hy')
      have hp := h j x v S ℓ α₀ α τ_p_0 τ_p w₀ X a hget hry hle₀ hsub₀ hexp₀ hl₀ ha₀
      refine (hp.spineFixed_m21 hsf hww (.inl ?_)).of_chain (hC a)
      exact (Value.FoldedSpineAlong.append_iff_tuD hrS).mpr
        ⟨hexp.1, by simpa [Value.FoldedSpineAlong] using hsX⟩
    · exact .inr (.inl hsX)
  · rw [hbind, List.getElem?_set_ne (Ne.symm hji)] at hb
    exact (h j x r S ℓ α₀ α τ_p_0 τ_p w X a hb hrS hle₀ hsub₀ hexp hlX ha₀).of_chain (hC a)


/-- **`outer_nf_syn` along a spine-fixed rewrite of one binding** (round m354A; the syntactic twin
    of `Env.LoansLandedOuter.spineFixed_m98I`: on the rewritten spine a subject is the source's,
    whose activated content or hiding-chain fold is kept; off it, it is off the spine). -/
theorem Env.OuterNFSyn_m349I.spineFixed_m354A {Γ : BC.LftCtx} {Ω : Env} {i : Nat} {b : Binder}
    {v v' : Value} (h : Env.OuterNFSyn_m349I Γ Ω) (hget : Ω.bindings[i]? = some (b, v))
    (hsf : Value.SpineFixed v v')
    (hH : ∀ a, a ∈ (Ω.update i v').hidden ↔ a ∈ Ω.hidden)
    (hA : ∀ p, p ∈ (Ω.update i v').anchors ↔ p ∈ Ω.anchors) :
    Env.OuterNFSyn_m349I Γ (Ω.update i v') := by
  have hC := Env.chain_sub_of_iff_m354A hH hA
  have hfz : Env.frz Γ Ω ⊆ Env.frz Γ (Ω.update i v') :=
    Env.frz_sub_of_iff_m367B subset_rfl hA
  have hbind := Env.bindings_update Ω i v' hget
  have hlt : i < Ω.bindings.length := (List.getElem?_eq_some_iff.mp hget).1
  intro j x r P a hle hb hsubj
  rw [Env.curFrame_bindings_length_update] at hle
  by_cases hji : j = i
  · subst hji
    rw [hbind, List.getElem?_set_self hlt] at hb
    obtain ⟨hb', rfl⟩ := Prod.mk.inj (Option.some.inj hb)
    subst hb'
    by_cases hs : v'.FoldedSpineAlong P
    · obtain ⟨-, hback, -⟩ := hsf.path_m21 hs
      have hsubj₀ : (v.LandSubjectAt P a ∧ a ∉ Γ.frozen) ∨
          (v.RbNeAt_m402A P a ∧ a ∉ Γ.frozen ∧ a ∉ Env.frz Γ Ω) := by
        rcases hsubj with ⟨hl, hf⟩ | ⟨hr, hf, hfrz⟩
        · obtain ⟨y', hry', hy'⟩ := Value.LandSubjectAt.split_tuD hl
          obtain ⟨y, hry, hyy⟩ := hback y' hry'
          exact .inl ⟨Value.LandSubjectAt.of_read_tuD hry (hyy.subject_back_m21 hy'), hf⟩
        · obtain ⟨y', hry', hy'⟩ := hr.split
          obtain ⟨y, hry, hyy⟩ := hback y' hry'
          obtain ⟨res, ℓ, α, τ_p, τs, β₀, β, τ_f_0, τ_f, rfl, hne⟩ := hy'.nil_cases
          cases hyy with
          | inert _ _ _ _ hrb =>
              have hh := (hrb a).mpr ⟨rfl, hne⟩
              cases y with
              | resBorrow res' ℓ' a' α' τ_p' τs' β₀' β' τ_f_0' τ_f' =>
                  obtain ⟨rfl, hne'⟩ := hh
                  exact .inr ⟨⟨res', ℓ', α', τ_p', τs', β₀', β', τ_f_0', τ_f', hry, hne'⟩,
                    hf, fun h' => hfrz (hfz h')⟩
              | _ => exact hh.elim
      rcases h j x v P a hle hget hsubj₀ with hns | hfc
      · exact absurd (hsf.path_m21 hs).1 hns
      · exact .inr ((hfc.spineFixed_m21 hsf hs).of_chain_m354A hC)
    · exact .inl hs
  · rw [hbind, List.getElem?_set_ne (Ne.symm hji)] at hb
    have hsubj₀ : (r.LandSubjectAt P a ∧ a ∉ Γ.frozen) ∨
        (r.RbNeAt_m402A P a ∧ a ∉ Γ.frozen ∧ a ∉ Env.frz Γ Ω) := by
      rcases hsubj with ⟨hl, hf⟩ | ⟨hr, hf, hfrz⟩
      · exact .inl ⟨hl, hf⟩
      · exact .inr ⟨hr, hf, fun h' => hfrz (hfz h')⟩
    rcases h j x r P a hle hb hsubj₀ with h1 | h3
    · exact .inl h1
    · exact .inr (h3.of_chain_m354A hC)

/-- A mutable borrow of the new value at a spine-fixed node is one of the old value, with the same
    header (round m367B): a spine-inert node is no mutable borrow (a folded spine leaves it). -/
theorem Value.SpineFixed.mb_back_m367B {n n' : Value} {ℓ : LoanId} {α₀ : Lifetime}
    {α : Option Lifetime} {τ0 τ : BC.Ty} {w : Value}
    (h : Value.SpineFixed n n') (he : n' = .mutBorrow ℓ α₀ α τ0 τ w) :
    ∃ w₀, n = .mutBorrow ℓ α₀ α τ0 τ w₀ := by
  subst he
  cases h with
  | inert _ hx _ _ => exact absurd (by simp [Value.FoldedSpineAlong]) (hx .deref)
  | mutBorrow _ => exact ⟨_, rfl⟩

/-- **`outer_mb_syn` along a spine-fixed rewrite of one binding** (round m367B; the borrow twin of
    `Env.OuterNFSyn_m349I.spineFixed_m354A`: on the rewritten spine a subject is the source's,
    whose activated content or hiding-chain fold is kept; off it, it is off the spine). -/
theorem Env.OuterMbSyn_m353I.spineFixed_m367B {Γ : BC.LftCtx} {Ω : Env} {i : Nat} {b : Binder}
    {v v' : Value} (h : Env.OuterMbSyn_m353I Γ Ω) (hget : Ω.bindings[i]? = some (b, v))
    (hsf : Value.SpineFixed v v')
    (hH : ∀ a, a ∈ (Ω.update i v').hidden ↔ a ∈ Ω.hidden)
    (hA : ∀ p, p ∈ (Ω.update i v').anchors ↔ p ∈ Ω.anchors) :
    Env.OuterMbSyn_m353I Γ (Ω.update i v') := by
  have hC := Env.chain_sub_of_iff_m354A hH hA
  have hfz := Env.frz_sub_of_iff_m367B (Γ := Γ) subset_rfl hA
  have hbind := Env.bindings_update Ω i v' hget
  have hlt : i < Ω.bindings.length := (List.getElem?_eq_some_iff.mp hget).1
  intro j x r P ℓ α₀ α τ_p_0 τ_p w hle hb hr
  rw [Env.curFrame_bindings_length_update] at hle
  by_cases hji : j = i
  · subst hji
    rw [hbind, List.getElem?_set_self hlt] at hb
    obtain ⟨hb', rfl⟩ := Prod.mk.inj (Option.some.inj hb)
    subst hb'
    by_cases hs : v'.FoldedSpineAlong P
    · obtain ⟨-, hback, -⟩ := hsf.path_m21 hs
      obtain ⟨y, hry, hyy⟩ := hback _ hr
      obtain ⟨w₀, rfl⟩ := hyy.mb_back_m367B rfl
      have h' := h j x v P ℓ α₀ α τ_p_0 τ_p w₀ hle hget hry
      refine ⟨fun hf hfrz => ?_, fun a ha hf hfrz => ?_⟩
      · rcases h'.1 hf (fun hm => hfrz (hfz hm)) with hns | hfc
        · exact absurd (hsf.path_m21 hs).1 hns
        · exact .inr ((hfc.spineFixed_m21 hsf hs).of_chain_m354A hC)
      · rcases h'.2 a ha hf (fun hm => hfrz (hfz hm)) with hns | hfc
        · exact absurd (hsf.path_m21 hs).1 hns
        · exact .inr ((hfc.spineFixed_m21 hsf hs).of_chain_m354A hC)
    · exact ⟨fun _ _ => .inl hs, fun _ _ _ _ => .inl hs⟩
  · rw [hbind, List.getElem?_set_ne (Ne.symm hji)] at hb
    have h' := h j x r P ℓ α₀ α τ_p_0 τ_p w hle hb hr
    exact ⟨fun hf hfrz => Value.synMb_of_chain_m367B (h'.1 hf (fun hm => hfrz (hfz hm))) hC,
      fun a ha hf hfrz => Value.synMb_of_chain_m367B (h'.2 a ha hf (fun hm => hfrz (hfz hm))) hC⟩

end BorrowCheck.LLBCA
