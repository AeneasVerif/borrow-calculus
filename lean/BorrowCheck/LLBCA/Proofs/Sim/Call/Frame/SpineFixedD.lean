module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.TrackedUncrossableDWrite
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.SpineFixed

@[expose] public section

/-! # P3D across a spine-fixed rewrite (proof layer)

Round 39 (`reports/bc3-w1-r39.md`); fix F-A′ of `reports/bc3-atk-cycrepr.md` §4, the route of its
`of_spineFixed`. A spine-fixed pair (`Value.SpineFixed`) keeps every node a folded spine leaves,
up to related children; the notions of `Environment/DeepBot.lean` read a value only along folded
spines (the crossing walk stays on them, `Value.StructAtD.spine_of_cross_tuD`; the landing reads
are made at spine paths), so they correspond:

* `Value.SpineFixed.read_tuD`: nodes read along a spine are related;
* `Value.StructAtD.spineFixed_tuD`: a walk along a spine is a walk of the related node;
* `Value.TypeAnchor.spineFixed_tuD`, `Value.BelowBotD.spineFixed_tuD`,
  `Value.InArlArbContent.spineFixed_tuD`, `Value.InsideFoldedHidingChainAlong.spineFixed_tuD`:
  the anchors, deep ⊥, the activated contents and the hiding folds at spine paths. -/

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx}

/-- Symmetry of the spine-fixed relation. -/
theorem Value.SpineFixed.symm_tuD {v v' : Value} (h : Value.SpineFixed v v') :
    Value.SpineFixed v' v := by
  induction h with
  | inert hn hx hl hs hrb =>
      exact .inert hx hn (fun α₀ => (hl α₀).symm) (fun a => (hs a).symm) fun a => (hrb a).symm
  | box _ ih => exact .box ih
  | mutBorrow _ ih => exact .mutBorrow ih
  | tuple hlen _ ih => exact .tuple hlen.symm fun i h₁ h₂ => ih i h₂ h₁
  | adt hlen _ ih => exact .adt hlen.symm fun i h₁ h₂ => ih i h₂ h₁
  | variants hlen _ ih => exact .variants hlen.symm fun i h₁ h₂ => ih i h₂ h₁
  | fakeMutLoan _ ih => exact .fakeMutLoan ih
  | shrLoan _ ih => exact .shrLoan ih
  | resLoan _ ih => exact .resLoan ih
  | activatedResLoan _ ih => exact .activatedResLoan ih
  | activatedResBorrow _ ih => exact .activatedResBorrow ih
  | ifThenElse _ ih => exact .ifThenElse ih

/-- **A child a folded spine enters is related to the other side's child.** -/
theorem Value.SpineFixed.child_tuD {n n' c : Value} {e : PathElem}
    (h : Value.SpineFixed n n') (hs : n.FoldedSpineAlong [e]) (hc : n.childAt e = some c) :
    ∃ d, n'.childAt e = some d ∧ Value.SpineFixed c d := by
  cases h with
  | inert hn => exact absurd hs (hn e)
  | @box c₀ d hcd =>
      cases e with
      | deref =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          exact ⟨d, rfl, hcd⟩
      | var | loan | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc
  | @mutBorrow _ _ _ _ _ c₀ d hcd =>
      cases e with
      | deref =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          exact ⟨d, rfl, hcd⟩
      | var | loan | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc
  | @tuple cs ds hlen hrel =>
      cases e with
      | field i =>
          simp only [Value.childAt] at hc ⊢
          obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hc
          exact ⟨ds[i], List.getElem?_eq_getElem (hlen ▸ hi), hrel i hi (hlen ▸ hi)⟩
      | var | deref | loan | cycle | bot | ifThenElse => simp [Value.childAt] at hc
  | @adt _ _ _ _ _ _ _ _ cs ds hlen hrel =>
      cases e with
      | field i =>
          simp only [Value.childAt] at hc ⊢
          obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hc
          exact ⟨ds[i], List.getElem?_eq_getElem (hlen ▸ hi), hrel i hi (hlen ▸ hi)⟩
      | var | deref | loan | cycle | bot | ifThenElse => simp [Value.childAt] at hc
  | @variants _ _ _ _ cs ds hlen hrel =>
      cases e with
      | field i =>
          simp only [Value.childAt] at hc ⊢
          obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hc
          exact ⟨ds[i], List.getElem?_eq_getElem (hlen ▸ hi), hrel i hi (hlen ▸ hi)⟩
      | var | deref | loan | cycle | bot | ifThenElse => simp [Value.childAt] at hc
  | @fakeMutLoan _ c₀ d hcd =>
      cases e with
      | loan =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          exact ⟨d, rfl, hcd⟩
      | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc
  | @shrLoan _ _ _ c₀ d hcd =>
      cases e with
      | loan =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          exact ⟨d, rfl, hcd⟩
      | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc
  | @resLoan _ _ _ _ _ _ _ _ _ _ c₀ d hcd =>
      cases e with
      | loan =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          exact ⟨d, rfl, hcd⟩
      | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc
  | @activatedResLoan _ _ _ _ _ c₀ d hcd =>
      cases e with
      | loan =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          exact ⟨d, rfl, hcd⟩
      | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc
  | @activatedResBorrow _ _ _ _ c₀ d hcd =>
      cases e with
      | loan =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          exact ⟨d, rfl, hcd⟩
      | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc
  | @ifThenElse _ _ _ _ c₀ d hcd =>
      cases e with
      | ifThenElse =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          exact ⟨d, rfl, hcd⟩
      | var | deref | loan | cycle | bot | field => simp [Value.childAt] at hc

/-- **Nodes read along a folded spine are related.** -/
theorem Value.SpineFixed.read_tuD : ∀ {P : PathElems} {n n' x : Value},
    Value.SpineFixed n n' → n.FoldedSpineAlong P → Read n P x →
      ∃ x', Read n' P x' ∧ Value.SpineFixed x x'
  | [], n, n', x, h, _, hr => by
      obtain rfl := Read.det hr (.base rfl rfl)
      exact ⟨n', .base rfl rfl, h⟩
  | e :: P, n, n', x, h, hs, hr => by
      obtain ⟨hs₁, c, hc, hsP⟩ := Value.foldedSpineAlong_cons_iff.mp hs
      obtain ⟨c₀, hc₀, hr'⟩ := Read.cons_iff.mp hr
      rw [hc] at hc₀
      cases hc₀
      obtain ⟨d, hd, hcd⟩ := h.child_tuD hs₁ hc
      obtain ⟨x', hx', hxx⟩ := Value.SpineFixed.read_tuD hcd hsP hr'
      exact ⟨x', Read.cons_iff.mpr ⟨d, hd, hx'⟩, hxx⟩

/-- Only a conditional value has a conditional child, on both sides. -/
theorem Value.SpineFixed.childAt_ite_none_tuD {n n' : Value} (h : Value.SpineFixed n n')
    (hn : n.childAt .ifThenElse = none) : n'.childAt .ifThenElse = none := by
  cases h with
  | inert _ hx =>
      cases n' with
      | ifThenElse => exact absurd (by simp [Value.FoldedSpineAlong]) (hx .ifThenElse)
      | bot o | deadMutBorrow _ _ _ _ _ o | deadShrBorrow _ _ _ o =>
          cases o with | none | some => rfl
      | lit | var | tuple | mutLoan | mutBorrow | cyclicMutLoan
      | cyclicMutBorrow | pinnedMutBorrow | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow
      | resBorrow | activatedResBorrow | cyclicResBorrow | resLoan
      | activatedResLoan | cyclicResLoan | box | adt | variants | fnPtr => rfl
  | ifThenElse => simp [Value.childAt] at hn
  | box | mutBorrow | tuple | adt | variants | fakeMutLoan | shrLoan | resLoan | activatedResLoan
  | activatedResBorrow => rfl

/-- A mutable-loan head is kept. -/
theorem Value.SpineFixed.loanHead_tuD {n n' : Value} {α₀ : Lifetime} (h : Value.SpineFixed n n')
    (hl : n.LoanHeadSF α₀) : n'.LoanHeadSF α₀ := by
  cases h with
  | inert _ _ hiff => exact (hiff α₀).mp hl
  | box | mutBorrow | tuple | adt | variants | fakeMutLoan | shrLoan | resLoan | activatedResLoan
  | activatedResBorrow | ifThenElse =>
      rcases hl with ⟨_, _, _, _, _, he⟩ | ⟨_, _, _, _, he⟩
      · cases he
      · cases he

/-- A soft-subject head is kept (round m9). -/
theorem Value.SpineFixed.softHead_tuD {n n' : Value} {a : Lifetime} (h : Value.SpineFixed n n')
    (hl : n.SoftHeadSF a) : n'.SoftHeadSF a := by
  cases h with
  | inert _ _ _ hiff => exact (hiff a).mp hl
  | @resLoan res =>
      cases res with
      | true => simp [Value.SoftHeadSF] at hl
      | false => simpa [Value.SoftHeadSF] using hl
  | box | mutBorrow | tuple | adt | variants | fakeMutLoan | shrLoan | activatedResLoan
  | activatedResBorrow | ifThenElse => simp [Value.SoftHeadSF] at hl

/-- A prefix of a folded spine is a folded spine. -/
theorem Value.FoldedSpineAlong.of_append_tuD : ∀ {A B : PathElems} {v : Value},
    v.FoldedSpineAlong (A ++ B) → v.FoldedSpineAlong A
  | [], _, _, _ => trivial
  | e :: A, B, v, h => by
      obtain ⟨hs, c, hc, h'⟩ := Value.foldedSpineAlong_cons_iff.mp h
      exact Value.foldedSpineAlong_cons_iff.mpr ⟨hs, c, hc, Value.FoldedSpineAlong.of_append_tuD h'⟩

/-- **A crossing walk stays on a folded spine.** -/
theorem Value.StructAtD.spine_of_cross_tuD {x : Value} {τ u : BC.Ty} {P : PathElems}
    (h : Value.StructAtD D false x τ P u) : x.FoldedSpineAlong P := by
  induction h with
  | nil => trivial
  | tyIte hlt => cases hlt
  | botBelow hlt => cases hlt
  | tyMutLoan hlt => cases hlt
  | tyShrLoan hlt => cases hlt
  | tyMutLoanE _ ih => exact ih
  | tyShrLoanE _ ih => exact ih
  | tyResLoan hlt => cases hlt
  | resLoanCur hlt => cases hlt
  | resBorrow hlt => cases hlt
  | ite _ ih => exact ih
  | vIte _ ih => exact ih
  | vLoan hl hsp _ _ ih => exact Value.foldedSpineAlong_cons_iff.mpr ⟨hsp rfl, _, hl, ih⟩
  | box _ ih => exact ih
  | mutBorrow _ ih => exact ih
  | tuple hwi _ _ ih => exact ⟨_, hwi, ih⟩
  | cons hwk _ _ ih => exact ⟨_, hwk, ih⟩
  | variants hltV hnV hwk _ _ ih => exact ⟨_, hwk, ih⟩
  | vField hltV hwk _ _ ih => exact ⟨_, hwk, ih⟩
  | adt _ hwk _ _ ih => exact ⟨_, hwk, ih⟩

/-- Being a live reservation is kept by a spine-fixed pair (a live reservation is left by a folded
    spine, so it is no inert node). -/
theorem Value.SpineFixed.liveRes_iff_tuD {n n' : Value} (h : Value.SpineFixed n n') :
    n.IsLiveRes ↔ n'.IsLiveRes := by
  have hin : ∀ {m : Value}, m.SpineInert → ¬ m.IsLiveRes := fun {m} hm hl => by
    obtain ⟨ℓ, α₀, α, τp, w, vis, β₀, β, τf, τs, rfl⟩ := Value.IsLiveRes.eq_tuD hl
    exact hm .loan trivial
  cases h with
  | inert hn hx => exact ⟨fun h₁ => absurd h₁ (hin hn), fun h₁ => absurd h₁ (hin hx)⟩
  | @resLoan res =>
      cases res with
      | true => exact Iff.rfl
      | false => exact Iff.rfl
  | box | mutBorrow | tuple | adt | variants | fakeMutLoan | shrLoan | activatedResLoan
  | activatedResBorrow | ifThenElse => exact Iff.rfl

/-- (Fix T) Holding a live reservation is kept by a spine-fixed pair: the holders are left by a
    folded spine, so they are no inert nodes, and the holding chain is related pointwise. -/
theorem Value.SpineFixed.holdsLiveRes_iff_tuD {n n' : Value} (h : Value.SpineFixed n n') :
    n.HoldsLiveRes ↔ n'.HoldsLiveRes := by
  have hin : ∀ {m : Value}, m.SpineInert → ¬ m.HoldsLiveRes := fun {m} hm hl => by
    cases m with
    | resLoan res =>
        cases res with
        | true => exact hm .loan trivial
        | false => exact hl
    | shrLoan => exact hm .loan trivial
    | fakeMutLoan => exact hm .loan trivial
    | ifThenElse => exact hm .ifThenElse trivial
    | _ => exact hl
  induction h with
  | inert hn hx => exact ⟨fun h₁ => absurd h₁ (hin hn), fun h₁ => absurd h₁ (hin hx)⟩
  | @resLoan res =>
      cases res with
      | true => exact Iff.rfl
      | false => exact Iff.rfl
  | fakeMutLoan _ ih => exact ih
  | shrLoan _ ih => exact ih
  | ifThenElse _ ih => exact ih
  | box | mutBorrow | tuple | adt | variants | activatedResLoan | activatedResBorrow =>
      exact Iff.rfl

/-- **A walk along a folded spine is a walk of the related node.** -/
theorem Value.StructAtD.spineFixed_tuD {lt : Bool} {n : Value} {τ u : BC.Ty} {P : PathElems}
    (hw : Value.StructAtD D lt n τ P u) :
    ∀ {n' : Value}, Value.SpineFixed n n' → n.FoldedSpineAlong P →
      Value.StructAtD D lt n' τ P u := by
  induction hw with
  | nil => exact fun _ _ => .nil
  | tyIte hlt _ _ ih₀ ih₁ => exact fun h hs => .tyIte hlt (ih₀ h hs) (ih₁ h hs)
  | botBelow hlt => exact fun _ _ => .botBelow hlt
  | tyMutLoan hlt _ ih => exact fun h hs => .tyMutLoan hlt (ih h hs)
  | tyShrLoan hlt _ ih => exact fun h hs => .tyShrLoan hlt (ih h hs)
  | tyMutLoanE _ ih => exact fun h hs => .tyMutLoanE (ih h hs)
  | tyShrLoanE _ ih => exact fun h hs => .tyShrLoanE (ih h hs)
  | tyResLoan hlt hres _ ih =>
      exact fun h hs => .tyResLoan hlt (fun h₁ => hres (h.holdsLiveRes_iff_tuD.mpr h₁)) (ih h hs)
  | resLoanCur hlt _ ih =>
      intro n' h hs
      obtain ⟨-, c, hc, hsP⟩ := Value.foldedSpineAlong_cons_iff.mp hs
      simp only [Value.childAt, Option.some.injEq] at hc
      subst hc
      cases h with
      | inert hn => exact absurd trivial (hn .loan)
      | resLoan hcd => exact .resLoanCur hlt (ih hcd hsP)
  | resBorrow hlt _ ih =>
      intro n' h hs
      cases h with
      | inert hn => exact absurd (by simp [Value.FoldedSpineAlong]) (hn .deref)
      | mutBorrow hcd => exact .resBorrow hlt (ih hcd hs)
  | ite _ ih =>
      intro n' h hs
      cases h with
      | inert hn => exact absurd (by simp [Value.FoldedSpineAlong]) (hn .ifThenElse)
      | ifThenElse hcd => exact .ite (ih hcd hs)
  | vIte _ ih =>
      intro n' h hs
      cases h with
      | inert hn => exact absurd (by simp [Value.FoldedSpineAlong]) (hn .ifThenElse)
      | ifThenElse hcd => exact .vIte (ih hcd hs)
  | vLoan hl _ hres _ ih =>
      intro n' h hs
      obtain ⟨hs₁, c, hc, hsP⟩ := Value.foldedSpineAlong_cons_iff.mp hs
      rw [hl] at hc
      cases hc
      obtain ⟨d, hd, hcd⟩ := h.child_tuD hs₁ hl
      exact .vLoan hd (fun _ => (h.spine_iff [.loan]).mp hs₁)
        (fun h₁ => hres (h.liveRes_iff_tuD.mpr h₁)) (ih hcd hsP)
  | box _ ih =>
      intro n' h hs
      cases h with
      | inert hn => exact absurd (by simp [Value.FoldedSpineAlong]) (hn .deref)
      | box hcd => exact .box (ih hcd hs)
  | mutBorrow _ ih =>
      intro n' h hs
      cases h with
      | inert hn => exact absurd (by simp [Value.FoldedSpineAlong]) (hn .deref)
      | mutBorrow hcd => exact .mutBorrow (ih hcd hs)
  | @tuple ws τs i w τ u P hwi hτ _ ih =>
      intro n' h hs
      obtain ⟨w', hw', hsP⟩ := hs
      rw [hwi] at hw'
      cases hw'
      cases h with
      | inert hn => exact absurd ⟨w, hwi, trivial⟩ (hn (.field i))
      | @tuple _ ds hlen hrel =>
          obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hwi
          exact .tuple (List.getElem?_eq_getElem (hlen ▸ hi)) hτ
            (ih (hrel i hi (hlen ▸ hi)) hsP)
  | @cons T n c hd τs' vs ηs ζ φ τs υs k w υ u P hwk hυ _ ih =>
      intro n' h hs
      obtain ⟨w', hw', hsP⟩ := hs
      rw [hwk] at hw'
      cases hw'
      cases h with
      | inert hn => exact absurd ⟨w, hwk, trivial⟩ (hn (.field k))
      | @adt _ _ _ _ _ _ _ _ _ ds hlen hrel =>
          obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hwk
          exact .cons (List.getElem?_eq_getElem (hlen ▸ hi)) hυ
            (ih (hrel k hi (hlen ▸ hi)) hsP)
  | @variants T n c hd τs' vs ηs ζ φ τs Vv υs k w υ u P hltV hnV hwk hυ _ ih =>
      intro n' h hs
      obtain ⟨w', hw', hsP⟩ := hs
      rw [hwk] at hw'
      cases hw'
      cases h with
      | inert hn => exact absurd ⟨w, hwk, trivial⟩ (hn (.field k))
      | @adt _ _ _ _ _ _ _ _ _ ds hlen hrel =>
          obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hwk
          exact .variants hltV hnV (List.getElem?_eq_getElem (hlen ▸ hi)) hυ
            (ih (hrel k hi (hlen ▸ hi)) hsP)
  | @vField T n τsF vs VF τF k w υ u P hltV hwk hυ _ ih =>
      intro n' h hs
      obtain ⟨w', hw', hsP⟩ := hs
      rw [hwk] at hw'
      cases hw'
      cases h with
      | inert hn => exact absurd ⟨w, hwk, trivial⟩ (hn (.field k))
      | @variants _ _ _ _ _ ds hlen hrel =>
          obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hwk
          exact .vField hltV (List.getElem?_eq_getElem (hlen ▸ hi)) hυ
            (ih (hrel k hi (hlen ▸ hi)) hsP)
  | @adt T n c hd τs' vs ηs ζ φ T_d αsT τsT k w τ u P hT hwk hτ _ ih =>
      intro n' h hs
      obtain ⟨w', hw', hsP⟩ := hs
      rw [hwk] at hw'
      cases hw'
      cases h with
      | inert hn => exact absurd ⟨w, hwk, trivial⟩ (hn (.field k))
      | @adt _ _ _ _ _ _ _ _ _ ds hlen hrel =>
          obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hwk
          exact .adt hT (List.getElem?_eq_getElem (hlen ▸ hi)) hτ
            (ih (hrel k hi (hlen ▸ hi)) hsP)

/-- **A typing anchor corresponds**, its node related. -/
theorem Value.TypeAnchor.spineFixed_tuD {v v' x : Value} {Q : PathElems} {τ : BC.Ty}
    (h : Value.SpineFixed v v') (ha : v.TypeAnchor D Q x τ) :
    ∃ x', v'.TypeAnchor D Q x' τ ∧ Value.SpineFixed x x' := by
  obtain ⟨Z, hsp, hrQ, hcase⟩ := ha
  have hsp' := (h.spine_iff Z).mp hsp
  rcases hcase with ⟨k, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, T_d, rfl, hrK, hT, hτ⟩ |
      ⟨α, τ_p, β, τ_f, c, rfl, hrB, rfl⟩ | ⟨α, τ_p, τ_c, β, τ_f, c, rfl, hrL, hcs, hres, rfl⟩
  · obtain ⟨k', hrK', hkk⟩ := h.read_tuD hsp hrK
    obtain ⟨n₁, hn₁, hrx⟩ := Read.split hrQ
    obtain rfl := Read.det hn₁ hrK
    obtain ⟨x₁, hx₁, hx⟩ := Read.cons_iff.mp hrx
    obtain rfl := Read.det hx (.base rfl rfl)
    have hvk : vs[k]? = some x := by simpa [Value.childAt] using hx₁
    have hsk : (Value.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ).FoldedSpineAlong [.field k] := by
      simp only [Value.FoldedSpineAlong]
      exact ⟨x, hvk, trivial⟩
    obtain ⟨d, hd, hxd⟩ := hkk.child_tuD hsk hx₁
    cases hkk with
    | inert hn => exact absurd hsk (hn (.field k))
    | @adt _ _ _ _ _ _ _ _ _ ds hlen hrel =>
        exact ⟨d, ⟨Z, hsp', hrK'.append (Read.cons_iff.mpr ⟨d, hd, .base rfl rfl⟩),
          .inl ⟨k, T, n, αs, θ₀, τs, ds, ηs, ζ, φ, T_d, rfl, hrK', hT, hτ⟩⟩, hxd⟩
  · obtain ⟨k', hrK', hkk⟩ := h.read_tuD hsp hrB
    obtain ⟨n₁, hn₁, hrx⟩ := Read.split hrQ
    obtain rfl := Read.det hn₁ hrB
    obtain ⟨x₁, hx₁, hx⟩ := Read.cons_iff.mp hrx
    obtain rfl := Read.det hx (.base rfl rfl)
    obtain ⟨d, hd, hxd⟩ := hkk.child_tuD (by simp [Value.FoldedSpineAlong]) hx₁
    cases hkk with
    | inert hn => exact absurd (by simp [Value.FoldedSpineAlong]) (hn .loan)
    | activatedResBorrow =>
        exact ⟨d, ⟨Z, hsp', hrK'.append (Read.cons_iff.mpr ⟨d, hd, .base rfl rfl⟩),
          .inr (.inl ⟨α, τ_p, β, _, _, rfl, hrK', rfl⟩)⟩, hxd⟩
  · obtain ⟨k', hrK', hkk⟩ := h.read_tuD hsp hrL
    obtain ⟨n₁, hn₁, hrx⟩ := Read.split hrQ
    obtain rfl := Read.det hn₁ hrL
    obtain ⟨c₁, hc₁, hrx'⟩ := Read.cons_iff.mp hrx
    simp only [Value.childAt, Option.some.injEq] at hc₁
    subst hc₁
    obtain ⟨x₁, hx₁, hx⟩ := Read.cons_iff.mp hrx'
    obtain rfl := Read.det hx (.base rfl rfl)
    cases hkk with
    | inert hn => exact absurd (by simp [Value.FoldedSpineAlong]) (hn .loan)
    | @activatedResLoan _ _ _ _ _ _ d hcd =>
        obtain ⟨y, hy, hxy⟩ := hcd.child_tuD hcs hx₁
        exact ⟨y, ⟨Z, hsp', hrK'.append (Read.cons_iff.mpr ⟨d, rfl,
          Read.cons_iff.mpr ⟨y, hy, .base rfl rfl⟩⟩),
          .inr (.inr ⟨α, τ_p, τ_c, β, _, d, rfl, hrK', (hcd.spine_iff [.loan]).mp hcs,
            fun h₁ => hres (hcd.holdsLiveRes_iff_tuD.mpr h₁), rfl⟩)⟩,
          hxy⟩

/-- **Deep below ⊥ at a spine path corresponds.** -/
theorem Value.BelowBotD.spineFixed_tuD {v v' : Value} {S : PathElems}
    (h : Value.SpineFixed v v') (hs : v.FoldedSpineAlong S) (hb : v.BelowBotD D S) :
    v'.BelowBotD D S := by
  obtain ⟨Q, x, τ, S₁, S₂, A, rfl, ha, hwk⟩ := hb
  obtain ⟨x', ha', hxx⟩ := Value.TypeAnchor.spineFixed_tuD h ha
  have hrQ : Read v Q x := by
    obtain ⟨_, _, h', _⟩ := ha
    exact h'
  have hsQ : x.FoldedSpineAlong S₁ :=
    ((Value.FoldedSpineAlong.append_iff_tuD hrQ).mp (Value.FoldedSpineAlong.of_append_tuD hs)).2
  exact ⟨Q, x', τ, S₁, S₂, A, rfl, ha', hwk.spineFixed_tuD hxx hsQ⟩

/-- **Activated contents at a spine path correspond.** -/
theorem Value.InArlArbContent.spineFixed_tuD {v v' : Value} {P : PathElems}
    (h : Value.SpineFixed v v') (hs : v.FoldedSpineAlong P) (hin : v.InArlArbContent P) :
    v'.InArlArbContent P := by
  obtain ⟨Z, R, u, rfl, hru, hu⟩ := hin
  obtain ⟨u', hru', huu⟩ := h.read_tuD (Value.FoldedSpineAlong.of_append_tuD hs) hru
  refine ⟨Z, R, u', rfl, hru', ?_⟩
  rcases hu with ⟨α, τ_p, β, τ_f, c, rfl⟩ | ⟨α, τ_p, τ_c, β, τ_f, c, rfl⟩
  · cases huu with
    | inert hn => exact absurd (by simp [Value.FoldedSpineAlong]) (hn .loan)
    | activatedResBorrow => exact .inl ⟨_, _, _, _, _, rfl⟩
  · cases huu with
    | inert hn => exact absurd (by simp [Value.FoldedSpineAlong]) (hn .loan)
    | activatedResLoan => exact .inr ⟨_, _, _, _, _, _, rfl⟩

/-- **Hiding folds at a spine path correspond.** -/
theorem Value.InsideFoldedHidingChainAlong.spineFixed_tuD {E : Env} {v v' : Value}
    {P : PathElems} {α₀ : Lifetime} (h : Value.SpineFixed v v') (hs : v.FoldedSpineAlong P)
    (hin : v.InsideFoldedHidingChainAlong E P α₀) : v'.InsideFoldedHidingChainAlong E P α₀ := by
  obtain ⟨Q, e, S, T, n, αs, τs, υs, ηs, ζ, φ, rfl, hrQ, hη⟩ := hin
  have hsQe : v.FoldedSpineAlong (Q ++ [e]) :=
    Value.FoldedSpineAlong.of_append_tuD (B := S) (by simpa using hs)
  obtain ⟨hsQ, hse⟩ := (Value.FoldedSpineAlong.append_iff_tuD hrQ).mp hsQe
  obtain ⟨u', hru', huu⟩ := h.read_tuD hsQ hrQ
  cases huu with
  | inert hn => exact absurd hse (hn e)
  | @adt _ _ _ _ _ _ _ _ _ ds _ _ => exact ⟨Q, e, S, T, n, αs, τs, ds, ηs, ζ, φ, rfl, hru', hη⟩

end BorrowCheck.LLBCA

end
