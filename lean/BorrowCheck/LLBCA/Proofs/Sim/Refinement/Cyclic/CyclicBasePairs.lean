module

public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Cyclic.CyclicBaseConstruction
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Cyclic.CyclicViewsInvariant
public import BorrowCheck.LLBCA.Proofs.Sim.Paths.WriteReadCases
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.ReservedEndpointTransport

@[expose] public section

namespace BorrowCheck.LLBCA


theorem EnvWrite.refine_cyclicBase_read
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω Ω' : Env}
    {π q : Path} {v : Value} {ℓ : LoanId} {b₀ : Lifetime} {β : Option Lifetime}
    {future₀ future old new : BC.Value} {suffix : List BC.Value}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω)
    (hr : EnvRead Ω π (.cyclicResBorrow ℓ Α_c b₀ β future₀ future old suffix))
    (hcf : BC.SourceConstructorRefines D Γ old new)
    (hw : EnvWrite Ω π (.cyclicResBorrow ℓ Α_c b₀ β future₀ future new suffix) Ω')
    (hq : EnvRead Ω q v) :
    ∃ w, EnvRead Ω' q w ∧ CyclicRepr D Δ Γ v w ∧
      (∀ Ξ Α, BC.Subtype D Δ.toBC Ξ Α w.toBC v.toBC) := by
  have hD := hwf.declsWf
  cases hw with
  | @base root target hlook hw he =>
      subst Ω'
      have hrroot : Read root π.projs (.cyclicResBorrow ℓ Α_c b₀ β future₀ future old suffix) := by
        cases hr with
        | base hlook' hr =>
            cases Option.some.inj (hlook.symm.trans hlook')
            exact hr
      obtain ⟨binder, hmem⟩ := Env.mem_bindings_of_lookup hlook
      have hroot := hwf.bindingsWf _ hmem
      have hrel : CyclicRepr D Δ Γ root target := hw.refine_cyclicBase_repr hrroot
        (hcf.subtypeRec hwf.declsWf (hroot.read_at hrroot).2.2.2.2.2.2.1)
      cases hq with
      | @base root' hlook' hread =>
          by_cases heq : π.pos = q.pos
          · have hrootEq : root' = root := by
              rw [← heq] at hlook'
              exact Option.some.inj (hlook'.symm.trans hlook)
            subst root'
            obtain ⟨w, hread', hrel'⟩ := hrel.read hread
            refine ⟨w, .base (by rw [← heq]; exact Env.lookup_update_self hlook) hread', hrel', ?_⟩
            rcases hw.read_cases hread' with hdisj | hinside | habove
            · cases hread.det hdisj.2
              intro Ξ Α
              exact .refl rfl
            · obtain ⟨S, hpath, hleaf⟩ := hinside
              obtain ⟨rfl, rfl⟩ := hleaf.cyclicResBorrow_eq
              simp only [List.append_nil] at hpath
              rw [hpath] at hread
              cases hread.det hrroot
              exact (cyclicResBorrow_refine_local hwf.declsWf (hroot.read_at hrroot) hcf).2.1
            · obtain ⟨S, hpath, hS, oldValue, hold, hwrite⟩ := habove
              cases hread.det hold
              have hleafRead : Read v S (.cyclicResBorrow ℓ Α_c b₀ β future₀ future old suffix) := by
                rw [hpath] at hrroot
                obtain ⟨mid, hm, hs⟩ := hrroot.split
                cases hread.det hm
                exact hs
              exact hwrite.refine_cyclicBase_image hwf.declsWf hleafRead (hroot.read_at hread) hcf
          · refine ⟨v, .base ?_ hread, .refl v, fun Ξ Α => .refl rfl⟩
            rw [Env.lookup_update_ne heq]
            exact hlook'

theorem EnvWrite.rebase_cyclicBase_read
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω Ω' : Env}
    {π q : Path} {v : Value} {ℓ : LoanId} {b₀ : Lifetime} {β : Option Lifetime}
    {future₀ future old new : BC.Value} {suffix : List BC.Value}
    (hr : EnvRead Ω π (.cyclicResBorrow ℓ Α_c b₀ β future₀ future old suffix))
    (hs : BC.Subtype D Δ.toBC Γ ∅ new old)
    (hw : EnvWrite Ω π (.cyclicResBorrow ℓ Α_c b₀ β future₀ future new suffix) Ω')
    (hq : EnvRead Ω q v)
    (hΩw : ∀ p ∈ Ω.bindings, p.2.WeakWellFormed D Δ) :
    ∃ w, EnvRead Ω' q w ∧ CyclicRepr D Δ Γ v w ∧
      (∀ Α, BC.Subtype D Δ.toBC Γ Α w.toBC v.toBC) := by
  have hvw := hq.weak_value hΩw
  have hlw := hr.weak_value hΩw
  cases hw with
  | @base root target hlook hw he =>
      subst Ω'
      have hrroot : Read root π.projs (.cyclicResBorrow ℓ Α_c b₀ β future₀ future old suffix) := by
        cases hr with
        | base hlook' hr =>
            cases Option.some.inj (hlook.symm.trans hlook')
            exact hr
      have hrel : CyclicRepr D Δ Γ root target := hw.refine_cyclicBase_repr hrroot hs
      cases hq with
      | @base root' hlook' hread =>
          by_cases heq : π.pos = q.pos
          · have hrootEq : root' = root := by
              rw [← heq] at hlook'
              exact Option.some.inj (hlook'.symm.trans hlook)
            subst root'
            obtain ⟨w, hread', hrel'⟩ := hrel.read hread
            refine ⟨w, .base (by rw [← heq]; exact Env.lookup_update_self hlook) hread', hrel', ?_⟩
            rcases hw.read_cases hread' with hdisj | hinside | habove
            · cases hread.det hdisj.2
              intro Α
              exact .refl rfl
            · obtain ⟨S, hpath, hleaf⟩ := hinside
              obtain ⟨rfl, rfl⟩ := hleaf.cyclicResBorrow_eq
              simp only [List.append_nil] at hpath
              rw [hpath] at hread
              cases hread.det hrroot
              exact (Write.base rfl rfl).rebase_cyclicBase_image (.base rfl rfl) hs hlw
            · obtain ⟨S, hpath, hS, oldValue, hold, hwrite⟩ := habove
              cases hread.det hold
              have hleafRead : Read v S (.cyclicResBorrow ℓ Α_c b₀ β future₀ future old suffix) := by
                rw [hpath] at hrroot
                obtain ⟨mid, hm, hs⟩ := hrroot.split
                cases hread.det hm
                exact hs
              exact hwrite.rebase_cyclicBase_image hleafRead hs hvw
          · refine ⟨v, .base ?_ hread, .refl v, fun Α => .refl rfl⟩
            rw [Env.lookup_update_ne heq]
            exact hlook'

theorem EnvWrite.rebase_cyclicBase_envRepr
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω Ω' : Env}
    {π : Path} {ℓ : LoanId} {b₀ : Lifetime} {β : Option Lifetime}
    {future₀ future old new : BC.Value} {suffix : List BC.Value}
    (hr : EnvRead Ω π (.cyclicResBorrow ℓ Α_c b₀ β future₀ future old suffix))
    (hs : BC.Subtype D Δ.toBC Γ ∅ new old)
    (hw : EnvWrite Ω π (.cyclicResBorrow ℓ Α_c b₀ β future₀ future new suffix) Ω') :
    Env.CyclicRepr D Δ Γ Ω Ω' := by
  cases hw with
  | @base root target hlook hw he =>
      subst Ω'
      obtain ⟨⟨binder, root'⟩, hget, heq⟩ := Option.map_eq_some_iff.mp hlook
      simp only at heq
      subst root'
      have hrroot : Read root π.projs (.cyclicResBorrow ℓ Α_c b₀ β future₀ future old suffix) := by
        cases hr with
        | base hlook' hr =>
            cases Option.some.inj (hlook.symm.trans hlook')
            exact hr
      exact Env.CyclicRepr.update hget (hw.refine_cyclicBase_repr hrroot hs)


theorem EnvWrite.refine_cyclicBase_envRepr
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω Ω' : Env}
    {π : Path} {ℓ : LoanId} {b₀ : Lifetime} {β : Option Lifetime}
    {future₀ future old new : BC.Value} {suffix : List BC.Value}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω)
    (hr : EnvRead Ω π (.cyclicResBorrow ℓ Α_c b₀ β future₀ future old suffix))
    (hcf : BC.SourceConstructorRefines D Γ old new)
    (hw : EnvWrite Ω π (.cyclicResBorrow ℓ Α_c b₀ β future₀ future new suffix) Ω') :
    Env.CyclicRepr D Δ Γ Ω Ω' := by
  exact hw.rebase_cyclicBase_envRepr hr
    (hcf.subtypeRec hwf.declsWf (Env.wellFormed_read_at hwf.bindingsWf hr hwf.declsWf).2.2.2.2.2.2.1)

theorem EnvWrite.rebase_cyclicBase_pairs
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω Ω' : Env}
    {π : Path} {ℓ : LoanId} {b₀ : Lifetime} {β : Option Lifetime}
    {future₀ future old new : BC.Value} {suffix : List BC.Value}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω)
    (hclosed : Ω.ClosedCycles)
    (hr : EnvRead Ω π (.cyclicResBorrow ℓ Α_c b₀ β future₀ future old suffix))
    (hs : BC.Subtype D Δ.toBC Γ ∅ new old)
    (howner : ∀ {π_l vis β_l f ts current Α_c},
      EnvRead Ω π_l (.cyclicResLoan vis ℓ Α_c b₀ β_l f ts current) →
      HasType D Δ Γ ∅ current new)
    (hw : EnvWrite Ω π (.cyclicResBorrow ℓ Α_c b₀ β future₀ future new suffix) Ω') :
    ∀ binding ∈ Ω'.bindings, CyclicPairs D Δ Γ binding.2 := by
  have hrel := hw.rebase_cyclicBase_envRepr hr hs
  have hclosed' := hrel.closedCycles hclosed
  have hsourcePairs := hwf.toWellFormed
  have htargetPairs :
      (∀ {π_l vis k Α_c α f ts}, EnvRead Ω' π_l (.cyclicMutLoan vis k Α_c α f ts) →
        ∃ π_b β p₀ p c₀ c child, EnvRead Ω' π_b (.cyclicMutBorrow k Α_c β p₀ p c₀ c child) ∧
          BC.Compat D c f ∧ HasType D Δ Γ ∅ child f) ∧
      (∀ {π_l vis k Α_c c₀ β_l f ts current}, EnvRead Ω' π_l (.cyclicResLoan vis k Α_c c₀ β_l f ts current) →
        ∃ π_b β_b f_b_0 f_b p ts_b,
          EnvRead Ω' π_b (.cyclicResBorrow k Α_c c₀ β_b f_b_0 f_b p ts_b) ∧
          (∃ τ_c, HasType D Δ Γ ∅ current τ_c ∧ BC.Compat D τ_c p) ∧
          BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ .regular f_b f ∧ HasType D Δ Γ ∅ current p) := by
    constructor
    · intro π_l vis k A α f ts hloan
      obtain ⟨oldLoan, hloan₀, hloanRel⟩ := hrel.read_back hloan
      obtain ⟨f₀, ts₀, he, hf, hts⟩ := hloanRel.invert_back
      subst oldLoan
      have hunchanged : f = f₀ ∧ ts = ts₀ := by
        rcases hw.read_cases hloan with hdisj | hinside | habove
        · cases hloan₀.det hdisj.2
          exact ⟨rfl, rfl⟩
        · obtain ⟨S, hpath, hh⟩ := hinside
          obtain ⟨hS, hv⟩ := hh.cyclicResBorrow_eq
          cases hv
        · obtain ⟨S, hpath, hS, v, hv, hw⟩ := habove
          exact (hw.cyclicMutLoan_not_ancestor hS).elim
      obtain ⟨rfl, rfl⟩ := hunchanged
      obtain ⟨π_b, β, p₀, p, c₀, c, child, hborrow, ht⟩ := hsourcePairs.cmlToCmb hloan₀
      have hcontent := hsourcePairs.cmbContent_hasType hloan₀ hborrow
      obtain ⟨borrow, hborrow', hborrowRel⟩ := hrel.read hborrow
      obtain ⟨child', rfl, hchild⟩ := hborrowRel.invert
      have hread₀ := hborrow.append (Read.cyclicMutBorrow rfl rfl (.base rfl rfl))
      have hread := hborrow'.append (Read.cyclicMutBorrow rfl rfl (.base rfl rfl))
      obtain ⟨out, hout, -, hback⟩ := hw.rebase_cyclicBase_read hr hs hread₀
        (fun p hp => (hwf.bindingsWf p hp).weak hwf.declsWf)
      cases hout.det hread
      exact ⟨π_b, β, p₀, p, c₀, c, child', hborrow', ht,
        HasType.ofSubtypeBack_at (hback ∅) hchild.hiddenOf_eq.ge hcontent⟩
    · intro π_l vis k A c₀ β_l f ts current hloan
      obtain ⟨loan₀, hloan₀, hloanRel⟩ := hrel.read_back hloan
      obtain ⟨current₀, ts₀, rfl, -, hcurrent⟩ := hloanRel.invert_back
      obtain ⟨π_b, β_b, f_b_0, f_b, p, ts_b, hborrow, htyped, hfuture⟩ :=
        hsourcePairs.crlToCrb hloan₀
      have hcontent := hsourcePairs.crlContent_hasType hloan₀ hborrow
      obtain ⟨borrow, hborrow', hborrowRel⟩ := hrel.read hborrow
      obtain ⟨p', ts_b', rfl, hbase, hviews⟩ := hborrowRel.invert
      have hread₀ := hloan₀.append (Read.cyclicResLoan rfl rfl (.base rfl rfl))
      have hread := hloan.append (Read.cyclicResLoan rfl rfl (.base rfl rfl))
      obtain ⟨out, hout, houtRel, hback⟩ := hw.rebase_cyclicBase_read hr hs hread₀
        (fun p hp => (hwf.bindingsWf p hp).weak hwf.declsWf)
      cases hout.det hread
      have htyped' : (∃ τ_c, HasType D Δ Γ ∅ current τ_c ∧ BC.Compat D τ_c p') ∧
          HasType D Δ Γ ∅ current p' := by
        rcases hw.read_cases hborrow' with hdisj | hinside | habove
        · cases hborrow.det hdisj.2
          exact ⟨Value.CompatTransport.of_subtypeBack hwf.declsWf
            (hloan₀.weak_value fun p hp => (hwf.bindingsWf p hp).weak hwf.declsWf).1
            (hback ∅) htyped,
            HasType.ofSubtypeBack_at (hback ∅) hcurrent.hiddenOf_eq.ge hcontent⟩
        · obtain ⟨S, hpath, hh⟩ := hinside
          obtain ⟨rfl, hv⟩ := hh.cyclicResBorrow_eq
          cases hv
          have ht := HasType.ofSubtypeBack_at (hback ∅) hcurrent.hiddenOf_eq.ge (howner hloan₀)
          exact ⟨⟨_, ht, .refl rfl⟩, ht⟩
        · obtain ⟨S, hpath, hS, v, hv, hw⟩ := habove
          exact (hw.cyclicResBorrow_no_child hS).elim
      exact ⟨π_b, β_b, f_b_0, f_b, p', ts_b', hborrow', htyped'.1, hfuture, htyped'.2⟩
  intro binding hbinding
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hbinding
  have hlook : Ω'.lookup i = some binding.2 := by simp [Env.lookup, hi]
  constructor
  · intro Pi vis k A α f ts hloan
    have hloan' : EnvRead Ω' ⟨i, Pi⟩ (.cyclicMutLoan vis k A α f ts) := .base hlook hloan
    obtain ⟨π_b, β, p₀, p, c₀, c, child, hborrow, ht⟩ := htargetPairs.1 hloan'
    obtain ⟨π_b', β', p₀', p', c₀', c', child', hborrow', hprefix⟩ := hclosed'.1 hloan'
    have hpath := hrel.borrowUnique hsourcePairs hborrow hborrow' rfl rfl
    subst π_b'
    have hpos : π_b.pos = i := hprefix.1
    cases hborrow with
    | base hlook' hb =>
        rw [hpos, hlook] at hlook'
        cases hlook'
        exact ⟨_, β, p₀, p, c₀, c, child, hb, ht⟩
  · intro Pi vis k A c₀ β_l f ts current hloan
    have hloan' : EnvRead Ω' ⟨i, Pi⟩ (.cyclicResLoan vis k A c₀ β_l f ts current) := .base hlook hloan
    obtain ⟨π_b, β_b, f_b_0, f_b, p, ts_b, hborrow, ht, hf⟩ := htargetPairs.2 hloan'
    obtain ⟨π_l', vis', β_l', f', ts', current', hloan'', hprefix⟩ := hclosed'.2 hborrow
    have hpath := hrel.loanUnique hsourcePairs hloan' hloan'' rfl rfl
    rw [hpath] at hprefix
    have hpos : π_b.pos = i := hprefix.1.symm
    cases hborrow with
    | base hlook' hb =>
        rw [hpos, hlook] at hlook'
        cases hlook'
        exact ⟨_, β_b, f_b_0, f_b, p, ts_b, hb, ht, hf⟩


theorem EnvWrite.refine_cyclicBase_pairs
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω Ω' : Env}
    {π : Path} {ℓ : LoanId} {b₀ : Lifetime} {β : Option Lifetime}
    {future₀ future old new : BC.Value} {suffix : List BC.Value}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω)
    (hclosed : Ω.ClosedCycles)
    (hr : EnvRead Ω π (.cyclicResBorrow ℓ Α_c b₀ β future₀ future old suffix))
    (hcf : BC.SourceConstructorRefines D Γ old new)
    (howner : ∀ {π_l vis β_l f ts current Α_c},
      EnvRead Ω π_l (.cyclicResLoan vis ℓ Α_c b₀ β_l f ts current) →
      HasType D Δ Γ ∅ current new)
    (hw : EnvWrite Ω π (.cyclicResBorrow ℓ Α_c b₀ β future₀ future new suffix) Ω') :
    ∀ binding ∈ Ω'.bindings, CyclicPairs D Δ Γ binding.2 := by
  exact hw.rebase_cyclicBase_pairs hwf hclosed hr
    (hcf.subtypeRec hwf.declsWf (Env.wellFormed_read_at hwf.bindingsWf hr hwf.declsWf).2.2.2.2.2.2.1)
    howner

end BorrowCheck.LLBCA

end
