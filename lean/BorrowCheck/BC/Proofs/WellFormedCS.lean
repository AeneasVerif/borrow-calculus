/-
  BorrowCheck.BC.Proofs.WellFormedCS — the `callable` part of
  well-formedness (`Value.WellFormedCS`, `BC/Proofs/WellFormed.lean`) does not
  depend on lifetimes: it is preserved and reflected by every map of the free
  lifetimes, hence does not depend on the lifetimes opening a binder. Hence a
  well-formed type satisfies it (`Value.WellFormed.toCS`), and well-formedness
  is closedness together with its lifetime-insensitive part and its
  `callable` part (`Value.WellFormed.iff_closed_L`). Proof-only.
-/
module

public import BorrowCheck.BC.Proofs.CallableShape

@[expose] public section

namespace BorrowCheck.BC

/-- A lifetime of a type whose image under a map of the free lifetimes is free
    (or `∅`) is itself free (or `∅`). -/
theorem LftVar.exists_ofOpt_of_mapFree {g : Option Lifetime → Option Lifetime}
    {α : Option LftVar} {a : Option Lifetime} (h : LftVar.mapFree g α = LftVar.ofOpt a) :
    ∃ b : Option Lifetime, α = LftVar.ofOpt b := by
  match α, h with
  | none, _ => exact ⟨none, rfl⟩
  | some (.free b), _ => exact ⟨some b, rfl⟩
  | some (.bound b), h =>
      rcases a with _ | a
      · simp [LftVar.mapFree, LftVar.ofOpt] at h
      · simp [LftVar.mapFree, LftVar.ofOpt] at h

/-- `LftVar.exists_ofOpt_of_mapFree` for lists. -/
theorem LftVar.exists_map_ofOpt_of_map_mapFree {g : Option Lifetime → Option Lifetime} :
    ∀ {αs : List (Option LftVar)} {αs₀ : List (Option Lifetime)},
      αs.map (LftVar.mapFree g) = αs₀.map LftVar.ofOpt →
      ∃ αs₁ : List (Option Lifetime), αs = αs₁.map LftVar.ofOpt
  | [], _, _ => ⟨[], rfl⟩
  | α :: αs, αs₀, h => by
      cases αs₀ with
      | nil => simp at h
      | cons a αs₀ =>
          simp only [List.map_cons, List.cons.injEq] at h
          obtain ⟨b, rfl⟩ := LftVar.exists_ofOpt_of_mapFree h.1
          obtain ⟨αs₁, rfl⟩ := LftVar.exists_map_ofOpt_of_map_mapFree h.2
          exact ⟨b :: αs₁, rfl⟩

/-- Opening a mapped binder at arbitrary lifetimes is mapping its opening at
    distinct lifetimes `ηs` not occurring in it. -/
theorem Value.openBody_eq_mapOpt_of_fresh {x : Value} {ηs βs : List Lifetime}
    (hnd : ηs.Nodup) (hlen : ηs.length = βs.length) (hx : ∀ a ∈ x.allLifetimes, a ∉ ηs)
    (g : Option Lifetime → Option Lifetime) :
    ∃ g' : Option Lifetime → Option Lifetime,
      (x.mapOptLifetimes g).openBody (βs.map some) =
        (x.openBody (ηs.map some)).mapOptLifetimes g' := by
  obtain ⟨g', h0, hg', hmap⟩ := Lifetime.exists_mapOpt_list_of_nodup hnd hlen g
  exact ⟨g', Value.mapOpt_openBody_of_not_mem h0 hg' hmap hx⟩

/-- Opening a binder at arbitrary lifetimes is mapping its opening at distinct
    lifetimes `ηs` not occurring in it. -/
theorem Value.openBody_eq_mapOpt_of_fresh' {x : Value} {ηs βs : List Lifetime}
    (hnd : ηs.Nodup) (hlen : ηs.length = βs.length) (hx : ∀ a ∈ x.allLifetimes, a ∉ ηs) :
    ∃ g' : Option Lifetime → Option Lifetime,
      x.openBody (βs.map some) = (x.openBody (ηs.map some)).mapOptLifetimes g' := by
  obtain ⟨g', h⟩ := Value.openBody_eq_mapOpt_of_fresh hnd hlen hx (fun a => a)
  rw [Value.mapOptLifetimes_id'] at h
  exact ⟨g', h⟩

/-! ### `callable` is reflected by lifetime maps -/

/-- The head constructors of a `callable` type. Proof-only. -/
def Value.CSHead : Value → Prop
  | .lit _ => True
  | .var _ => True
  | .tuple _ => True
  | .mutBorrow _ _ _ => True
  | .shrBorrow _ _ => True
  | .box _ => True
  | .adt _ _ _ => True
  | .cons _ _ _ _ => True
  | .fnPtr _ _ _ _ => True
  | _ => False

theorem Value.Callable.head {D : DeclCtx} {Δ : TyVarCtx} {τ : Value}
    (h : τ.Callable D Δ) : τ.CSHead := by
  cases h with
  | lit he => subst he; trivial
  | var he => subst he; trivial
  | tuple he => subst he; trivial
  | mutBorrow he => subst he; trivial
  | shrBorrow he => subst he; trivial
  | box he => subst he; trivial
  | adt he => subst he; trivial
  | cons he => subst he; trivial
  | fnPtr he => subst he; trivial

/-- **`callable` is reflected by every map of the free lifetimes.** -/
theorem Value.Callable.of_mapOpt {D : DeclCtx} {Δ : TyVarCtx} :
    ∀ (τ : Value) (g : Option Lifetime → Option Lifetime),
      (τ.mapOptLifetimes g).Callable D Δ → τ.Callable D Δ := by
  intro τ
  induction τ using Value.induct_open with
  | lit l => intro _ _; exact .lit rfl
  | var a => intro g h; simpa only [Value.mapOptLifetimes] using h
  | symbolic s l => intro g h; simpa only [Value.mapOptLifetimes] using h
  | tuple τs ih =>
      intro g h
      simp only [Value.mapOptLifetimes] at h
      cases h with
      | tuple he hs =>
          injection he with he
          subst he
          refine .tuple rfl (fun i hi => ?_)
          have hi' : i < (τs.map (Value.mapOptLifetimes g)).length := by simpa using hi
          have := hs i hi'
          simp only [List.getElem_map] at this
          exact ih τs[i] (List.getElem_mem hi) g this
      | lit he => cases he
      | var he => cases he
      | mutBorrow he => cases he
      | shrBorrow he => cases he
      | box he => cases he
      | adt he => cases he
      | cons he => cases he
      | fnPtr he => cases he
  | mutBorrow α τ_p τ_c ihp ihc =>
      intro g h
      simp only [Value.mapOptLifetimes] at h
      cases h with
      | mutBorrow he hp hc =>
          injection he with hα hp' hc'
          subst hp' hc'
          rw [LftVar.monadLift_eq_ofOpt] at hα
          obtain ⟨b, rfl⟩ := LftVar.exists_ofOpt_of_mapFree hα
          exact .mutBorrow (α := b) (by rw [LftVar.monadLift_eq_ofOpt]) (ihp g hp)
            (ihc g hc)
      | lit he => cases he
      | var he => cases he
      | tuple he => cases he
      | shrBorrow he => cases he
      | box he => cases he
      | adt he => cases he
      | cons he => cases he
      | fnPtr he => cases he
  | shrBorrow α τ ih =>
      intro g h
      simp only [Value.mapOptLifetimes] at h
      cases h with
      | shrBorrow he hτ =>
          injection he with hα hτ'
          subst hτ'
          rw [LftVar.monadLift_eq_ofOpt] at hα
          obtain ⟨b, rfl⟩ := LftVar.exists_ofOpt_of_mapFree hα
          exact .shrBorrow (α := b) (by rw [LftVar.monadLift_eq_ofOpt]) (ih g hτ)
      | lit he => cases he
      | var he => cases he
      | tuple he => cases he
      | mutBorrow he => cases he
      | box he => cases he
      | adt he => cases he
      | cons he => cases he
      | fnPtr he => cases he
  | box τ ih =>
      intro g h
      simp only [Value.mapOptLifetimes] at h
      cases h with
      | box he hτ =>
          injection he with hτ'
          subst hτ'
          exact .box rfl (ih g hτ)
      | lit he => cases he
      | var he => cases he
      | tuple he => cases he
      | mutBorrow he => cases he
      | shrBorrow he => cases he
      | adt he => cases he
      | cons he => cases he
      | fnPtr he => cases he
  | adt T αs τs ih =>
      intro g h
      simp only [Value.mapOptLifetimes] at h
      cases h with
      | adt he hd hc hargs =>
          injection he with hT hαs hτs
          subst hT hτs
          obtain ⟨αs₁, rfl⟩ := LftVar.exists_map_ofOpt_of_map_mapFree hαs
          refine .adt rfl hd hc (fun j hj => ?_)
          have hj' : j < (τs.map (Value.mapOptLifetimes g)).length := by simpa using hj
          have := hargs j hj'
          simp only [List.getElem_map] at this
          exact ih τs[j] (List.getElem_mem hj) g this
      | lit he => cases he
      | var he => cases he
      | tuple he => cases he
      | mutBorrow he => cases he
      | shrBorrow he => cases he
      | box he => cases he
      | cons he => cases he
      | fnPtr he => cases he
  | cons T n τs υs _ ihυ =>
      intro g h
      simp only [Value.mapOptLifetimes] at h
      cases h with
      | cons he hs =>
          injection he with hT hn hτs hυs
          subst hT hn hτs hυs
          refine .cons rfl (fun k hk => ?_)
          have hk' : k < (υs.map (Value.mapOptLifetimes g)).length := by simpa using hk
          have := hs k hk'
          simp only [List.getElem_map] at this
          exact ihυ υs[k] (List.getElem_mem hk) g this
      | lit he => cases he
      | var he => cases he
      | tuple he => cases he
      | mutBorrow he => cases he
      | shrBorrow he => cases he
      | box he => cases he
      | adt he => cases he
      | fnPtr he => cases he
  | fnPtr n C τs τ _ _ ihopen =>
      intro g h
      apply Value.Callable.fnPtr_of_open
      intro βs hβlen
      obtain ⟨ηs, hfr⟩ := Fresh.exists (Value.fnPtr n C τs τ).allLifetimes n
      have hcomp := Value.allLifetimes_fnPtr_components (n := n) (C := C) (τs := τs) (τ := τ)
      have hx : ∀ x ∈ τs, ∀ a ∈ x.allLifetimes, a ∉ ηs :=
        fun x hx a ha hη => hfr.not_mem hη (hcomp.2.1 x hx a ha)
      have hxτ : ∀ a ∈ τ.allLifetimes, a ∉ ηs := fun a ha hη => hfr.not_mem hη (hcomp.2.2 a ha)
      have hηβ : ηs.length = βs.length := hfr.1.trans hβlen.symm
      simp only [Value.mapOptLifetimes] at h
      cases h with
      | @fnPtr _ n₀ C₀ τs₀ τ₀ βs₀ he hfr₀ hs ht =>
          injection he with hn hC hτs hτ
          subst hn hC hτs hτ
          have hη₀ : ηs.length = βs₀.length := hfr.1.trans hfr₀.1.symm
          refine ⟨fun k hk => ?_, ?_⟩
          · obtain ⟨g', he'⟩ := Value.openBody_eq_mapOpt_of_fresh hfr.2.1 hη₀
              (hx τs[k] (List.getElem_mem hk)) g
            have hk' : k < (τs.map (Value.mapOptLifetimes g)).length := by simpa using hk
            have h₁ := hs k hk'
            simp only [List.getElem_map] at h₁
            rw [he'] at h₁
            have h₂ : (τs[k].openBody (ηs.map some)).Callable D Δ :=
              (ihopen 0 (ηs.map some)).1 τs[k] (List.getElem_mem hk) g' h₁
            obtain ⟨g'', he''⟩ := Value.openBody_eq_mapOpt_of_fresh' hfr.2.1 hηβ
              (hx τs[k] (List.getElem_mem hk))
            rw [he'']
            exact h₂.mapOpt g''
          · obtain ⟨g', he'⟩ := Value.openBody_eq_mapOpt_of_fresh hfr.2.1 hη₀ hxτ g
            have h₁ := ht
            rw [he'] at h₁
            have h₂ : (τ.openBody (ηs.map some)).Callable D Δ :=
              (ihopen 0 (ηs.map some)).2 g' h₁
            obtain ⟨g'', he''⟩ := Value.openBody_eq_mapOpt_of_fresh' hfr.2.1 hηβ hxτ
            rw [he'']
            exact h₂.mapOpt g''
      | lit he => cases he
      | var he => cases he
      | tuple he => cases he
      | mutBorrow he => cases he
      | shrBorrow he => cases he
      | box he => cases he
      | adt he => cases he
      | cons he => cases he
  | mutLoan α τ _ =>
      intro g h
      have := h.head
      simp only [Value.mapOptLifetimes, Value.CSHead] at this
  | shrLoan α τ _ =>
      intro g h
      have := h.head
      simp only [Value.mapOptLifetimes, Value.CSHead] at this
  | resLoan α τ_p τ_c β τ_f _ _ _ =>
      intro g h
      have := h.head
      simp only [Value.mapOptLifetimes, Value.CSHead] at this
  | resBorrow α τ_p β τ_f _ _ =>
      intro g h
      have := h.head
      simp only [Value.mapOptLifetimes, Value.CSHead] at this
  | bot τ _ =>
      intro g h
      have := h.head
      simp only [Value.mapOptLifetimes, Value.CSHead] at this
  | ifThenElse s τ₀ τ₁ _ _ =>
      intro g h
      have := h.head
      simp only [Value.mapOptLifetimes, Value.CSHead] at this

/-- **`callable` does not depend on the lifetimes opening a binder.** -/
theorem Value.Callable.reopen {D : DeclCtx} {Δ : TyVarCtx} {x : Value}
    {βs₀ βs : List Lifetime} (hlen : βs₀.length = βs.length)
    (h : (x.openBody (βs₀.map some)).Callable D Δ) :
    (x.openBody (βs.map some)).Callable D Δ := by
  obtain ⟨ηs, hfr⟩ := Fresh.exists x.allLifetimes βs.length
  have hx : ∀ a ∈ x.allLifetimes, a ∉ ηs := fun a ha hη => hfr.not_mem hη ha
  obtain ⟨g₀, h₀⟩ := Value.openBody_eq_mapOpt_of_fresh' hfr.2.1 (hfr.1.trans hlen.symm) hx
  obtain ⟨g₁, h₁⟩ := Value.openBody_eq_mapOpt_of_fresh' hfr.2.1 hfr.1 hx
  rw [h₀] at h
  rw [h₁]
  exact (Value.Callable.of_mapOpt _ g₀ h).mapOpt g₁

/-- `callable` is monotone in the `Callable` constraints of the type-variable
    context. -/
theorem Value.Callable.tyVar_mono {D : DeclCtx} {Δ Δ' : TyVarCtx}
    (hcl : ∀ a, TyVarCallable Δ a → TyVarCallable Δ' a) {τ : Value}
    (h : τ.Callable D Δ) : τ.Callable D Δ' := by
  induction h with
  | lit he => exact .lit he
  | var he hv => exact .var he (hcl _ hv)
  | tuple he _ ih => exact .tuple he ih
  | mutBorrow he _ _ ihp ihc => exact .mutBorrow he ihp ihc
  | shrBorrow he _ ih => exact .shrBorrow he ih
  | box he _ ih => exact .box he ih
  | adt he hd hc _ ih => exact .adt he hd hc ih
  | cons he _ ih => exact .cons he ih
  | fnPtr he hfr _ _ ihs ih => exact .fnPtr he hfr ihs ih

/-! ### The `callable` part of well-formedness ignores lifetimes -/

/-- **The `callable` part of well-formedness is preserved by every map of
    the free lifetimes.** -/
theorem Value.WellFormedCS.mapOpt {D : DeclCtx} {Δ : TyVarCtx} :
    ∀ (τ : Value) (g : Option Lifetime → Option Lifetime),
      τ.WellFormedCS D Δ → (τ.mapOptLifetimes g).WellFormedCS D Δ := by
  intro τ
  induction τ using Value.induct_open with
  | lit l => intro _ _; simp [Value.mapOptLifetimes]
  | var a => intro _ _; simp [Value.mapOptLifetimes]
  | symbolic s l => intro _ _; simp [Value.mapOptLifetimes]
  | bot τ ih =>
      intro g h
      simp only [Value.mapOptLifetimes, Value.WellFormedCS.bot_iff] at h ⊢
      exact ih g h
  | tuple τs ih =>
      intro g h
      simp only [Value.mapOptLifetimes, Value.WellFormedCS.tuple_iff, List.forall_mem_map] at h ⊢
      exact fun τ hτ => ih τ hτ g (h τ hτ)
  | mutBorrow α τ_p τ_c ihp ihc =>
      intro g h
      simp only [Value.mapOptLifetimes, Value.WellFormedCS.mutBorrow_iff] at h ⊢
      exact ⟨ihp g h.1, ihc g h.2⟩
  | shrBorrow α τ ih =>
      intro g h
      simp only [Value.mapOptLifetimes, Value.WellFormedCS.shrBorrow_iff] at h ⊢
      exact ih g h
  | mutLoan α τ ih =>
      intro g h
      simp only [Value.mapOptLifetimes, Value.WellFormedCS.mutLoan_iff] at h ⊢
      exact ih g h
  | shrLoan α τ ih =>
      intro g h
      simp only [Value.mapOptLifetimes, Value.WellFormedCS.shrLoan_iff] at h ⊢
      exact ih g h
  | box τ ih =>
      intro g h
      simp only [Value.mapOptLifetimes, Value.WellFormedCS.box_iff] at h ⊢
      exact ih g h
  | resBorrow α τ_p β τ_f ihp ihf =>
      intro g h
      simp only [Value.mapOptLifetimes, Value.WellFormedCS.resBorrow_iff] at h ⊢
      exact ⟨ihp g h.1, ihf g h.2⟩
  | resLoan α τ_p τ_c β τ_f ihp ihc ihf =>
      intro g h
      simp only [Value.mapOptLifetimes, Value.WellFormedCS.resLoan_iff] at h ⊢
      exact ⟨ihp g h.1, ihc g h.2.1, ihf g h.2.2⟩
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro g h
      simp only [Value.mapOptLifetimes, Value.WellFormedCS.ifThenElse_iff] at h ⊢
      exact ⟨ih₀ g h.1, ih₁ g h.2⟩
  | cons T n τs υs ihτ ihυ =>
      intro g h
      simp only [Value.mapOptLifetimes, Value.WellFormedCS.cons_iff, List.forall_mem_map] at h ⊢
      exact ⟨fun τ hτ => ihτ τ hτ g (h.1 τ hτ), fun υ hυ => ihυ υ hυ g (h.2 υ hυ)⟩
  | adt T αs τs ih =>
      intro g h
      rw [Value.WellFormedCS.adt_iff] at h
      simp only [Value.mapOptLifetimes]
      rw [Value.WellFormedCS.adt_iff]
      refine ⟨fun T_d hd j hj hcj => ?_, ?_⟩
      · have hj' : j < τs.length := by simpa using hj
        simp only [List.getElem_map]
        exact (h.1 T_d hd j hj' hcj).mapOpt g
      · simp only [List.forall_mem_map]
        exact fun τ hτ => ih τ hτ g (h.2 τ hτ)
  | fnPtr n C τs τ _ _ ihopen =>
      intro g h
      rw [Value.WellFormedCS.fnPtr_iff] at h
      obtain ⟨hcs, hβ⟩ := h
      have hcs' := hcs.mapOpt g
      simp only [Value.mapOptLifetimes] at hcs' ⊢
      rw [Value.WellFormedCS.fnPtr_iff]
      refine ⟨hcs', fun βs hβlen => ?_⟩
      obtain ⟨ηs, hfr⟩ := Fresh.exists (Value.fnPtr n C τs τ).allLifetimes n
      have hcomp := Value.allLifetimes_fnPtr_components (n := n) (C := C) (τs := τs) (τ := τ)
      have hηβ : ηs.length = βs.length := hfr.1.trans hβlen.symm
      obtain ⟨hηs, hητ⟩ := hβ ηs hfr.1
      refine ⟨fun τ' hτ' => ?_, ?_⟩
      · obtain ⟨τ'', hτ'', rfl⟩ := List.mem_map.mp hτ'
        obtain ⟨g', he⟩ := Value.openBody_eq_mapOpt_of_fresh hfr.2.1 hηβ
          (fun a ha hη => hfr.not_mem hη (hcomp.2.1 τ'' hτ'' a ha)) g
        rw [he]
        exact (ihopen 0 (ηs.map some)).1 τ'' hτ'' g' (hηs τ'' hτ'')
      · obtain ⟨g', he⟩ := Value.openBody_eq_mapOpt_of_fresh hfr.2.1 hηβ
          (fun a ha hη => hfr.not_mem hη (hcomp.2.2 a ha)) g
        rw [he]
        exact (ihopen 0 (ηs.map some)).2 g' hητ

/-- **The `callable` part of well-formedness is reflected by every map of
    the free lifetimes.** -/
theorem Value.WellFormedCS.of_mapOpt {D : DeclCtx} {Δ : TyVarCtx} :
    ∀ (τ : Value) (g : Option Lifetime → Option Lifetime),
      (τ.mapOptLifetimes g).WellFormedCS D Δ → τ.WellFormedCS D Δ := by
  intro τ
  induction τ using Value.induct_open with
  | lit l => intro _ _; simp
  | var a => intro _ _; simp
  | symbolic s l => intro _ _; simp
  | bot τ ih =>
      intro g h
      simp only [Value.mapOptLifetimes, Value.WellFormedCS.bot_iff] at h ⊢
      exact ih g h
  | tuple τs ih =>
      intro g h
      simp only [Value.mapOptLifetimes, Value.WellFormedCS.tuple_iff, List.forall_mem_map] at h ⊢
      exact fun τ hτ => ih τ hτ g (h τ hτ)
  | mutBorrow α τ_p τ_c ihp ihc =>
      intro g h
      simp only [Value.mapOptLifetimes, Value.WellFormedCS.mutBorrow_iff] at h ⊢
      exact ⟨ihp g h.1, ihc g h.2⟩
  | shrBorrow α τ ih =>
      intro g h
      simp only [Value.mapOptLifetimes, Value.WellFormedCS.shrBorrow_iff] at h ⊢
      exact ih g h
  | mutLoan α τ ih =>
      intro g h
      simp only [Value.mapOptLifetimes, Value.WellFormedCS.mutLoan_iff] at h ⊢
      exact ih g h
  | shrLoan α τ ih =>
      intro g h
      simp only [Value.mapOptLifetimes, Value.WellFormedCS.shrLoan_iff] at h ⊢
      exact ih g h
  | box τ ih =>
      intro g h
      simp only [Value.mapOptLifetimes, Value.WellFormedCS.box_iff] at h ⊢
      exact ih g h
  | resBorrow α τ_p β τ_f ihp ihf =>
      intro g h
      simp only [Value.mapOptLifetimes, Value.WellFormedCS.resBorrow_iff] at h ⊢
      exact ⟨ihp g h.1, ihf g h.2⟩
  | resLoan α τ_p τ_c β τ_f ihp ihc ihf =>
      intro g h
      simp only [Value.mapOptLifetimes, Value.WellFormedCS.resLoan_iff] at h ⊢
      exact ⟨ihp g h.1, ihc g h.2.1, ihf g h.2.2⟩
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro g h
      simp only [Value.mapOptLifetimes, Value.WellFormedCS.ifThenElse_iff] at h ⊢
      exact ⟨ih₀ g h.1, ih₁ g h.2⟩
  | cons T n τs υs ihτ ihυ =>
      intro g h
      simp only [Value.mapOptLifetimes, Value.WellFormedCS.cons_iff, List.forall_mem_map] at h ⊢
      exact ⟨fun τ hτ => ihτ τ hτ g (h.1 τ hτ), fun υ hυ => ihυ υ hυ g (h.2 υ hυ)⟩
  | adt T αs τs ih =>
      intro g h
      simp only [Value.mapOptLifetimes] at h
      rw [Value.WellFormedCS.adt_iff] at h ⊢
      refine ⟨fun T_d hd j hj hcj => ?_, ?_⟩
      · have hj' : j < (τs.map (Value.mapOptLifetimes g)).length := by simpa using hj
        have := h.1 T_d hd j hj' hcj
        simp only [List.getElem_map] at this
        exact Value.Callable.of_mapOpt _ g this
      · have h₂ := h.2
        simp only [List.forall_mem_map] at h₂
        exact fun τ hτ => ih τ hτ g (h₂ τ hτ)
  | fnPtr n C τs τ _ _ ihopen =>
      intro g h
      simp only [Value.mapOptLifetimes] at h
      rw [Value.WellFormedCS.fnPtr_iff] at h ⊢
      obtain ⟨hcs, hβ⟩ := h
      refine ⟨Value.Callable.of_mapOpt (Value.fnPtr n C τs τ) g
        (by simp only [Value.mapOptLifetimes]; exact hcs), fun βs hβlen => ?_⟩
      obtain ⟨ηs, hfr⟩ := Fresh.exists (Value.fnPtr n C τs τ).allLifetimes n
      have hcomp := Value.allLifetimes_fnPtr_components (n := n) (C := C) (τs := τs) (τ := τ)
      have hηβ : ηs.length = βs.length := hfr.1.trans hβlen.symm
      obtain ⟨hηs, hητ⟩ := hβ ηs hfr.1
      have hx : ∀ x ∈ τs, ∀ a ∈ x.allLifetimes, a ∉ ηs :=
        fun x hx a ha hη => hfr.not_mem hη (hcomp.2.1 x hx a ha)
      have hxτ : ∀ a ∈ τ.allLifetimes, a ∉ ηs := fun a ha hη => hfr.not_mem hη (hcomp.2.2 a ha)
      refine ⟨fun τ' hτ' => ?_, ?_⟩
      · obtain ⟨g', he⟩ := Value.openBody_eq_mapOpt_of_fresh hfr.2.1 rfl (hx τ' hτ') g
        have h₁ := hηs (τ'.mapOptLifetimes g) (List.mem_map_of_mem hτ')
        rw [he] at h₁
        have h₂ := (ihopen 0 (ηs.map some)).1 τ' hτ' g' h₁
        obtain ⟨g'', he''⟩ := Value.openBody_eq_mapOpt_of_fresh' hfr.2.1 hηβ (hx τ' hτ')
        rw [he'']
        exact Value.WellFormedCS.mapOpt _ g'' h₂
      · obtain ⟨g', he⟩ := Value.openBody_eq_mapOpt_of_fresh hfr.2.1 rfl hxτ g
        have h₁ := hητ
        rw [he] at h₁
        have h₂ := (ihopen 0 (ηs.map some)).2 g' h₁
        obtain ⟨g'', he''⟩ := Value.openBody_eq_mapOpt_of_fresh' hfr.2.1 hηβ hxτ
        rw [he'']
        exact Value.WellFormedCS.mapOpt _ g'' h₂

/-- **The `callable` part of well-formedness does not depend on the
    lifetimes opening a binder.** -/
theorem Value.WellFormedCS.reopen {D : DeclCtx} {Δ : TyVarCtx} {x : Value}
    {βs₀ βs : List Lifetime} (hlen : βs₀.length = βs.length)
    (h : (x.openBody (βs₀.map some)).WellFormedCS D Δ) :
    (x.openBody (βs.map some)).WellFormedCS D Δ := by
  obtain ⟨ηs, hfr⟩ := Fresh.exists x.allLifetimes βs.length
  have hx : ∀ a ∈ x.allLifetimes, a ∉ ηs := fun a ha hη => hfr.not_mem hη ha
  obtain ⟨g₀, h₀⟩ := Value.openBody_eq_mapOpt_of_fresh' hfr.2.1 (hfr.1.trans hlen.symm) hx
  obtain ⟨g₁, h₁⟩ := Value.openBody_eq_mapOpt_of_fresh' hfr.2.1 hfr.1 hx
  rw [h₀] at h
  rw [h₁]
  exact Value.WellFormedCS.mapOpt _ g₁ (Value.WellFormedCS.of_mapOpt _ g₀ h)

/-- The `callable` part of well-formedness is monotone in the `Callable`
    constraints of the type-variable context. -/
theorem Value.WellFormedCS.tyVar_mono {D : DeclCtx} {Δ Δ' : TyVarCtx}
    (hcl : ∀ a, TyVarCallable Δ a → TyVarCallable Δ' a) :
    ∀ (τ : Value), τ.WellFormedCS D Δ → τ.WellFormedCS D Δ' := by
  intro τ
  induction τ using Value.induct_open with
  | lit l => intro _; simp
  | var a => intro _; simp
  | symbolic s l => intro _; simp
  | bot τ ih =>
      intro h
      rw [Value.WellFormedCS.bot_iff] at h ⊢
      exact ih h
  | tuple τs ih =>
      intro h
      rw [Value.WellFormedCS.tuple_iff] at h ⊢
      exact fun τ hτ => ih τ hτ (h τ hτ)
  | mutBorrow α τ_p τ_c ihp ihc =>
      intro h
      rw [Value.WellFormedCS.mutBorrow_iff] at h ⊢
      exact ⟨ihp h.1, ihc h.2⟩
  | shrBorrow α τ ih =>
      intro h
      rw [Value.WellFormedCS.shrBorrow_iff] at h ⊢
      exact ih h
  | mutLoan α τ ih =>
      intro h
      rw [Value.WellFormedCS.mutLoan_iff] at h ⊢
      exact ih h
  | shrLoan α τ ih =>
      intro h
      rw [Value.WellFormedCS.shrLoan_iff] at h ⊢
      exact ih h
  | box τ ih =>
      intro h
      rw [Value.WellFormedCS.box_iff] at h ⊢
      exact ih h
  | resBorrow α τ_p β τ_f ihp ihf =>
      intro h
      rw [Value.WellFormedCS.resBorrow_iff] at h ⊢
      exact ⟨ihp h.1, ihf h.2⟩
  | resLoan α τ_p τ_c β τ_f ihp ihc ihf =>
      intro h
      rw [Value.WellFormedCS.resLoan_iff] at h ⊢
      exact ⟨ihp h.1, ihc h.2.1, ihf h.2.2⟩
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro h
      rw [Value.WellFormedCS.ifThenElse_iff] at h ⊢
      exact ⟨ih₀ h.1, ih₁ h.2⟩
  | cons T n τs υs ihτ ihυ =>
      intro h
      rw [Value.WellFormedCS.cons_iff] at h ⊢
      exact ⟨fun τ hτ => ihτ τ hτ (h.1 τ hτ), fun υ hυ => ihυ υ hυ (h.2 υ hυ)⟩
  | adt T αs τs ih =>
      intro h
      rw [Value.WellFormedCS.adt_iff] at h ⊢
      exact ⟨fun T_d hd j hj hcj => (h.1 T_d hd j hj hcj).tyVar_mono hcl,
        fun τ hτ => ih τ hτ (h.2 τ hτ)⟩
  | fnPtr n C τs τ _ _ ihopen =>
      intro h
      rw [Value.WellFormedCS.fnPtr_iff] at h ⊢
      exact ⟨h.1.tyVar_mono hcl, fun βs hβ =>
        ⟨fun τ' hτ' => (ihopen 0 (βs.map some)).1 τ' hτ' ((h.2 βs hβ).1 τ' hτ'),
          (ihopen 0 (βs.map some)).2 (h.2 βs hβ).2⟩⟩

/-! ### Well-formedness and its `callable` part -/

/-- A well-formed type satisfies the `callable` part of well-formedness. -/
theorem Value.WellFormed.toCS {D : DeclCtx} {Δ : TyVarCtx} {τ : Value}
    (h : τ.WellFormed D Δ) : τ.WellFormedCS D Δ := by
  induction h with
  | lit hv => subst hv; simp
  | var hv _ => subst hv; simp
  | symbolic hv => subst hv; simp
  | bot hv _ ih => subst hv; exact Value.WellFormedCS.bot_iff.mpr ih
  | tuple hv _ ih =>
      subst hv
      exact Value.WellFormedCS.tuple_iff.mpr ih
  | adt hv hD _ _ _ hcs ih =>
      subst hv
      refine Value.WellFormedCS.adt_iff.mpr ⟨fun T_d' hd' => ?_, ih⟩
      have := hD.unique hd'
      subst this
      exact hcs
  | cons hv _ _ _ _ _ _ _ ihτ ihυ =>
      subst hv
      exact Value.WellFormedCS.cons_iff.mpr ⟨ihτ, ihυ⟩
  | box hv _ ih =>
      subst hv
      exact Value.WellFormedCS.box_iff.mpr ih
  | mutBorrow hv _ _ _ ihp ihc =>
      subst hv
      exact Value.WellFormedCS.mutBorrow_iff.mpr ⟨ihp, ihc⟩
  | shrBorrow hv _ ih =>
      subst hv
      exact Value.WellFormedCS.shrBorrow_iff.mpr ih
  | mutLoan hv _ ih =>
      subst hv
      exact Value.WellFormedCS.mutLoan_iff.mpr ih
  | shrLoan hv _ ih =>
      subst hv
      exact Value.WellFormedCS.shrLoan_iff.mpr ih
  | resBorrow hv _ _ _ ihp ihf =>
      subst hv
      exact Value.WellFormedCS.resBorrow_iff.mpr ⟨ihp, ihf⟩
  | resLoan hv _ _ _ _ _ ihp ihc ihf =>
      subst hv
      exact Value.WellFormedCS.resLoan_iff.mpr ⟨ihp, ihc, ihf⟩
  | ifThenElse hv _ _ _ ih₀ ih₁ =>
      subst hv
      exact Value.WellFormedCS.ifThenElse_iff.mpr ⟨ih₀, ih₁⟩
  | fnPtr hv hcs hlen _ _ _ ihs ih =>
      subst hv
      refine Value.WellFormedCS.fnPtr_iff.mpr ⟨hcs, fun βs hβ => ⟨fun τ' hτ' => ?_, ?_⟩⟩
      · exact Value.WellFormedCS.reopen (hlen.trans hβ.symm) (ihs τ' hτ')
      · exact Value.WellFormedCS.reopen (hlen.trans hβ.symm) ih

/-- Well-formedness is closedness together with its lifetime-insensitive part
    and its `callable` part. -/
theorem Value.WellFormed.iff_closed_L {D : DeclCtx} {Δ : TyVarCtx} {τ : Value} :
    τ.WellFormed D Δ ↔ τ.Closed ∧ τ.WellFormedL D Δ ∧ τ.WellFormedCS D Δ :=
  ⟨fun h => ⟨h.closed _, h.toL, h.toCS⟩, fun h => h.2.1.toWF h.1 h.2.2⟩

/-- Well-formedness is a well-formed layout together with the `callable`
    part of well-formedness. -/
theorem Value.WellFormed.iff_layout_CS {D : DeclCtx} {Δ : TyVarCtx} {τ : Value} :
    τ.WellFormed D Δ ↔ τ.WellFormedLayout D Δ ∧ τ.WellFormedCS D Δ :=
  ⟨fun h => ⟨h.toLayout, h.toCS⟩, fun h => h.1.toWF h.2⟩

/-- Renaming the free lifetimes (along any map) preserves well-formedness. -/
theorem Value.WellFormed.substLifetimes (σ : Lifetime → Lifetime) {D : DeclCtx} {Δ : TyVarCtx}
    {τ : Value} (h : τ.WellFormed D Δ) : (τ.substLifetimes σ).WellFormed D Δ := by
  refine Value.WellFormed.iff_layout_CS.mpr ⟨h.toLayout.substLifetimes σ, ?_⟩
  rw [Value.substLifetimes_eq_mapOpt]
  exact h.toCS.mapOpt _ _

/-- An ADT whose arguments satisfy `WellFormedCS`, and are `callable` at the
    `Callable`-marked parameters of its declaration, satisfies `WellFormedCS`. -/
theorem Value.WellFormedCS.adt_of_get {D : DeclCtx} {Δ : TyVarCtx} {T : String}
    {T_d : TypeDecl} {αs : List (Option LftVar)} {τs : List Value}
    (hd : D.HasTypeDecl T T_d)
    (hcall : ∀ j (hj : j < τs.length), T_d.callable[j]? = some true → τs[j].Callable D Δ)
    (hcs : ∀ j (hj : j < τs.length), τs[j].WellFormedCS D Δ) :
    (Value.adt T αs τs).WellFormedCS D Δ := by
  refine Value.WellFormedCS.adt_iff.mpr ⟨fun T_d' hd' => ?_, fun τ hτ => ?_⟩
  · obtain rfl := hd.unique hd'
    exact hcall
  · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hτ
    exact hcs j hj

end BorrowCheck.BC

end
