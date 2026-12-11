module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.FrozenForget
public import BorrowCheck.BC.Proofs.KillLifetimes
public import BorrowCheck.BC.Proofs.StrongEnd.Transport

@[expose] public section

namespace BorrowCheck.LLBCA.FrozenForget

/-- `Ξ.endLft`, as the lifetime map of a lifetime morphism: its action on the
    lifetimes of types (`LftVar.mapFree`) is `Ξ.killOpt`. -/
noncomputable def killOptFree (Ξ : BC.LftCtx) (a : Option Lifetime) : Option Lifetime :=
  if BC.LftDead Ξ a then none else a

theorem mapFree_killOptFree (Ξ : BC.LftCtx) (α : Option BC.LftVar) :
    BC.LftVar.mapFree (killOptFree Ξ) α = Ξ.killOptV α := rfl

theorem LftMorphism.endCtx {Ξ Γ Γ' : BC.LftCtx}
    (hm : LftMorphism (killOptFree Ξ) Γ Γ') : BC.EndCtx Γ Γ' Ξ where
  lftLe := fun h => hm.le h
  lftDead := fun h => hm.dead h

/-! ### `KillRel` commutes with opening a binder at fresh lifetimes -/

theorem addLives_live_iff {Ξ : BC.LftCtx} {βs : List Lifetime} {α : Lifetime} :
    BC.LftLive (Ξ.addLives βs) α ↔ BC.LftLive Ξ α ∨ α ∈ βs :=
  BC.LftCtx.extend_nil_live Ξ βs α

/-- Ending a lifetime commutes with opening a binder at lifetimes that do not occur
    in it, made live. -/
theorem killOpt_openLft {Ξ : BC.LftCtx} {βs : List Lifetime} (k : Nat)
    (x : Option BC.LftVar) (hx : ∀ β ∈ βs, β ∉ BC.LftVar.freeLifetimes x) :
    (Ξ.killOptV x).bind (BC.LftVar.open (βs.map some) k) =
      (Ξ.addLives βs).killOptV (x.bind (BC.LftVar.open (βs.map some) k)) := by
  rcases x with _ | ⟨γ⟩ | ⟨d, i⟩
  · simp
  · have hγ : γ ∉ βs := fun h => hx γ h (by simp [BC.LftVar.freeLifetimes, BC.LftVar.toFree?])
    have hdead : BC.LftDead (Ξ.addLives βs) (some γ) ↔ BC.LftDead Ξ (some γ) := by
      rw [BC.LftDead.some_iff, BC.LftDead.some_iff, addLives_live_iff]
      simp [hγ]
    simp only [BC.LftCtx.killOptV, BC.LftVar.mapFree, Option.bind_some, BC.LftVar.open]
    by_cases hd : BC.LftDead Ξ (some γ)
    · rw [BC.LftCtx.endLft, if_pos hd, BC.LftCtx.endLft, if_pos (hdead.mpr hd)]
      rfl
    · rw [BC.LftCtx.endLft, if_neg hd, BC.LftCtx.endLft, if_neg (mt hdead.mp hd)]
      rfl
  · simp only [BC.LftCtx.killOptV_bound, Option.bind_some, BC.LftVar.open]
    by_cases hd : d = k
    · subst hd
      simp only [if_true, List.getElem?_map]
      cases hi : βs[i]? with
      | none => simp
      | some β =>
          have hβ : β ∈ βs := List.mem_of_getElem? hi
          have hlive : BC.LftValid (Ξ.addLives βs) (some β) :=
            BC.LftValid_some.mpr (addLives_live_iff.mpr (Or.inr hβ))
          simp only [Option.map_some, BC.LftVar.ofOpt]
          rw [← BC.LftVar.ofOpt_some, BC.LftCtx.killOptV_ofOpt, BC.LftCtx.endLft_eq_self hlive]
    · simp [hd]

private theorem killRels_map {Ξ Ξ' : BC.LftCtx} {f g : BC.Ty → BC.Ty} :
    ∀ {as bs : List BC.Ty}, (∀ a ∈ as, ∀ b, BC.KillRel Ξ a b → BC.KillRel Ξ' (f a) (g b)) →
      BC.KillRels Ξ as bs → BC.KillRels Ξ' (as.map f) (bs.map g)
  | [], [], _, _ => trivial
  | a :: as, b :: bs, h, hr =>
      ⟨h a (by simp) b hr.1, killRels_map (fun a' ha' => h a' (by simp [ha'])) hr.2⟩
  | [], _ :: _, _, hr => hr.elim
  | _ :: _, [], _, hr => hr.elim

/-- Ending the free lifetimes of function-pointer constraints, seen through the
    binder opened at lifetimes that do not occur in them and made live. -/
theorem endConstraints_openFree {Ξ : BC.LftCtx} {βs : List Lifetime}
    (C : List BC.LftVarConstraint) (hC : ∀ β ∈ βs, β ∉ BC.LftVarConstraint.lifetimes C)
    (hcl : BC.LftVarConstraint.Closed (BC.LftVarConstraint.open (βs.map some) 0 C)) :
    BC.LftVarConstraint.open (βs.map some) 0
        (BC.LftVarConstraint.mapFree (BC.LftCtx.endLft Ξ) C) =
      (BC.endConstraints (Ξ.addLives βs)
        (BC.LftVarConstraint.openFree (βs.map some) C)).map BC.LftOptConstraint.toVar := by
  simp only [BC.LftVarConstraint.open, BC.endConstraints,
    BC.LftVarConstraint.openFree, BC.LftVarConstraint.mapFree, List.map_map, Function.comp_def]
  refine List.map_congr_left fun c hc => ?_
  have hcl' := hcl ⟨c.shorter.bind (BC.LftVar.open (βs.map some) 0),
    c.longer.bind (BC.LftVar.open (βs.map some) 0)⟩
    (by
      simp only [BC.LftVarConstraint.open, List.mem_map]
      exact ⟨c, hc, rfl⟩)
  have h₁ := killOpt_openLft (Ξ := Ξ) 0 c.shorter (fun β hβ h => hC β hβ
    (BC.LftVarConstraint.mem_lifetimes_iff.mpr ⟨c, hc, Or.inl h⟩))
  have h₂ := killOpt_openLft (Ξ := Ξ) 0 c.longer (fun β hβ h => hC β hβ
    (BC.LftVarConstraint.mem_lifetimes_iff.mpr ⟨c, hc, Or.inr h⟩))
  simp only [BC.LftCtx.killOptV] at h₁ h₂
  simp only at hcl'
  obtain ⟨a₁, ha₁⟩ := BC.LftVar.closed_iff_exists_ofOpt.mp hcl'.1
  obtain ⟨a₂, ha₂⟩ := BC.LftVar.closed_iff_exists_ofOpt.mp hcl'.2
  simp only [BC.LftVarConstraint.toFree, BC.LftOptConstraint.toVar]
  rw [h₁, h₂, ha₁, ha₂, BC.LftVar.mapFree_ofOpt, BC.LftVar.mapFree_ofOpt,
    BC.LftVar.toFree?_ofOpt, BC.LftVar.toFree?_ofOpt]

/-- `KillRel` is preserved by opening a binder at lifetimes not occurring in the
    source, made live. -/
private theorem killRel_openLft {Ξ : BC.LftCtx} {βs : List Lifetime} :
    ∀ (a b : BC.Ty) (k : Nat), (∀ β ∈ βs, β ∉ a.lifetimes) → BC.KillRel Ξ a b →
      BC.KillRel (Ξ.addLives βs) (a.open (βs.map some) k) (b.open (βs.map some) k) := by
  intro a
  induction a using BC.Ty.induct with
  | lit l =>
      intro b k _ hr
      match b with
      | .lit l' =>
          simp only [BC.Ty.open, BC.KillRel] at hr ⊢
          exact hr
  | var name =>
      intro b k _ hr
      match b with
      | .var name' =>
          simp only [BC.Ty.open, BC.KillRel] at hr ⊢
          exact hr
  | tuple ts ih =>
      intro b k hf hr
      match b with
      | .tuple ss =>
          simp only [BC.Ty.lifetimes] at hf
          simp only [BC.KillRel, BC.Ty.open] at hr ⊢
          exact killRels_map (fun a ha b hab => ih a ha b k (fun β hβ h => hf β hβ
            (BC.Tys.mem_foldl_lifetimes ha h)) hab) hr
  | fnPtr n C ts t ihs ih =>
      intro b k hf hr
      match b with
      | .fnPtr m C' ss u =>
          obtain ⟨rfl, rfl, hrs, hr⟩ := hr
          simp only [BC.Ty.lifetimes, Finset.mem_union, not_or] at hf
          simp only [BC.KillRel, BC.Ty.open]
          refine ⟨trivial, ?_, ?_,
            ih u (k + 1) (fun β hβ => (hf β hβ).2) hr⟩
          · simp only [BC.LftVarConstraint.open, BC.LftVarConstraint.mapFree, List.map_map,
              Function.comp_def]
            refine List.map_congr_left fun c hc => ?_
            have h₁ := killOpt_openLft (Ξ := Ξ) (k + 1) c.shorter (fun β hβ h => (hf β hβ).1.1
              (BC.LftVarConstraint.mem_lifetimes_iff.mpr ⟨c, hc, Or.inl h⟩))
            have h₂ := killOpt_openLft (Ξ := Ξ) (k + 1) c.longer (fun β hβ h => (hf β hβ).1.1
              (BC.LftVarConstraint.mem_lifetimes_iff.mpr ⟨c, hc, Or.inr h⟩))
            simp only [BC.LftCtx.killOptV] at h₁ h₂
            rw [h₁, h₂]
          · exact killRels_map (fun a ha b hab => ihs a ha b (k + 1) (fun β hβ h => (hf β hβ).1.2
              (BC.Tys.mem_foldl_lifetimes ha h)) hab) hrs
  | mutBorrow α p c ihp ihc =>
      intro b k hf hr
      match b with
      | .mutBorrow β p' c' =>
          obtain ⟨rfl, hp, hc⟩ := hr
          simp only [BC.Ty.lifetimes, Finset.mem_union, not_or] at hf
          simp only [BC.Ty.open, BC.KillRel]
          exact ⟨killOpt_openLft k α (fun β hβ => (hf β hβ).1.1),
            ihp p' k (fun β hβ => (hf β hβ).1.2) hp, ihc c' k (fun β hβ => (hf β hβ).2) hc⟩
  | shrBorrow α τ ih =>
      intro b k hf hr
      match b with
      | .shrBorrow β τ' =>
          obtain ⟨rfl, hτ⟩ := hr
          simp only [BC.Ty.lifetimes, Finset.mem_union, not_or] at hf
          simp only [BC.Ty.open, BC.KillRel]
          exact ⟨killOpt_openLft k α (fun β hβ => (hf β hβ).1),
            ih τ' k (fun β hβ => (hf β hβ).2) hτ⟩
  | mutLoan α τ ih =>
      intro b k hf hr
      match b with
      | .mutLoan β τ' =>
          obtain ⟨rfl, hτ⟩ := hr
          simp only [BC.Ty.lifetimes, Finset.mem_union, not_or] at hf
          simp only [BC.Ty.open, BC.KillRel]
          exact ⟨killOpt_openLft k α (fun β hβ => (hf β hβ).1),
            ih τ' k (fun β hβ => (hf β hβ).2) hτ⟩
  | shrLoan α τ ih =>
      intro b k hf hr
      match b with
      | .shrLoan β τ' =>
          obtain ⟨rfl, hτ⟩ := hr
          simp only [BC.Ty.lifetimes, Finset.mem_union, not_or] at hf
          simp only [BC.Ty.open, BC.KillRel]
          exact ⟨killOpt_openLft k α (fun β hβ => (hf β hβ).1),
            ih τ' k (fun β hβ => (hf β hβ).2) hτ⟩
  | resLoan α p c β f ihp ihc ihf =>
      intro b k hf hr
      match b with
      | .resLoan α' p' c' β' f' =>
          obtain ⟨rfl, rfl, hp, hc, hfr⟩ := hr
          simp only [BC.Ty.lifetimes, Finset.mem_union, not_or] at hf
          simp only [BC.Ty.open, BC.KillRel]
          exact ⟨killOpt_openLft k α (fun γ hγ => (hf γ hγ).1.1.1.1),
            killOpt_openLft k β (fun γ hγ => (hf γ hγ).1.2),
            ihp p' k (fun γ hγ => (hf γ hγ).1.1.1.2) hp,
            ihc c' k (fun γ hγ => (hf γ hγ).1.1.2) hc,
            ihf f' k (fun γ hγ => (hf γ hγ).2) hfr⟩
  | resBorrow α p β f ihp ihf =>
      intro b k hf hr
      match b with
      | .resBorrow α' p' β' f' =>
          obtain ⟨rfl, rfl, hp, hfr⟩ := hr
          simp only [BC.Ty.lifetimes, Finset.mem_union, not_or] at hf
          simp only [BC.Ty.open, BC.KillRel]
          exact ⟨killOpt_openLft k α (fun γ hγ => (hf γ hγ).1.1.1),
            killOpt_openLft k β (fun γ hγ => (hf γ hγ).1.2),
            ihp p' k (fun γ hγ => (hf γ hγ).1.1.2) hp,
            ihf f' k (fun γ hγ => (hf γ hγ).2) hfr⟩
  | box τ ih =>
      intro b k hf hr
      match b with
      | .box τ' =>
          simp only [BC.Ty.lifetimes] at hf
          simp only [BC.Ty.open, BC.KillRel]
          exact ih τ' k hf hr
  | adt T αs ts ih =>
      intro b k hf hr
      match b with
      | .adt U βs' ss =>
          obtain ⟨rfl, rfl, hrs⟩ := hr
          simp only [BC.Ty.lifetimes, Finset.mem_union, not_or] at hf
          simp only [BC.KillRel, BC.Ty.open]
          refine ⟨trivial, ?_, killRels_map (fun a ha b hab => ih a ha b k (fun β hβ h => (hf β hβ).2
            (BC.Tys.mem_foldl_lifetimes ha h)) hab) hrs⟩
          simp only [List.map_map, Function.comp_def]
          refine List.map_congr_left fun α hα => killOpt_openLft k α fun β hβ hm => (hf β hβ).1 ?_
          simp only [List.mem_toFinset, List.mem_flatMap]
          exact ⟨α, hα, by
            rcases α with _ | ⟨γ⟩ | b
            · simp [BC.LftVar.freeLifetimes, BC.LftVar.toFree?] at hm
            · simpa [BC.LftVar.freeLifetimes, BC.LftVar.toFree?] using hm
            · simp [BC.LftVar.freeLifetimes, BC.LftVar.toFree?] at hm⟩
  | cons T n ts vs iht ihv =>
      intro b k hf hr
      match b with
      | .cons U m ss ws =>
          obtain ⟨rfl, rfl, hshapes, hfields⟩ := hr
          simp only [BC.Ty.lifetimes] at hf
          simp only [BC.KillRel, BC.Ty.open]
          refine ⟨trivial, trivial, ?_, killRels_map (fun a ha b hab => ihv a ha b k
            (fun β hβ h => hf β hβ (BC.Tys.mem_foldl_lifetimes ha h)) hab) hfields⟩
          simp only [List.map_map, Function.comp_def, BC.Ty.shape_openLft]
          exact hshapes
  | variants T ts V iht ihV =>
      intro b k hf hr
      match b with
      | .variants U ss W =>
          obtain ⟨rfl, hshapes, hV⟩ := hr
          obtain ⟨hlen, hlk⟩ := BC.KillRelVs.iff.mp hV
          simp only [BC.Ty.open_variants, BC.KillRel]
          refine ⟨trivial, ?_, BC.KillRelVs.iff.mpr ⟨by simp only [List.length_map, hlen],
            fun n => ?_⟩⟩
          · simp only [List.map_map, Function.comp_def, BC.Ty.shape_openLft]
            exact hshapes
          · rw [BC.Variants.lookup_map_optMap, BC.Variants.lookup_map_optMap]
            have hn := hlk n
            generalize hu : BC.Variants.lookup V n = o at hn ⊢
            generalize BC.Variants.lookup W n = o' at hn ⊢
            cases hn with
            | none => exact .none
            | @some us ws hus =>
                refine .some (killRels_map (fun a ha b hab => ihV us
                  (BC.Variants.lookup_mem hu) a ha b k (fun β hβ h => hf β hβ
                    (BC.Ty.mem_lifetimes_variants.mpr
                      ⟨us, BC.Variants.lookup_mem hu, a, ha, h⟩)) hab) hus)
  | bot τ ih =>
      intro b k _ hr
      match b with
      | .bot τ' =>
          simp only [BC.KillRel, BC.Ty.open, BC.Ty.shape_openLft] at hr ⊢
          exact hr
  | symbolic s τ =>
      intro b k _ hr
      match b with
      | .symbolic t τ' =>
          simp only [BC.Ty.open, BC.KillRel] at hr ⊢
          exact hr
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro b k hf hr
      match b with
      | .ifThenElse t σ₀ σ₁ =>
          obtain ⟨rfl, h₀, h₁⟩ := hr
          simp only [BC.Ty.lifetimes, Finset.mem_union, not_or] at hf
          simp only [BC.Ty.open, BC.KillRel]
          exact ⟨trivial, ih₀ σ₀ k (fun β hβ => (hf β hβ).1) h₀, ih₁ σ₁ k (fun β hβ => (hf β hβ).2) h₁⟩

private theorem liveNonempty_of_not_dead {Ξ : BC.LftCtx} {α : Option Lifetime}
    (hd : ¬ BC.LftDead Ξ α) : BC.LftLiveOpt Ξ α := by
  rcases α with _ | γ
  · exact absurd (.emptyDead rfl) hd
  · exact BC.LftDead.some_iff.not.mp hd |> not_not.mp

/-- A well-formed relational lifetime normalization is an ordinary ending.
    Opaque bottom/constructor layout positions use actual endpoint WF to
    turn the relation's shape equality into compatibility. Only the recursive
    part of well-formedness is used, together with the closedness of the
    endpoints (a bound lifetime is neither dead nor live, so that no ending rule
    applies to it, and compatibility only relates free lifetimes). Function-pointer binders are
    opened at fresh lifetimes (`End-FnPtr`). -/
theorem killRel_endLifetimesRec {D : BC.DeclCtx} (hD : D.WellFormed) {Δ : BC.TyVarCtx}
    {Ξ : BC.LftCtx} {a b : BC.Ty} (hwa : a.WellFormedL D Δ) (hwb : b.WellFormedL D Δ)
    (hr : BC.KillRel Ξ a b) (hca : a.Closed) (hcb : b.Closed) :
    BC.Ty.EndLifetimes D Ξ a b := by
  induction a using BC.Ty.induct_open generalizing b Ξ with
  | lit l =>
      match b with
      | .lit l' =>
          simp only [BC.KillRel] at hr
          subst l'
          exact .lit rfl rfl
  | var name =>
      match b with
      | .var name' =>
          simp only [BC.KillRel] at hr
          subst name'
          exact .var rfl rfl
  | tuple ts ih =>
      match b with
      | .tuple ss =>
          simp only [BC.KillRel] at hr
          simp only [BC.Ty.WellFormedL] at hwa hwb
          simp only [BC.Ty.Closed, BC.Ty.ClosedIn, BC.Tys.LC_iff] at hca hcb
          refine .tuple rfl rfl hr.length ?_
          intro i hi
          exact ih _ (List.getElem_mem hi)
            (hwa _ (List.getElem_mem hi))
            (hwb _ (List.getElem_mem (by simpa only [← hr.length] using hi)))
            (hr.get i hi (by simpa only [← hr.length] using hi))
            (hca _ (List.getElem_mem hi))
            (hcb _ (List.getElem_mem (by simpa only [← hr.length] using hi)))
  | fnPtr n C ts t _ _ ihopen =>
      match b with
      | .fnPtr m C' ss u =>
          obtain ⟨rfl, rfl, hrs, hr⟩ := hr
          have hca₀ := hca
          have hcb₀ := hcb
          simp only [BC.Ty.Closed, BC.Ty.ClosedIn, BC.Tys.LC_iff] at hca hcb
          obtain ⟨βs, hlen, hnd, hfr⟩ := BC.Lifetime.exists_fresh_list
            (Ξ.lifetimes ∪ (BC.Ty.fnPtr n C ts t).lifetimes ∪
              (BC.Ty.fnPtr n (BC.LftVarConstraint.mapFree Ξ.endLft C) ss u).fullLifetimes) n
          have hfresh : BC.Fresh n βs (Ξ.lifetimes ∪ (BC.Ty.fnPtr n C ts t).lifetimes) := by
            refine ⟨hlen, hnd, ?_⟩
            ext x
            simp only [Finset.mem_inter, List.mem_toFinset, Finset.notMem_empty, iff_false,
              not_and]
            exact fun hx h => hfr x hx (Finset.mem_union_left _ h)
          have hfa : ∀ β ∈ βs, β ∉ (BC.Ty.fnPtr n C ts t).lifetimes :=
            fun β hβ h => hfr β hβ (Finset.mem_union_left _ (Finset.mem_union_right _ h))
          have hfb : ∀ β ∈ βs,
              β ∉ (BC.Ty.fnPtr n (BC.LftVarConstraint.mapFree Ξ.endLft C) ss u).fullLifetimes :=
            fun β hβ h => hfr β hβ (Finset.mem_union_right _ h)
          simp only [BC.Ty.lifetimes, Finset.mem_union, not_or] at hfa
          simp only [BC.Ty.fullLifetimes, Finset.mem_union, not_or] at hfb
          have hl : (βs.map some).length = n := by simp [hlen]
          have hwa' := BC.Ty.WellFormedL.fnPtr_open hD hwa hca₀ (βs.map some) hl
          have hwb' := BC.Ty.WellFormedL.fnPtr_open hD hwb hcb₀ (βs.map some) hl
          have hlen' : ts.length = ss.length := hrs.length
          have hcl : BC.LftVarConstraint.Closed (BC.LftVarConstraint.open (βs.map some) 0 C) := by
            intro c hc
            simp only [BC.LftVarConstraint.open,
              List.mem_map] at hc
            obtain ⟨c₀, hc₀, rfl⟩ := hc
            exact ⟨BC.LftVar.LC_openLft (A := []) hl (hca.1 c₀ hc₀).1,
              BC.LftVar.LC_openLft (A := []) hl (hca.1 c₀ hc₀).2⟩
          refine BC.Ty.EndLifetimes.fnPtrOld (βs := βs)
            (τs'' := ss.map (·.open (βs.map some))) (τ''₀ := u.open (βs.map some))
            rfl rfl hfresh rfl (by simp [hlen']) hlen' ?_ ?_ ?_ ?_ hcl ?_
          · intro i hi
            have hi' : i < ss.length := by omega
            simp only [List.getElem_map]
            exact (ihopen 0 (βs.map some)).1 _ (List.getElem_mem hi)
              (hwa'.2.1 _ (List.getElem_mem hi)) (hwb'.2.1 _ (List.getElem_mem hi'))
              (killRel_openLft _ _ 0 (fun β hβ h => (hfa β hβ).1.2
                (BC.Tys.mem_foldl_lifetimes (List.getElem_mem hi) h))
                (hrs.get i hi hi'))
              (BC.Ty.LC_openBody hl (hca.2.1 _ (List.getElem_mem hi)))
              (BC.Ty.LC_openBody hl (hcb.2.1 _ (List.getElem_mem hi')))
          · intro i hi
            have hi' : i < ss.length := by omega
            simp only [List.getElem_map]
            exact (BC.Ty.closeBody_openBody hnd (fun β hβ h => (hfb β hβ).1.2
              (BC.Tys.mem_foldl_fullLifetimes (List.getElem_mem hi') h))).symm
          · exact (ihopen 0 (βs.map some)).2 hwa'.2.2 hwb'.2.2
              (killRel_openLft _ _ 0 (fun β hβ => (hfa β hβ).2) hr)
              (BC.Ty.LC_openBody hl hca.2.2) (BC.Ty.LC_openBody hl hcb.2.2)
          · exact (BC.Ty.closeBody_openBody hnd (fun β hβ => (hfb β hβ).2)).symm
          · rw [BC.LftOptConstraint.close,
              ← endConstraints_openFree C (fun β hβ => (hfa β hβ).1.1) hcl]
            exact (BC.LftVarConstraint.closeBody_openBody hnd (fun β hβ => (hfb β hβ).1.1)).symm
  | mutBorrow α p c ihp ihc =>
      match b with
      | .mutBorrow β p' c' =>
          obtain ⟨rfl, hp, hc⟩ := hr
          simp only [BC.Ty.WellFormedL] at hwa hwb
          simp only [BC.Ty.Closed, BC.Ty.ClosedIn] at hca hcb
          have hep := ihp hwa.2.1 hwb.2.1 hp hca.2.1 hcb.2.1
          have hec := ihc hwa.2.2 hwb.2.2 hc hca.2.2 hcb.2.2
          obtain ⟨a, rfl⟩ := BC.LftVar.closed_iff_exists_ofOpt.mp hca.1
          rw [BC.LftCtx.killOptV_ofOpt]
          by_cases hd : BC.LftDead Ξ a
          · rw [BC.LftCtx.endLft, if_pos hd, BC.LftVar.ofOpt_none, ← BC.LftVar.monadLift_eq_ofOpt]
            exact BC.Ty.EndLifetimes.mutBorrowDead rfl rfl hd hep hec
          · rw [BC.LftCtx.endLft, if_neg hd, ← BC.LftVar.monadLift_eq_ofOpt]
            exact BC.Ty.EndLifetimes.mutBorrowLive rfl rfl (liveNonempty_of_not_dead hd) hep hec
  | shrBorrow α τ ih =>
      match b with
      | .shrBorrow β τ' =>
          obtain ⟨rfl, hτ⟩ := hr
          simp only [BC.Ty.WellFormedL] at hwa hwb
          simp only [BC.Ty.Closed, BC.Ty.ClosedIn] at hca hcb
          have he := ih hwa hwb hτ hca.2 hcb.2
          obtain ⟨a, rfl⟩ := BC.LftVar.closed_iff_exists_ofOpt.mp hca.1
          rw [BC.LftCtx.killOptV_ofOpt]
          by_cases hd : BC.LftDead Ξ a
          · rw [BC.LftCtx.endLft, if_pos hd, BC.LftVar.ofOpt_none, ← BC.LftVar.monadLift_eq_ofOpt]
            exact BC.Ty.EndLifetimes.shrBorrowDead rfl rfl hd he
          · rw [BC.LftCtx.endLft, if_neg hd, ← BC.LftVar.monadLift_eq_ofOpt]
            exact BC.Ty.EndLifetimes.shrBorrowLive rfl rfl (liveNonempty_of_not_dead hd) he
  | mutLoan α τ ih =>
      match b with
      | .mutLoan β τ' =>
          obtain ⟨rfl, hτ⟩ := hr
          simp only [BC.Ty.WellFormedL] at hwa hwb
          simp only [BC.Ty.Closed, BC.Ty.ClosedIn] at hca hcb
          have he := ih hwa hwb hτ hca.2 hcb.2
          obtain ⟨a, rfl⟩ := BC.LftVar.closed_iff_exists_ofOpt.mp hca.1
          rw [BC.LftCtx.killOptV_ofOpt]
          by_cases hd : BC.LftDead Ξ a
          · rw [BC.LftCtx.endLft, if_pos hd, BC.LftVar.ofOpt_none, ← BC.LftVar.monadLift_eq_ofOpt]
            exact BC.Ty.EndLifetimes.mutLoanDead rfl rfl hd he
          · rw [BC.LftCtx.endLft, if_neg hd, ← BC.LftVar.monadLift_eq_ofOpt]
            exact BC.Ty.EndLifetimes.mutLoanLive rfl rfl (liveNonempty_of_not_dead hd) he
  | shrLoan α τ ih =>
      match b with
      | .shrLoan β τ' =>
          obtain ⟨rfl, hτ⟩ := hr
          simp only [BC.Ty.WellFormedL] at hwa hwb
          simp only [BC.Ty.Closed, BC.Ty.ClosedIn] at hca hcb
          have he := ih hwa hwb hτ hca.2 hcb.2
          obtain ⟨a, rfl⟩ := BC.LftVar.closed_iff_exists_ofOpt.mp hca.1
          rw [BC.LftCtx.killOptV_ofOpt]
          by_cases hd : BC.LftDead Ξ a
          · rw [BC.LftCtx.endLft, if_pos hd, BC.LftVar.ofOpt_none, ← BC.LftVar.monadLift_eq_ofOpt]
            exact BC.Ty.EndLifetimes.shrLoanDead rfl rfl hd he
          · rw [BC.LftCtx.endLft, if_neg hd, ← BC.LftVar.monadLift_eq_ofOpt]
            exact BC.Ty.EndLifetimes.shrLoanLive rfl rfl (liveNonempty_of_not_dead hd) he
  | resLoan α p c β f ihp ihc ihf =>
      match b with
      | .resLoan α' p' c' β' f' =>
          obtain ⟨rfl, rfl, hp, hc, hf⟩ := hr
          simp only [BC.Ty.WellFormedL] at hwa hwb
          simp only [BC.Ty.Closed, BC.Ty.ClosedIn] at hca hcb
          obtain ⟨a, rfl⟩ := BC.LftVar.closed_iff_exists_ofOpt.mp hca.1
          obtain ⟨b, rfl⟩ := BC.LftVar.closed_iff_exists_ofOpt.mp hca.2.2.2.1
          simp only [BC.LftCtx.killOptV_ofOpt]
          simp only [← BC.LftVar.monadLift_eq_ofOpt]
          exact .resLoan rfl rfl rfl rfl
            (ihp hwa.2.2.1 hwb.2.2.1 hp hca.2.1 hcb.2.1)
            (ihc hwa.2.2.2.1 hwb.2.2.2.1 hc hca.2.2.1 hcb.2.2.1)
            (ihf hwa.2.2.2.2 hwb.2.2.2.2 hf hca.2.2.2.2 hcb.2.2.2.2)
  | resBorrow α p β f ihp ihf =>
      match b with
      | .resBorrow α' p' β' f' =>
          obtain ⟨rfl, rfl, hp, hf⟩ := hr
          simp only [BC.Ty.WellFormedL] at hwa hwb
          simp only [BC.Ty.Closed, BC.Ty.ClosedIn] at hca hcb
          obtain ⟨a, rfl⟩ := BC.LftVar.closed_iff_exists_ofOpt.mp hca.1
          obtain ⟨b, rfl⟩ := BC.LftVar.closed_iff_exists_ofOpt.mp hca.2.2.1
          simp only [BC.LftCtx.killOptV_ofOpt]
          simp only [← BC.LftVar.monadLift_eq_ofOpt]
          exact .resBorrow rfl rfl rfl rfl
            (ihp hwa.2.1 hwb.2.1 hp hca.2.1 hcb.2.1) (ihf hwa.2.2 hwb.2.2 hf hca.2.2.2 hcb.2.2.2)
  | box τ ih =>
      match b with
      | .box τ' =>
          simp only [BC.KillRel] at hr
          simp only [BC.Ty.WellFormedL] at hwa hwb
          simp only [BC.Ty.Closed, BC.Ty.ClosedIn] at hca hcb
          exact .box rfl rfl (ih hwa hwb hr hca hcb)
  | adt T αs ts ih =>
      match b with
      | .adt U βs ss =>
          obtain ⟨rfl, rfl, hrs⟩ := hr
          simp only [BC.Ty.WellFormedL] at hwa hwb
          simp only [BC.Ty.Closed, BC.Ty.ClosedIn, BC.Tys.LC_iff] at hca hcb
          obtain ⟨as₀, rfl⟩ : ∃ as₀ : List (Option Lifetime), αs = as₀.map BC.LftVar.ofOpt :=
            ⟨_, (BC.LftVar.map_ofOpt_toFree?_of_closed hca.1).symm⟩
          have has : (as₀.map BC.LftVar.ofOpt).map Ξ.killOptV = (as₀.map Ξ.endLft).map BC.LftVar.ofOpt := by
            simp only [List.map_map, Function.comp_def, BC.LftCtx.killOptV_ofOpt]
          rw [has]
          refine .adt rfl rfl (List.length_map ..).symm (fun i hi => List.getElem_map ..)
            hrs.length ?_
          intro i hi
          exact ih _ (List.getElem_mem hi) (hwa.2 _ (List.getElem_mem hi))
            (hwb.2 _ (List.getElem_mem (by simpa only [← hrs.length] using hi)))
            (hrs.get i hi (by simpa only [← hrs.length] using hi))
            (hca.2 _ (List.getElem_mem hi))
            (hcb.2 _ (List.getElem_mem (by simpa only [← hrs.length] using hi)))
  | cons T n ts vs iht ihv =>
      match b with
      | .cons U m ss ws =>
          obtain ⟨rfl, rfl, hshapes, hfields⟩ := hr
          simp only [BC.Ty.WellFormedL] at hwa hwb
          simp only [BC.Ty.Closed, BC.Ty.ClosedIn, BC.Tys.LC_iff] at hca hcb
          have hlen := BC.Tys.shape_map_length hshapes
          refine .cons rfl rfl hlen ?_ hfields.length ?_
          · intro i hi
            have hi' : i < ss.length := hlen ▸ hi
            exact BC.Compat.ofShapeRec (hwa.1 _ (List.getElem_mem hi))
              (hwb.1 _ (List.getElem_mem hi')) (hca.1 _ (List.getElem_mem hi))
              (hcb.1 _ (List.getElem_mem hi'))
              (BC.Tys.shape_map_getElem hshapes i hi hi')
          · intro i hi
            exact ihv _ (List.getElem_mem hi) (hwa.2.2 _ (List.getElem_mem hi))
              (hwb.2.2 _ (List.getElem_mem (by simpa only [← hfields.length] using hi)))
              (hfields.get i hi (by simpa only [← hfields.length] using hi))
              (hca.2 _ (List.getElem_mem hi))
              (hcb.2 _ (List.getElem_mem (by simpa only [← hfields.length] using hi)))
  | variants T ts V iht ihV =>
      match b with
      | .variants U ss W =>
          obtain ⟨rfl, hshapes, hV⟩ := hr
          obtain ⟨hlen, hlk⟩ := BC.KillRelVs.iff.mp hV
          obtain ⟨hargs, -, hVwf⟩ := BC.Ty.WellFormedL.variants_iff.mp hwa
          obtain ⟨hargs', -, hVwf'⟩ := BC.Ty.WellFormedL.variants_iff.mp hwb
          simp only [BC.Ty.Closed, BC.Ty.ClosedIn, BC.Tys.LC_iff, BC.Variants.LC_iff] at hca hcb
          have hlenτ := BC.Tys.shape_map_length hshapes
          have hrel : ∀ n υs υs', BC.Variants.lookup V n = some υs ∧
              BC.Variants.lookup W n = some υs' → BC.KillRels Ξ υs υs' := by
            intro n υs υs' h
            have hn := hlk n
            rw [h.1, h.2] at hn
            exact Option.rel_some_some.mp hn
          refine .variants rfl rfl hlenτ ?_ hlen ?_ (fun n υs υs' h => (hrel n υs υs' h).length) ?_
          · intro i hi
            have hi' : i < ss.length := hlenτ ▸ hi
            exact BC.Compat.ofShapeRec (hargs _ (List.getElem_mem hi))
              (hargs' _ (List.getElem_mem hi')) (hca.1 _ (List.getElem_mem hi))
              (hcb.1 _ (List.getElem_mem hi'))
              (BC.Tys.shape_map_getElem hshapes i hi hi')
          · intro n
            have hn := hlk n
            generalize BC.Variants.lookup V n = o at hn ⊢
            generalize BC.Variants.lookup W n = o' at hn ⊢
            cases hn with
            | none => exact Iff.rfl
            | some => simp only [reduceCtorEq]
          · intro n υs υs' h k hk hk'
            have hm := BC.Variants.lookup_mem h.1
            have hm' := BC.Variants.lookup_mem h.2
            exact ihV υs hm _ (List.getElem_mem hk) (hVwf υs hm _ (List.getElem_mem hk))
              (hVwf' υs' hm' _ (List.getElem_mem hk')) ((hrel n υs υs' h).get k hk hk')
              (hca.2 υs hm _ (List.getElem_mem hk)) (hcb.2 υs' hm' _ (List.getElem_mem hk'))
  | bot τ ih =>
      match b with
      | .bot τ' =>
          simp only [BC.KillRel] at hr
          simp only [BC.Ty.WellFormedL] at hwa hwb
          simp only [BC.Ty.Closed, BC.Ty.ClosedIn] at hca hcb
          exact .bot rfl rfl (BC.Compat.ofShapeRec hwa hwb hca hcb hr)
  | symbolic s τ =>
      match b with
      | .symbolic t τ' =>
          obtain ⟨rfl, rfl⟩ := hr
          exact .symbolic rfl rfl
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      match b with
      | .ifThenElse t σ₀ σ₁ =>
          obtain ⟨rfl, h₀, h₁⟩ := hr
          simp only [BC.Ty.WellFormedL] at hwa hwb
          simp only [BC.Ty.Closed, BC.Ty.ClosedIn] at hca hcb
          exact .ifThenElse rfl rfl
            (ih₀ hwa.2.1 hwb.2.1 h₀ hca.1 hcb.1) (ih₁ hwa.2.2 hwb.2.2 h₁ hca.2 hcb.2)

/-- `killRel_endLifetimesRec` for well-formed endpoints. -/
theorem killRel_endLifetimes {D : BC.DeclCtx} (hD : D.WellFormed) {Δ : BC.TyVarCtx}
    {Ξ : BC.LftCtx}
    {a b : BC.Ty} (hwa : a.WellFormed D Δ) (hwb : b.WellFormed D Δ)
    (hr : BC.KillRel Ξ a b) : BC.Ty.EndLifetimes D Ξ a b :=
  killRel_endLifetimesRec hD hwa.toL hwb.toL hr (BC.Ty.WellFormed.closed _ hwa)
    (BC.Ty.WellFormed.closed _ hwb)

end BorrowCheck.LLBCA.FrozenForget

end
