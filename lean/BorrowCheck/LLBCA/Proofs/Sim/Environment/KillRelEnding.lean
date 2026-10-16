module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.FrozenForget
public import BorrowCheck.BC.Proofs.KillLifetimes
public import BorrowCheck.BC.Proofs.StrongEnd.Transport

@[expose] public section

namespace BorrowCheck.LLBCA.FrozenForget

theorem killOpt_eq_endLifetime (Ξ : BC.LftCtx) (α : Option BC.LftVar) :
    Ξ.killOpt α = BC.LftCtx.endLft Ξ α := rfl

/-- `Ξ.killOpt` on lifetimes without bound part: the lifetime morphism whose
    action on lifetimes of types (`LftVar.mapFree`) is `Ξ.killOpt`. -/
noncomputable def killOptFree (Ξ : BC.LftCtx) (a : Option Lifetime) : Option Lifetime :=
  if BC.LftDead Ξ (BC.LftVar.ofOpt a) then none else a

theorem mapFree_killOptFree (Ξ : BC.LftCtx) (α : Option BC.LftVar) :
    BC.LftVar.mapFree (killOptFree Ξ) α = Ξ.killOpt α := by
  rcases α with _ | (a | b)
  · show BC.LftVar.ofOpt (if BC.LftDead Ξ none then none else none) = Ξ.killOpt none
    rw [ite_self, BC.LftCtx.killOpt_none]
    rfl
  · show BC.LftVar.ofOpt (if BC.LftDead Ξ (some (.free a)) then none else some a) =
      (if BC.LftDead Ξ (some (.free a)) then none else some (.free a))
    by_cases hd : BC.LftDead Ξ (some (.free a))
    · rw [if_pos hd, if_pos hd]
      rfl
    · rw [if_neg hd, if_neg hd]
      rfl
  · exact (BC.LftCtx.killOpt_bound Ξ b).symm

theorem LftMorphism.endCtx {Ξ Γ Γ' : BC.LftCtx}
    (hm : LftMorphism (killOptFree Ξ) Γ Γ') : BC.EndCtx Γ Γ' Ξ where
  lftLe := fun h => by
    have hle := hm.le h
    rw [mapFree_killOptFree, mapFree_killOptFree] at hle
    exact hle
  lftDead := fun h => by
    have hd := hm.dead h
    rw [mapFree_killOptFree] at hd
    exact hd

/-! ### `KillRel` commutes with opening a binder at fresh lifetimes -/

private theorem addLives_live_iff {Ξ : BC.LftCtx} {βs : List Lifetime} {α : Lifetime} :
    BC.LftLive (Ξ.addLives βs) α ↔ BC.LftLive Ξ α ∨ α ∈ βs :=
  BC.LftCtx.extend_nil_live Ξ βs α

/-- Ending a lifetime commutes with opening a binder at lifetimes that do not occur
    in it, made live. -/
private theorem killOpt_openLft {Ξ : BC.LftCtx} {βs : List Lifetime} (k : Nat)
    (x : Option BC.LftVar) (hx : ∀ β ∈ βs, β ∉ BC.LftVar.freeLifetimes x) :
    (Ξ.killOpt x).bind (BC.LftVar.openLft k (βs.map some)) =
      (Ξ.addLives βs).killOpt (x.bind (BC.LftVar.openLft k (βs.map some))) := by
  rcases x with _ | ⟨γ⟩ | ⟨d, i⟩
  · simp
  · have hγ : γ ∉ βs := fun h => hx γ h (by simp [BC.LftVar.freeLifetimes, BC.LftVar.toFree?])
    have hdead : BC.LftDead (Ξ.addLives βs) (some (.free γ)) ↔ BC.LftDead Ξ (some (.free γ)) := by
      rw [BC.LftDead.some_iff, BC.LftDead.some_iff, addLives_live_iff]
      simp [hγ]
    simp only [BC.LftCtx.killOpt, BC.LftCtx.endLft, hdead, Option.bind_some, BC.LftVar.openLft]
    split <;> rfl
  · simp only [BC.LftCtx.killOpt_bound, Option.bind_some, BC.LftVar.openLft]
    by_cases hd : d = k
    · subst hd
      simp only [if_true, List.getElem?_map]
      cases hi : βs[i]? with
      | none => simp
      | some β =>
          have hβ : β ∈ βs := List.mem_of_getElem? hi
          have hlive : BC.LftLiveOpt (Ξ.addLives βs) (some (.free β)) :=
            addLives_live_iff.mpr (Or.inr hβ)
          simp only [Option.map_some, BC.LftVar.ofOpt]
          exact (BC.LftCtx.endLft_eq_self hlive).symm
    · simp [hd]

private theorem killRels_map {Ξ Ξ' : BC.LftCtx} {f g : BC.Value → BC.Value} :
    ∀ {as bs : List BC.Value}, (∀ a ∈ as, ∀ b, BC.KillRel Ξ a b → BC.KillRel Ξ' (f a) (g b)) →
      BC.KillRels Ξ as bs → BC.KillRels Ξ' (as.map f) (bs.map g)
  | [], [], _, _ => trivial
  | a :: as, b :: bs, h, hr =>
      ⟨h a (by simp) b hr.1, killRels_map (fun a' ha' => h a' (by simp [ha'])) hr.2⟩
  | [], _ :: _, _, hr => hr.elim
  | _ :: _, [], _, hr => hr.elim

private theorem endConstraints_openLft {Ξ : BC.LftCtx} {βs : List Lifetime} (k : Nat)
    (C : List BC.LftVarConstraint) (hC : ∀ β ∈ βs, β ∉ BC.LftVarConstraint.lifetimes C) :
    BC.LftVarConstraint.openLft k (βs.map some) (BC.endConstraints Ξ C) =
      BC.endConstraints (Ξ.addLives βs) (BC.LftVarConstraint.openLft k (βs.map some) C) := by
  simp only [BC.LftVarConstraint.openLft, BC.endConstraints, List.map_map, Function.comp_def]
  refine List.map_congr_left fun c hc => ?_
  have h₁ := killOpt_openLft (Ξ := Ξ) k c.shorter (fun β hβ h => hC β hβ
    (BC.LftVarConstraint.mem_lifetimes_iff.mpr ⟨c, hc, Or.inl h⟩))
  have h₂ := killOpt_openLft (Ξ := Ξ) k c.longer (fun β hβ h => hC β hβ
    (BC.LftVarConstraint.mem_lifetimes_iff.mpr ⟨c, hc, Or.inr h⟩))
  simp only [BC.LftCtx.killOpt] at h₁ h₂
  rw [h₁, h₂]

/-- `KillRel` is preserved by opening a binder at lifetimes not occurring in the
    source, made live. -/
private theorem killRel_openLft {Ξ : BC.LftCtx} {βs : List Lifetime} :
    ∀ (a b : BC.Value) (k : Nat), (∀ β ∈ βs, β ∉ a.allLifetimes) → BC.KillRel Ξ a b →
      BC.KillRel (Ξ.addLives βs) (a.openLft k (βs.map some)) (b.openLft k (βs.map some)) := by
  intro a
  induction a using BC.Value.induct with
  | lit l =>
      intro b k _ hr
      match b with
      | .lit l' =>
          simp only [BC.Value.openLft, BC.KillRel] at hr ⊢
          exact hr
  | var name =>
      intro b k _ hr
      match b with
      | .var name' =>
          simp only [BC.Value.openLft, BC.KillRel] at hr ⊢
          exact hr
  | tuple ts ih =>
      intro b k hf hr
      match b with
      | .tuple ss =>
          simp only [BC.Value.allLifetimes] at hf
          simp only [BC.KillRel, BC.Value.openLft] at hr ⊢
          exact killRels_map (fun a ha b hab => ih a ha b k (fun β hβ h => hf β hβ
            (BC.Values.mem_foldl_allLifetimes ha h)) hab) hr
  | fnPtr n C ts t ihs ih =>
      intro b k hf hr
      match b with
      | .fnPtr m C' ss u =>
          obtain ⟨rfl, rfl, hrs, hr⟩ := hr
          simp only [BC.Value.allLifetimes, Finset.mem_union, not_or] at hf
          simp only [BC.KillRel, BC.Value.openLft]
          refine ⟨trivial, endConstraints_openLft (k + 1) C (fun β hβ => (hf β hβ).1.1), ?_,
            ih u (k + 1) (fun β hβ => (hf β hβ).2) hr⟩
          exact killRels_map (fun a ha b hab => ihs a ha b (k + 1) (fun β hβ h => (hf β hβ).1.2
            (BC.Values.mem_foldl_allLifetimes ha h)) hab) hrs
  | mutBorrow α p c ihp ihc =>
      intro b k hf hr
      match b with
      | .mutBorrow β p' c' =>
          obtain ⟨rfl, hp, hc⟩ := hr
          simp only [BC.Value.allLifetimes, Finset.mem_union, not_or] at hf
          simp only [BC.Value.openLft, BC.KillRel]
          exact ⟨killOpt_openLft k α (fun β hβ => (hf β hβ).1.1),
            ihp p' k (fun β hβ => (hf β hβ).1.2) hp, ihc c' k (fun β hβ => (hf β hβ).2) hc⟩
  | shrBorrow α τ ih =>
      intro b k hf hr
      match b with
      | .shrBorrow β τ' =>
          obtain ⟨rfl, hτ⟩ := hr
          simp only [BC.Value.allLifetimes, Finset.mem_union, not_or] at hf
          simp only [BC.Value.openLft, BC.KillRel]
          exact ⟨killOpt_openLft k α (fun β hβ => (hf β hβ).1),
            ih τ' k (fun β hβ => (hf β hβ).2) hτ⟩
  | mutLoan α τ ih =>
      intro b k hf hr
      match b with
      | .mutLoan β τ' =>
          obtain ⟨rfl, hτ⟩ := hr
          simp only [BC.Value.allLifetimes, Finset.mem_union, not_or] at hf
          simp only [BC.Value.openLft, BC.KillRel]
          exact ⟨killOpt_openLft k α (fun β hβ => (hf β hβ).1),
            ih τ' k (fun β hβ => (hf β hβ).2) hτ⟩
  | shrLoan α τ ih =>
      intro b k hf hr
      match b with
      | .shrLoan β τ' =>
          obtain ⟨rfl, hτ⟩ := hr
          simp only [BC.Value.allLifetimes, Finset.mem_union, not_or] at hf
          simp only [BC.Value.openLft, BC.KillRel]
          exact ⟨killOpt_openLft k α (fun β hβ => (hf β hβ).1),
            ih τ' k (fun β hβ => (hf β hβ).2) hτ⟩
  | resLoan α p c β f ihp ihc ihf =>
      intro b k hf hr
      match b with
      | .resLoan α' p' c' β' f' =>
          obtain ⟨rfl, rfl, hp, hc, hfr⟩ := hr
          simp only [BC.Value.allLifetimes, Finset.mem_union, not_or] at hf
          simp only [BC.Value.openLft, BC.KillRel]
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
          simp only [BC.Value.allLifetimes, Finset.mem_union, not_or] at hf
          simp only [BC.Value.openLft, BC.KillRel]
          exact ⟨killOpt_openLft k α (fun γ hγ => (hf γ hγ).1.1.1),
            killOpt_openLft k β (fun γ hγ => (hf γ hγ).1.2),
            ihp p' k (fun γ hγ => (hf γ hγ).1.1.2) hp,
            ihf f' k (fun γ hγ => (hf γ hγ).2) hfr⟩
  | box τ ih =>
      intro b k hf hr
      match b with
      | .box τ' =>
          simp only [BC.Value.allLifetimes] at hf
          simp only [BC.Value.openLft, BC.KillRel]
          exact ih τ' k hf hr
  | adt T αs ts ih =>
      intro b k hf hr
      match b with
      | .adt U βs' ss =>
          obtain ⟨rfl, rfl, hrs⟩ := hr
          simp only [BC.Value.allLifetimes, Finset.mem_union, not_or] at hf
          simp only [BC.KillRel, BC.Value.openLft]
          refine ⟨trivial, ?_, killRels_map (fun a ha b hab => ih a ha b k (fun β hβ h => (hf β hβ).2
            (BC.Values.mem_foldl_allLifetimes ha h)) hab) hrs⟩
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
          simp only [BC.Value.allLifetimes, Finset.mem_union, not_or] at hf
          simp only [BC.KillRel, BC.Value.openLft]
          refine ⟨trivial, trivial, ?_, killRels_map (fun a ha b hab => ihv a ha b k
            (fun β hβ h => (hf β hβ).2 (BC.Values.mem_foldl_allLifetimes ha h)) hab) hfields⟩
          simp only [List.map_map, Function.comp_def, BC.Value.shape_openLft]
          exact hshapes
  | bot τ ih =>
      intro b k _ hr
      match b with
      | .bot τ' =>
          simp only [BC.KillRel, BC.Value.openLft, BC.Value.shape_openLft] at hr ⊢
          exact hr
  | symbolic s τ =>
      intro b k _ hr
      match b with
      | .symbolic t τ' =>
          simp only [BC.Value.openLft, BC.KillRel] at hr ⊢
          exact hr
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro b k hf hr
      match b with
      | .ifThenElse t σ₀ σ₁ =>
          obtain ⟨rfl, h₀, h₁⟩ := hr
          simp only [BC.Value.allLifetimes, Finset.mem_union, not_or] at hf
          simp only [BC.Value.openLft, BC.KillRel]
          exact ⟨trivial, ih₀ σ₀ k (fun β hβ => (hf β hβ).1) h₀, ih₁ σ₁ k (fun β hβ => (hf β hβ).2) h₁⟩

private theorem liveNonempty_of_closed_not_dead {Ξ : BC.LftCtx} {α : Option BC.LftVar}
    (hc : BC.LftVar.Closed α) (hd : ¬ BC.LftDead Ξ α) : BC.LftLiveNonempty Ξ α := by
  rcases α with _ | ⟨γ⟩ | ⟨d, i⟩
  · exact absurd .empty hd
  · show γ ∈ Ξ.live
    by_contra h
    exact hd (.mem h)
  · simp [BC.LftVar.Closed, BC.LftVar.ClosedIn] at hc

/-- A well-formed relational lifetime normalization is an ordinary ending.
    Opaque bottom/constructor layout positions use actual endpoint WF to
    turn the relation's shape equality into compatibility. Only the recursive
    part of well-formedness is used, together with the closedness of the
    source outside its layout annotations (a bound lifetime is neither dead nor
    live, so that no ending rule applies to it). Function-pointer binders are
    opened at fresh lifetimes (`End-FnPtr`). -/
theorem killRel_endLifetimesRec {D : BC.DeclCtx} (hD : D.WellFormed) {Δ : BC.TyVarCtx}
    {Ξ : BC.LftCtx} {a b : BC.Value} (hwa : a.WellFormedL D Δ) (hwb : b.WellFormedL D Δ)
    (hr : BC.KillRel Ξ a b) (hla : a.LCv []) : BC.Value.EndLifetimes D Ξ a b := by
  induction a using BC.Value.induct_open generalizing b Ξ with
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
          simp only [BC.Value.WellFormedL] at hwa hwb
          simp only [BC.Value.LCv, BC.Values.LCv_iff] at hla
          refine .tuple rfl rfl hr.length ?_
          intro i hi
          exact ih _ (List.getElem_mem hi)
            (hwa _ (List.getElem_mem hi))
            (hwb _ (List.getElem_mem (by simpa only [← hr.length] using hi)))
            (hr.get i hi (by simpa only [← hr.length] using hi))
            (hla _ (List.getElem_mem hi))
  | fnPtr n C ts t _ _ ihopen =>
      match b with
      | .fnPtr m C' ss u =>
          obtain ⟨rfl, rfl, hrs, hr⟩ := hr
          simp only [BC.Value.LCv, BC.Values.LCv_iff] at hla
          obtain ⟨βs, hlen, hnd, hfr⟩ := BC.Lifetime.exists_fresh_list
            (Ξ.lifetimes ∪ (BC.Value.fnPtr n C ts t).allLifetimes ∪
              (BC.Value.fnPtr n (BC.endConstraints Ξ C) ss u).allLifetimes) n
          have hfresh : BC.Fresh n βs (Ξ.lifetimes ∪ (BC.Value.fnPtr n C ts t).allLifetimes) := by
            refine ⟨hlen, hnd, ?_⟩
            ext x
            simp only [Finset.mem_inter, List.mem_toFinset, Finset.notMem_empty, iff_false,
              not_and]
            exact fun hx h => hfr x hx (Finset.mem_union_left _ h)
          have hfa : ∀ β ∈ βs, β ∉ (BC.Value.fnPtr n C ts t).allLifetimes :=
            fun β hβ h => hfr β hβ (Finset.mem_union_left _ (Finset.mem_union_right _ h))
          have hfb : ∀ β ∈ βs, β ∉ (BC.Value.fnPtr n (BC.endConstraints Ξ C) ss u).allLifetimes :=
            fun β hβ h => hfr β hβ (Finset.mem_union_right _ h)
          simp only [BC.Value.allLifetimes, Finset.mem_union, not_or] at hfa hfb
          have hl : (βs.map some).length = n := by simp [hlen]
          have hwa' := BC.Value.WellFormedL.fnPtr_open hD hwa (βs.map some) hl
          have hwb' := BC.Value.WellFormedL.fnPtr_open hD hwb (βs.map some) hl
          have hlen' : ts.length = ss.length := hrs.length
          refine BC.Value.EndLifetimes.fnPtr (βs := βs)
            (τs'' := ss.map (·.openBody (βs.map some))) (τ''₀ := u.openBody (βs.map some))
            rfl rfl hfresh rfl (by simp [hlen']) hlen' ?_ ?_ ?_ ?_ ?_
          · intro i hi
            have hi' : i < ss.length := by omega
            simp only [List.getElem_map]
            exact (ihopen 0 (βs.map some)).1 _ (List.getElem_mem hi)
              (hwa'.2.1 _ (List.getElem_mem hi)) (hwb'.2.1 _ (List.getElem_mem hi'))
              (killRel_openLft _ _ 0 (fun β hβ h => (hfa β hβ).1.2
                (BC.Values.mem_foldl_allLifetimes (List.getElem_mem hi) h))
                (hrs.get i hi hi'))
              (BC.Value.LCv_openBody hl (hla.2.1 _ (List.getElem_mem hi)))
          · intro i hi
            have hi' : i < ss.length := by omega
            simp only [List.getElem_map]
            exact (BC.Value.closeBody_openBody hnd (fun β hβ h => (hfb β hβ).1.2
              (BC.Values.mem_foldl_allLifetimes (List.getElem_mem hi') h))).symm
          · exact (ihopen 0 (βs.map some)).2 hwa'.2.2 hwb'.2.2
              (killRel_openLft _ _ 0 (fun β hβ => (hfa β hβ).2) hr)
              (BC.Value.LCv_openBody hl hla.2.2)
          · exact (BC.Value.closeBody_openBody hnd (fun β hβ => (hfb β hβ).2)).symm
          · have h := endConstraints_openLft (Ξ := Ξ) 0 C (fun β hβ => (hfa β hβ).1.1)
            simp only [BC.LftVarConstraint.openBody]
            rw [← h]
            exact (BC.LftVarConstraint.closeBody_openBody hnd (fun β hβ => (hfb β hβ).1.1)).symm
  | mutBorrow α p c ihp ihc =>
      match b with
      | .mutBorrow β p' c' =>
          obtain ⟨rfl, hp, hc⟩ := hr
          simp only [BC.Value.WellFormedL] at hwa hwb
          simp only [BC.Value.LCv] at hla
          have hep := ihp hwa.2.1 hwb.2.1 hp hla.2.1
          have hec := ihc hwa.2.2 hwb.2.2 hc hla.2.2
          rw [killOpt_eq_endLifetime]
          by_cases hd : BC.LftDead Ξ α
          · simpa only [BC.LftCtx.endLft, if_pos hd] using
              BC.Value.EndLifetimes.mutBorrowDead rfl rfl hd hep hec
          · simpa only [BC.LftCtx.endLft, if_neg hd] using
              BC.Value.EndLifetimes.mutBorrowLive rfl rfl (liveNonempty_of_closed_not_dead hla.1 hd) hep hec
  | shrBorrow α τ ih =>
      match b with
      | .shrBorrow β τ' =>
          obtain ⟨rfl, hτ⟩ := hr
          simp only [BC.Value.WellFormedL] at hwa hwb
          simp only [BC.Value.LCv] at hla
          have he := ih hwa hwb hτ hla.2
          rw [killOpt_eq_endLifetime]
          by_cases hd : BC.LftDead Ξ α
          · simpa only [BC.LftCtx.endLft, if_pos hd] using BC.Value.EndLifetimes.shrBorrowDead rfl rfl hd he
          · simpa only [BC.LftCtx.endLft, if_neg hd] using
              BC.Value.EndLifetimes.shrBorrowLive rfl rfl (liveNonempty_of_closed_not_dead hla.1 hd) he
  | mutLoan α τ ih =>
      match b with
      | .mutLoan β τ' =>
          obtain ⟨rfl, hτ⟩ := hr
          simp only [BC.Value.WellFormedL] at hwa hwb
          simp only [BC.Value.LCv] at hla
          have he := ih hwa hwb hτ hla.2
          rw [killOpt_eq_endLifetime]
          by_cases hd : BC.LftDead Ξ α
          · simpa only [BC.LftCtx.endLft, if_pos hd] using BC.Value.EndLifetimes.mutLoanDead rfl rfl hd he
          · simpa only [BC.LftCtx.endLft, if_neg hd] using
              BC.Value.EndLifetimes.mutLoanLive rfl rfl (liveNonempty_of_closed_not_dead hla.1 hd) he
  | shrLoan α τ ih =>
      match b with
      | .shrLoan β τ' =>
          obtain ⟨rfl, hτ⟩ := hr
          simp only [BC.Value.WellFormedL] at hwa hwb
          simp only [BC.Value.LCv] at hla
          have he := ih hwa hwb hτ hla.2
          rw [killOpt_eq_endLifetime]
          by_cases hd : BC.LftDead Ξ α
          · simpa only [BC.LftCtx.endLft, if_pos hd] using BC.Value.EndLifetimes.shrLoanDead rfl rfl hd he
          · simpa only [BC.LftCtx.endLft, if_neg hd] using
              BC.Value.EndLifetimes.shrLoanLive rfl rfl (liveNonempty_of_closed_not_dead hla.1 hd) he
  | resLoan α p c β f ihp ihc ihf =>
      match b with
      | .resLoan α' p' c' β' f' =>
          obtain ⟨rfl, rfl, hp, hc, hf⟩ := hr
          simp only [BC.Value.WellFormedL] at hwa hwb
          simp only [BC.Value.LCv] at hla
          exact .resLoan rfl rfl (killOpt_eq_endLifetime Ξ α) (killOpt_eq_endLifetime Ξ β)
            (ihp hwa.2.2.1 hwb.2.2.1 hp hla.2.1)
            (ihc hwa.2.2.2.1 hwb.2.2.2.1 hc hla.2.2.1)
            (ihf hwa.2.2.2.2 hwb.2.2.2.2 hf hla.2.2.2.2)
  | resBorrow α p β f ihp ihf =>
      match b with
      | .resBorrow α' p' β' f' =>
          obtain ⟨rfl, rfl, hp, hf⟩ := hr
          simp only [BC.Value.WellFormedL] at hwa hwb
          simp only [BC.Value.LCv] at hla
          exact .resBorrow rfl rfl (killOpt_eq_endLifetime Ξ α) (killOpt_eq_endLifetime Ξ β)
            (ihp hwa.2.1 hwb.2.1 hp hla.2.1) (ihf hwa.2.2 hwb.2.2 hf hla.2.2.2)
  | box τ ih =>
      match b with
      | .box τ' =>
          simp only [BC.KillRel] at hr
          simp only [BC.Value.WellFormedL] at hwa hwb
          simp only [BC.Value.LCv] at hla
          exact .box rfl rfl (ih hwa hwb hr hla)
  | adt T αs ts ih =>
      match b with
      | .adt U βs ss =>
          obtain ⟨rfl, rfl, hrs⟩ := hr
          simp only [BC.Value.WellFormedL] at hwa hwb
          simp only [BC.Value.LCv, BC.Values.LCv_iff] at hla
          refine .adt rfl rfl (by simp) (fun i hi => by simp [killOpt_eq_endLifetime])
            hrs.length ?_
          intro i hi
          exact ih _ (List.getElem_mem hi) (hwa.2 _ (List.getElem_mem hi))
            (hwb.2 _ (List.getElem_mem (by simpa only [← hrs.length] using hi)))
            (hrs.get i hi (by simpa only [← hrs.length] using hi))
            (hla.2 _ (List.getElem_mem hi))
  | cons T n ts vs iht ihv =>
      match b with
      | .cons U m ss ws =>
          obtain ⟨rfl, rfl, hshapes, hfields⟩ := hr
          simp only [BC.Value.WellFormedL] at hwa hwb
          simp only [BC.Value.LCv, BC.Values.LCv_iff] at hla
          have hlen := BC.Values.shape_map_length hshapes
          refine .cons rfl rfl hlen ?_ hfields.length ?_
          · intro i hi
            exact BC.Compat.ofShapeRec (hwa.1 _ (List.getElem_mem hi))
              (hwb.1 _ (List.getElem_mem (by omega)))
              (BC.Values.shape_map_getElem hshapes i hi (by omega))
          · intro i hi
            exact ihv _ (List.getElem_mem hi) (hwa.2.2 _ (List.getElem_mem hi))
              (hwb.2.2 _ (List.getElem_mem (by simpa only [← hfields.length] using hi)))
              (hfields.get i hi (by simpa only [← hfields.length] using hi))
              (hla _ (List.getElem_mem hi))
  | bot τ ih =>
      match b with
      | .bot τ' =>
          simp only [BC.KillRel] at hr
          simp only [BC.Value.WellFormedL] at hwa hwb
          exact .bot rfl rfl (BC.Compat.ofShapeRec hwa hwb hr)
  | symbolic s τ =>
      match b with
      | .symbolic t τ' =>
          obtain ⟨rfl, rfl⟩ := hr
          exact .symbolic rfl rfl
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      match b with
      | .ifThenElse t σ₀ σ₁ =>
          obtain ⟨rfl, h₀, h₁⟩ := hr
          simp only [BC.Value.WellFormedL] at hwa hwb
          simp only [BC.Value.LCv] at hla
          exact .ifThenElse rfl rfl
            (ih₀ hwa.2.1 hwb.2.1 h₀ hla.1) (ih₁ hwa.2.2 hwb.2.2 h₁ hla.2)

/-- `killRel_endLifetimesRec` for well-formed endpoints. -/
theorem killRel_endLifetimes {D : BC.DeclCtx} (hD : D.WellFormed) {Δ : BC.TyVarCtx}
    {Ξ : BC.LftCtx}
    {a b : BC.Value} (hwa : a.WellFormed D Δ) (hwb : b.WellFormed D Δ)
    (hr : BC.KillRel Ξ a b) : BC.Value.EndLifetimes D Ξ a b :=
  killRel_endLifetimesRec hD hwa.toL hwb.toL hr (BC.Value.ClosedIn.toLCv (BC.Value.WellFormed.closed _ hwa))

end BorrowCheck.LLBCA.FrozenForget

end
