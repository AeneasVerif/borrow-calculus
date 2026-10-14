module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.FrozenForget
public import BorrowCheck.BC.Proofs.KillLifetimes
public import BorrowCheck.BC.Proofs.StrongEnd.Transport

@[expose] public section

namespace BorrowCheck.LLBCA.FrozenForget

theorem killOpt_eq_endLifetime (Ξ : BC.LftCtx) (α : Option BC.LftVar) :
    Ξ.killOpt α = BC.endLifetime Ξ α := rfl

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

/-- A well-formed relational lifetime normalization is an ordinary ending.
    Opaque bottom/constructor layout positions use actual endpoint WF to
    turn the relation's shape equality into compatibility. Only the recursive
    part of well-formedness is used, so that function-pointer bodies, which
    are not closed, are covered. -/
theorem killRel_endLifetimesRec {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Ξ : BC.LftCtx}
    {a b : BC.Value} (hwa : a.WellFormedRec D Δ) (hwb : b.WellFormedRec D Δ)
    (hr : BC.KillRel Ξ a b) : BC.Value.EndLifetimes D Ξ a b := by
  induction a using BC.Value.induct generalizing b with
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
          simp only [BC.Value.WellFormedRec] at hwa hwb
          refine .tuple rfl rfl hr.length ?_
          intro i hi
          exact ih _ (List.getElem_mem hi)
            (hwa _ (List.getElem_mem hi))
            (hwb _ (List.getElem_mem (by simpa only [← hr.length] using hi)))
            (hr.get i hi (by simpa only [← hr.length] using hi))
  | fnPtr n C ts t ihs ih =>
      match b with
      | .fnPtr m C' ss u =>
          obtain ⟨rfl, rfl, hrs, hr⟩ := hr
          simp only [BC.Value.WellFormedRec] at hwa hwb
          refine .fnPtr rfl rfl hrs.length ?_ (ih hwa.2 hwb.2 hr)
          intro i hi
          exact ihs _ (List.getElem_mem hi)
            (hwa.1 _ (List.getElem_mem hi))
            (hwb.1 _ (List.getElem_mem (by simpa only [← hrs.length] using hi)))
            (hrs.get i hi (by simpa only [← hrs.length] using hi))
  | mutBorrow α p c ihp ihc =>
      match b with
      | .mutBorrow β p' c' =>
          obtain ⟨rfl, hp, hc⟩ := hr
          simp only [BC.Value.WellFormedRec] at hwa hwb
          have hep := ihp hwa.2.1 hwb.2.1 hp
          have hec := ihc hwa.2.2 hwb.2.2 hc
          rw [killOpt_eq_endLifetime]
          by_cases hd : BC.LftDead Ξ α
          · simpa only [BC.endLifetime, if_pos hd] using
              BC.Value.EndLifetimes.mutBorrowDead rfl rfl hd hep hec
          · simpa only [BC.endLifetime, if_neg hd] using
              BC.Value.EndLifetimes.mutBorrowLive rfl rfl hd hep hec
  | shrBorrow α τ ih =>
      match b with
      | .shrBorrow β τ' =>
          obtain ⟨rfl, hτ⟩ := hr
          simp only [BC.Value.WellFormedRec] at hwa hwb
          have he := ih hwa hwb hτ
          rw [killOpt_eq_endLifetime]
          by_cases hd : BC.LftDead Ξ α
          · simpa only [BC.endLifetime, if_pos hd] using BC.Value.EndLifetimes.shrBorrowDead rfl rfl hd he
          · simpa only [BC.endLifetime, if_neg hd] using
              BC.Value.EndLifetimes.shrBorrowLive rfl rfl hd he
  | mutLoan α τ ih =>
      match b with
      | .mutLoan β τ' =>
          obtain ⟨rfl, hτ⟩ := hr
          simp only [BC.Value.WellFormedRec] at hwa hwb
          have he := ih hwa hwb hτ
          rw [killOpt_eq_endLifetime]
          by_cases hd : BC.LftDead Ξ α
          · simpa only [BC.endLifetime, if_pos hd] using BC.Value.EndLifetimes.mutLoanDead rfl rfl hd he
          · simpa only [BC.endLifetime, if_neg hd] using
              BC.Value.EndLifetimes.mutLoanLive rfl rfl hd he
  | shrLoan α τ ih =>
      match b with
      | .shrLoan β τ' =>
          obtain ⟨rfl, hτ⟩ := hr
          simp only [BC.Value.WellFormedRec] at hwa hwb
          have he := ih hwa hwb hτ
          rw [killOpt_eq_endLifetime]
          by_cases hd : BC.LftDead Ξ α
          · simpa only [BC.endLifetime, if_pos hd] using BC.Value.EndLifetimes.shrLoanDead rfl rfl hd he
          · simpa only [BC.endLifetime, if_neg hd] using
              BC.Value.EndLifetimes.shrLoanLive rfl rfl hd he
  | resLoan α p c β f ihp ihc ihf =>
      match b with
      | .resLoan α' p' c' β' f' =>
          obtain ⟨rfl, rfl, hp, hc, hf⟩ := hr
          simp only [BC.Value.WellFormedRec] at hwa hwb
          exact .resLoan rfl rfl (killOpt_eq_endLifetime Ξ α) (killOpt_eq_endLifetime Ξ β)
            (ihp hwa.2.2.1 hwb.2.2.1 hp)
            (ihc hwa.2.2.2.1 hwb.2.2.2.1 hc)
            (ihf hwa.2.2.2.2 hwb.2.2.2.2 hf)
  | resBorrow α p β f ihp ihf =>
      match b with
      | .resBorrow α' p' β' f' =>
          obtain ⟨rfl, rfl, hp, hf⟩ := hr
          simp only [BC.Value.WellFormedRec] at hwa hwb
          exact .resBorrow rfl rfl (killOpt_eq_endLifetime Ξ α) (killOpt_eq_endLifetime Ξ β)
            (ihp hwa.2.1 hwb.2.1 hp) (ihf hwa.2.2 hwb.2.2 hf)
  | box τ ih =>
      match b with
      | .box τ' =>
          simp only [BC.KillRel] at hr
          simp only [BC.Value.WellFormedRec] at hwa hwb
          exact .box rfl rfl (ih hwa hwb hr)
  | adt T αs ts ih =>
      match b with
      | .adt U βs ss =>
          obtain ⟨rfl, rfl, hrs⟩ := hr
          simp only [BC.Value.WellFormedRec] at hwa hwb
          have hargs : αs.map Ξ.killOpt = BC.endLftArgs Ξ αs := by
            apply List.map_congr_left
            intro α hα
            exact killOpt_eq_endLifetime Ξ α
          refine .adt rfl (by rw [hargs]) hrs.length ?_
          intro i hi
          exact ih _ (List.getElem_mem hi) (hwa.2 _ (List.getElem_mem hi))
            (hwb.2 _ (List.getElem_mem (by simpa only [← hrs.length] using hi)))
            (hrs.get i hi (by simpa only [← hrs.length] using hi))
  | cons T n ts vs iht ihv =>
      match b with
      | .cons U m ss ws =>
          obtain ⟨rfl, rfl, hshapes, hfields⟩ := hr
          simp only [BC.Value.WellFormedRec] at hwa hwb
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
  | bot τ ih =>
      match b with
      | .bot τ' =>
          simp only [BC.KillRel] at hr
          simp only [BC.Value.WellFormedRec] at hwa hwb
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
          simp only [BC.Value.WellFormedRec] at hwa hwb
          exact .ifThenElse rfl rfl
            (ih₀ hwa.2.1 hwb.2.1 h₀) (ih₁ hwa.2.2 hwb.2.2 h₁)

/-- `killRel_endLifetimesRec` for well-formed endpoints. -/
theorem killRel_endLifetimes {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Ξ : BC.LftCtx}
    {a b : BC.Value} (hwa : a.WellFormed D Δ) (hwb : b.WellFormed D Δ)
    (hr : BC.KillRel Ξ a b) : BC.Value.EndLifetimes D Ξ a b :=
  killRel_endLifetimesRec hwa.2 hwb.2 hr

end BorrowCheck.LLBCA.FrozenForget

end
