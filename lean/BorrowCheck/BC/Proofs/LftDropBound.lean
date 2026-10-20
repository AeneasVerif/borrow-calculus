module

public import BorrowCheck.BC.Proofs.LftDrop
public import BorrowCheck.BC.Proofs.HR.LCv
public import BorrowCheck.BC.Proofs.Equivariance

@[expose] public section

/-!
# Dropping lifetimes around binders

Variants of `LftVar.Drop.closeLft`, `Value.LftDrop.closeLft` and `FunDecl.sig_lftDrop` in which
the kept lifetimes that become bound (the closed `β⃗`) need not satisfy the predicate.
-/

namespace BorrowCheck.BC

theorem LftVar.Drop.closeLft_bound {P P' : Lifetime → Prop} {k : Nat} {βs : List Lifetime}
    (hP : ∀ a, P' a → a ∉ βs → P a) {x y : Option LftVar} (h : LftVar.Drop P' x y) :
    LftVar.Drop P (x.map (LftVar.closeLft k βs)) (y.map (LftVar.closeLft k βs)) := by
  rcases h with rfl | ⟨rfl, hP'⟩
  · exact Or.inl rfl
  · refine Or.inr ⟨rfl, fun a ha => ?_⟩
    rcases y with _ | (b | ⟨d, i⟩)
    · cases ha
    · simp only [Option.map_some, LftVar.closeLft] at ha
      cases hi : βs.idxOf? b with
      | none =>
          rw [hi] at ha
          simp only [Option.some.injEq, LftVar.free.injEq] at ha
          subst ha
          exact hP _ (hP' _ rfl) (by simpa using hi)
      | some i => rw [hi] at ha; cases ha
    · cases ha

theorem Value.LftDrop.closeLft_bound {P P' : Lifetime → Prop} {βs : List Lifetime}
    (hP : ∀ a, P' a → a ∉ βs → P a) {τ τ' : Value}
    (h : Value.LftDrop P' τ τ') : ∀ k, Value.LftDrop P (τ.closeLft k βs) (τ'.closeLft k βs) := by
  induction h with
  | lit => intro k; simp only [Value.closeLft]; exact .lit
  | var => intro k; simp only [Value.closeLft]; exact .var
  | tuple hlen _ ih =>
      intro k
      simp only [Value.closeLft]
      exact .tuple (by simpa using hlen) (fun i hi hi' => by
        simp only [List.getElem_map]
        exact ih i (by simpa using hi) (by simpa using hi') k)
  | mutBorrow hα _ _ ihp ihc => intro k; simp only [Value.closeLft]; exact .mutBorrow (hα.closeLft_bound hP) (ihp k) (ihc k)
  | shrBorrow hα _ ih => intro k; simp only [Value.closeLft]; exact .shrBorrow (hα.closeLft_bound hP) (ih k)
  | mutLoan hα _ ih => intro k; simp only [Value.closeLft]; exact .mutLoan (hα.closeLft_bound hP) (ih k)
  | shrLoan hα _ ih => intro k; simp only [Value.closeLft]; exact .shrLoan (hα.closeLft_bound hP) (ih k)
  | resBorrow hα hβ _ _ ihp ihf =>
      intro k; simp only [Value.closeLft]; exact .resBorrow (hα.closeLft_bound hP) (hβ.closeLft_bound hP) (ihp k) (ihf k)
  | resLoan hα hβ _ _ _ ihp ihc ihf =>
      intro k; simp only [Value.closeLft]; exact .resLoan (hα.closeLft_bound hP) (hβ.closeLft_bound hP) (ihp k) (ihc k) (ihf k)
  | box _ ih => intro k; simp only [Value.closeLft]; exact .box (ih k)
  | adt hlenα hα hlen _ ih =>
      intro k
      simp only [Value.closeLft]
      exact .adt (by simpa using hlenα) (fun i hi hi' => by
          simp only [List.getElem_map]
          exact (hα i (by simpa using hi) (by simpa using hi')).closeLft_bound hP)
        (by simpa using hlen) (fun i hi hi' => by
          simp only [List.getElem_map]
          exact ih i (by simpa using hi) (by simpa using hi') k)
  | cons hlen _ ih =>
      intro k
      simp only [Value.closeLft]
      exact .cons (by simpa using hlen) (fun i hi hi' => by
        simp only [List.getElem_map]
        exact ih i (by simpa using hi) (by simpa using hi') k)
  | bot => intro k; simp only [Value.closeLft]; exact .bot
  | fnPtr hlen _ _ ih ihτ =>
      intro k
      simp only [Value.closeLft]
      exact .fnPtr (by simpa using hlen) (fun i hi hi' => by
        simp only [List.getElem_map]
        exact ih i (by simpa using hi) (by simpa using hi') (k + 1)) (ihτ (k + 1))
  | symbolic => intro k; simp only [Value.closeLft]; exact .symbolic
  | ifThenElse _ _ ih₀ ih₁ => intro k; simp only [Value.closeLft]; exact .ifThenElse (ih₀ k) (ih₁ k)

theorem FunDecl.sig_lftDrop_bound {P P' : Lifetime → Prop} (f_d : FunDecl) (βs : List Lifetime)
    (hP : ∀ a, P' a → a ∉ βs → P a)
    {κs κs' : List (Option Lifetime)} {τs τs' : List Value}
    (hlenκ : κs.length = κs'.length)
    (hκ : ∀ i (hi : i < κs.length) (hi' : i < κs'.length), LftOptDrop P' κs[i] κs'[i])
    (hlen : τs.length = τs'.length)
    (hτ : ∀ i (hi : i < τs.length) (hi' : i < τs'.length), Value.LftDrop P' τs[i] τs'[i]) :
    Value.LftDrop P (f_d.sig βs κs τs) (f_d.sig βs κs' τs') := by
  have hα : ∀ i (hi : i < (κs.map LftVar.ofOpt).length)
      (hi' : i < (κs'.map LftVar.ofOpt).length),
      LftVar.Drop P' (κs.map LftVar.ofOpt)[i] (κs'.map LftVar.ofOpt)[i] := by
    intro i hi hi'
    simp only [List.getElem_map]
    exact (hκ i (by simpa using hi) (by simpa using hi')).ofOpt
  have hlenα : (κs.map LftVar.ofOpt).length = (κs'.map LftVar.ofOpt).length := by
    simpa using hlenκ
  simp only [FunDecl.sig]
  exact .fnPtr (by simp) (fun i hi hi' => by
      simp only [List.getElem_map]
      exact (Value.lftDrop_substDecl _ hlenα hα hlen hτ).closeLft_bound hP 0)
    ((Value.lftDrop_substDecl _ hlenα hα hlen hτ).closeLft_bound hP 0)

/-- A self-drop at a free stored lifetime: the lifetime is optionally live. -/
private theorem LftVar.Drop.self_liveOpt {P : Lifetime → Prop} {Γ' : LftCtx}
    (hP : ∀ a, P a → LftLive Γ' a) {α : Option LftVar} (hc : LftVar.ClosedIn [] α)
    (h : LftVar.Drop P α α) :
    ∃ b : Option Lifetime, α = (do let a ← b; pure (LftVar.free a)) ∧ LftLiveOpt Γ' b := by
  obtain ⟨b, rfl⟩ := LftVar.LC_nil_exists hc
  rcases b with _ | b
  · exact ⟨none, rfl, trivial⟩
  · rcases h with h | ⟨-, hb⟩
    · cases h
    · exact ⟨some b, rfl, hP b (hb b rfl)⟩

/-- **Callability survives filling `∅` back** (the converse of `Value.CallableAt.ofLftDrop`):
    `τ` is `τ'` with some lifetimes dropped to `∅` (`hd`), and the lifetimes of `τ'` satisfy
    `P`, live in the target context (`hself`); `τ'` is locally closed, so the lifetimes it
    exposes outside a binder are free. -/
theorem Value.CallableAt.ofLftUndrop {D : DeclCtx} {Δ : TyVarCtx} :
    ∀ (τ : Value) {Γ Γ' : LftCtx} {P Q : Lifetime → Prop} {τ' : Value},
      (∀ a, P a → LftLive Γ' a) → τ.CallableAt D Δ (live := LftLiveOpt) Γ →
      Value.LftDrop Q τ' τ → Value.LftDrop P τ' τ' → τ'.LCv [] →
      τ'.CallableAt D Δ (live := LftLiveOpt) Γ' := by
  have hl : ∀ (ρ : Equiv.Perm Lifetime) Γ α, LftLiveOpt Γ α →
      LftLiveOpt (Γ.substLifetimes ρ) (α.map ρ) :=
    fun ρ _ _ h => (LftLiveOpt.substLifetimes_iff ρ).mpr h
  refine Value.induct_open ?lit ?var ?tuple ?mutBorrow ?shrBorrow ?mutLoan ?shrLoan ?resLoan
    ?resBorrow ?box ?adt ?cons ?bot ?fnPtr ?symbolic ?ifThenElse
  case lit => intro l Γ Γ' P Q τ' _ _ hd _ _; cases hd; exact .lit rfl
  case var =>
    intro a Γ Γ' P Q τ' _ hc hd _ _
    cases hd
    cases hc with
    | var he hv => exact .var he hv
    | _ => cases ‹_ = _›
  case tuple =>
    intro τs ih Γ Γ' P Q τ' hP hc hd hs hlc
    cases hd with
    | tuple hlen h =>
        cases hs with
        | tuple _ hs' =>
            cases hc with
            | tuple he hcs =>
                cases he
                simp only [Value.LCv, Values.LCv_iff] at hlc
                exact .tuple rfl (fun i hi => ih _ (List.getElem_mem (by omega)) hP
                  (hcs i (by omega)) (h i hi (by omega)) (hs' i hi hi)
                  (hlc _ (List.getElem_mem hi)))
            | _ => cases ‹_ = _›
  case mutBorrow =>
    intro α τ_p τ_c ihp ihc Γ Γ' P Q τ' hP hc hd hs hlc
    cases hc with
    | mutBorrow he hα hp hcc =>
        cases he
        cases hd with
        | mutBorrow _ hdp hdc =>
            cases hs with
            | mutBorrow hα' hsp hsc =>
                simp only [Value.LCv] at hlc
                obtain ⟨b, rfl, hbl⟩ := LftVar.Drop.self_liveOpt hP hlc.1 hα'
                exact .mutBorrow rfl hbl (ihp hP hp hdp hsp hlc.2.1) (ihc hP hcc hdc hsc hlc.2.2)
    | _ => cases ‹_ = _›
  case shrBorrow =>
    intro α τ ih Γ Γ' P Q τ' hP hc hd hs hlc
    cases hc with
    | shrBorrow he hα hcc =>
        cases he
        cases hd with
        | shrBorrow _ hd' =>
            cases hs with
            | shrBorrow hα' hs' =>
                simp only [Value.LCv] at hlc
                obtain ⟨b, rfl, hbl⟩ := LftVar.Drop.self_liveOpt hP hlc.1 hα'
                exact .shrBorrow rfl hbl (ih hP hcc hd' hs' hlc.2)
    | _ => cases ‹_ = _›
  case mutLoan => intro α τ _ Γ Γ' P Q τ' _ hc _ _ _; cases hc <;> cases ‹_ = _›
  case shrLoan => intro α τ _ Γ Γ' P Q τ' _ hc _ _ _; cases hc <;> cases ‹_ = _›
  case resLoan => intro α τ_p τ_c β τ_f _ _ _ Γ Γ' P Q τ' _ hc _ _ _; cases hc <;> cases ‹_ = _›
  case resBorrow => intro α τ_p β τ_f _ _ Γ Γ' P Q τ' _ hc _ _ _; cases hc <;> cases ‹_ = _›
  case bot => intro τ _ Γ Γ' P Q τ' _ hc _ _ _; cases hc <;> cases ‹_ = _›
  case symbolic => intro s l Γ Γ' P Q τ' _ hc _ _ _; cases hc <;> cases ‹_ = _›
  case ifThenElse => intro s τ₀ τ₁ _ _ Γ Γ' P Q τ' _ hc _ _ _; cases hc <;> cases ‹_ = _›
  case box =>
    intro τ ih Γ Γ' P Q τ' hP hc hd hs hlc
    cases hc with
    | box he hcc =>
        cases he
        cases hd with
        | box hd' =>
            cases hs with
            | box hs' => exact .box rfl (ih hP hcc hd' hs' (by simpa [Value.LCv] using hlc))
    | _ => cases ‹_ = _›
  case adt =>
    intro T αs τs ih Γ Γ' P Q τ' hP hc hd hs hlc
    cases hc with
    | @adt _ _ _ T_d αs₀ _ he hdecl hcl hαs hτs =>
        cases he
        cases hd with
        | @adt _ αs' _ τs' _ hlenα _ hlen h =>
            cases hs with
            | adt _ hα _ hs' =>
                simp only [Value.LCv, Values.LCv_iff] at hlc
                have hαs' : ∀ i (hi : i < αs'.length), ∃ b, αs'[i] = LftVar.ofOpt b ∧
                    LftLiveOpt Γ' b := by
                  intro i hi
                  obtain ⟨b, hb, hbl⟩ := LftVar.Drop.self_liveOpt hP
                    (hlc.1 _ (List.getElem_mem hi)) (hα i hi hi)
                  refine ⟨b, ?_, hbl⟩
                  rw [hb]
                  rcases b with _ | b
                  · rfl
                  · rfl
                choose g hg hgl using hαs'
                have heq : αs' = (List.ofFn (fun i : Fin αs'.length => g i i.2)).map
                    LftVar.ofOpt := by
                  apply List.ext_getElem (by simp)
                  intro i h₁ h₂
                  simp only [List.getElem_map, List.getElem_ofFn]
                  exact hg i h₁
                rw [heq]
                exact .adt rfl hdecl hcl (fun i hi => by
                    simp only [List.getElem_ofFn]
                    exact hgl i (by simpa using hi))
                  (fun j hj => ih _ (List.getElem_mem (by omega)) hP (hτs j (by omega))
                    (h j hj (by omega)) (hs' j hj hj) (hlc.2 _ (List.getElem_mem hj)))
    | _ => cases ‹_ = _›
  case cons =>
    intro T n τs υs _ ihυ Γ Γ' P Q τ' hP hc hd hs hlc
    cases hc with
    | cons he hυs =>
        cases he
        cases hd with
        | cons hlen h =>
            cases hs with
            | cons _ hs' =>
                simp only [Value.LCv, Values.LCv_iff] at hlc
                exact .cons rfl (fun k hk => ihυ _ (List.getElem_mem (by omega)) hP
                  (hυs k (by omega)) (h k hk (by omega)) (hs' k hk hk)
                  (hlc _ (List.getElem_mem hk)))
    | _ => cases ‹_ = _›
  case fnPtr =>
    intro n C τs τ _ _ ihop Γ Γ' P Q τ' hP hc hd hs hlc
    cases hd with
    | @fnPtr _ C' _ τs' _ τ'' _ hlen h hτ =>
        cases hs with
        | fnPtr _ hs' hsτ =>
            simp only [Value.LCv, Values.LCv_iff] at hlc
            obtain ⟨βs, hfr⟩ := Fresh.exists (Γ.lifetimes ∪ (Value.fnPtr n C τs τ).allLifetimes ∪
              (Γ'.lifetimes ∪ (Value.fnPtr n C' τs' τ'').allLifetimes)) n
            have hβl : (βs.map some).length = n := by simpa using hfr.1
            obtain ⟨hτs, hτb⟩ := hc.fnPtr_forall hl (hfr.mono Finset.subset_union_left)
            have hP' : ∀ a, (P a ∨ a ∈ βs) → LftLive (Γ'.addLives βs) a := by
              rintro a (ha | ha)
              · exact LftLive.addLives_iff.mpr (Or.inl (hP a ha))
              · exact LftLive.addLives_iff.mpr (Or.inr ha)
            exact .fnPtr rfl (hfr.mono Finset.subset_union_right)
              (fun k hk => (ihop 0 (βs.map some)).1 _ (List.getElem_mem (by omega)) hP'
                (hτs _ (List.getElem_mem (by omega))) ((h k hk (by omega)).openLft 0)
                ((hs' k hk hk).openLft 0)
                (Value.LCv_openLft hβl _ [] (hlc.2.1 _ (List.getElem_mem hk))))
              ((ihop 0 (βs.map some)).2 hP' hτb (hτ.openLft 0) (hsτ.openLft 0)
                (Value.LCv_openLft hβl _ [] hlc.2.2))

end BorrowCheck.BC

end
