/-
  BorrowCheck.BC.Proofs.LftDrop — dropping lifetimes to `∅`.

  `Ty.LftDrop P τ τ'` holds when `τ'` is `τ` with some of its lifetimes
  replaced by `∅`, the kept free lifetimes satisfying `P`; layout annotations
  and function-pointer constraints are unconstrained. Instantiated signatures drop
  their lifetimes with their arguments (`FunDecl.sig_lftDrop`), and so does any
  lifetime map that sends lifetimes to themselves or to `∅`
  (`Ty.lftDrop_mapOptNoLayout`).
-/
module

public import BorrowCheck.BC.Proofs.SigRename

@[expose] public section

namespace BorrowCheck.BC

/-- A position of the target keeps the lifetime of the source, or is `∅`; a kept
    free lifetime satisfies `P`. Proof-only. -/
def LftVar.Drop (P : Lifetime → Prop) (x y : Option LftVar) : Prop :=
  y = none ∨ (y = x ∧ ∀ a, y = some (.free a) → P a)

/-- The target is the source with some lifetimes replaced by `∅`, the kept free
    lifetimes satisfying `P`. Proof-only. -/
inductive Ty.LftDrop (P : Lifetime → Prop) : Ty → Ty → Prop where
  | lit {l : Literal.Ty} : LftDrop P (.lit l) (.lit l)
  | var {a : String} : LftDrop P (.var a) (.var a)
  | tuple {τs τs' : List Ty} (hlen : τs.length = τs'.length)
      (h : ∀ i (hi : i < τs.length) (hi' : i < τs'.length), LftDrop P τs[i] τs'[i]) :
      LftDrop P (.tuple τs) (.tuple τs')
  | mutBorrow {α α' : Option LftVar} {τ_p τ_p' τ_c τ_c' : Ty} (hα : LftVar.Drop P α α')
      (hp : LftDrop P τ_p τ_p') (hc : LftDrop P τ_c τ_c') :
      LftDrop P (.mutBorrow α τ_p τ_c) (.mutBorrow α' τ_p' τ_c')
  | shrBorrow {α α' : Option LftVar} {τ τ' : Ty} (hα : LftVar.Drop P α α')
      (h : LftDrop P τ τ') : LftDrop P (.shrBorrow α τ) (.shrBorrow α' τ')
  | mutLoan {α α' : Option LftVar} {τ τ' : Ty} (hα : LftVar.Drop P α α')
      (h : LftDrop P τ τ') : LftDrop P (.mutLoan α τ) (.mutLoan α' τ')
  | shrLoan {α α' : Option LftVar} {τ τ' : Ty} (hα : LftVar.Drop P α α')
      (h : LftDrop P τ τ') : LftDrop P (.shrLoan α τ) (.shrLoan α' τ')
  | resBorrow {α α' β β' : Option LftVar} {τ_p τ_p' τ_f τ_f' : Ty}
      (hα : LftVar.Drop P α α') (hβ : LftVar.Drop P β β')
      (hp : LftDrop P τ_p τ_p') (hf : LftDrop P τ_f τ_f') :
      LftDrop P (.resBorrow α τ_p β τ_f) (.resBorrow α' τ_p' β' τ_f')
  | resLoan {α α' β β' : Option LftVar} {τ_p τ_p' τ_c τ_c' τ_f τ_f' : Ty}
      (hα : LftVar.Drop P α α') (hβ : LftVar.Drop P β β')
      (hp : LftDrop P τ_p τ_p') (hc : LftDrop P τ_c τ_c') (hf : LftDrop P τ_f τ_f') :
      LftDrop P (.resLoan α τ_p τ_c β τ_f) (.resLoan α' τ_p' τ_c' β' τ_f')
  | box {τ τ' : Ty} (h : LftDrop P τ τ') : LftDrop P (.box τ) (.box τ')
  | adt {T : String} {αs αs' : List (Option LftVar)} {τs τs' : List Ty}
      (hlenα : αs.length = αs'.length)
      (hα : ∀ i (hi : i < αs.length) (hi' : i < αs'.length), LftVar.Drop P αs[i] αs'[i])
      (hlen : τs.length = τs'.length)
      (h : ∀ i (hi : i < τs.length) (hi' : i < τs'.length), LftDrop P τs[i] τs'[i]) :
      LftDrop P (.adt T αs τs) (.adt T αs' τs')
  | cons {T : String} {n : Nat} {τs τs' υs υs' : List Ty}
      (hlen : υs.length = υs'.length)
      (h : ∀ i (hi : i < υs.length) (hi' : i < υs'.length), LftDrop P υs[i] υs'[i]) :
      LftDrop P (.cons T n τs υs) (.cons T n τs' υs')
  | bot {τ τ' : Ty} : LftDrop P (.bot τ) (.bot τ')
  | fnPtr {n : Nat} {C C' : List LftVarConstraint} {τs τs' : List Ty} {τ τ' : Ty}
      (hlen : τs.length = τs'.length)
      (h : ∀ i (hi : i < τs.length) (hi' : i < τs'.length), LftDrop P τs[i] τs'[i])
      (hτ : LftDrop P τ τ') :
      LftDrop P (.fnPtr n C τs τ) (.fnPtr n C' τs' τ')
  | symbolic {s : SymbolicId} {l : Literal.Ty} : LftDrop P (.symbolic s l) (.symbolic s l)
  | ifThenElse {s : SymbolicId} {τ₀ τ₀' τ₁ τ₁' : Ty} (h₀ : LftDrop P τ₀ τ₀')
      (h₁ : LftDrop P τ₁ τ₁') : LftDrop P (.ifThenElse s τ₀ τ₁) (.ifThenElse s τ₀' τ₁')
  | variants {T : String} {τs τs' : List Ty} {V V' : List (Option (List Ty))}
      (hlen : V.length = V'.length)
      (hnone : ∀ n, Variants.lookup V n = none ↔ Variants.lookup V' n = none)
      (hlenυ : ∀ n υs υs', Variants.lookup V n = some υs → Variants.lookup V' n = some υs' →
        υs.length = υs'.length)
      (h : ∀ n υs υs', Variants.lookup V n = some υs → Variants.lookup V' n = some υs' →
        ∀ k (hk : k < υs.length) (hk' : k < υs'.length), LftDrop P υs[k] υs'[k]) :
      LftDrop P (.variants T τs V) (.variants T τs' V')

/-- `Ty.LftDrop` between two sets of variants whose field types are mapped by the same
    function. -/
theorem Ty.LftDrop.variants_map {Q : Lifetime → Prop} {T : String} {τs τs' : List Ty}
    {V V' : List (Option (List Ty))} (f : Ty → Ty)
    (hlen : V.length = V'.length)
    (hnone : ∀ n, Variants.lookup V n = none ↔ Variants.lookup V' n = none)
    (hlenυ : ∀ n υs υs', Variants.lookup V n = some υs → Variants.lookup V' n = some υs' →
      υs.length = υs'.length)
    (h : ∀ n υs υs', Variants.lookup V n = some υs → Variants.lookup V' n = some υs' →
      ∀ k (hk : k < υs.length) (hk' : k < υs'.length), Ty.LftDrop Q (f υs[k]) (f υs'[k])) :
    Ty.LftDrop Q (.variants T τs (V.map (Option.map (List.map f))))
      (.variants T τs' (V'.map (Option.map (List.map f)))) := by
  refine .variants (by simpa using hlen) (fun n => by
      rw [Variants.lookup_map_optMap_eq_none, Variants.lookup_map_optMap_eq_none]
      exact hnone n) ?_ ?_
  · intro n ws ws' hw hw'
    obtain ⟨υs, h₀, rfl⟩ := Variants.lookup_map_optMap_eq_some.mp hw
    obtain ⟨υs', h₀', rfl⟩ := Variants.lookup_map_optMap_eq_some.mp hw'
    simpa using hlenυ n υs υs' h₀ h₀'
  · intro n ws ws' hw hw' k hk hk'
    obtain ⟨υs, h₀, rfl⟩ := Variants.lookup_map_optMap_eq_some.mp hw
    obtain ⟨υs', h₀', rfl⟩ := Variants.lookup_map_optMap_eq_some.mp hw'
    simp only [List.getElem_map]
    exact h n υs υs' h₀ h₀' k (by simpa using hk) (by simpa using hk')

/-! ### Positions -/

theorem LftVar.Drop.mono {P Q : Lifetime → Prop} (hPQ : ∀ a, P a → Q a)
    {x y : Option LftVar} (h : LftVar.Drop P x y) : LftVar.Drop Q x y := by
  rcases h with h | ⟨h, hP⟩
  · exact Or.inl h
  · exact Or.inr ⟨h, fun a ha => hPQ a (hP a ha)⟩

theorem LftVar.Drop.refl_bound {P : Lifetime → Prop} (b : BoundLft) :
    LftVar.Drop P (some (.bound b)) (some (.bound b)) :=
  Or.inr ⟨rfl, fun a h => by cases h⟩

theorem LftVar.Drop.openLft {P : Lifetime → Prop} {k : Nat} {βs : List Lifetime}
    {x y : Option LftVar} (h : LftVar.Drop P x y) :
    LftVar.Drop (fun a => P a ∨ a ∈ βs) (x.bind (LftVar.open (βs.map some) k))
      (y.bind (LftVar.open (βs.map some) k)) := by
  rcases h with rfl | ⟨rfl, hP⟩
  · exact Or.inl rfl
  · refine Or.inr ⟨rfl, fun a ha => ?_⟩
    rcases y with _ | (b | ⟨d, i⟩)
    · cases ha
    · simp only [Option.bind_some, LftVar.open, Option.some.injEq, LftVar.free.injEq] at ha
      subst ha
      exact Or.inl (hP _ rfl)
    · simp only [Option.bind_some, LftVar.open] at ha
      by_cases hd : d = k
      · rw [ite_eq_left hd] at ha
        cases hβ : (βs.map some)[i]? with
        | none => rw [hβ] at ha; cases ha
        | some β =>
            rw [hβ] at ha
            rw [List.getElem?_map] at hβ
            obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp hβ
            simp only [LftVar.ofOpt, Option.map_some, Option.some.injEq,
              LftVar.free.injEq] at ha
            subst ha
            exact Or.inr (List.mem_of_getElem? hb)
      · rw [ite_eq_right hd] at ha
        cases ha

theorem LftVar.Drop.shift {P : Lifetime → Prop} {c : Nat} {x y : Option LftVar}
    (h : LftVar.Drop P x y) :
    LftVar.Drop P (x.map (LftVar.shift c)) (y.map (LftVar.shift c)) := by
  rcases h with rfl | ⟨rfl, hP⟩
  · exact Or.inl rfl
  · refine Or.inr ⟨rfl, fun a ha => ?_⟩
    rcases y with _ | (b | ⟨d, i⟩)
    · cases ha
    · simp only [Option.map_some, LftVar.shift, Option.some.injEq, LftVar.free.injEq] at ha
      subst ha
      exact hP _ rfl
    · simp only [Option.map_some, LftVar.shift] at ha
      split at ha <;> cases ha

theorem LftVar.Drop.closeLft {P : Lifetime → Prop} {k : Nat} {βs : List Lifetime}
    {x y : Option LftVar} (h : LftVar.Drop P x y) :
    LftVar.Drop P (x.map (LftVar.close βs k)) (y.map (LftVar.close βs k)) := by
  rcases h with rfl | ⟨rfl, hP⟩
  · exact Or.inl rfl
  · refine Or.inr ⟨rfl, fun a ha => ?_⟩
    rcases y with _ | (b | ⟨d, i⟩)
    · cases ha
    · simp only [Option.map_some, LftVar.close] at ha
      cases hi : βs.idxOf? b with
      | none =>
          rw [hi] at ha
          simp only [Option.some.injEq, LftVar.free.injEq] at ha
          subst ha
          exact hP _ rfl
      | some i => rw [hi] at ha; cases ha
    · cases ha

/-! ### Structural lemmas -/

theorem Ty.LftDrop.mono {P Q : Lifetime → Prop} (hPQ : ∀ a, P a → Q a) {τ τ' : Ty}
    (h : Ty.LftDrop P τ τ') : Ty.LftDrop Q τ τ' := by
  induction h with
  | lit => exact .lit
  | var => exact .var
  | tuple hlen _ ih => exact .tuple hlen ih
  | mutBorrow hα _ _ ihp ihc => exact .mutBorrow (hα.mono hPQ) ihp ihc
  | shrBorrow hα _ ih => exact .shrBorrow (hα.mono hPQ) ih
  | mutLoan hα _ ih => exact .mutLoan (hα.mono hPQ) ih
  | shrLoan hα _ ih => exact .shrLoan (hα.mono hPQ) ih
  | resBorrow hα hβ _ _ ihp ihf => exact .resBorrow (hα.mono hPQ) (hβ.mono hPQ) ihp ihf
  | resLoan hα hβ _ _ _ ihp ihc ihf =>
      exact .resLoan (hα.mono hPQ) (hβ.mono hPQ) ihp ihc ihf
  | box _ ih => exact .box ih
  | adt hlenα hα hlen _ ih =>
      exact .adt hlenα (fun i hi hi' => (hα i hi hi').mono hPQ) hlen ih
  | cons hlen _ ih => exact .cons hlen ih
  | bot => exact .bot
  | fnPtr hlen _ _ ih ihτ => exact .fnPtr hlen ih ihτ
  | symbolic => exact .symbolic
  | ifThenElse _ _ ih₀ ih₁ => exact .ifThenElse ih₀ ih₁
  | variants hlen hnone hlenυ _ ih => exact .variants hlen hnone hlenυ ih

theorem Ty.LftDrop.openLft {P : Lifetime → Prop} {βs : List Lifetime} {τ τ' : Ty}
    (h : Ty.LftDrop P τ τ') :
    ∀ k, Ty.LftDrop (fun a => P a ∨ a ∈ βs) (τ.open (βs.map some) k)
      (τ'.open (βs.map some) k) := by
  induction h with
  | lit => intro k; simp only [Ty.open]; exact .lit
  | var => intro k; simp only [Ty.open]; exact .var
  | tuple hlen _ ih =>
      intro k
      simp only [Ty.open]
      exact .tuple (by simpa using hlen) (fun i hi hi' => by
        simp only [List.getElem_map]
        exact ih i (by simpa using hi) (by simpa using hi') k)
  | mutBorrow hα _ _ ihp ihc => intro k; simp only [Ty.open]; exact .mutBorrow hα.openLft (ihp k) (ihc k)
  | shrBorrow hα _ ih => intro k; simp only [Ty.open]; exact .shrBorrow hα.openLft (ih k)
  | mutLoan hα _ ih => intro k; simp only [Ty.open]; exact .mutLoan hα.openLft (ih k)
  | shrLoan hα _ ih => intro k; simp only [Ty.open]; exact .shrLoan hα.openLft (ih k)
  | resBorrow hα hβ _ _ ihp ihf => intro k; simp only [Ty.open]; exact .resBorrow hα.openLft hβ.openLft (ihp k) (ihf k)
  | resLoan hα hβ _ _ _ ihp ihc ihf =>
      intro k; simp only [Ty.open]; exact .resLoan hα.openLft hβ.openLft (ihp k) (ihc k) (ihf k)
  | box _ ih => intro k; simp only [Ty.open]; exact .box (ih k)
  | adt hlenα hα hlen _ ih =>
      intro k
      simp only [Ty.open]
      exact .adt (by simpa using hlenα) (fun i hi hi' => by
          simp only [List.getElem_map]
          exact (hα i (by simpa using hi) (by simpa using hi')).openLft)
        (by simpa using hlen) (fun i hi hi' => by
          simp only [List.getElem_map]
          exact ih i (by simpa using hi) (by simpa using hi') k)
  | cons hlen _ ih =>
      intro k
      simp only [Ty.open]
      exact .cons (by simpa using hlen) (fun i hi hi' => by
        simp only [List.getElem_map]
        exact ih i (by simpa using hi) (by simpa using hi') k)
  | bot => intro k; simp only [Ty.open]; exact .bot
  | fnPtr hlen _ _ ih ihτ =>
      intro k
      simp only [Ty.open]
      exact .fnPtr (by simpa using hlen) (fun i hi hi' => by
        simp only [List.getElem_map]
        exact ih i (by simpa using hi) (by simpa using hi') (k + 1)) (ihτ (k + 1))
  | symbolic => intro k; simp only [Ty.open]; exact .symbolic
  | ifThenElse _ _ ih₀ ih₁ => intro k; simp only [Ty.open]; exact .ifThenElse (ih₀ k) (ih₁ k)
  | variants hlen hnone hlenυ _ ih =>
      intro k
      rw [Ty.open_variants, Ty.open_variants]
      exact Ty.LftDrop.variants_map _ hlen hnone hlenυ
        (fun n υs υs' h h' j hj hj' => ih n υs υs' h h' j hj hj' k)

theorem Ty.LftDrop.shiftLft {P : Lifetime → Prop} {τ τ' : Ty}
    (h : Ty.LftDrop P τ τ') : ∀ c, Ty.LftDrop P (τ.shiftLft c) (τ'.shiftLft c) := by
  induction h with
  | lit => intro c; simp only [Ty.shiftLft]; exact .lit
  | var => intro c; simp only [Ty.shiftLft]; exact .var
  | tuple hlen _ ih =>
      intro c
      simp only [Ty.shiftLft]
      exact .tuple (by simpa using hlen) (fun i hi hi' => by
        simp only [List.getElem_map]
        exact ih i (by simpa using hi) (by simpa using hi') c)
  | mutBorrow hα _ _ ihp ihc => intro c; simp only [Ty.shiftLft]; exact .mutBorrow hα.shift (ihp c) (ihc c)
  | shrBorrow hα _ ih => intro c; simp only [Ty.shiftLft]; exact .shrBorrow hα.shift (ih c)
  | mutLoan hα _ ih => intro c; simp only [Ty.shiftLft]; exact .mutLoan hα.shift (ih c)
  | shrLoan hα _ ih => intro c; simp only [Ty.shiftLft]; exact .shrLoan hα.shift (ih c)
  | resBorrow hα hβ _ _ ihp ihf => intro c; simp only [Ty.shiftLft]; exact .resBorrow hα.shift hβ.shift (ihp c) (ihf c)
  | resLoan hα hβ _ _ _ ihp ihc ihf =>
      intro c; simp only [Ty.shiftLft]; exact .resLoan hα.shift hβ.shift (ihp c) (ihc c) (ihf c)
  | box _ ih => intro c; simp only [Ty.shiftLft]; exact .box (ih c)
  | adt hlenα hα hlen _ ih =>
      intro c
      simp only [Ty.shiftLft]
      exact .adt (by simpa using hlenα) (fun i hi hi' => by
          simp only [List.getElem_map]
          exact (hα i (by simpa using hi) (by simpa using hi')).shift)
        (by simpa using hlen) (fun i hi hi' => by
          simp only [List.getElem_map]
          exact ih i (by simpa using hi) (by simpa using hi') c)
  | cons hlen _ ih =>
      intro c
      simp only [Ty.shiftLft]
      exact .cons (by simpa using hlen) (fun i hi hi' => by
        simp only [List.getElem_map]
        exact ih i (by simpa using hi) (by simpa using hi') c)
  | bot => intro c; simp only [Ty.shiftLft]; exact .bot
  | fnPtr hlen _ _ ih ihτ =>
      intro c
      simp only [Ty.shiftLft]
      exact .fnPtr (by simpa using hlen) (fun i hi hi' => by
        simp only [List.getElem_map]
        exact ih i (by simpa using hi) (by simpa using hi') (c + 1)) (ihτ (c + 1))
  | symbolic => intro c; simp only [Ty.shiftLft]; exact .symbolic
  | ifThenElse _ _ ih₀ ih₁ => intro c; simp only [Ty.shiftLft]; exact .ifThenElse (ih₀ c) (ih₁ c)
  | variants hlen hnone hlenυ _ ih =>
      intro c
      rw [Ty.shiftLft_variants, Ty.shiftLft_variants]
      exact Ty.LftDrop.variants_map _ hlen hnone hlenυ
        (fun n υs υs' h h' j hj hj' => ih n υs υs' h h' j hj hj' c)

theorem Ty.LftDrop.closeLft {P : Lifetime → Prop} {βs : List Lifetime} {τ τ' : Ty}
    (h : Ty.LftDrop P τ τ') : ∀ k, Ty.LftDrop P (τ.close βs k) (τ'.close βs k) := by
  induction h with
  | lit => intro k; simp only [Ty.close]; exact .lit
  | var => intro k; simp only [Ty.close]; exact .var
  | tuple hlen _ ih =>
      intro k
      simp only [Ty.close]
      exact .tuple (by simpa using hlen) (fun i hi hi' => by
        simp only [List.getElem_map]
        exact ih i (by simpa using hi) (by simpa using hi') k)
  | mutBorrow hα _ _ ihp ihc => intro k; simp only [Ty.close]; exact .mutBorrow hα.closeLft (ihp k) (ihc k)
  | shrBorrow hα _ ih => intro k; simp only [Ty.close]; exact .shrBorrow hα.closeLft (ih k)
  | mutLoan hα _ ih => intro k; simp only [Ty.close]; exact .mutLoan hα.closeLft (ih k)
  | shrLoan hα _ ih => intro k; simp only [Ty.close]; exact .shrLoan hα.closeLft (ih k)
  | resBorrow hα hβ _ _ ihp ihf =>
      intro k; simp only [Ty.close]; exact .resBorrow hα.closeLft hβ.closeLft (ihp k) (ihf k)
  | resLoan hα hβ _ _ _ ihp ihc ihf =>
      intro k; simp only [Ty.close]; exact .resLoan hα.closeLft hβ.closeLft (ihp k) (ihc k) (ihf k)
  | box _ ih => intro k; simp only [Ty.close]; exact .box (ih k)
  | adt hlenα hα hlen _ ih =>
      intro k
      simp only [Ty.close]
      exact .adt (by simpa using hlenα) (fun i hi hi' => by
          simp only [List.getElem_map]
          exact (hα i (by simpa using hi) (by simpa using hi')).closeLft)
        (by simpa using hlen) (fun i hi hi' => by
          simp only [List.getElem_map]
          exact ih i (by simpa using hi) (by simpa using hi') k)
  | cons hlen _ ih =>
      intro k
      simp only [Ty.close]
      exact .cons (by simpa using hlen) (fun i hi hi' => by
        simp only [List.getElem_map]
        exact ih i (by simpa using hi) (by simpa using hi') k)
  | bot => intro k; simp only [Ty.close]; exact .bot
  | fnPtr hlen _ _ ih ihτ =>
      intro k
      simp only [Ty.close]
      exact .fnPtr (by simpa using hlen) (fun i hi hi' => by
        simp only [List.getElem_map]
        exact ih i (by simpa using hi) (by simpa using hi') (k + 1)) (ihτ (k + 1))
  | symbolic => intro k; simp only [Ty.close]; exact .symbolic
  | ifThenElse _ _ ih₀ ih₁ => intro k; simp only [Ty.close]; exact .ifThenElse (ih₀ k) (ih₁ k)
  | variants hlen hnone hlenυ _ ih =>
      intro k
      rw [Ty.close_variants, Ty.close_variants]
      exact Ty.LftDrop.variants_map _ hlen hnone hlenυ
        (fun n υs υs' h h' j hj hj' => ih n υs υs' h h' j hj hj' k)

/-! ### Instantiation and signatures -/

/-- Instantiating a declared type at dropped arguments drops its lifetimes. -/
theorem Ty.lftDrop_substDecl {P : Lifetime → Prop} {T_d : TypeDecl} :
    ∀ (τ : Ty) {αs αs' : List (Option LftVar)} {τs τs' : List Ty},
      αs.length = αs'.length →
      (∀ i (hi : i < αs.length) (hi' : i < αs'.length), LftVar.Drop P αs[i] αs'[i]) →
      τs.length = τs'.length →
      (∀ i (hi : i < τs.length) (hi' : i < τs'.length), Ty.LftDrop P τs[i] τs'[i]) →
      Ty.LftDrop P (τ.substDecl T_d αs τs) (τ.substDecl T_d αs' τs') := by
  have hlft : ∀ {αs αs' : List (Option LftVar)}, αs.length = αs'.length →
      (∀ i (hi : i < αs.length) (hi' : i < αs'.length), LftVar.Drop P αs[i] αs'[i]) →
      ∀ x : Option LftVar, LftVar.Drop P (T_d.substLftVar αs x) (T_d.substLftVar αs' x) := by
    intro αs αs' hlen hα x
    rcases x with _ | (a | b)
    · exact Or.inl rfl
    · simp only [TypeDecl.substLftVar, TypeDecl.lftArg]
      cases T_d.lifetimes.findIdx? (fun b => b.name = a) with
      | none => exact Or.inl rfl
      | some i =>
          show LftVar.Drop P (αs[i]?.getD none) (αs'[i]?.getD none)
          by_cases hi : i < αs.length
          · rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem (by omega)]
            exact hα i hi (by omega)
          · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
            exact Or.inl rfl
    · exact LftVar.Drop.refl_bound b
  have hshiftα : ∀ {αs αs' : List (Option LftVar)}, αs.length = αs'.length →
      (∀ i (hi : i < αs.length) (hi' : i < αs'.length), LftVar.Drop P αs[i] αs'[i]) →
      (∀ i (hi : i < (αs.map (·.map (LftVar.shift 0))).length)
        (hi' : i < (αs'.map (·.map (LftVar.shift 0))).length),
        LftVar.Drop P (αs.map (·.map (LftVar.shift 0)))[i]
          (αs'.map (·.map (LftVar.shift 0)))[i]) := by
    intro αs αs' hlen hα i hi hi'
    simp only [List.getElem_map]
    exact (hα i (by simpa using hi) (by simpa using hi')).shift
  have hshiftτ : ∀ {τs τs' : List Ty}, τs.length = τs'.length →
      (∀ i (hi : i < τs.length) (hi' : i < τs'.length), Ty.LftDrop P τs[i] τs'[i]) →
      (∀ i (hi : i < (τs.map (Ty.shiftLft 0)).length)
        (hi' : i < (τs'.map (Ty.shiftLft 0)).length),
        Ty.LftDrop P (τs.map (Ty.shiftLft 0))[i] (τs'.map (Ty.shiftLft 0))[i]) := by
    intro τs τs' hlen hτ i hi hi'
    simp only [List.getElem_map]
    exact (hτ i (by simpa using hi) (by simpa using hi')).shiftLft 0
  intro τ
  induction τ using Ty.induct with
  | lit l => intros; simp only [Ty.substDecl]; exact .lit
  | var a =>
      intro αs αs' τs τs' _ _ hlen hτ
      simp only [Ty.substDecl, TypeDecl.tyArg]
      cases T_d.typeVars.findIdx? (fun c => c.name = a) with
      | none => exact .var
      | some j =>
          show Ty.LftDrop P (τs[j]?.getD (.var a)) (τs'[j]?.getD (.var a))
          by_cases hj : j < τs.length
          · rw [List.getElem?_eq_getElem hj, List.getElem?_eq_getElem (by omega)]
            exact hτ j hj (by omega)
          · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
            exact .var
  | symbolic s l => intros; simp only [Ty.substDecl]; exact .symbolic
  | tuple vs ih =>
      intro αs αs' τs τs' hlenα hα hlen hτ
      simp only [Ty.substDecl]
      exact .tuple (by simp) (fun i hi hi' => by
        simp only [List.getElem_map]
        exact ih _ (List.getElem_mem (by simpa using hi)) hlenα hα hlen hτ)
  | mutBorrow α τ_p τ_c ihp ihc =>
      intro αs αs' τs τs' hlenα hα hlen hτ
      simp only [Ty.substDecl]
      exact .mutBorrow (hlft hlenα hα α) (ihp hlenα hα hlen hτ) (ihc hlenα hα hlen hτ)
  | shrBorrow α τ ih =>
      intro αs αs' τs τs' hlenα hα hlen hτ
      simp only [Ty.substDecl]
      exact .shrBorrow (hlft hlenα hα α) (ih hlenα hα hlen hτ)
  | mutLoan α τ ih =>
      intro αs αs' τs τs' hlenα hα hlen hτ
      simp only [Ty.substDecl]
      exact .mutLoan (hlft hlenα hα α) (ih hlenα hα hlen hτ)
  | shrLoan α τ ih =>
      intro αs αs' τs τs' hlenα hα hlen hτ
      simp only [Ty.substDecl]
      exact .shrLoan (hlft hlenα hα α) (ih hlenα hα hlen hτ)
  | resLoan α p c β f ihp ihc ihf =>
      intro αs αs' τs τs' hlenα hα hlen hτ
      simp only [Ty.substDecl]
      exact .resLoan (hlft hlenα hα α) (hlft hlenα hα β) (ihp hlenα hα hlen hτ)
        (ihc hlenα hα hlen hτ) (ihf hlenα hα hlen hτ)
  | resBorrow α p β f ihp ihf =>
      intro αs αs' τs τs' hlenα hα hlen hτ
      simp only [Ty.substDecl]
      exact .resBorrow (hlft hlenα hα α) (hlft hlenα hα β) (ihp hlenα hα hlen hτ)
        (ihf hlenα hα hlen hτ)
  | box τ ih =>
      intro αs αs' τs τs' hlenα hα hlen hτ
      simp only [Ty.substDecl]
      exact .box (ih hlenα hα hlen hτ)
  | bot τ ih => intros; simp only [Ty.substDecl]; exact .bot
  | adt U βs υs ih =>
      intro αs αs' τs τs' hlenα hα hlen hτ
      simp only [Ty.substDecl]
      exact .adt (by simp) (fun i hi hi' => by
          simp only [List.getElem_map]
          exact hlft hlenα hα _)
        (by simp) (fun i hi hi' => by
          simp only [List.getElem_map]
          exact ih _ (List.getElem_mem (by simpa using hi)) hlenα hα hlen hτ)
  | cons U n υs ws ihυ ihw =>
      intro αs αs' τs τs' hlenα hα hlen hτ
      simp only [Ty.substDecl]
      exact .cons (by simp) (fun i hi hi' => by
        simp only [List.getElem_map]
        exact ihw _ (List.getElem_mem (by simpa using hi)) hlenα hα hlen hτ)
  | fnPtr n C υs τ ihs ih =>
      intro αs αs' τs τs' hlenα hα hlen hτ
      simp only [Ty.substDecl]
      have hlenα' : (αs.map (·.map (LftVar.shift 0))).length =
          (αs'.map (·.map (LftVar.shift 0))).length := by simpa using hlenα
      have hlen' : (τs.map (Ty.shiftLft 0)).length = (τs'.map (Ty.shiftLft 0)).length := by
        simpa using hlen
      exact .fnPtr (by simp) (fun i hi hi' => by
          simp only [List.getElem_map]
          exact ihs _ (List.getElem_mem (by simpa using hi)) hlenα' (hshiftα hlenα hα) hlen'
            (hshiftτ hlen hτ))
        (ih hlenα' (hshiftα hlenα hα) hlen' (hshiftτ hlen hτ))
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro αs αs' τs τs' hlenα hα hlen hτ
      simp only [Ty.substDecl]
      exact .ifThenElse (ih₀ hlenα hα hlen hτ) (ih₁ hlenα hα hlen hτ)
  | variants U υs V _ ihV =>
      intro αs αs' τs τs' hlenα hα hlen hτ
      rw [Ty.substDecl_variants, Ty.substDecl_variants]
      refine .variants (by simp) (fun n => by
          rw [Variants.lookup_map_optMap_eq_none, Variants.lookup_map_optMap_eq_none]) ?_ ?_
      · intro n ws ws' h h'
        obtain ⟨w₀, h₀, rfl⟩ := Variants.lookup_map_optMap_eq_some.mp h
        obtain ⟨w₀', h₀', rfl⟩ := Variants.lookup_map_optMap_eq_some.mp h'
        rw [h₀] at h₀'
        cases h₀'
        simp
      · intro n ws ws' h h' k hk hk'
        obtain ⟨w₀, h₀, rfl⟩ := Variants.lookup_map_optMap_eq_some.mp h
        obtain ⟨w₀', h₀', rfl⟩ := Variants.lookup_map_optMap_eq_some.mp h'
        rw [h₀] at h₀'
        cases h₀'
        simp only [List.getElem_map]
        exact ihV w₀ (Variants.lookup_mem h₀) _ (List.getElem_mem (by simpa using hk))
            hlenα hα hlen hτ

/-- A pointwise drop of optional free lifetimes. -/
def LftOptDrop (P : Lifetime → Prop) (a b : Option Lifetime) : Prop :=
  b = none ∨ (b = a ∧ ∀ x, b = some x → P x)

theorem LftOptDrop.ofOpt {P : Lifetime → Prop} {a b : Option Lifetime} (h : LftOptDrop P a b) :
    LftVar.Drop P (LftVar.ofOpt a) (LftVar.ofOpt b) := by
  rcases h with rfl | ⟨rfl, hP⟩
  · exact Or.inl rfl
  · refine Or.inr ⟨rfl, fun x hx => hP x ?_⟩
    rcases b with _ | b
    · cases hx
    · simp only [LftVar.ofOpt, Option.map_some, Option.some.injEq, LftVar.free.injEq] at hx
      rw [hx]

/-- **The instantiated signature drops its lifetimes with its arguments.** -/
theorem FunDecl.sig_lftDrop {P : Lifetime → Prop} (f_d : FunDecl) (βs : List Lifetime)
    {κs κs' : List (Option Lifetime)} {τs τs' : List Ty}
    (hlenκ : κs.length = κs'.length)
    (hκ : ∀ i (hi : i < κs.length) (hi' : i < κs'.length), LftOptDrop P κs[i] κs'[i])
    (hlen : τs.length = τs'.length)
    (hτ : ∀ i (hi : i < τs.length) (hi' : i < τs'.length), Ty.LftDrop P τs[i] τs'[i]) :
    Ty.LftDrop P (f_d.sig βs κs τs) (f_d.sig βs κs' τs') := by
  have hα : ∀ i (hi : i < (κs.map LftVar.ofOpt).length)
      (hi' : i < (κs'.map LftVar.ofOpt).length),
      LftVar.Drop P (κs.map LftVar.ofOpt)[i] (κs'.map LftVar.ofOpt)[i] := by
    intro i hi hi'
    simp only [List.getElem_map]
    exact (hκ i (by simpa using hi) (by simpa using hi')).ofOpt
  have hlenα : (κs.map LftVar.ofOpt).length = (κs'.map LftVar.ofOpt).length := by
    simpa using hlenκ
  simp only [FunDecl.sig_eq]
  exact .fnPtr (by simp) (fun i hi hi' => by
      simp only [List.getElem_map]
      exact (Ty.lftDrop_substDecl _ hlenα hα hlen hτ).closeLft 0)
    ((Ty.lftDrop_substDecl _ hlenα hα hlen hτ).closeLft 0)

/-! ### Lifetime maps that drop lifetimes -/

/-- A lifetime map sending each lifetime to itself or to `∅` drops lifetimes
    (outside the layout annotations). -/
theorem Ty.lftDrop_mapOptNoLayout {P : Lifetime → Prop} {g g' : Option Lifetime → Option Lifetime}
    (hg : ∀ o, LftOptDrop P (g o) (g' o)) :
    ∀ τ : Ty, Ty.LftDrop P (τ.mapOptLifetimesNoLayout g) (τ.mapOptLifetimesNoLayout g') := by
  have hv : ∀ x : Option LftVar, LftVar.Drop P (LftVar.mapFree g x) (LftVar.mapFree g' x) := by
    intro x
    rcases x with _ | (a | b)
    · exact (hg none).ofOpt
    · exact (hg (some a)).ofOpt
    · exact LftVar.Drop.refl_bound b
  intro τ
  induction τ using Ty.induct with
  | lit l => simp only [Ty.mapOptLifetimesNoLayout]; exact .lit
  | var a => simp only [Ty.mapOptLifetimesNoLayout]; exact .var
  | symbolic s l => simp only [Ty.mapOptLifetimesNoLayout]; exact .symbolic
  | tuple vs ih =>
      simp only [Ty.mapOptLifetimesNoLayout]
      exact .tuple (by simp) (fun i hi hi' => by
        simp only [List.getElem_map]
        exact ih _ (List.getElem_mem (by simpa using hi)))
  | mutBorrow α τ_p τ_c ihp ihc =>
      simp only [Ty.mapOptLifetimesNoLayout]; exact .mutBorrow (hv α) ihp ihc
  | shrBorrow α τ ih =>
      simp only [Ty.mapOptLifetimesNoLayout]; exact .shrBorrow (hv α) ih
  | mutLoan α τ ih =>
      simp only [Ty.mapOptLifetimesNoLayout]; exact .mutLoan (hv α) ih
  | shrLoan α τ ih =>
      simp only [Ty.mapOptLifetimesNoLayout]; exact .shrLoan (hv α) ih
  | resLoan α p c β f ihp ihc ihf =>
      simp only [Ty.mapOptLifetimesNoLayout]; exact .resLoan (hv α) (hv β) ihp ihc ihf
  | resBorrow α p β f ihp ihf =>
      simp only [Ty.mapOptLifetimesNoLayout]; exact .resBorrow (hv α) (hv β) ihp ihf
  | box τ ih =>
      simp only [Ty.mapOptLifetimesNoLayout]; exact .box ih
  | bot τ ih => simp only [Ty.mapOptLifetimesNoLayout]; exact .bot
  | adt T αs τs ih =>
      simp only [Ty.mapOptLifetimesNoLayout]
      exact .adt (by simp) (fun i hi hi' => by
          simp only [List.getElem_map]
          exact hv _)
        (by simp) (fun i hi hi' => by
          simp only [List.getElem_map]
          exact ih _ (List.getElem_mem (by simpa using hi)))
  | cons T n τs υs ihτ ihυ =>
      simp only [Ty.mapOptLifetimesNoLayout]
      exact .cons (by simp) (fun i hi hi' => by
        simp only [List.getElem_map]
        exact ihυ _ (List.getElem_mem (by simpa using hi)))
  | fnPtr n C τs τ ihs ih =>
      simp only [Ty.mapOptLifetimesNoLayout]
      exact .fnPtr (by simp) (fun i hi hi' => by
        simp only [List.getElem_map]
        exact ihs _ (List.getElem_mem (by simpa using hi))) ih
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      simp only [Ty.mapOptLifetimesNoLayout]; exact .ifThenElse ih₀ ih₁
  | variants T τs V _ ihV =>
      rw [Ty.mapOptLifetimesNoLayout_variants, Ty.mapOptLifetimesNoLayout_variants]
      refine .variants (by simp) (fun n => by
          rw [Variants.lookup_map_optMap_eq_none, Variants.lookup_map_optMap_eq_none]) ?_ ?_
      · intro n ws ws' h h'
        obtain ⟨w₀, h₀, rfl⟩ := Variants.lookup_map_optMap_eq_some.mp h
        obtain ⟨w₀', h₀', rfl⟩ := Variants.lookup_map_optMap_eq_some.mp h'
        rw [h₀] at h₀'
        cases h₀'
        simp
      · intro n ws ws' h h' k hk hk'
        obtain ⟨w₀, h₀, rfl⟩ := Variants.lookup_map_optMap_eq_some.mp h
        obtain ⟨w₀', h₀', rfl⟩ := Variants.lookup_map_optMap_eq_some.mp h'
        rw [h₀] at h₀'
        cases h₀'
        simp only [List.getElem_map]
        exact ihV w₀ (Variants.lookup_mem h₀) _ (List.getElem_mem (by simpa using hk))

/-- A lifetime map that only keeps or drops lifetimes introduces no lifetime. -/
theorem Ty.not_mem_lifetimes_mapOptNoLayout {g : Option Lifetime → Option Lifetime}
    {x : Lifetime} (hg : ∀ o, g o = some x → o = some x) (τ : Ty) (h : x ∉ τ.lifetimes) :
    x ∉ (τ.mapOptLifetimesNoLayout g).lifetimes := by
  have hv : ∀ a : Option LftVar, x ∉ LftVar.freeLifetimes a →
      x ∉ LftVar.freeLifetimes (LftVar.mapFree g a) := by
    intro a ha hm
    rcases a with _ | (b | b)
    · simp only [LftVar.mapFree] at hm
      cases hgo : g none with
      | none => rw [hgo] at hm; simp [LftVar.ofOpt, LftVar.freeLifetimes, LftVar.toFree?] at hm
      | some y =>
          rw [hgo] at hm
          simp [LftVar.ofOpt, LftVar.freeLifetimes, LftVar.toFree?] at hm
          subst hm
          cases hg none hgo
    · simp only [LftVar.mapFree] at hm
      cases hgo : g (some b) with
      | none => rw [hgo] at hm; simp [LftVar.ofOpt, LftVar.freeLifetimes, LftVar.toFree?] at hm
      | some y =>
          rw [hgo] at hm
          simp [LftVar.ofOpt, LftVar.freeLifetimes, LftVar.toFree?] at hm
          subst hm
          have := hg _ hgo
          simp only [Option.some.injEq] at this
          subst this
          exact ha (by simp [LftVar.freeLifetimes, LftVar.toFree?])
    · simp [LftVar.mapFree, LftVar.freeLifetimes, LftVar.toFree?] at hm
  have hC : ∀ C : List LftVarConstraint, x ∉ LftVarConstraint.lifetimes C →
      x ∉ LftVarConstraint.lifetimes (LftVarConstraint.mapFree g C) := by
    intro C hC hm
    obtain ⟨c, hc, hm⟩ := LftVarConstraint.mem_lifetimes_iff.mp hm
    simp only [LftVarConstraint.mapFree, List.mem_map] at hc
    obtain ⟨c₀, hc₀, rfl⟩ := hc
    rcases hm with hm | hm
    · exact hv c₀.shorter (fun h' => hC (LftVarConstraint.mem_lifetimes_iff.mpr
        ⟨c₀, hc₀, Or.inl h'⟩)) hm
    · exact hv c₀.longer (fun h' => hC (LftVarConstraint.mem_lifetimes_iff.mpr
        ⟨c₀, hc₀, Or.inr h'⟩)) hm
  have hlist : ∀ (τs : List Ty), (∀ τ ∈ τs, x ∉ τ.lifetimes →
      x ∉ (τ.mapOptLifetimesNoLayout g).lifetimes) →
      x ∉ τs.foldl (fun acc τ => acc ∪ τ.lifetimes) ∅ →
      x ∉ (τs.map (Ty.mapOptLifetimesNoLayout g)).foldl (fun acc τ => acc ∪ τ.lifetimes) ∅ := by
    intro τs ih h hx
    obtain ⟨τ, hτ, hxτ⟩ := (Tys.mem_foldl_lifetimes_iff.mp hx).resolve_left
      (Finset.notMem_empty x)
    obtain ⟨τ₀, hτ₀, rfl⟩ := List.mem_map.mp hτ
    exact ih τ₀ hτ₀ (fun h' => h (Tys.mem_foldl_lifetimes_iff.mpr (Or.inr ⟨τ₀, hτ₀, h'⟩)))
      hxτ
  induction τ using Ty.induct with
  | lit | var | symbolic => simp [Ty.mapOptLifetimesNoLayout, Ty.lifetimes]
  | tuple τs ih =>
      simp only [Ty.mapOptLifetimesNoLayout, Ty.lifetimes] at h ⊢; exact hlist τs ih h
  | mutBorrow α p c ihp ihc =>
      simp only [Ty.mapOptLifetimesNoLayout, Ty.lifetimes, Finset.mem_union,
        not_or] at h ⊢
      exact ⟨⟨hv α h.1.1, ihp h.1.2⟩, ihc h.2⟩
  | shrBorrow α τ ih =>
      simp only [Ty.mapOptLifetimesNoLayout, Ty.lifetimes, Finset.mem_union,
        not_or] at h ⊢
      exact ⟨hv α h.1, ih h.2⟩
  | mutLoan α τ ih =>
      simp only [Ty.mapOptLifetimesNoLayout, Ty.lifetimes, Finset.mem_union,
        not_or] at h ⊢
      exact ⟨hv α h.1, ih h.2⟩
  | shrLoan α τ ih =>
      simp only [Ty.mapOptLifetimesNoLayout, Ty.lifetimes, Finset.mem_union,
        not_or] at h ⊢
      exact ⟨hv α h.1, ih h.2⟩
  | resLoan α p c β f ihp ihc ihf =>
      simp only [Ty.mapOptLifetimesNoLayout, Ty.lifetimes, Finset.mem_union,
        not_or] at h ⊢
      exact ⟨⟨⟨⟨hv α h.1.1.1.1, ihp h.1.1.1.2⟩, ihc h.1.1.2⟩, hv β h.1.2⟩, ihf h.2⟩
  | resBorrow α p β f ihp ihf =>
      simp only [Ty.mapOptLifetimesNoLayout, Ty.lifetimes, Finset.mem_union,
        not_or] at h ⊢
      exact ⟨⟨⟨hv α h.1.1.1, ihp h.1.1.2⟩, hv β h.1.2⟩, ihf h.2⟩
  | box τ ih =>
      simp only [Ty.mapOptLifetimesNoLayout, Ty.lifetimes] at h ⊢; exact ih h
  | bot τ ih => simp only [Ty.mapOptLifetimesNoLayout, Ty.lifetimes] at h ⊢; exact h
  | adt T αs τs ih =>
      simp only [Ty.mapOptLifetimesNoLayout, Ty.lifetimes, Finset.mem_union,
        not_or] at h ⊢
      refine ⟨fun hm => ?_, hlist τs ih h.2⟩
      simp only [List.mem_toFinset, List.mem_flatMap, List.mem_map] at hm
      obtain ⟨_, ⟨a, ha, rfl⟩, hm⟩ := hm
      refine hv a (fun h' => h.1 ?_) (by simpa [LftVar.freeLifetimes] using hm)
      simp only [List.mem_toFinset, List.mem_flatMap]
      exact ⟨a, ha, by simpa [LftVar.freeLifetimes] using h'⟩
  | cons T n τs υs ihτ ihυ =>
      simp only [Ty.mapOptLifetimesNoLayout, Ty.lifetimes] at h ⊢
      exact hlist υs ihυ h
  | fnPtr n C τs τ ihs ih =>
      simp only [Ty.mapOptLifetimesNoLayout, Ty.lifetimes, Finset.mem_union,
        not_or] at h ⊢
      exact ⟨⟨hC C h.1.1, hlist τs ihs h.1.2⟩, ih h.2⟩
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      simp only [Ty.mapOptLifetimesNoLayout, Ty.lifetimes, Finset.mem_union,
        not_or] at h ⊢
      exact ⟨ih₀ h.1, ih₁ h.2⟩
  | variants T τs V _ ihV =>
      intro hm
      rw [Ty.mapOptLifetimesNoLayout_variants, Ty.mem_lifetimes_variants] at hm
      obtain ⟨υs', hυs', υ', hυ', hm⟩ := hm
      obtain ⟨υs, h₀, rfl⟩ := Variants.some_mem_map_optMap.mp hυs'
      obtain ⟨υ, hυ, rfl⟩ := List.mem_map.mp hυ'
      exact ihV υs h₀ υ hυ (fun h' => h (Ty.mem_lifetimes_variants.mpr ⟨υs, h₀, υ, hυ, h'⟩)) hm

end BorrowCheck.BC

end
