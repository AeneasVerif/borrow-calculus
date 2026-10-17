/-
  BorrowCheck.BC.Proofs.LftDrop — dropping lifetimes to `∅`.

  `Value.LftDrop P τ τ'` holds when `τ'` is `τ` with some of its lifetimes
  replaced by `∅`, the kept free lifetimes satisfying `P`; layout annotations
  and function-pointer constraints are unconstrained. Callability, which reads
  `∅` as live, survives dropping lifetimes when the kept ones are live in the
  target context (`Value.CallableAt.ofLftDrop`). Instantiated signatures drop
  their lifetimes with their arguments (`FunDecl.sig_lftDrop`), and so does any
  lifetime map that sends lifetimes to themselves or to `∅`
  (`Value.lftDrop_mapOptNoLayout`).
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
inductive Value.LftDrop (P : Lifetime → Prop) : Value → Value → Prop where
  | lit {l : Literal.Ty} : LftDrop P (.lit l) (.lit l)
  | var {a : String} : LftDrop P (.var a) (.var a)
  | tuple {τs τs' : List Value} (hlen : τs.length = τs'.length)
      (h : ∀ i (hi : i < τs.length) (hi' : i < τs'.length), LftDrop P τs[i] τs'[i]) :
      LftDrop P (.tuple τs) (.tuple τs')
  | mutBorrow {α α' : Option LftVar} {τ_p τ_p' τ_c τ_c' : Value} (hα : LftVar.Drop P α α')
      (hp : LftDrop P τ_p τ_p') (hc : LftDrop P τ_c τ_c') :
      LftDrop P (.mutBorrow α τ_p τ_c) (.mutBorrow α' τ_p' τ_c')
  | shrBorrow {α α' : Option LftVar} {τ τ' : Value} (hα : LftVar.Drop P α α')
      (h : LftDrop P τ τ') : LftDrop P (.shrBorrow α τ) (.shrBorrow α' τ')
  | mutLoan {α α' : Option LftVar} {τ τ' : Value} (hα : LftVar.Drop P α α')
      (h : LftDrop P τ τ') : LftDrop P (.mutLoan α τ) (.mutLoan α' τ')
  | shrLoan {α α' : Option LftVar} {τ τ' : Value} (hα : LftVar.Drop P α α')
      (h : LftDrop P τ τ') : LftDrop P (.shrLoan α τ) (.shrLoan α' τ')
  | resBorrow {α α' β β' : Option LftVar} {τ_p τ_p' τ_f τ_f' : Value}
      (hα : LftVar.Drop P α α') (hβ : LftVar.Drop P β β')
      (hp : LftDrop P τ_p τ_p') (hf : LftDrop P τ_f τ_f') :
      LftDrop P (.resBorrow α τ_p β τ_f) (.resBorrow α' τ_p' β' τ_f')
  | resLoan {α α' β β' : Option LftVar} {τ_p τ_p' τ_c τ_c' τ_f τ_f' : Value}
      (hα : LftVar.Drop P α α') (hβ : LftVar.Drop P β β')
      (hp : LftDrop P τ_p τ_p') (hc : LftDrop P τ_c τ_c') (hf : LftDrop P τ_f τ_f') :
      LftDrop P (.resLoan α τ_p τ_c β τ_f) (.resLoan α' τ_p' τ_c' β' τ_f')
  | box {τ τ' : Value} (h : LftDrop P τ τ') : LftDrop P (.box τ) (.box τ')
  | adt {T : String} {αs αs' : List (Option LftVar)} {τs τs' : List Value}
      (hlenα : αs.length = αs'.length)
      (hα : ∀ i (hi : i < αs.length) (hi' : i < αs'.length), LftVar.Drop P αs[i] αs'[i])
      (hlen : τs.length = τs'.length)
      (h : ∀ i (hi : i < τs.length) (hi' : i < τs'.length), LftDrop P τs[i] τs'[i]) :
      LftDrop P (.adt T αs τs) (.adt T αs' τs')
  | cons {T : String} {n : Nat} {τs τs' υs υs' : List Value}
      (hlen : υs.length = υs'.length)
      (h : ∀ i (hi : i < υs.length) (hi' : i < υs'.length), LftDrop P υs[i] υs'[i]) :
      LftDrop P (.cons T n τs υs) (.cons T n τs' υs')
  | bot {τ τ' : Value} : LftDrop P (.bot τ) (.bot τ')
  | fnPtr {n : Nat} {C C' : List LftVarConstraint} {τs τs' : List Value} {τ τ' : Value}
      (hlen : τs.length = τs'.length)
      (h : ∀ i (hi : i < τs.length) (hi' : i < τs'.length), LftDrop P τs[i] τs'[i])
      (hτ : LftDrop P τ τ') :
      LftDrop P (.fnPtr n C τs τ) (.fnPtr n C' τs' τ')
  | symbolic {s : SymbolId} {l : Literal.Ty} : LftDrop P (.symbolic s l) (.symbolic s l)
  | ifThenElse {s : SymbolId} {τ₀ τ₀' τ₁ τ₁' : Value} (h₀ : LftDrop P τ₀ τ₀')
      (h₁ : LftDrop P τ₁ τ₁') : LftDrop P (.ifThenElse s τ₀ τ₁) (.ifThenElse s τ₀' τ₁')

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
    LftVar.Drop (fun a => P a ∨ a ∈ βs) (x.bind (LftVar.openLft k (βs.map some)))
      (y.bind (LftVar.openLft k (βs.map some))) := by
  rcases h with rfl | ⟨rfl, hP⟩
  · exact Or.inl rfl
  · refine Or.inr ⟨rfl, fun a ha => ?_⟩
    rcases y with _ | (b | ⟨d, i⟩)
    · cases ha
    · simp only [Option.bind_some, LftVar.openLft, Option.some.injEq, LftVar.free.injEq] at ha
      subst ha
      exact Or.inl (hP _ rfl)
    · simp only [Option.bind_some, LftVar.openLft] at ha
      by_cases hd : d = k
      · rw [if_pos hd] at ha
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
      · rw [if_neg hd] at ha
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
    LftVar.Drop P (x.map (LftVar.closeLft k βs)) (y.map (LftVar.closeLft k βs)) := by
  rcases h with rfl | ⟨rfl, hP⟩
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
          exact hP _ rfl
      | some i => rw [hi] at ha; cases ha
    · cases ha

/-! ### Structural lemmas -/

theorem Value.LftDrop.mono {P Q : Lifetime → Prop} (hPQ : ∀ a, P a → Q a) {τ τ' : Value}
    (h : Value.LftDrop P τ τ') : Value.LftDrop Q τ τ' := by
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

theorem Value.LftDrop.openLft {P : Lifetime → Prop} {βs : List Lifetime} {τ τ' : Value}
    (h : Value.LftDrop P τ τ') :
    ∀ k, Value.LftDrop (fun a => P a ∨ a ∈ βs) (τ.openLft k (βs.map some))
      (τ'.openLft k (βs.map some)) := by
  induction h with
  | lit => intro k; simp only [Value.openLft]; exact .lit
  | var => intro k; simp only [Value.openLft]; exact .var
  | tuple hlen _ ih =>
      intro k
      simp only [Value.openLft]
      exact .tuple (by simpa using hlen) (fun i hi hi' => by
        simp only [List.getElem_map]
        exact ih i (by simpa using hi) (by simpa using hi') k)
  | mutBorrow hα _ _ ihp ihc => intro k; simp only [Value.openLft]; exact .mutBorrow hα.openLft (ihp k) (ihc k)
  | shrBorrow hα _ ih => intro k; simp only [Value.openLft]; exact .shrBorrow hα.openLft (ih k)
  | mutLoan hα _ ih => intro k; simp only [Value.openLft]; exact .mutLoan hα.openLft (ih k)
  | shrLoan hα _ ih => intro k; simp only [Value.openLft]; exact .shrLoan hα.openLft (ih k)
  | resBorrow hα hβ _ _ ihp ihf => intro k; simp only [Value.openLft]; exact .resBorrow hα.openLft hβ.openLft (ihp k) (ihf k)
  | resLoan hα hβ _ _ _ ihp ihc ihf =>
      intro k; simp only [Value.openLft]; exact .resLoan hα.openLft hβ.openLft (ihp k) (ihc k) (ihf k)
  | box _ ih => intro k; simp only [Value.openLft]; exact .box (ih k)
  | adt hlenα hα hlen _ ih =>
      intro k
      simp only [Value.openLft]
      exact .adt (by simpa using hlenα) (fun i hi hi' => by
          simp only [List.getElem_map]
          exact (hα i (by simpa using hi) (by simpa using hi')).openLft)
        (by simpa using hlen) (fun i hi hi' => by
          simp only [List.getElem_map]
          exact ih i (by simpa using hi) (by simpa using hi') k)
  | cons hlen _ ih =>
      intro k
      simp only [Value.openLft]
      exact .cons (by simpa using hlen) (fun i hi hi' => by
        simp only [List.getElem_map]
        exact ih i (by simpa using hi) (by simpa using hi') k)
  | bot => intro k; simp only [Value.openLft]; exact .bot
  | fnPtr hlen _ _ ih ihτ =>
      intro k
      simp only [Value.openLft]
      exact .fnPtr (by simpa using hlen) (fun i hi hi' => by
        simp only [List.getElem_map]
        exact ih i (by simpa using hi) (by simpa using hi') (k + 1)) (ihτ (k + 1))
  | symbolic => intro k; simp only [Value.openLft]; exact .symbolic
  | ifThenElse _ _ ih₀ ih₁ => intro k; simp only [Value.openLft]; exact .ifThenElse (ih₀ k) (ih₁ k)

theorem Value.LftDrop.shiftLft {P : Lifetime → Prop} {τ τ' : Value}
    (h : Value.LftDrop P τ τ') : ∀ c, Value.LftDrop P (τ.shiftLft c) (τ'.shiftLft c) := by
  induction h with
  | lit => intro c; simp only [Value.shiftLft]; exact .lit
  | var => intro c; simp only [Value.shiftLft]; exact .var
  | tuple hlen _ ih =>
      intro c
      simp only [Value.shiftLft]
      exact .tuple (by simpa using hlen) (fun i hi hi' => by
        simp only [List.getElem_map]
        exact ih i (by simpa using hi) (by simpa using hi') c)
  | mutBorrow hα _ _ ihp ihc => intro c; simp only [Value.shiftLft]; exact .mutBorrow hα.shift (ihp c) (ihc c)
  | shrBorrow hα _ ih => intro c; simp only [Value.shiftLft]; exact .shrBorrow hα.shift (ih c)
  | mutLoan hα _ ih => intro c; simp only [Value.shiftLft]; exact .mutLoan hα.shift (ih c)
  | shrLoan hα _ ih => intro c; simp only [Value.shiftLft]; exact .shrLoan hα.shift (ih c)
  | resBorrow hα hβ _ _ ihp ihf => intro c; simp only [Value.shiftLft]; exact .resBorrow hα.shift hβ.shift (ihp c) (ihf c)
  | resLoan hα hβ _ _ _ ihp ihc ihf =>
      intro c; simp only [Value.shiftLft]; exact .resLoan hα.shift hβ.shift (ihp c) (ihc c) (ihf c)
  | box _ ih => intro c; simp only [Value.shiftLft]; exact .box (ih c)
  | adt hlenα hα hlen _ ih =>
      intro c
      simp only [Value.shiftLft]
      exact .adt (by simpa using hlenα) (fun i hi hi' => by
          simp only [List.getElem_map]
          exact (hα i (by simpa using hi) (by simpa using hi')).shift)
        (by simpa using hlen) (fun i hi hi' => by
          simp only [List.getElem_map]
          exact ih i (by simpa using hi) (by simpa using hi') c)
  | cons hlen _ ih =>
      intro c
      simp only [Value.shiftLft]
      exact .cons (by simpa using hlen) (fun i hi hi' => by
        simp only [List.getElem_map]
        exact ih i (by simpa using hi) (by simpa using hi') c)
  | bot => intro c; simp only [Value.shiftLft]; exact .bot
  | fnPtr hlen _ _ ih ihτ =>
      intro c
      simp only [Value.shiftLft]
      exact .fnPtr (by simpa using hlen) (fun i hi hi' => by
        simp only [List.getElem_map]
        exact ih i (by simpa using hi) (by simpa using hi') (c + 1)) (ihτ (c + 1))
  | symbolic => intro c; simp only [Value.shiftLft]; exact .symbolic
  | ifThenElse _ _ ih₀ ih₁ => intro c; simp only [Value.shiftLft]; exact .ifThenElse (ih₀ c) (ih₁ c)

theorem Value.LftDrop.closeLft {P : Lifetime → Prop} {βs : List Lifetime} {τ τ' : Value}
    (h : Value.LftDrop P τ τ') : ∀ k, Value.LftDrop P (τ.closeLft k βs) (τ'.closeLft k βs) := by
  induction h with
  | lit => intro k; simp only [Value.closeLft]; exact .lit
  | var => intro k; simp only [Value.closeLft]; exact .var
  | tuple hlen _ ih =>
      intro k
      simp only [Value.closeLft]
      exact .tuple (by simpa using hlen) (fun i hi hi' => by
        simp only [List.getElem_map]
        exact ih i (by simpa using hi) (by simpa using hi') k)
  | mutBorrow hα _ _ ihp ihc => intro k; simp only [Value.closeLft]; exact .mutBorrow hα.closeLft (ihp k) (ihc k)
  | shrBorrow hα _ ih => intro k; simp only [Value.closeLft]; exact .shrBorrow hα.closeLft (ih k)
  | mutLoan hα _ ih => intro k; simp only [Value.closeLft]; exact .mutLoan hα.closeLft (ih k)
  | shrLoan hα _ ih => intro k; simp only [Value.closeLft]; exact .shrLoan hα.closeLft (ih k)
  | resBorrow hα hβ _ _ ihp ihf =>
      intro k; simp only [Value.closeLft]; exact .resBorrow hα.closeLft hβ.closeLft (ihp k) (ihf k)
  | resLoan hα hβ _ _ _ ihp ihc ihf =>
      intro k; simp only [Value.closeLft]; exact .resLoan hα.closeLft hβ.closeLft (ihp k) (ihc k) (ihf k)
  | box _ ih => intro k; simp only [Value.closeLft]; exact .box (ih k)
  | adt hlenα hα hlen _ ih =>
      intro k
      simp only [Value.closeLft]
      exact .adt (by simpa using hlenα) (fun i hi hi' => by
          simp only [List.getElem_map]
          exact (hα i (by simpa using hi) (by simpa using hi')).closeLft)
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

/-! ### Callability survives dropping lifetimes -/

private theorem LftVar.Drop.liveOpt {P : Lifetime → Prop} {Γ' : LftCtx}
    (hP : ∀ a, P a → LftLive Γ' a) {a : Option Lifetime} {y : Option LftVar}
    (h : LftVar.Drop P (LftVar.ofOpt a) y) : ∃ b, y = LftVar.ofOpt b ∧ LftLiveOpt Γ' b := by
  rcases h with rfl | ⟨rfl, hP'⟩
  · exact ⟨none, rfl, trivial⟩
  · rcases a with _ | a
    · exact ⟨none, rfl, trivial⟩
    · exact ⟨some a, rfl, hP a (hP' a rfl)⟩

private theorem LftVar.Drop.liveOpt' {P : Lifetime → Prop} {Γ' : LftCtx}
    (hP : ∀ a, P a → LftLive Γ' a) {a : Option Lifetime} {y : Option LftVar}
    (h : LftVar.Drop P (a : Option LftVar) y) :
    ∃ b : Option Lifetime, y = (b : Option LftVar) ∧ LftLiveOpt Γ' b := by
  rcases a with _ | a
  · rcases h with rfl | ⟨rfl, -⟩
    · exact ⟨none, rfl, trivial⟩
    · exact ⟨none, rfl, trivial⟩
  · rcases h with rfl | ⟨rfl, hP'⟩
    · exact ⟨none, rfl, trivial⟩
    · exact ⟨some a, rfl, hP a (hP' a rfl)⟩

/-- **Callability survives dropping lifetimes to `∅`**, the kept lifetimes being
    live in the target context: the structure of the target is that of the
    callable source. -/
theorem Value.CallableAt.ofLftDrop {D : DeclCtx} {Δ : TyVarCtx} :
    ∀ (τ : Value) {Γ Γ' : LftCtx} {P : Lifetime → Prop} {τ' : Value},
      (∀ a, P a → LftLive Γ' a) → τ.CallableAt D Δ (live := LftLiveOpt) Γ →
      Value.LftDrop P τ τ' → τ'.CallableAt D Δ (live := LftLiveOpt) Γ' := by
  have hl : ∀ (ρ : Equiv.Perm Lifetime) Γ α, LftLiveOpt Γ α →
      LftLiveOpt (Γ.substLifetimes ρ) (α.map ρ) :=
    fun ρ _ _ h => (LftLiveOpt.substLifetimes_iff ρ).mpr h
  refine Value.induct_open ?lit ?var ?tuple ?mutBorrow ?shrBorrow ?mutLoan ?shrLoan ?resLoan
    ?resBorrow ?box ?adt ?cons ?bot ?fnPtr ?symbolic ?ifThenElse
  case lit => intro l Γ Γ' P τ' _ _ hd; cases hd; exact .lit rfl
  case var =>
    intro a Γ Γ' P τ' _ hc hd
    cases hd
    cases hc with
    | var he hv => exact .var he hv
    | _ => cases ‹_ = _›
  case tuple =>
    intro τs ih Γ Γ' P τ' hP hc hd
    cases hd with
    | tuple hlen h =>
        cases hc with
        | tuple he hcs =>
            cases he
            exact .tuple rfl (fun i hi => ih _ (List.getElem_mem (by omega)) hP
              (hcs i (by omega)) (h i (by omega) hi))
        | _ => cases ‹_ = _›
  case mutBorrow =>
    intro α τ_p τ_c ihp ihc Γ Γ' P τ' hP hc hd
    cases hc with
    | mutBorrow he hα hp hcc =>
        cases he
        cases hd with
        | mutBorrow hα' hdp hdc =>
            obtain ⟨b, rfl, hb⟩ := hα'.liveOpt' hP
            exact .mutBorrow rfl hb (ihp hP hp hdp) (ihc hP hcc hdc)
    | _ => cases ‹_ = _›
  case shrBorrow =>
    intro α τ ih Γ Γ' P τ' hP hc hd
    cases hc with
    | shrBorrow he hα hcc =>
        cases he
        cases hd with
        | shrBorrow hα' hd' =>
            obtain ⟨b, rfl, hb⟩ := hα'.liveOpt' hP
            exact .shrBorrow rfl hb (ih hP hcc hd')
    | _ => cases ‹_ = _›
  case mutLoan => intro α τ _ Γ Γ' P τ' _ hc _; cases hc <;> cases ‹_ = _›
  case shrLoan => intro α τ _ Γ Γ' P τ' _ hc _; cases hc <;> cases ‹_ = _›
  case resLoan => intro α τ_p τ_c β τ_f _ _ _ Γ Γ' P τ' _ hc _; cases hc <;> cases ‹_ = _›
  case resBorrow => intro α τ_p β τ_f _ _ Γ Γ' P τ' _ hc _; cases hc <;> cases ‹_ = _›
  case bot => intro τ _ Γ Γ' P τ' _ hc _; cases hc <;> cases ‹_ = _›
  case symbolic => intro s l Γ Γ' P τ' _ hc _; cases hc <;> cases ‹_ = _›
  case ifThenElse => intro s τ₀ τ₁ _ _ Γ Γ' P τ' _ hc _; cases hc <;> cases ‹_ = _›
  case box =>
    intro τ ih Γ Γ' P τ' hP hc hd
    cases hc with
    | box he hcc =>
        cases he
        cases hd with
        | box hd' => exact .box rfl (ih hP hcc hd')
    | _ => cases ‹_ = _›
  case adt =>
    intro T αs τs ih Γ Γ' P τ' hP hc hd
    cases hc with
    | @adt _ _ _ T_d αs₀ _ he hdecl hcl hαs hτs =>
        cases he
        cases hd with
        | adt hlenα hα hlen h =>
            rename_i αs' τs'
            have hlenα' : αs₀.length = αs'.length := by simpa using hlenα
            have hαs' : ∀ i (hi : i < αs'.length), ∃ b, αs'[i] = LftVar.ofOpt b ∧
                LftLiveOpt Γ' b := by
              intro i hi
              have := hα i (by simp; omega) hi
              simp only [List.getElem_map] at this
              exact this.liveOpt hP
            choose g hg hgl using hαs'
            have heq : αs' = (List.ofFn (fun i : Fin αs'.length => g i i.2)).map LftVar.ofOpt := by
              apply List.ext_getElem (by simp)
              intro i h₁ h₂
              simp only [List.getElem_map, List.getElem_ofFn]
              exact hg i h₁
            rw [heq]
            exact .adt rfl hdecl hcl (fun i hi => by
                simp only [List.getElem_ofFn]
                exact hgl i (by simpa using hi))
              (fun j hj => ih _ (List.getElem_mem (by omega)) hP (hτs j (by omega))
                (h j (by omega) hj))
    | _ => cases ‹_ = _›
  case cons =>
    intro T n τs υs _ ihυ Γ Γ' P τ' hP hc hd
    cases hc with
    | cons he hυs =>
        cases he
        cases hd with
        | cons hlen h =>
            exact .cons rfl (fun k hk => ihυ _ (List.getElem_mem (by omega)) hP
              (hυs k (by omega)) (h k (by omega) hk))
    | _ => cases ‹_ = _›
  case fnPtr =>
    intro n C τs τ _ _ ihop Γ Γ' P τ' hP hc hd
    cases hd with
    | @fnPtr _ _ C' _ τs' _ τ'' hlen h hτ =>
        obtain ⟨βs, hfr⟩ := Fresh.exists (Γ.lifetimes ∪ (Value.fnPtr n C τs τ).allLifetimes ∪
          (Γ'.lifetimes ∪ (Value.fnPtr n C' τs' τ'').allLifetimes)) n
        obtain ⟨hτs, hτb⟩ := hc.fnPtr_forall hl (hfr.mono Finset.subset_union_left)
        have hP' : ∀ a, (P a ∨ a ∈ βs) → LftLive (Γ'.addLives βs) a := by
          rintro a (ha | ha)
          · exact LftLive.addLives_iff.mpr (Or.inl (hP a ha))
          · exact LftLive.addLives_iff.mpr (Or.inr ha)
        exact .fnPtr rfl (hfr.mono Finset.subset_union_right)
          (fun k hk => (ihop 0 (βs.map some)).1 _ (List.getElem_mem (by omega)) hP'
            (hτs _ (List.getElem_mem (by omega))) ((h k (by omega) hk).openLft 0))
          ((ihop 0 (βs.map some)).2 hP' hτb (hτ.openLft 0))

/-! ### Instantiation and signatures -/

/-- Instantiating a declared type at dropped arguments drops its lifetimes. -/
theorem Value.lftDrop_substDecl {P : Lifetime → Prop} {T_d : TypeDecl} :
    ∀ (τ : Value) {αs αs' : List (Option LftVar)} {τs τs' : List Value},
      αs.length = αs'.length →
      (∀ i (hi : i < αs.length) (hi' : i < αs'.length), LftVar.Drop P αs[i] αs'[i]) →
      τs.length = τs'.length →
      (∀ i (hi : i < τs.length) (hi' : i < τs'.length), Value.LftDrop P τs[i] τs'[i]) →
      Value.LftDrop P (τ.substDecl T_d αs τs) (τ.substDecl T_d αs' τs') := by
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
  have hshiftτ : ∀ {τs τs' : List Value}, τs.length = τs'.length →
      (∀ i (hi : i < τs.length) (hi' : i < τs'.length), Value.LftDrop P τs[i] τs'[i]) →
      (∀ i (hi : i < (τs.map (Value.shiftLft 0)).length)
        (hi' : i < (τs'.map (Value.shiftLft 0)).length),
        Value.LftDrop P (τs.map (Value.shiftLft 0))[i] (τs'.map (Value.shiftLft 0))[i]) := by
    intro τs τs' hlen hτ i hi hi'
    simp only [List.getElem_map]
    exact (hτ i (by simpa using hi) (by simpa using hi')).shiftLft 0
  intro τ
  induction τ using Value.induct with
  | lit l => intros; simp only [Value.substDecl]; exact .lit
  | var a =>
      intro αs αs' τs τs' _ _ hlen hτ
      simp only [Value.substDecl, TypeDecl.tyArg]
      cases T_d.typeVars.findIdx? (fun c => c.name = a) with
      | none => exact .var
      | some j =>
          show Value.LftDrop P (τs[j]?.getD (.var a)) (τs'[j]?.getD (.var a))
          by_cases hj : j < τs.length
          · rw [List.getElem?_eq_getElem hj, List.getElem?_eq_getElem (by omega)]
            exact hτ j hj (by omega)
          · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
            exact .var
  | symbolic s l => intros; simp only [Value.substDecl]; exact .symbolic
  | tuple vs ih =>
      intro αs αs' τs τs' hlenα hα hlen hτ
      simp only [Value.substDecl]
      exact .tuple (by simp) (fun i hi hi' => by
        simp only [List.getElem_map]
        exact ih _ (List.getElem_mem (by simpa using hi)) hlenα hα hlen hτ)
  | mutBorrow α τ_p τ_c ihp ihc =>
      intro αs αs' τs τs' hlenα hα hlen hτ
      simp only [Value.substDecl]
      exact .mutBorrow (hlft hlenα hα α) (ihp hlenα hα hlen hτ) (ihc hlenα hα hlen hτ)
  | shrBorrow α τ ih =>
      intro αs αs' τs τs' hlenα hα hlen hτ
      simp only [Value.substDecl]
      exact .shrBorrow (hlft hlenα hα α) (ih hlenα hα hlen hτ)
  | mutLoan α τ ih =>
      intro αs αs' τs τs' hlenα hα hlen hτ
      simp only [Value.substDecl]
      exact .mutLoan (hlft hlenα hα α) (ih hlenα hα hlen hτ)
  | shrLoan α τ ih =>
      intro αs αs' τs τs' hlenα hα hlen hτ
      simp only [Value.substDecl]
      exact .shrLoan (hlft hlenα hα α) (ih hlenα hα hlen hτ)
  | resLoan α p c β f ihp ihc ihf =>
      intro αs αs' τs τs' hlenα hα hlen hτ
      simp only [Value.substDecl]
      exact .resLoan (hlft hlenα hα α) (hlft hlenα hα β) (ihp hlenα hα hlen hτ)
        (ihc hlenα hα hlen hτ) (ihf hlenα hα hlen hτ)
  | resBorrow α p β f ihp ihf =>
      intro αs αs' τs τs' hlenα hα hlen hτ
      simp only [Value.substDecl]
      exact .resBorrow (hlft hlenα hα α) (hlft hlenα hα β) (ihp hlenα hα hlen hτ)
        (ihf hlenα hα hlen hτ)
  | box τ ih =>
      intro αs αs' τs τs' hlenα hα hlen hτ
      simp only [Value.substDecl]
      exact .box (ih hlenα hα hlen hτ)
  | bot τ ih => intros; simp only [Value.substDecl]; exact .bot
  | adt U βs υs ih =>
      intro αs αs' τs τs' hlenα hα hlen hτ
      simp only [Value.substDecl]
      exact .adt (by simp) (fun i hi hi' => by
          simp only [List.getElem_map]
          exact hlft hlenα hα _)
        (by simp) (fun i hi hi' => by
          simp only [List.getElem_map]
          exact ih _ (List.getElem_mem (by simpa using hi)) hlenα hα hlen hτ)
  | cons U n υs ws ihυ ihw =>
      intro αs αs' τs τs' hlenα hα hlen hτ
      simp only [Value.substDecl]
      exact .cons (by simp) (fun i hi hi' => by
        simp only [List.getElem_map]
        exact ihw _ (List.getElem_mem (by simpa using hi)) hlenα hα hlen hτ)
  | fnPtr n C υs τ ihs ih =>
      intro αs αs' τs τs' hlenα hα hlen hτ
      simp only [Value.substDecl]
      have hlenα' : (αs.map (·.map (LftVar.shift 0))).length =
          (αs'.map (·.map (LftVar.shift 0))).length := by simpa using hlenα
      have hlen' : (τs.map (Value.shiftLft 0)).length = (τs'.map (Value.shiftLft 0)).length := by
        simpa using hlen
      exact .fnPtr (by simp) (fun i hi hi' => by
          simp only [List.getElem_map]
          exact ihs _ (List.getElem_mem (by simpa using hi)) hlenα' (hshiftα hlenα hα) hlen'
            (hshiftτ hlen hτ))
        (ih hlenα' (hshiftα hlenα hα) hlen' (hshiftτ hlen hτ))
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro αs αs' τs τs' hlenα hα hlen hτ
      simp only [Value.substDecl]
      exact .ifThenElse (ih₀ hlenα hα hlen hτ) (ih₁ hlenα hα hlen hτ)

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
    {κs κs' : List (Option Lifetime)} {τs τs' : List Value}
    (hlenκ : κs.length = κs'.length)
    (hκ : ∀ i (hi : i < κs.length) (hi' : i < κs'.length), LftOptDrop P κs[i] κs'[i])
    (hlen : τs.length = τs'.length)
    (hτ : ∀ i (hi : i < τs.length) (hi' : i < τs'.length), Value.LftDrop P τs[i] τs'[i]) :
    Value.LftDrop P (f_d.sig βs κs τs) (f_d.sig βs κs' τs') := by
  have hα : ∀ i (hi : i < (κs.map LftVar.ofOpt).length)
      (hi' : i < (κs'.map LftVar.ofOpt).length),
      LftVar.Drop P (κs.map LftVar.ofOpt)[i] (κs'.map LftVar.ofOpt)[i] := by
    intro i hi hi'
    simp only [List.getElem_map]
    exact (hκ i (by simpa using hi) (by simpa using hi')).ofOpt
  have hlenα : (κs.map LftVar.ofOpt).length = (κs'.map LftVar.ofOpt).length := by
    simpa using hlenκ
  simp only [FunDecl.sig]
  exact .fnPtr (by simp) (fun i hi hi' => by
      simp only [List.getElem_map]
      exact (Value.lftDrop_substDecl _ hlenα hα hlen hτ).closeLft 0)
    ((Value.lftDrop_substDecl _ hlenα hα hlen hτ).closeLft 0)

/-! ### Lifetime maps that drop lifetimes -/

/-- A lifetime map sending each lifetime to itself or to `∅` drops lifetimes
    (outside the layout annotations). -/
theorem Value.lftDrop_mapOptNoLayout {P : Lifetime → Prop} {g g' : Option Lifetime → Option Lifetime}
    (hg : ∀ o, LftOptDrop P (g o) (g' o)) :
    ∀ τ : Value, Value.LftDrop P (τ.mapOptLifetimesNoLayout g) (τ.mapOptLifetimesNoLayout g') := by
  have hv : ∀ x : Option LftVar, LftVar.Drop P (LftVar.mapFree g x) (LftVar.mapFree g' x) := by
    intro x
    rcases x with _ | (a | b)
    · exact (hg none).ofOpt
    · exact (hg (some a)).ofOpt
    · exact LftVar.Drop.refl_bound b
  intro τ
  induction τ using Value.induct with
  | lit l => simp only [Value.mapOptLifetimesNoLayout]; exact .lit
  | var a => simp only [Value.mapOptLifetimesNoLayout]; exact .var
  | symbolic s l => simp only [Value.mapOptLifetimesNoLayout]; exact .symbolic
  | tuple vs ih =>
      simp only [Value.mapOptLifetimesNoLayout]
      exact .tuple (by simp) (fun i hi hi' => by
        simp only [List.getElem_map]
        exact ih _ (List.getElem_mem (by simpa using hi)))
  | mutBorrow α τ_p τ_c ihp ihc =>
      simp only [Value.mapOptLifetimesNoLayout]; exact .mutBorrow (hv α) ihp ihc
  | shrBorrow α τ ih =>
      simp only [Value.mapOptLifetimesNoLayout]; exact .shrBorrow (hv α) ih
  | mutLoan α τ ih =>
      simp only [Value.mapOptLifetimesNoLayout]; exact .mutLoan (hv α) ih
  | shrLoan α τ ih =>
      simp only [Value.mapOptLifetimesNoLayout]; exact .shrLoan (hv α) ih
  | resLoan α p c β f ihp ihc ihf =>
      simp only [Value.mapOptLifetimesNoLayout]; exact .resLoan (hv α) (hv β) ihp ihc ihf
  | resBorrow α p β f ihp ihf =>
      simp only [Value.mapOptLifetimesNoLayout]; exact .resBorrow (hv α) (hv β) ihp ihf
  | box τ ih =>
      simp only [Value.mapOptLifetimesNoLayout]; exact .box ih
  | bot τ ih => simp only [Value.mapOptLifetimesNoLayout]; exact .bot
  | adt T αs τs ih =>
      simp only [Value.mapOptLifetimesNoLayout]
      exact .adt (by simp) (fun i hi hi' => by
          simp only [List.getElem_map]
          exact hv _)
        (by simp) (fun i hi hi' => by
          simp only [List.getElem_map]
          exact ih _ (List.getElem_mem (by simpa using hi)))
  | cons T n τs υs ihτ ihυ =>
      simp only [Value.mapOptLifetimesNoLayout]
      exact .cons (by simp) (fun i hi hi' => by
        simp only [List.getElem_map]
        exact ihυ _ (List.getElem_mem (by simpa using hi)))
  | fnPtr n C τs τ ihs ih =>
      simp only [Value.mapOptLifetimesNoLayout]
      exact .fnPtr (by simp) (fun i hi hi' => by
        simp only [List.getElem_map]
        exact ihs _ (List.getElem_mem (by simpa using hi))) ih
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      simp only [Value.mapOptLifetimesNoLayout]; exact .ifThenElse ih₀ ih₁

/-- A lifetime map that only keeps or drops lifetimes introduces no lifetime. -/
theorem Value.not_mem_allLifetimes_mapOptNoLayout {g : Option Lifetime → Option Lifetime}
    {x : Lifetime} (hg : ∀ o, g o = some x → o = some x) (τ : Value) (h : x ∉ τ.allLifetimes) :
    x ∉ (τ.mapOptLifetimesNoLayout g).allLifetimes := by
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
  have hlist : ∀ (τs : List Value), (∀ τ ∈ τs, x ∉ τ.allLifetimes →
      x ∉ (τ.mapOptLifetimesNoLayout g).allLifetimes) →
      x ∉ τs.foldl (fun acc τ => acc ∪ τ.allLifetimes) ∅ →
      x ∉ (τs.map (Value.mapOptLifetimesNoLayout g)).foldl (fun acc τ => acc ∪ τ.allLifetimes) ∅ := by
    intro τs ih h hx
    obtain ⟨τ, hτ, hxτ⟩ := (Values.mem_foldl_allLifetimes_iff.mp hx).resolve_left
      (Finset.notMem_empty x)
    obtain ⟨τ₀, hτ₀, rfl⟩ := List.mem_map.mp hτ
    exact ih τ₀ hτ₀ (fun h' => h (Values.mem_foldl_allLifetimes_iff.mpr (Or.inr ⟨τ₀, hτ₀, h'⟩)))
      hxτ
  induction τ using Value.induct with
  | lit | var | symbolic => simp [Value.mapOptLifetimesNoLayout, Value.allLifetimes]
  | tuple τs ih =>
      simp only [Value.mapOptLifetimesNoLayout, Value.allLifetimes] at h ⊢; exact hlist τs ih h
  | mutBorrow α p c ihp ihc =>
      simp only [Value.mapOptLifetimesNoLayout, Value.allLifetimes, Finset.mem_union,
        not_or] at h ⊢
      exact ⟨⟨hv α h.1.1, ihp h.1.2⟩, ihc h.2⟩
  | shrBorrow α τ ih =>
      simp only [Value.mapOptLifetimesNoLayout, Value.allLifetimes, Finset.mem_union,
        not_or] at h ⊢
      exact ⟨hv α h.1, ih h.2⟩
  | mutLoan α τ ih =>
      simp only [Value.mapOptLifetimesNoLayout, Value.allLifetimes, Finset.mem_union,
        not_or] at h ⊢
      exact ⟨hv α h.1, ih h.2⟩
  | shrLoan α τ ih =>
      simp only [Value.mapOptLifetimesNoLayout, Value.allLifetimes, Finset.mem_union,
        not_or] at h ⊢
      exact ⟨hv α h.1, ih h.2⟩
  | resLoan α p c β f ihp ihc ihf =>
      simp only [Value.mapOptLifetimesNoLayout, Value.allLifetimes, Finset.mem_union,
        not_or] at h ⊢
      exact ⟨⟨⟨⟨hv α h.1.1.1.1, ihp h.1.1.1.2⟩, ihc h.1.1.2⟩, hv β h.1.2⟩, ihf h.2⟩
  | resBorrow α p β f ihp ihf =>
      simp only [Value.mapOptLifetimesNoLayout, Value.allLifetimes, Finset.mem_union,
        not_or] at h ⊢
      exact ⟨⟨⟨hv α h.1.1.1, ihp h.1.1.2⟩, hv β h.1.2⟩, ihf h.2⟩
  | box τ ih =>
      simp only [Value.mapOptLifetimesNoLayout, Value.allLifetimes] at h ⊢; exact ih h
  | bot τ ih => simp only [Value.mapOptLifetimesNoLayout, Value.allLifetimes] at h ⊢; exact h
  | adt T αs τs ih =>
      simp only [Value.mapOptLifetimesNoLayout, Value.allLifetimes, Finset.mem_union,
        not_or] at h ⊢
      refine ⟨fun hm => ?_, hlist τs ih h.2⟩
      simp only [List.mem_toFinset, List.mem_flatMap, List.mem_map] at hm
      obtain ⟨_, ⟨a, ha, rfl⟩, hm⟩ := hm
      refine hv a (fun h' => h.1 ?_) (by simpa [LftVar.freeLifetimes] using hm)
      simp only [List.mem_toFinset, List.mem_flatMap]
      exact ⟨a, ha, by simpa [LftVar.freeLifetimes] using h'⟩
  | cons T n τs υs ihτ ihυ =>
      simp only [Value.mapOptLifetimesNoLayout, Value.allLifetimes, Finset.mem_union,
        not_or] at h ⊢
      exact ⟨h.1, hlist υs ihυ h.2⟩
  | fnPtr n C τs τ ihs ih =>
      simp only [Value.mapOptLifetimesNoLayout, Value.allLifetimes, Finset.mem_union,
        not_or] at h ⊢
      exact ⟨⟨hC C h.1.1, hlist τs ihs h.1.2⟩, ih h.2⟩
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      simp only [Value.mapOptLifetimesNoLayout, Value.allLifetimes, Finset.mem_union,
        not_or] at h ⊢
      exact ⟨ih₀ h.1, ih₁ h.2⟩

end BorrowCheck.BC

end
