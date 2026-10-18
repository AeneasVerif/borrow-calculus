/-
  BorrowCheck.LLBCA.Proofs.EmptyInst — `γ`-instances of a type
  (`τ' ∈ {∅ ↦ γ}^?(τ)`, `EmptyInst`): lifetime-map transport.
-/
module

public import BorrowCheck.LLBCA.TypeVariable
public import BorrowCheck.BC.Proofs.LftMapTransport

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftVar)

/-! The `γ`-instances of a type (`EmptyInst`), moved from the definition layer
    (`LLBCA/TypeVariable.lean`) by WP6: the rules now use `Value.collapse` (R4/R5). -/

/-- An endpoint of a function-pointer constraint of a `γ`-instance: the endpoint
    `β` is `α`, or `α` is `∅` and `β` is `γ` (`doc/Proofs/llbca.typ`,
    `Eval-CallPtr-Body-Return`). -/
def EmptyInstLft (γ : BC.Lifetime) (α β : Option BC.LftVar) : Prop :=
  β = α ∨ (α = none ∧ β = some (.free γ))

mutual
/-- `τ' ∈ {∅ ↦ γ}^?(τ)`: `τ'` is a `γ`-instance of `τ` (`doc/Proofs/llbca.typ`,
    `Eval-CallPtr-Body-Return` before R4/R5; superseded by `Value.collapse`). Every occurrence of `∅` in `τ` is replaced
    with `γ`, except that an endpoint `∅` of a constraint of a function-pointer
    type may also be kept; the layout annotations (the type of a bottom, the
    type arguments of a constructor application) are only equal up to
    lifetimes. Bound lifetimes are unchanged. -/
def EmptyInst (γ : BC.Lifetime) : BC.Value → BC.Value → Prop
  | .lit l, .lit l' => l' = l
  | .var a, .var a' => a' = a
  | .tuple τs, .tuple τs' => EmptyInsts γ τs τs'
  | .mutBorrow α τ_p τ_c, .mutBorrow α' τ_p' τ_c' =>
      α' = BC.LftVar.mapFree (fun α => some (BC.Lifetime.substEmpty γ α)) α ∧
        EmptyInst γ τ_p τ_p' ∧ EmptyInst γ τ_c τ_c'
  | .shrBorrow α τ, .shrBorrow α' τ' =>
      α' = BC.LftVar.mapFree (fun α => some (BC.Lifetime.substEmpty γ α)) α ∧
        EmptyInst γ τ τ'
  | .mutLoan α τ, .mutLoan α' τ' =>
      α' = BC.LftVar.mapFree (fun α => some (BC.Lifetime.substEmpty γ α)) α ∧
        EmptyInst γ τ τ'
  | .shrLoan α τ, .shrLoan α' τ' =>
      α' = BC.LftVar.mapFree (fun α => some (BC.Lifetime.substEmpty γ α)) α ∧
        EmptyInst γ τ τ'
  | .resBorrow α τ_p β τ_f, .resBorrow α' τ_p' β' τ_f' =>
      α' = BC.LftVar.mapFree (fun α => some (BC.Lifetime.substEmpty γ α)) α ∧
        β' = BC.LftVar.mapFree (fun α => some (BC.Lifetime.substEmpty γ α)) β ∧
        EmptyInst γ τ_p τ_p' ∧ EmptyInst γ τ_f τ_f'
  | .resLoan α τ_p τ_c β τ_f, .resLoan α' τ_p' τ_c' β' τ_f' =>
      α' = BC.LftVar.mapFree (fun α => some (BC.Lifetime.substEmpty γ α)) α ∧
        β' = BC.LftVar.mapFree (fun α => some (BC.Lifetime.substEmpty γ α)) β ∧
        EmptyInst γ τ_p τ_p' ∧ EmptyInst γ τ_c τ_c' ∧ EmptyInst γ τ_f τ_f'
  | .box τ, .box τ' => EmptyInst γ τ τ'
  | .adt T αs τs, .adt T' αs' τs' =>
      T' = T ∧ αs' = αs.map (BC.LftVar.mapFree (fun α => some (BC.Lifetime.substEmpty γ α))) ∧
        EmptyInsts γ τs τs'
  | .cons T n τs υs, .cons T' n' τs' υs' =>
      T' = T ∧ n' = n ∧ τs'.map BC.Value.eraseLifetimes = τs.map BC.Value.eraseLifetimes ∧
        EmptyInsts γ υs υs'
  | .bot τ, .bot τ' => τ'.eraseLifetimes = τ.eraseLifetimes
  | .fnPtr n C τs τ, .fnPtr n' C' τs' τ' =>
      n' = n ∧
        List.Forall₂ (fun c c' => EmptyInstLft γ c.shorter c'.shorter ∧
          EmptyInstLft γ c.longer c'.longer) C C' ∧
        EmptyInsts γ τs τs' ∧ EmptyInst γ τ τ'
  | .symbolic s l, .symbolic s' l' => s' = s ∧ l' = l
  | .ifThenElse s τ₀ τ₁, .ifThenElse s' τ₀' τ₁' =>
      s' = s ∧ EmptyInst γ τ₀ τ₀' ∧ EmptyInst γ τ₁ τ₁'
  | _, _ => False

/-- `EmptyInst` pointwise on lists of the same length. -/
def EmptyInsts (γ : BC.Lifetime) : List BC.Value → List BC.Value → Prop
  | [], [] => True
  | τ :: τs, τ' :: τs' => EmptyInst γ τ τ' ∧ EmptyInsts γ τs τs'
  | _, _ => False
end

/-- The `∅ ↦ γ` map on the lifetimes of a type: the action of `EmptyInst` at the
    lifetime positions outside function-pointer constraints. -/
abbrev substEmptyLft (γ : BC.Lifetime) : Option LftVar → Option LftVar :=
  LftVar.mapFree (fun α => some (BC.Lifetime.substEmpty γ α))

theorem EmptyInsts_iff {γ : BC.Lifetime} :
    ∀ {τs τs' : List BC.Value}, EmptyInsts γ τs τs' ↔ List.Forall₂ (EmptyInst γ) τs τs'
  | [], [] => by simp [EmptyInsts]
  | [], _ :: _ => by simp [EmptyInsts]
  | _ :: _, [] => by simp [EmptyInsts]
  | τ :: τs, τ' :: τs' => by
      simp only [EmptyInsts, List.forall₂_cons]
      exact and_congr_right (fun _ => EmptyInsts_iff)

/-- `Value.LftsSat` is monotone in the property. -/
theorem lftsSat_mono {P Q : Option LftVar → Prop} (hPQ : ∀ α, P α → Q α) :
    ∀ {τ : BC.Value}, τ.LftsSat P → τ.LftsSat Q := by
  intro τ
  induction τ using BC.Value.induct with
  | lit | var | symbolic | bot => intro _; trivial
  | tuple τs ih =>
      intro h
      rw [BC.Value.LftsSat, BC.Values.lftsSat_iff] at h ⊢
      exact fun τ hτ => ih τ hτ (h τ hτ)
  | mutBorrow α τ_p τ_c ihp ihc =>
      intro h
      exact ⟨hPQ α h.1, ihp h.2.1, ihc h.2.2⟩
  | shrBorrow α τ ih => intro h; exact ⟨hPQ α h.1, ih h.2⟩
  | mutLoan α τ ih => intro h; exact ⟨hPQ α h.1, ih h.2⟩
  | shrLoan α τ ih => intro h; exact ⟨hPQ α h.1, ih h.2⟩
  | resBorrow α τ_p β τ_f ihp ihf =>
      intro h
      exact ⟨hPQ α h.1, hPQ β h.2.1, ihp h.2.2.1, ihf h.2.2.2⟩
  | resLoan α τ_p τ_c β τ_f ihp ihc ihf =>
      intro h
      exact ⟨hPQ α h.1, hPQ β h.2.1, ihp h.2.2.1, ihc h.2.2.2.1, ihf h.2.2.2.2⟩
  | box τ ih => intro h; exact ih h
  | adt T αs τs ih =>
      intro h
      rw [BC.Value.LftsSat, BC.Values.lftsSat_iff] at h ⊢
      exact ⟨fun α hα => hPQ α (h.1 α hα), fun τ hτ => ih τ hτ (h.2 τ hτ)⟩
  | cons T n τs υs _ ihυ =>
      intro h
      rw [BC.Value.LftsSat, BC.Values.lftsSat_iff] at h ⊢
      exact fun υ hυ => ihυ υ hυ (h υ hυ)
  | fnPtr n C τs τ ihs ih =>
      intro h
      rw [BC.Value.LftsSat, BC.Values.lftsSat_iff] at h ⊢
      exact ⟨fun a ha => hPQ _ (h.1 a ha), fun τ hτ => ihs τ hτ (h.2.1 τ hτ), ih h.2.2⟩
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro h
      exact ⟨ih₀ h.1, ih₁ h.2⟩

/-- Pointwise transport of `EmptyInsts` along two maps. -/
private theorem EmptyInsts.map {γ₁ γ : BC.Lifetime} {F G : BC.Value → BC.Value}
    {τs τs' : List BC.Value}
    (ih : ∀ τ ∈ τs, ∀ τ', EmptyInst γ₁ τ τ' → EmptyInst γ (F τ) (G τ'))
    (h : EmptyInsts γ₁ τs τs') : EmptyInsts γ (τs.map F) (τs'.map G) := by
  rw [EmptyInsts_iff] at h ⊢
  rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
  induction h with
  | nil => exact .nil
  | cons hr _ ihs =>
      exact .cons (ih _ List.mem_cons_self _ hr)
        (ihs (fun τ hτ => ih τ (List.mem_cons_of_mem _ hτ)))

/-- Erasing the lifetimes of a lifetime image. -/
theorem eraseLifetimes_mapOpt (f : Option BC.Lifetime → Option BC.Lifetime) (τ : BC.Value) :
    (τ.mapOptLifetimes f).eraseLifetimes = τ.eraseLifetimes := by
  simp only [BC.Value.eraseLifetimes, BC.Value.mapOptLifetimes_comp]

/-- **`γ`-instances along lifetime maps.** If `τ'` is a `γ₁`-instance of `τ`,
    then the image of `τ'` by `m` is a `γ`-instance of the image of `τ` by `g`
    outside its layout annotations followed by `t`, provided the maps agree on
    the lifetimes of `τ` (those satisfying `P`, and `∅` in constraints): at a
    lifetime position outside constraints (`hty`), and at a constraint endpoint
    (`hcon`), where the choice of keeping `∅` is transported. -/
theorem EmptyInst.mapOpt {γ₁ γ : BC.Lifetime} {P : Option LftVar → Prop}
    {g t m : Option BC.Lifetime → Option BC.Lifetime}
    (hty : ∀ α, P α → LftVar.mapFree m (substEmptyLft γ₁ α) =
      substEmptyLft γ (LftVar.mapFree t (LftVar.mapFree g α)))
    (hcon : ∀ α e, (α = none ∨ ∃ a, α = some (.free a) ∧ P α) → EmptyInstLft γ₁ α e →
      EmptyInstLft γ (LftVar.mapFree t (LftVar.mapFree g α)) (LftVar.mapFree m e)) :
    ∀ (τ τ' : BC.Value), τ.LftsSat P → EmptyInst γ₁ τ τ' →
      EmptyInst γ ((τ.mapOptLifetimesNoLayout g).mapOptLifetimes t) (τ'.mapOptLifetimes m) := by
  intro τ
  induction τ using BC.Value.induct with
  | lit l =>
      intro τ' _ h
      cases τ' with
      | lit l' =>
          simp only [BC.Value.mapOptLifetimesNoLayout, BC.Value.mapOptLifetimes, EmptyInst]
          exact h
      | _ => exact h.elim
  | var a =>
      intro τ' _ h
      cases τ' with
      | var a' =>
          simp only [BC.Value.mapOptLifetimesNoLayout, BC.Value.mapOptLifetimes, EmptyInst]
          exact h
      | _ => exact h.elim
  | symbolic s l =>
      intro τ' _ h
      cases τ' with
      | symbolic s' l' =>
          simp only [BC.Value.mapOptLifetimesNoLayout, BC.Value.mapOptLifetimes, EmptyInst]
          exact h
      | _ => exact h.elim
  | tuple τs ih =>
      intro τ' hP h
      rw [BC.Value.LftsSat, BC.Values.lftsSat_iff] at hP
      cases τ' with
      | tuple τs' =>
          simp only [BC.Value.mapOptLifetimesNoLayout, BC.Value.mapOptLifetimes, List.map_map]
          exact EmptyInsts.map (fun τ hτ τ' hr => ih τ hτ τ' (hP τ hτ) hr) h
      | _ => exact h.elim
  | mutBorrow α τ_p τ_c ihp ihc =>
      intro τ' hP h
      cases τ' with
      | mutBorrow α' τ_p' τ_c' =>
          obtain ⟨rfl, hp, hc⟩ := h
          simp only [BC.Value.mapOptLifetimesNoLayout, BC.Value.mapOptLifetimes, EmptyInst]
          exact ⟨hty α hP.1, ihp τ_p' hP.2.1 hp, ihc τ_c' hP.2.2 hc⟩
      | _ => exact h.elim
  | shrBorrow α τ ih =>
      intro τ' hP h
      cases τ' with
      | shrBorrow α' τ' =>
          obtain ⟨rfl, h⟩ := h
          simp only [BC.Value.mapOptLifetimesNoLayout, BC.Value.mapOptLifetimes, EmptyInst]
          exact ⟨hty α hP.1, ih τ' hP.2 h⟩
      | _ => exact h.elim
  | mutLoan α τ ih =>
      intro τ' hP h
      cases τ' with
      | mutLoan α' τ' =>
          obtain ⟨rfl, h⟩ := h
          simp only [BC.Value.mapOptLifetimesNoLayout, BC.Value.mapOptLifetimes, EmptyInst]
          exact ⟨hty α hP.1, ih τ' hP.2 h⟩
      | _ => exact h.elim
  | shrLoan α τ ih =>
      intro τ' hP h
      cases τ' with
      | shrLoan α' τ' =>
          obtain ⟨rfl, h⟩ := h
          simp only [BC.Value.mapOptLifetimesNoLayout, BC.Value.mapOptLifetimes, EmptyInst]
          exact ⟨hty α hP.1, ih τ' hP.2 h⟩
      | _ => exact h.elim
  | resBorrow α τ_p β τ_f ihp ihf =>
      intro τ' hP h
      cases τ' with
      | resBorrow α' τ_p' β' τ_f' =>
          obtain ⟨rfl, rfl, hp, hf⟩ := h
          simp only [BC.Value.mapOptLifetimesNoLayout, BC.Value.mapOptLifetimes, EmptyInst]
          exact ⟨hty α hP.1, hty β hP.2.1, ihp τ_p' hP.2.2.1 hp,
            ihf τ_f' hP.2.2.2 hf⟩
      | _ => exact h.elim
  | resLoan α τ_p τ_c β τ_f ihp ihc ihf =>
      intro τ' hP h
      cases τ' with
      | resLoan α' τ_p' τ_c' β' τ_f' =>
          obtain ⟨rfl, rfl, hp, hc, hf⟩ := h
          simp only [BC.Value.mapOptLifetimesNoLayout, BC.Value.mapOptLifetimes, EmptyInst]
          exact ⟨hty α hP.1, hty β hP.2.1, ihp τ_p' hP.2.2.1 hp,
            ihc τ_c' hP.2.2.2.1 hc, ihf τ_f' hP.2.2.2.2 hf⟩
      | _ => exact h.elim
  | box τ ih =>
      intro τ' hP h
      cases τ' with
      | box τ' =>
          simp only [BC.Value.mapOptLifetimesNoLayout, BC.Value.mapOptLifetimes, EmptyInst]
          exact ih τ' hP h
      | _ => exact h.elim
  | adt T αs τs ih =>
      intro τ' hP h
      rw [BC.Value.LftsSat, BC.Values.lftsSat_iff] at hP
      cases τ' with
      | adt T' αs' τs' =>
          obtain ⟨rfl, rfl, hs⟩ := h
          simp only [BC.Value.mapOptLifetimesNoLayout, BC.Value.mapOptLifetimes, List.map_map]
          refine ⟨rfl, ?_, EmptyInsts.map (fun τ hτ τ' hr => ih τ hτ τ' (hP.2 τ hτ) hr) hs⟩
          rw [List.map_map]
          exact List.map_congr_left (fun α hα => hty α (hP.1 α hα))
      | _ => exact h.elim
  | cons T n τs υs _ ihυ =>
      intro τ' hP h
      rw [BC.Value.LftsSat, BC.Values.lftsSat_iff] at hP
      cases τ' with
      | cons T' n' τs' υs' =>
          obtain ⟨rfl, rfl, hτs, hυs⟩ := h
          simp only [BC.Value.mapOptLifetimesNoLayout, BC.Value.mapOptLifetimes, List.map_map]
          refine ⟨rfl, rfl, ?_, EmptyInsts.map (fun υ hυ υ' hr => ihυ υ hυ υ' (hP υ hυ) hr) hυs⟩
          simp only [List.map_map, Function.comp_def, eraseLifetimes_mapOpt]
          exact hτs
      | _ => exact h.elim
  | bot τ _ =>
      intro τ' _ h
      cases τ' with
      | bot τ' =>
          simp only [BC.Value.mapOptLifetimesNoLayout, BC.Value.mapOptLifetimes]
          show (τ'.mapOptLifetimes m).eraseLifetimes = (τ.mapOptLifetimes t).eraseLifetimes
          rw [eraseLifetimes_mapOpt, eraseLifetimes_mapOpt]
          exact h
      | _ => exact h.elim
  | fnPtr n C τs τ ihs ih =>
      intro τ' hP h
      rw [BC.Value.LftsSat, BC.Values.lftsSat_iff] at hP
      cases τ' with
      | fnPtr n' C' τs' τ' =>
          obtain ⟨rfl, hC, hs, h⟩ := h
          simp only [BC.Value.mapOptLifetimesNoLayout, BC.Value.mapOptLifetimes, List.map_map]
          refine ⟨rfl, ?_, EmptyInsts.map (fun τ hτ τ' hr => ihs τ hτ τ' (hP.2.1 τ hτ) hr) hs,
            ih τ' hP.2.2 h⟩
          have hend : ∀ c ∈ C, ∀ e e', (e = c.shorter ∨ e = c.longer) → EmptyInstLft γ₁ e e' →
              EmptyInstLft γ (LftVar.mapFree t (LftVar.mapFree g e)) (LftVar.mapFree m e') := by
            intro c hc e e' he hr
            rcases e with _ | (a | b)
            · exact hcon none e' (Or.inl rfl) hr
            · refine hcon _ e' (Or.inr ⟨a, rfl, hP.1 a ?_⟩) hr
              refine BC.LftVarConstraint.mem_lifetimes_iff.mpr ⟨c, hc, ?_⟩
              rcases he with he | he
              · exact Or.inl (BC.LftVar.mem_freeLifetimes.mpr he.symm)
              · exact Or.inr (BC.LftVar.mem_freeLifetimes.mpr he.symm)
            · rcases hr with rfl | ⟨hn, _⟩
              · exact Or.inl rfl
              · exact absurd hn (Option.some_ne_none _)
          simp only [BC.LftVarConstraint.mapFree, List.forall₂_map_left_iff,
            List.forall₂_map_right_iff]
          clear ihs ih hs h hP
          induction hC with
          | nil => exact .nil
          | @cons c c' C C' hcc _ ihC =>
              refine .cons ⟨hend c List.mem_cons_self _ _ (Or.inl rfl) hcc.1,
                hend c List.mem_cons_self _ _ (Or.inr rfl) hcc.2⟩ (ihC ?_)
              exact fun c hc => hend c (List.mem_cons_of_mem _ hc)
      | _ => exact h.elim
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro τ' hP h
      cases τ' with
      | ifThenElse s' τ₀' τ₁' =>
          obtain ⟨rfl, h₀, h₁⟩ := h
          simp only [BC.Value.mapOptLifetimesNoLayout, BC.Value.mapOptLifetimes, EmptyInst]
          exact ⟨trivial, ih₀ τ₀' hP.1 h₀, ih₁ τ₁' hP.2 h₁⟩
      | _ => exact h.elim

/-- Every element of the right list of `Forall₂` is related to an element of
    the left list. -/
theorem forall₂_exists_left {α β : Type} {R : α → β → Prop} {l : List α} {l' : List β}
    (h : List.Forall₂ R l l') : ∀ b ∈ l', ∃ a ∈ l, R a b := by
  induction h with
  | nil => intro b hb; simp at hb
  | @cons a b l l' hab _ ih =>
      intro b' hb'
      rcases List.mem_cons.mp hb' with rfl | hb'
      · exact ⟨a, List.mem_cons_self, hab⟩
      · obtain ⟨a', ha', hr⟩ := ih b' hb'
        exact ⟨a', List.mem_cons_of_mem _ ha', hr⟩

/-- A property of the elements of the right list of `EmptyInsts`. -/
private theorem EmptyInsts.forall_right {γ : BC.Lifetime} {S : BC.Value → Prop}
    {τs τs' : List BC.Value} (ih : ∀ τ ∈ τs, ∀ τ', EmptyInst γ τ τ' → S τ')
    (h : EmptyInsts γ τs τs') : ∀ τ' ∈ τs', S τ' := by
  intro τ' hτ'
  obtain ⟨τ, hτ, hr⟩ := forall₂_exists_left (EmptyInsts_iff.mp h) τ' hτ'
  exact ih τ hτ τ' hr

/-- **The lifetimes of a `γ`-instance.** A property `P` of the lifetimes of `τ`
    (outside its layout annotations) becomes a property `Q` of those of a
    `γ`-instance: at a lifetime position outside constraints the lifetime is
    `{∅ ↦ γ}(α)`; a constraint endpoint is kept, or is `γ` in place of `∅`. -/
theorem EmptyInst.lftsSat {γ : BC.Lifetime} {P Q : Option LftVar → Prop}
    (hty : ∀ α, P α → Q (substEmptyLft γ α))
    (hcon : ∀ a, P (some (.free a)) → Q (some (.free a)))
    (hγ : Q (some (.free γ))) :
    ∀ (τ τ' : BC.Value), τ.LftsSat P → EmptyInst γ τ τ' → τ'.LftsSat Q := by
  intro τ
  induction τ using BC.Value.induct with
  | lit l =>
      intro τ' _ h
      cases τ' with
      | lit l' => trivial
      | _ => exact h.elim
  | var a =>
      intro τ' _ h
      cases τ' with
      | var a' => trivial
      | _ => exact h.elim
  | symbolic s l =>
      intro τ' _ h
      cases τ' with
      | symbolic s' l' => trivial
      | _ => exact h.elim
  | tuple τs ih =>
      intro τ' hP h
      rw [BC.Value.LftsSat, BC.Values.lftsSat_iff] at hP
      cases τ' with
      | tuple τs' =>
          rw [BC.Value.LftsSat, BC.Values.lftsSat_iff]
          exact EmptyInsts.forall_right (fun τ hτ τ' hr => ih τ hτ τ' (hP τ hτ) hr) h
      | _ => exact h.elim
  | mutBorrow α τ_p τ_c ihp ihc =>
      intro τ' hP h
      cases τ' with
      | mutBorrow α' τ_p' τ_c' =>
          obtain ⟨rfl, hp, hc⟩ := h
          exact ⟨hty α hP.1, ihp τ_p' hP.2.1 hp, ihc τ_c' hP.2.2 hc⟩
      | _ => exact h.elim
  | shrBorrow α τ ih =>
      intro τ' hP h
      cases τ' with
      | shrBorrow α' τ' =>
          obtain ⟨rfl, h⟩ := h
          exact ⟨hty α hP.1, ih τ' hP.2 h⟩
      | _ => exact h.elim
  | mutLoan α τ ih =>
      intro τ' hP h
      cases τ' with
      | mutLoan α' τ' =>
          obtain ⟨rfl, h⟩ := h
          exact ⟨hty α hP.1, ih τ' hP.2 h⟩
      | _ => exact h.elim
  | shrLoan α τ ih =>
      intro τ' hP h
      cases τ' with
      | shrLoan α' τ' =>
          obtain ⟨rfl, h⟩ := h
          exact ⟨hty α hP.1, ih τ' hP.2 h⟩
      | _ => exact h.elim
  | resBorrow α τ_p β τ_f ihp ihf =>
      intro τ' hP h
      cases τ' with
      | resBorrow α' τ_p' β' τ_f' =>
          obtain ⟨rfl, rfl, hp, hf⟩ := h
          exact ⟨hty α hP.1, hty β hP.2.1, ihp τ_p' hP.2.2.1 hp, ihf τ_f' hP.2.2.2 hf⟩
      | _ => exact h.elim
  | resLoan α τ_p τ_c β τ_f ihp ihc ihf =>
      intro τ' hP h
      cases τ' with
      | resLoan α' τ_p' τ_c' β' τ_f' =>
          obtain ⟨rfl, rfl, hp, hc, hf⟩ := h
          exact ⟨hty α hP.1, hty β hP.2.1, ihp τ_p' hP.2.2.1 hp, ihc τ_c' hP.2.2.2.1 hc,
            ihf τ_f' hP.2.2.2.2 hf⟩
      | _ => exact h.elim
  | box τ ih =>
      intro τ' hP h
      cases τ' with
      | box τ' => exact ih τ' hP h
      | _ => exact h.elim
  | adt T αs τs ih =>
      intro τ' hP h
      rw [BC.Value.LftsSat, BC.Values.lftsSat_iff] at hP
      cases τ' with
      | adt T' αs' τs' =>
          obtain ⟨rfl, rfl, hs⟩ := h
          rw [BC.Value.LftsSat, BC.Values.lftsSat_iff]
          refine ⟨fun α hα => ?_, EmptyInsts.forall_right
            (fun τ hτ τ' hr => ih τ hτ τ' (hP.2 τ hτ) hr) hs⟩
          obtain ⟨α₀, hα₀, rfl⟩ := List.mem_map.mp hα
          exact hty α₀ (hP.1 α₀ hα₀)
      | _ => exact h.elim
  | cons T n τs υs _ ihυ =>
      intro τ' hP h
      rw [BC.Value.LftsSat, BC.Values.lftsSat_iff] at hP
      cases τ' with
      | cons T' n' τs' υs' =>
          obtain ⟨-, -, -, hυs⟩ := h
          rw [BC.Value.LftsSat, BC.Values.lftsSat_iff]
          exact EmptyInsts.forall_right (fun υ hυ υ' hr => ihυ υ hυ υ' (hP υ hυ) hr) hυs
      | _ => exact h.elim
  | bot τ _ =>
      intro τ' _ h
      cases τ' with
      | bot τ' => trivial
      | _ => exact h.elim
  | fnPtr n C τs τ ihs ih =>
      intro τ' hP h
      rw [BC.Value.LftsSat, BC.Values.lftsSat_iff] at hP
      cases τ' with
      | fnPtr n' C' τs' τ' =>
          obtain ⟨-, hC, hs, h⟩ := h
          rw [BC.Value.LftsSat, BC.Values.lftsSat_iff]
          refine ⟨fun a ha => ?_, EmptyInsts.forall_right
            (fun τ hτ τ' hr => ihs τ hτ τ' (hP.2.1 τ hτ) hr) hs, ih τ' hP.2.2 h⟩
          obtain ⟨c', hc', ha'⟩ := BC.LftVarConstraint.mem_lifetimes_iff.mp ha
          obtain ⟨c, hc, hr⟩ := forall₂_exists_left hC c' hc'
          have hend : ∀ e e', (e = c.shorter ∨ e = c.longer) → EmptyInstLft γ e e' →
              e' = some (.free a) → Q (some (.free a)) := by
            intro e e' he hr he'
            rcases hr with rfl | ⟨rfl, hγ'⟩
            · subst he'
              refine hcon a (hP.1 a (BC.LftVarConstraint.mem_lifetimes_iff.mpr ⟨c, hc, ?_⟩))
              rcases he with he | he
              · exact Or.inl (BC.LftVar.mem_freeLifetimes.mpr he.symm)
              · exact Or.inr (BC.LftVar.mem_freeLifetimes.mpr he.symm)
            · rw [hγ'] at he'
              cases he'
              exact hγ
          rcases ha' with ha' | ha'
          · exact hend _ _ (Or.inl rfl) hr.1 (BC.LftVar.mem_freeLifetimes.mp ha')
          · exact hend _ _ (Or.inr rfl) hr.2 (BC.LftVar.mem_freeLifetimes.mp ha')
      | _ => exact h.elim
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro τ' hP h
      cases τ' with
      | ifThenElse s' τ₀' τ₁' =>
          obtain ⟨-, h₀, h₁⟩ := h
          exact ⟨ih₀ τ₀' hP.1 h₀, ih₁ τ₁' hP.2 h₁⟩
      | _ => exact h.elim

/-- `∅ ↦ γ` leaves a nonempty lifetime of a type unchanged. -/
theorem substEmptyLft_of_ne_none {γ : BC.Lifetime} {α : Option LftVar} (h : α ≠ none) :
    substEmptyLft γ α = α := by
  rcases α with _ | (a | b)
  · exact absurd rfl h
  · rfl
  · rfl

/-- A type without `∅` outside its constraints and layout annotations is its own
    `γ`-instance (every `∅` of its constraints is kept). -/
theorem EmptyInst.refl (γ : BC.Lifetime) :
    ∀ τ : BC.Value, τ.LftsSat (fun α => α ≠ none) → EmptyInst γ τ τ := by
  intro τ
  induction τ using BC.Value.induct with
  | lit l => intro _; exact rfl
  | var a => intro _; exact rfl
  | symbolic s l => intro _; exact ⟨rfl, rfl⟩
  | tuple τs ih =>
      intro hP
      rw [BC.Value.LftsSat, BC.Values.lftsSat_iff] at hP
      show EmptyInsts γ τs τs
      rw [EmptyInsts_iff, List.forall₂_same]
      exact fun τ hτ => ih τ hτ (hP τ hτ)
  | mutBorrow α τ_p τ_c ihp ihc =>
      intro hP
      exact ⟨(substEmptyLft_of_ne_none hP.1).symm, ihp hP.2.1, ihc hP.2.2⟩
  | shrBorrow α τ ih =>
      intro hP
      exact ⟨(substEmptyLft_of_ne_none hP.1).symm, ih hP.2⟩
  | mutLoan α τ ih =>
      intro hP
      exact ⟨(substEmptyLft_of_ne_none hP.1).symm, ih hP.2⟩
  | shrLoan α τ ih =>
      intro hP
      exact ⟨(substEmptyLft_of_ne_none hP.1).symm, ih hP.2⟩
  | resBorrow α τ_p β τ_f ihp ihf =>
      intro hP
      exact ⟨(substEmptyLft_of_ne_none hP.1).symm, (substEmptyLft_of_ne_none hP.2.1).symm,
        ihp hP.2.2.1, ihf hP.2.2.2⟩
  | resLoan α τ_p τ_c β τ_f ihp ihc ihf =>
      intro hP
      exact ⟨(substEmptyLft_of_ne_none hP.1).symm, (substEmptyLft_of_ne_none hP.2.1).symm,
        ihp hP.2.2.1, ihc hP.2.2.2.1, ihf hP.2.2.2.2⟩
  | box τ ih => intro hP; exact ih hP
  | adt T αs τs ih =>
      intro hP
      rw [BC.Value.LftsSat, BC.Values.lftsSat_iff] at hP
      refine ⟨rfl, ?_, ?_⟩
      · exact (List.map_congr_left (fun α hα => substEmptyLft_of_ne_none (hP.1 α hα))).trans
          (List.map_id _) |>.symm
      · rw [EmptyInsts_iff, List.forall₂_same]
        exact fun τ hτ => ih τ hτ (hP.2 τ hτ)
  | cons T n τs υs _ ihυ =>
      intro hP
      rw [BC.Value.LftsSat, BC.Values.lftsSat_iff] at hP
      refine ⟨rfl, rfl, rfl, ?_⟩
      rw [EmptyInsts_iff, List.forall₂_same]
      exact fun υ hυ => ihυ υ hυ (hP υ hυ)
  | bot τ _ => intro _; exact rfl
  | fnPtr n C τs τ ihs ih =>
      intro hP
      rw [BC.Value.LftsSat, BC.Values.lftsSat_iff] at hP
      refine ⟨rfl, ?_, ?_, ih hP.2.2⟩
      · rw [List.forall₂_same]
        exact fun c _ => ⟨Or.inl rfl, Or.inl rfl⟩
      · rw [EmptyInsts_iff, List.forall₂_same]
        exact fun τ hτ => ihs τ hτ (hP.2.1 τ hτ)
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro hP
      exact ⟨rfl, ih₀ hP.1, ih₁ hP.2⟩

/-- Mapping the two lists of `Forall₂` by a function equalizing related
    elements. -/
private theorem forall₂_map_eq {α β : Type} {R : α → α → Prop} {f : α → β} {l l' : List α}
    (h : List.Forall₂ R l l') (hf : ∀ a b, R a b → f b = f a) : l'.map f = l.map f := by
  induction h with
  | nil => rfl
  | cons hab _ ih => simp only [List.map_cons, hf _ _ hab, ih]

/-- Mapping the two lists of `EmptyInsts` by a function equalizing related
    elements. -/
private theorem EmptyInsts.map_eq {γ : BC.Lifetime} {β : Type} {F : BC.Value → β}
    {τs τs' : List BC.Value} (ih : ∀ τ ∈ τs, ∀ τ', EmptyInst γ τ τ' → F τ' = F τ)
    (h : EmptyInsts γ τs τs') : τs'.map F = τs.map F := by
  have hF := EmptyInsts_iff.mp h
  clear h
  induction hF with
  | nil => rfl
  | @cons τ τ' τs τs' hr _ ihs =>
      simp only [List.map_cons, ih τ List.mem_cons_self τ' hr,
        ihs (fun υ hυ => ih υ (List.mem_cons_of_mem _ hυ))]

/-- Erasing the lifetimes of an endpoint related by `EmptyInstLft`. -/
private theorem EmptyInstLft.erase {γ : BC.Lifetime} {α β : Option LftVar}
    (h : EmptyInstLft γ α β) :
    LftVar.mapFree (fun _ => none) β = LftVar.mapFree (fun _ => none) α := by
  rcases h with rfl | ⟨rfl, rfl⟩
  · rfl
  · rfl

/-- Erasing the lifetimes of a lifetime image by `∅ ↦ γ`. -/
private theorem substEmptyLft_erase (γ : BC.Lifetime) (α : Option LftVar) :
    LftVar.mapFree (fun _ => none) (substEmptyLft γ α) = LftVar.mapFree (fun _ => none) α := by
  rcases α with _ | (a | b)
  · rfl
  · rfl
  · rfl

/-- A `γ`-instance is equal to the type up to lifetimes. -/
theorem EmptyInst.eraseLifetimes {γ : BC.Lifetime} :
    ∀ (τ τ' : BC.Value), EmptyInst γ τ τ' → τ'.eraseLifetimes = τ.eraseLifetimes := by
  intro τ
  induction τ using BC.Value.induct with
  | lit l =>
      intro τ' h
      cases τ' with
      | lit l' =>
          cases h
          rfl
      | _ => exact h.elim
  | var a =>
      intro τ' h
      cases τ' with
      | var a' =>
          cases h
          rfl
      | _ => exact h.elim
  | symbolic s l =>
      intro τ' h
      cases τ' with
      | symbolic s' l' =>
          obtain ⟨rfl, rfl⟩ := h
          rfl
      | _ => exact h.elim
  | tuple τs ih =>
      intro τ' h
      cases τ' with
      | tuple τs' =>
          simp only [BC.Value.eraseLifetimes, BC.Value.mapOptLifetimes]
          exact congrArg BC.Value.tuple (EmptyInsts.map_eq ih h)
      | _ => exact h.elim
  | mutBorrow α τ_p τ_c ihp ihc =>
      intro τ' h
      cases τ' with
      | mutBorrow α' τ_p' τ_c' =>
          obtain ⟨rfl, hp, hc⟩ := h
          have hp' := ihp τ_p' hp
          have hc' := ihc τ_c' hc
          simp only [BC.Value.eraseLifetimes, BC.Value.mapOptLifetimes]
          simp only [BC.Value.eraseLifetimes] at hp' hc'
          rw [substEmptyLft_erase, hp', hc']
      | _ => exact h.elim
  | shrBorrow α τ ih =>
      intro τ' h
      cases τ' with
      | shrBorrow α' τ' =>
          obtain ⟨rfl, h⟩ := h
          have h' := ih τ' h
          simp only [BC.Value.eraseLifetimes, BC.Value.mapOptLifetimes]
          simp only [BC.Value.eraseLifetimes] at h'
          rw [substEmptyLft_erase, h']
      | _ => exact h.elim
  | mutLoan α τ ih =>
      intro τ' h
      cases τ' with
      | mutLoan α' τ' =>
          obtain ⟨rfl, h⟩ := h
          have h' := ih τ' h
          simp only [BC.Value.eraseLifetimes, BC.Value.mapOptLifetimes]
          simp only [BC.Value.eraseLifetimes] at h'
          rw [substEmptyLft_erase, h']
      | _ => exact h.elim
  | shrLoan α τ ih =>
      intro τ' h
      cases τ' with
      | shrLoan α' τ' =>
          obtain ⟨rfl, h⟩ := h
          have h' := ih τ' h
          simp only [BC.Value.eraseLifetimes, BC.Value.mapOptLifetimes]
          simp only [BC.Value.eraseLifetimes] at h'
          rw [substEmptyLft_erase, h']
      | _ => exact h.elim
  | resBorrow α τ_p β τ_f ihp ihf =>
      intro τ' h
      cases τ' with
      | resBorrow α' τ_p' β' τ_f' =>
          obtain ⟨rfl, rfl, hp, hf⟩ := h
          have hp' := ihp τ_p' hp
          have hf' := ihf τ_f' hf
          simp only [BC.Value.eraseLifetimes, BC.Value.mapOptLifetimes]
          simp only [BC.Value.eraseLifetimes] at hp' hf'
          rw [substEmptyLft_erase, substEmptyLft_erase, hp', hf']
      | _ => exact h.elim
  | resLoan α τ_p τ_c β τ_f ihp ihc ihf =>
      intro τ' h
      cases τ' with
      | resLoan α' τ_p' τ_c' β' τ_f' =>
          obtain ⟨rfl, rfl, hp, hc, hf⟩ := h
          have hp' := ihp τ_p' hp
          have hc' := ihc τ_c' hc
          have hf' := ihf τ_f' hf
          simp only [BC.Value.eraseLifetimes, BC.Value.mapOptLifetimes]
          simp only [BC.Value.eraseLifetimes] at hp' hc' hf'
          rw [substEmptyLft_erase, substEmptyLft_erase, hp', hc', hf']
      | _ => exact h.elim
  | box τ ih =>
      intro τ' h
      cases τ' with
      | box τ' =>
          have h' := ih τ' h
          simp only [BC.Value.eraseLifetimes, BC.Value.mapOptLifetimes]
          simp only [BC.Value.eraseLifetimes] at h'
          rw [h']
      | _ => exact h.elim
  | adt T αs τs ih =>
      intro τ' h
      cases τ' with
      | adt T' αs' τs' =>
          obtain ⟨rfl, rfl, hs⟩ := h
          simp only [BC.Value.eraseLifetimes, BC.Value.mapOptLifetimes]
          have hs' : τs'.map (BC.Value.mapOptLifetimes fun _ => none) =
              τs.map (BC.Value.mapOptLifetimes fun _ => none) := EmptyInsts.map_eq ih hs
          rw [hs']
          rw [List.map_map]
          exact congrArg₂ _ (List.map_congr_left (fun α _ => substEmptyLft_erase γ α)) rfl
      | _ => exact h.elim
  | cons T n τs υs _ ihυ =>
      intro τ' h
      cases τ' with
      | cons T' n' τs' υs' =>
          obtain ⟨rfl, rfl, hτs, hυs⟩ := h
          simp only [BC.Value.eraseLifetimes, BC.Value.mapOptLifetimes]
          have hυs' : υs'.map (BC.Value.mapOptLifetimes fun _ => none) =
              υs.map (BC.Value.mapOptLifetimes fun _ => none) := EmptyInsts.map_eq ihυ hυs
          have hτs' : τs'.map (BC.Value.mapOptLifetimes fun _ => none) =
              τs.map (BC.Value.mapOptLifetimes fun _ => none) := hτs
          rw [hυs', hτs']
      | _ => exact h.elim
  | bot τ _ =>
      intro τ' h
      cases τ' with
      | bot τ' =>
          simp only [BC.Value.eraseLifetimes, BC.Value.mapOptLifetimes]
          exact congrArg BC.Value.bot h
      | _ => exact h.elim
  | fnPtr n C τs τ ihs ih =>
      intro τ' h
      cases τ' with
      | fnPtr n' C' τs' τ' =>
          obtain ⟨rfl, hC, hs, h⟩ := h
          simp only [BC.Value.eraseLifetimes, BC.Value.mapOptLifetimes]
          have h' := ih τ' h
          simp only [BC.Value.eraseLifetimes] at h'
          have hs' : τs'.map (BC.Value.mapOptLifetimes fun _ => none) =
              τs.map (BC.Value.mapOptLifetimes fun _ => none) := EmptyInsts.map_eq ihs hs
          rw [hs', h']
          congr 1
          simp only [BC.LftVarConstraint.mapFree]
          exact forall₂_map_eq hC (fun c c' hr => by
            rw [EmptyInstLft.erase hr.1, EmptyInstLft.erase hr.2])
      | _ => exact h.elim
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro τ' h
      cases τ' with
      | ifThenElse s' τ₀' τ₁' =>
          obtain ⟨rfl, h₀, h₁⟩ := h
          have h₀' := ih₀ τ₀' h₀
          have h₁' := ih₁ τ₁' h₁
          simp only [BC.Value.eraseLifetimes, BC.Value.mapOptLifetimes]
          simp only [BC.Value.eraseLifetimes] at h₀' h₁'
          rw [h₀', h₁']
      | _ => exact h.elim

/-! ### Lifetimes of types -/

/-- A property of the inspected lifetimes of a type holds at every lifetime position
    (`Value.LftsSat`). -/
theorem BC.Value.lftsSat_of_lifetimes {Q : BC.Lifetime → Prop} :
    ∀ τ : BC.Value, (∀ a ∈ τ.lifetimes, Q a) →
      τ.LftsSat (fun α => ∀ a, α = some (.free a) → Q a) := by
  have hv : ∀ x : Option BC.LftVar, (∀ a ∈ BC.LftVar.freeLifetimes x, Q a) →
      ∀ a, x = some (.free a) → Q a := by
    rintro x h a rfl
    exact h a (by simp [BC.LftVar.freeLifetimes, BC.LftVar.toFree?])
  have hl : ∀ τs : List BC.Value, (∀ τ ∈ τs, (∀ a ∈ τ.lifetimes, Q a) →
        τ.LftsSat (fun α => ∀ a, α = some (.free a) → Q a)) →
      (∀ a ∈ τs.foldl (fun acc τ => acc ∪ τ.lifetimes) ∅, Q a) →
      BC.Values.LftsSat (fun α => ∀ a, α = some (.free a) → Q a) τs := by
    intro τs ih h
    rw [BC.Values.lftsSat_iff]
    exact fun τ hτ => ih τ hτ fun a ha =>
      h a (BC.Values.mem_foldl_lifetimes_iff.mpr (Or.inr ⟨τ, hτ, ha⟩))
  intro τ
  induction τ using BC.Value.induct with
  | lit l => intro _; trivial
  | var x => intro _; trivial
  | symbolic s l => intro _; trivial
  | bot τ _ => intro _; trivial
  | tuple τs ih =>
      intro h
      simp only [BC.Value.lifetimes] at h
      exact hl τs ih h
  | mutBorrow α τ_p τ_c ihp ihc =>
      intro h
      simp only [BC.Value.lifetimes, Finset.mem_union] at h
      exact ⟨hv α fun a ha => h a (Or.inl (Or.inl ha)),
        ihp fun a ha => h a (Or.inl (Or.inr ha)), ihc fun a ha => h a (Or.inr ha)⟩
  | shrBorrow α τ ih =>
      intro h
      simp only [BC.Value.lifetimes, Finset.mem_union] at h
      exact ⟨hv α fun a ha => h a (Or.inl ha), ih fun a ha => h a (Or.inr ha)⟩
  | mutLoan α τ ih =>
      intro h
      simp only [BC.Value.lifetimes, Finset.mem_union] at h
      exact ⟨hv α fun a ha => h a (Or.inl ha), ih fun a ha => h a (Or.inr ha)⟩
  | shrLoan α τ ih =>
      intro h
      simp only [BC.Value.lifetimes, Finset.mem_union] at h
      exact ⟨hv α fun a ha => h a (Or.inl ha), ih fun a ha => h a (Or.inr ha)⟩
  | resBorrow α τ_p β τ_f ihp ihf =>
      intro h
      simp only [BC.Value.lifetimes, Finset.mem_union] at h
      exact ⟨hv α fun a ha => h a (Or.inl (Or.inl (Or.inl ha))),
        hv β fun a ha => h a (Or.inl (Or.inr ha)),
        ihp fun a ha => h a (Or.inl (Or.inl (Or.inr ha))), ihf fun a ha => h a (Or.inr ha)⟩
  | resLoan α τ_p τ_c β τ_f ihp ihc ihf =>
      intro h
      simp only [BC.Value.lifetimes, Finset.mem_union] at h
      exact ⟨hv α fun a ha => h a (Or.inl (Or.inl (Or.inl (Or.inl ha)))),
        hv β fun a ha => h a (Or.inl (Or.inr ha)),
        ihp fun a ha => h a (Or.inl (Or.inl (Or.inl (Or.inr ha)))),
        ihc fun a ha => h a (Or.inl (Or.inl (Or.inr ha))), ihf fun a ha => h a (Or.inr ha)⟩
  | box τ ih =>
      intro h
      simp only [BC.Value.lifetimes] at h
      exact ih h
  | adt T αs τs ih =>
      intro h
      simp only [BC.Value.lifetimes, Finset.mem_union] at h
      refine ⟨fun α hα => hv α fun a ha => h a (Or.inl ?_),
        hl τs ih fun a ha => h a (Or.inr ha)⟩
      simp only [List.mem_toFinset, List.mem_flatMap]
      exact ⟨α, hα, by simpa [BC.LftVar.freeLifetimes] using ha⟩
  | cons T n τs υs _ ihυ =>
      intro h
      simp only [BC.Value.lifetimes] at h
      exact hl υs ihυ h
  | fnPtr n C τs τ ih ihτ =>
      intro h
      simp only [BC.Value.lifetimes, Finset.mem_union] at h
      refine ⟨fun a ha a' he => ?_, hl τs ih fun a ha => h a (Or.inl (Or.inr ha)),
        ihτ fun a ha => h a (Or.inr ha)⟩
      injection he with he
      injection he with he
      exact he ▸ h a (Or.inl (Or.inl ha))
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro h
      simp only [BC.Value.lifetimes, Finset.mem_union] at h
      exact ⟨ih₀ fun a ha => h a (Or.inl ha), ih₁ fun a ha => h a (Or.inr ha)⟩


end BorrowCheck.LLBCA

end
