module

public import BorrowCheck.BL.Spec.SoundSub
public import BorrowCheck.BL.Spec.SoundMove

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false

/-! `EndableLaws.adt` for every well-formed declaration, recursive ones included. `Rch`: the positions of a type
    that settlement visits, through a declared type at the arguments its fields reach. A forgettable type reaches
    only forget-marked variables (`rch_forget`), so a declared type whose lifetime arguments live settles once its
    forget-marked arguments do (`endable_adt`). -/

namespace BorrowCheck.BL.Sound

open BorrowCheck.BC BorrowCheck.BL.FromBC Share
open Worlds (dead)

variable [Adts]

section Reach
variable (D : DeclCtx)

/-- `Rch D k τ x`: `x` sits in `τ` at a position settlement visits (not under a shared borrow, not in a promise,
    not in a function pointer); a declared type is entered at an argument one of its fields reaches. `k` counts the
    constructors and declared types crossed. -/
inductive Rch : Nat → Ty → Ty → Prop
  | refl {τ : Ty} : Rch 0 τ τ
  | tuple {k : Nat} {τs : List Ty} {τ x : Ty} : τ ∈ τs → Rch k τ x → Rch k (.tuple τs) x
  | box {k : Nat} {τ x : Ty} : Rch k τ x → Rch k (.box τ) x
  | mutBorrow {k : Nat} {α : Option LftVar} {τ_p τ_c x : Ty} : Rch k τ_c x → Rch k (.mutBorrow α τ_p τ_c) x
  | resBorrow {k : Nat} {α β : Option LftVar} {τ_p τ_f x : Ty} : Rch k τ_p x → Rch k (.resBorrow α τ_p β τ_f) x
  | mutLoan {k : Nat} {α : Option LftVar} {τ x : Ty} : Rch k τ x → Rch k (.mutLoan α τ) x
  | shrLoan {k : Nat} {α : Option LftVar} {τ x : Ty} : Rch k τ x → Rch k (.shrLoan α τ) x
  | resLoanC {k : Nat} {α β : Option LftVar} {τ_p τ_c τ_f x : Ty} : Rch k τ_c x → Rch k (.resLoan α τ_p τ_c β τ_f) x
  | resLoanF {k : Nat} {α β : Option LftVar} {τ_p τ_c τ_f x : Ty} : Rch k τ_f x → Rch k (.resLoan α τ_p τ_c β τ_f) x
  | cons {k : Nat} {T : String} {n : Nat} {τs υs : List Ty} {υ x : Ty} : υ ∈ υs → Rch k υ x →
      Rch (k + 1) (.cons T n τs υs) x
  | variants {k : Nat} {T : String} {τs : List Ty} {V : List (Option (List Ty))} {υs : List Ty} {υ x : Ty} :
      some υs ∈ V → υ ∈ υs → Rch k υ x → Rch (k + 1) (.variants T τs V) x
  | ite₀ {k : Nat} {s : SymbolicId} {τ₀ τ₁ x : Ty} : Rch k τ₀ x → Rch k (.ifThenElse s τ₀ τ₁) x
  | ite₁ {k : Nat} {s : SymbolicId} {τ₀ τ₁ x : Ty} : Rch k τ₁ x → Rch k (.ifThenElse s τ₀ τ₁) x
  | adt {k₁ k₂ : Nat} {U : String} {U_d : TypeDecl} {n : Nat} {υ : Ty} {j : Nat} {αs : List (Option LftVar)}
      {τs : List Ty} {x : Ty} : D.HasTypeDecl U U_d → υ ∈ (U_d.ctor n).types → (hj : j < U_d.typeVars.length) →
      Rch k₁ υ (.var U_d.typeVars[j].name) → (hj' : j < τs.length) → Rch k₂ τs[j] x →
      Rch (k₁ + k₂ + 1) (.adt U αs τs) x

/-- The `j`-th variable of `U_d` is reached by a field. -/
def OwnedVar (U_d : TypeDecl) (j : Nat) : Prop :=
  ∃ hj : j < U_d.typeVars.length, ∃ n k, ∃ υ ∈ (U_d.ctor n).types, Rch D k υ (.var U_d.typeVars[j].name)

variable {D}

theorem Rch.subst {σ : Subst} {k₁ : Nat} {υ y : Ty} (h : Rch D k₁ υ y) :
    ∀ {b : String} {k₂ : Nat} {x : Ty}, y = .var b → Rch D k₂ (σ.tyVars b) x → Rch D (k₁ + k₂) (υ.subst σ) x := by
  induction h with
  | refl => intro b k₂ x e r; subst e; simpa [Ty.subst] using r
  | tuple hm _ ih => intro b k₂ x e r; simp only [Ty.subst]; exact .tuple (List.mem_map_of_mem hm) (ih e r)
  | box _ ih => intro b k₂ x e r; simp only [Ty.subst]; exact .box (ih e r)
  | mutBorrow _ ih => intro b k₂ x e r; simp only [Ty.subst]; exact .mutBorrow (ih e r)
  | resBorrow _ ih => intro b k₂ x e r; simp only [Ty.subst]; exact .resBorrow (ih e r)
  | mutLoan _ ih => intro b k₂ x e r; simp only [Ty.subst]; exact .mutLoan (ih e r)
  | shrLoan _ ih => intro b k₂ x e r; simp only [Ty.subst]; exact .shrLoan (ih e r)
  | resLoanC _ ih => intro b k₂ x e r; simp only [Ty.subst]; exact .resLoanC (ih e r)
  | resLoanF _ ih => intro b k₂ x e r; simp only [Ty.subst]; exact .resLoanF (ih e r)
  | cons hm _ ih =>
    intro b k₂ x e r
    rw [show ∀ a c : Nat, a + 1 + c = (a + c) + 1 from fun _ _ => by omega]
    simp only [Ty.subst]
    exact .cons (List.mem_map_of_mem hm) (ih e r)
  | variants hV hm _ ih =>
    intro b k₂ x e r
    rw [show ∀ a c : Nat, a + 1 + c = (a + c) + 1 from fun _ _ => by omega]
    rw [Ty.subst_variants]
    exact .variants (Variants.some_mem_map_optMap.mpr ⟨_, hV, rfl⟩) (List.mem_map_of_mem hm) (ih e r)
  | ite₀ _ ih => intro b k₂ x e r; simp only [Ty.subst]; exact .ite₀ (ih e r)
  | ite₁ _ ih => intro b k₂ x e r; simp only [Ty.subst]; exact .ite₁ (ih e r)
  | @adt k₁ k₂' U U_d n υ j αs τs x hd hυ hj r₁ hj' _ _ ih =>
    intro b k₂ x e r
    rw [show k₁ + k₂' + 1 + k₂ = k₁ + (k₂' + k₂) + 1 by omega]
    simp only [Ty.subst]
    have hj'' : j < (τs.map (Ty.subst σ)).length := by simpa using hj'
    have r' := ih e r
    exact .adt hd hυ hj r₁ hj'' (by simpa using r')

theorem Rch.of_subst {σ : Subst} {k : Nat} {t x : Ty} (h : Rch D k t x) :
    ∀ {υ : Ty} {a : String}, t = υ.subst σ → x = .var a →
      ∃ b k₁ k₂, k₁ + k₂ ≤ k ∧ Rch D k₁ υ (.var b) ∧ Rch D k₂ (σ.tyVars b) (.var a) := by
  induction h with
  | refl =>
    intro υ a e ex
    subst ex
    cases υ <;> simp [Ty.subst] at e
    exact ⟨_, 0, 0, le_rfl, .refl, e ▸ .refl⟩
  | @tuple k τs τ x hm r ih =>
    intro υ a e ex
    cases υ <;> simp only [Ty.subst, reduceCtorEq, Ty.tuple.injEq] at e
    · exact ⟨_, 0, k, by omega, .refl, e ▸ ex ▸ .tuple hm r⟩
    · subst e
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hm
      obtain ⟨b, k₁, k₂, hk, r₁, r₂⟩ := ih rfl ex
      exact ⟨b, k₁, k₂, hk, .tuple hc r₁, r₂⟩
  | @box k τ x r ih =>
    intro υ a e ex
    cases υ <;> simp only [Ty.subst, reduceCtorEq, Ty.box.injEq] at e
    · exact ⟨_, 0, k, by omega, .refl, e ▸ ex ▸ .box r⟩
    · obtain ⟨b, k₁, k₂, hk, r₁, r₂⟩ := ih e ex
      exact ⟨b, k₁, k₂, hk, .box r₁, r₂⟩
  | @mutBorrow k α τ_p τ_c x r ih =>
    intro υ a e ex
    cases υ <;> simp only [Ty.subst, reduceCtorEq, Ty.mutBorrow.injEq] at e
    · exact ⟨_, 0, k, by omega, .refl, e ▸ ex ▸ .mutBorrow r⟩
    · obtain ⟨b, k₁, k₂, hk, r₁, r₂⟩ := ih e.2.2 ex
      exact ⟨b, k₁, k₂, hk, .mutBorrow r₁, r₂⟩
  | @resBorrow k α β τ_p τ_f x r ih =>
    intro υ a e ex
    cases υ <;> simp only [Ty.subst, reduceCtorEq, Ty.resBorrow.injEq] at e
    · exact ⟨_, 0, k, by omega, .refl, e ▸ ex ▸ .resBorrow r⟩
    · obtain ⟨b, k₁, k₂, hk, r₁, r₂⟩ := ih e.2.1 ex
      exact ⟨b, k₁, k₂, hk, .resBorrow r₁, r₂⟩
  | @mutLoan k α τ x r ih =>
    intro υ a e ex
    cases υ <;> simp only [Ty.subst, reduceCtorEq, Ty.mutLoan.injEq] at e
    · exact ⟨_, 0, k, by omega, .refl, e ▸ ex ▸ .mutLoan r⟩
    · obtain ⟨b, k₁, k₂, hk, r₁, r₂⟩ := ih e.2 ex
      exact ⟨b, k₁, k₂, hk, .mutLoan r₁, r₂⟩
  | @shrLoan k α τ x r ih =>
    intro υ a e ex
    cases υ <;> simp only [Ty.subst, reduceCtorEq, Ty.shrLoan.injEq] at e
    · exact ⟨_, 0, k, by omega, .refl, e ▸ ex ▸ .shrLoan r⟩
    · obtain ⟨b, k₁, k₂, hk, r₁, r₂⟩ := ih e.2 ex
      exact ⟨b, k₁, k₂, hk, .shrLoan r₁, r₂⟩
  | @resLoanC k α β τ_p τ_c τ_f x r ih =>
    intro υ a e ex
    cases υ <;> simp only [Ty.subst, reduceCtorEq, Ty.resLoan.injEq] at e
    · exact ⟨_, 0, k, by omega, .refl, e ▸ ex ▸ .resLoanC r⟩
    · obtain ⟨b, k₁, k₂, hk, r₁, r₂⟩ := ih e.2.2.1 ex
      exact ⟨b, k₁, k₂, hk, .resLoanC r₁, r₂⟩
  | @resLoanF k α β τ_p τ_c τ_f x r ih =>
    intro υ a e ex
    cases υ <;> simp only [Ty.subst, reduceCtorEq, Ty.resLoan.injEq] at e
    · exact ⟨_, 0, k, by omega, .refl, e ▸ ex ▸ .resLoanF r⟩
    · obtain ⟨b, k₁, k₂, hk, r₁, r₂⟩ := ih e.2.2.2.2 ex
      exact ⟨b, k₁, k₂, hk, .resLoanF r₁, r₂⟩
  | @cons k T n τs υs υ x hm r ih =>
    intro υ' a e ex
    cases υ' <;> simp only [Ty.subst, reduceCtorEq, Ty.cons.injEq] at e
    · exact ⟨_, 0, k + 1, by omega, .refl, e ▸ ex ▸ .cons hm r⟩
    · obtain ⟨rfl, rfl, -, rfl⟩ := e
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hm
      obtain ⟨b, k₁, k₂, hk, r₁, r₂⟩ := ih rfl ex
      exact ⟨b, k₁ + 1, k₂, by omega, .cons hc r₁, r₂⟩
  | @variants k T τs V υs υ x hV hm r ih =>
    intro υ' a e ex
    cases υ' with
    | var b => exact ⟨b, 0, k + 1, by omega, .refl, by simp only [Ty.subst] at e; exact e ▸ ex ▸ .variants hV hm r⟩
    | variants T' τs' V' =>
        rw [Ty.subst_variants] at e
        obtain ⟨rfl, -, rfl⟩ := Ty.variants.inj e
        obtain ⟨υs₀, hV₀, rfl⟩ := Variants.some_mem_map_optMap.mp hV
        obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hm
        obtain ⟨b, k₁, k₂, hk, r₁, r₂⟩ := ih rfl ex
        exact ⟨b, k₁ + 1, k₂, by omega, .variants hV₀ hc r₁, r₂⟩
    | _ => simp only [Ty.subst, reduceCtorEq] at e
  | @ite₀ k s τ₀ τ₁ x r ih =>
    intro υ a e ex
    cases υ <;> simp only [Ty.subst, reduceCtorEq, Ty.ifThenElse.injEq] at e
    · exact ⟨_, 0, k, by omega, .refl, e ▸ ex ▸ .ite₀ r⟩
    · obtain ⟨b, k₁, k₂, hk, r₁, r₂⟩ := ih e.2.1 ex
      exact ⟨b, k₁, k₂, hk, .ite₀ r₁, r₂⟩
  | @ite₁ k s τ₀ τ₁ x r ih =>
    intro υ a e ex
    cases υ <;> simp only [Ty.subst, reduceCtorEq, Ty.ifThenElse.injEq] at e
    · exact ⟨_, 0, k, by omega, .refl, e ▸ ex ▸ .ite₁ r⟩
    · obtain ⟨b, k₁, k₂, hk, r₁, r₂⟩ := ih e.2.2 ex
      exact ⟨b, k₁, k₂, hk, .ite₁ r₁, r₂⟩
  | @adt k₁ k₂ U U_d n υ j αs τs x hd hυ hj r₁ hj' r₂ _ ih =>
    intro υ' a e ex
    cases υ' <;> simp only [Ty.subst, reduceCtorEq, Ty.adt.injEq] at e
    · exact ⟨_, 0, k₁ + k₂ + 1, by omega, .refl, e ▸ ex ▸ .adt hd hυ hj r₁ hj' r₂⟩
    · rename_i αs₀ τs₀
      obtain ⟨rfl, -, rfl⟩ := e
      have hj'' : j < τs₀.length := by simpa using hj'
      obtain ⟨b, k₃, k₄, hk, r₃, r₄⟩ := ih (υ := τs₀[j]) (by simp) ex
      exact ⟨b, k₁ + k₃ + 1, k₄, by omega, .adt hd hυ hj r₁ hj'' r₃, r₄⟩

end Reach

section Variance
variable {D : DeclCtx}

/-- A reached variable is declared at a variance that is not contravariant, at a polarity that is not. -/
theorem rch_variance (hD : D.WellFormed) {k : Nat} {τ y : Ty} (r : Rch D k τ y) :
    ∀ {c : String} {p : Variance} {T_d : TypeDecl}, y = .var c → WfVariance D p T_d τ → p ≠ .contravariant →
      ∃ i, ∃ hi : i < T_d.typeVars.length, T_d.typeVars[i].name = c ∧ T_d.typeVars[i].variance ≠ .contravariant := by
  induction r with
  | refl =>
    intro c p T_d e hw hp
    subst e
    cases hw <;> try contradiction
    rename_i a i hi hn hle he
    cases he
    refine ⟨i, hi, hn, ?_⟩
    intro hc
    rw [hc] at hle
    rcases Variance.le_elim hle with h | h
    · cases h
    · exact hp h
  | tuple hm _ ih =>
    intro c p T_d e hw hp
    cases hw <;> try contradiction
    rename_i hs he
    cases he
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hm
    exact ih e (hs i hi) hp
  | box _ ih =>
    intro c p T_d e hw hp
    cases hw <;> try contradiction
    rename_i hs he
    cases he
    exact ih e hs hp
  | mutBorrow _ ih =>
    intro c p T_d e hw hp
    cases hw <;> try contradiction
    rename_i hc he
    cases he
    exact ih e hc hp
  | resBorrow _ ih =>
    intro c p T_d e hw hp
    cases hw <;> try contradiction
    rename_i hpp _ he
    cases he
    exact ih e hpp hp
  | mutLoan _ ih =>
    intro c p T_d e hw hp
    cases hw <;> try contradiction
    rename_i hs he
    cases he
    exact ih e hs hp
  | shrLoan _ ih =>
    intro c p T_d e hw hp
    cases hw <;> try contradiction
    rename_i hs he
    cases he
    exact ih e hs hp
  | resLoanC _ ih =>
    intro c p T_d e hw hp
    cases hw <;> try contradiction
    rename_i hc _ he
    cases he
    exact ih e hc hp
  | resLoanF _ ih =>
    intro c p T_d e hw hp
    cases hw <;> try contradiction
    rename_i hf he
    cases he
    exact ih e hf hp
  | cons hm _ ih =>
    intro c p T_d e hw hp
    cases hw <;> try contradiction
    rename_i hs he
    cases he
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hm
    exact ih e (hs i hi) hp
  | ite₀ => intro c p T_d e hw hp; cases hw <;> contradiction
  | ite₁ => intro c p T_d e hw hp; cases hw <;> contradiction
  | variants => intro c p T_d e hw hp; cases hw <;> contradiction
  | @adt k₁ k₂ U U_d n υ j αs τs x hd hυ hj r₁ hj' r₂ ih₁ ih₂ =>
    intro c p T_d e hw hp
    cases hw <;> try contradiction
    rename_i hd' _ _ _ hs he
    injection he with h₁ h₂ h₃
    subst h₁ h₃
    obtain rfl := hd.unique hd'
    obtain ⟨i, hi, hn, hvar⟩ := ih₁ rfl (hD.ctor_wfVariance hd n hυ) (by decide)
    have hij : i = j := ((hD.lookup_nodup hd).2.getElem_inj_iff (hi := by simpa using hi)
      (hj := by simpa using hj)).1 (by simpa using hn)
    subst hij
    have hv : U_d.tyVarVariance i ≠ .contravariant := by
      simpa [TypeDecl.tyVarVariance, List.getElem?_eq_getElem hi] using hvar
    exact ih₂ e (hs i hj') (comp_ne₁ hp hv)

end Variance

section Forget
variable {D : DeclCtx}

theorem mem_types {C : Constructor} {υ : Ty} (h : υ ∈ C.types) : ∃ i, ∃ hi : i < C.fields.length, υ = C.fields[i].type := by
  simp only [Constructor.types, List.mem_map] at h
  obtain ⟨f, hf, rfl⟩ := h
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hf
  exact ⟨i, hi, rfl⟩

theorem field_mem_types (C : Constructor) (i : Nat) (hi : i < C.fields.length) : C.fields[i].type ∈ C.types :=
  List.mem_map.2 ⟨_, List.getElem_mem hi, rfl⟩

theorem forg_field (hD : D.WellFormed) {T : String} {T_d : TypeDecl} (hd : D.HasTypeDecl T T_d) {n : Nat} {υ : Ty}
    (hυ : υ ∈ (T_d.ctor n).types) : ∃ hc, Forgettable D T_d.tyVarCtx (T_d.lftCtx hc) ∅ false υ := by
  obtain ⟨hc, -, -, -, -, hF, -⟩ := hD.typeDecl hd
  refine ⟨hc, hF.types ?_ hυ⟩
  have hn := lt_of_mem_ctor_types hυ
  simp [TypeDecl.ctor, List.getElem?_eq_getElem hn]

theorem varIsForget_of (hD : D.WellFormed) {T : String} {T_d : TypeDecl} (hd : D.HasTypeDecl T T_d) {j : Nat}
    (hj : j < T_d.typeVars.length) (h : TyVarForget T_d.tyVarCtx T_d.typeVars[j].name) : T_d.varIsForget j = true := by
  simp only [TyVarForget, TypeDecl.tyVarCtx, Set.mem_ofPred_eq] at h
  obtain ⟨i, hi, hf, he⟩ := h
  simp only [TyVarConstraint.mk.injEq, and_true] at he
  have hij : j = i := ((hD.lookup_nodup hd).2.getElem_inj_iff (hi := by simpa using hj)
    (hj := by simpa using hi)).1 (by simpa using he)
  subst hij
  exact hf

variable (D) in
/-- What `τ` reaches within `n` crossings is a forgettable variable. -/
def Fv (n : Nat) (Δ : TyVarCtx) (τ : Ty) : Prop := ∀ k a, Rch D k τ (.var a) → k ≤ n → TyVarForget Δ a

variable (D) in
/-- What `τ` reaches within `n` crossings `τ'` reaches within as many, or is a forgettable variable. -/
def Tr (n : Nat) (Δ : TyVarCtx) (τ τ' : Ty) : Prop :=
  ∀ k a, Rch D k τ (.var a) → k ≤ n → (∃ k', k' ≤ k ∧ Rch D k' τ' (.var a)) ∨ TyVarForget Δ a

variable {n : Nat} {Δ : TyVarCtx}

theorem Tr.rfl' {τ : Ty} : Tr D n Δ τ τ := fun k _ r _ => .inl ⟨k, le_rfl, r⟩

theorem Tr.trans {τ₀ τ₁ τ₂ : Ty} (h₁ : Tr D n Δ τ₀ τ₁) (h₂ : Tr D n Δ τ₁ τ₂) : Tr D n Δ τ₀ τ₂ := fun k a r hk => by
  rcases h₁ k a r hk with ⟨k', hk', r'⟩ | h
  · rcases h₂ k' a r' (hk'.trans hk) with ⟨k'', hk'', r''⟩ | h
    · exact .inl ⟨k'', hk''.trans hk', r''⟩
    · exact .inr h
  · exact .inr h

theorem Tr.lift {P : Prop} {τ τ' : Ty} {k : Nat} {a : String} (f : ∀ k', Rch D k' τ (.var a) → Rch D k' τ' (.var a)) :
    (∃ k', k' ≤ k ∧ Rch D k' τ (.var a)) ∨ P → (∃ k', k' ≤ k ∧ Rch D k' τ' (.var a)) ∨ P
  | .inl ⟨k', hk, r⟩ => .inl ⟨k', hk, f k' r⟩
  | .inr h => .inr h

theorem types_ctor_zero {T_d : TypeDecl} (h1 : T_d.constructors.length = 1) {n : Nat} {υ : Ty}
    (hυ : υ ∈ (T_d.ctor n).types) : n = 0 := by
  have := lt_of_mem_ctor_types hυ
  omega

/-- A forgettable type reaches only forgettable variables, within any bound on the crossings. -/
theorem rch_forget_le (hD : D.WellFormed) (n : Nat) : ∀ {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet} {inside : Bool}
    {τ : Ty}, Forgettable D Δ Γ Α inside τ → Fv D n Δ τ := by
  induction n using Nat.strong_induction_on with
  | _ n IH =>
  intro Δ Γ Α inside τ h
  refine Forgettable.rec (motive_1 := fun _ _ m τ τ' _ => m ≠ .shared → Tr D n Δ τ τ')
    (motive_2 := fun _ m v τ τ' _ => m ≠ .shared → v ≠ .contravariant → Tr D n Δ τ τ')
    (motive_3 := fun _ _ _ τ _ => Fv D n Δ τ)
    ?s_refl ?s_trans ?s_literalValue ?s_mutBorrow ?s_shrBorrow ?s_resBorrow ?s_resBorrowActivate ?s_resBorrowRight ?s_mutLoan ?s_shrLoan ?s_shrLoanSubsumed ?s_resLoan ?s_resLoanActivate ?s_resLoanDeadRight ?s_box ?s_bot ?s_mutBorrowDeadRight ?s_shrBorrowDeadRight ?s_mutLoanDeadLeft ?s_mutLoanRightForget ?s_mutLoanRight ?s_shrLoanDeadLeft ?s_shrLoanRight ?s_tuple ?s_adt ?s_cons ?s_consAdt ?s_adtStruct ?s_fnPtr ?s_symbolicElim ?s_symbolicSubtype ?s_ifThenElse ?s_variants ?s_consVariants ?s_variantsCons ?s_variantsAdt ?s_sharedBot ?s_sharedMutBorrowDeadRight ?s_sharedShrBorrowDeadRight ?s_sharedMutLoanRight ?s_sharedShrLoanLeft ?s_sharedResLoan ?s_sharedResLoanActivate ?v_covariant ?v_contravariant ?v_invariant ?f_subtype ?f_var ?f_box ?f_lit ?f_bot ?f_fnPtr ?f_tuple ?f_mutBorrow ?f_shrBorrow ?f_resBorrow ?f_mutLoan ?f_shrLoan ?f_resLoan ?f_adt ?f_cons ?f_struct ?f_symbolic ?f_ifThenElse ?f_variants h
  case s_refl => intro _ _ _ _ _; exact Tr.rfl'
  case s_trans => rintro _ _ _ _ _ _ - - ih₁ ih₂ hm; exact (ih₁ hm).trans (ih₂ hm)
  case s_literalValue => rintro _ _ _ _ _ _ rfl rfl _ k a r _; cases r
  case s_mutBorrow =>
    rintro _ _ _ _ _ _ _ _ _ _ _ rfl rfl - - - - ih hm k a r hk
    cases r with | mutBorrow r => exact Tr.lift (fun _ => .mutBorrow) (ih hm k a r hk)
  case s_shrBorrow => rintro _ _ _ _ _ _ _ _ _ rfl rfl - - - _ k a r _; cases r
  case s_resBorrow =>
    rintro _ _ _ _ _ _ _ _ _ _ _ _ _ rfl rfl - - - - ih - hm k a r hk
    cases r with | resBorrow r => exact Tr.lift (fun _ => .resBorrow) (ih hm k a r hk)
  case s_resBorrowActivate =>
    rintro _ _ _ _ _ _ _ _ _ rfl rfl - - _ k a r _
    cases r with | resBorrow r => exact .inl ⟨_, le_rfl, .mutBorrow r⟩
  case s_resBorrowRight =>
    rintro _ _ _ _ _ _ _ _ _ rfl rfl _ k a r _
    cases r with | mutBorrow r => exact .inl ⟨_, le_rfl, .resBorrow r⟩
  case s_mutLoan =>
    rintro _ _ _ _ _ _ _ _ _ rfl rfl - - ih hm k a r hk
    cases r with | mutLoan r => exact Tr.lift (fun _ => .mutLoan) (ih hm k a r hk)
  case s_shrLoan =>
    rintro _ _ _ _ _ _ _ _ _ rfl rfl - - ih hm k a r hk
    cases r with | shrLoan r => exact Tr.lift (fun _ => .shrLoan) (ih hm k a r hk)
  case s_shrLoanSubsumed =>
    rintro _ _ _ _ _ _ _ _ rfl - - - - ih hm k a r hk
    cases r with | shrLoan r => exact ih hm k a r hk
  case s_resLoan =>
    rintro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ rfl rfl - - - - - - ihc ihf hm k a r hk
    cases r with
    | resLoanC r => exact Tr.lift (fun _ => .resLoanC) (ihc hm k a r hk)
    | resLoanF r => exact Tr.lift (fun _ => .resLoanF) (ihf hm k a r hk)
  case s_resLoanActivate =>
    rintro _ _ _ _ _ _ _ _ _ _ rfl rfl - - - - ih _ k a r hk
    cases r with
    | resLoanC r => exact .inr (ih k a (.mutBorrow r) hk)
    | resLoanF r => exact .inl ⟨_, le_rfl, .mutLoan r⟩
  case s_resLoanDeadRight =>
    rintro _ _ _ _ _ _ _ _ _ _ rfl rfl - - - - _ k a r _
    cases r with | mutLoan r => exact .inl ⟨_, le_rfl, .resLoanF r⟩
  case s_box =>
    rintro _ _ _ _ _ _ _ rfl rfl - ih hm k a r hk
    cases r with | box r => exact Tr.lift (fun _ => .box) (ih hm k a r hk)
  case s_bot => rintro _ _ _ _ _ _ rfl - - - ih _ k a r hk; exact .inr (ih k a r hk)
  case s_mutBorrowDeadRight => rintro _ _ _ _ _ _ _ _ rfl - - - - - ih _ k a r hk; exact .inr (ih k a r hk)
  case s_shrBorrowDeadRight => rintro _ _ _ _ _ _ _ rfl - - - - ih _ k a r hk; exact .inr (ih k a r hk)
  case s_mutLoanDeadLeft =>
    rintro _ _ _ _ _ _ _ rfl - - - ih hm k a r hk
    cases r with | mutLoan r => exact ih hm k a r hk
  case s_mutLoanRightForget => rintro _ _ _ _ _ _ _ rfl - - - - ih _ k a r hk; exact .inr (ih k a r hk)
  case s_mutLoanRight =>
    rintro _ _ _ _ _ _ _ rfl - ih hm k a r hk
    exact Tr.lift (fun _ => .mutLoan) (ih hm k a r hk)
  case s_shrLoanDeadLeft =>
    rintro _ _ _ _ _ _ _ rfl - - - ih hm k a r hk
    cases r with | shrLoan r => exact ih hm k a r hk
  case s_shrLoanRight =>
    rintro _ _ _ _ _ _ _ rfl - ih hm k a r hk
    exact Tr.lift (fun _ => .shrLoan) (ih hm k a r hk)
  case s_tuple =>
    rintro _ _ _ _ _ _ _ rfl rfl hlen - ih hm k a r hk
    cases r with
    | tuple hmem r =>
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hmem
      exact Tr.lift (fun _ r => .tuple (List.getElem_mem (by omega)) r) (ih i hi hm k a r hk)
  case s_adt =>
    rintro _ _ _ _ _ _ T_d _ _ _ _ rfl rfl hd - hlenτ - - ih hm k a r hk
    cases r with
    | adt hd' hυ hj r₁ hj' r₂ =>
      obtain rfl := hd.unique hd'
      obtain ⟨i, hi, hn, hvar⟩ := rch_variance hD r₁ rfl (hD.ctor_wfVariance hd _ hυ) (by decide)
      have hij : i = _ := ((hD.lookup_nodup hd).2.getElem_inj_iff (hi := by simpa using hi)
        (hj := by simpa using hj)).1 (by simpa using hn)
      subst hij
      have hv : T_d.tyVarVariance i ≠ .contravariant := by
        simpa [TypeDecl.tyVarVariance, List.getElem?_eq_getElem hi] using hvar
      rcases ih i hj' (adtMode_ne_shared hm) hv _ a r₂ (by omega) with ⟨k', hk', r'⟩ | h
      · exact .inl ⟨_, by omega, .adt hd hυ hj r₁ (by omega) r'⟩
      · exact .inr h
  case s_cons =>
    rintro _ _ _ _ _ _ _ _ _ _ _ rfl rfl - - hlenυ - ih hm k a r hk
    cases r with
    | cons hmem r =>
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hmem
      rcases ih i hi hm _ a r (by omega) with ⟨k', hk', r'⟩ | h
      · exact .inl ⟨k' + 1, by omega, .cons (List.getElem_mem (by omega)) r'⟩
      · exact .inr h
  case s_consAdt =>
    rintro _ _ _ _ _ T T_d n _ _ τs' _ _ rfl rfl hd - - hlτ' - - rfl hlenυ - ih hm k a r hk
    cases r with
    | cons hmem r =>
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hmem
      rcases ih i hi hm _ a r (by omega) with ⟨k', hk', r'⟩ | h
      · obtain ⟨b, k₁, k₂, hk12, r₁, r₂⟩ := r'.of_subst rfl rfl
        have hυ := field_mem_types (T_d.ctor n) i (by omega)
        obtain ⟨j, hj, hn, -⟩ := rch_variance hD r₁ rfl (hD.ctor_wfVariance hd n hυ) (by decide)
        subst hn
        rw [substParams_tyVars_name (hD.lookup_nodup hd).2 hj (by omega)] at r₂
        exact .inl ⟨k₁ + k₂ + 1, by omega, .adt hd hυ hj r₁ (by omega) r₂⟩
      · exact .inr h
  case s_adtStruct =>
    rintro _ _ _ _ _ T T_d αs τs _ _ _ rfl rfl hd - hc1 hlenτ hlτ' - rfl hlenυ - ih hm k a r hk
    cases r with
    | adt hd' hυ hj r₁ hj' r₂ =>
      obtain rfl := hd.unique hd'
      obtain rfl := types_ctor_zero hc1 hυ
      obtain ⟨i, hi, rfl⟩ := mem_types hυ
      have r₃ := r₁.subst (σ := T_d.substParams αs τs) rfl
        (by rw [substParams_tyVars_name (hD.lookup_nodup hd).2 hj hj']; exact r₂)
      rcases ih i (by omega) hm _ a r₃ (by omega) with ⟨k', hk', r'⟩ | h
      · exact .inl ⟨k' + 1, by omega, .cons (List.getElem_mem (by omega)) r'⟩
      · exact .inr h
  case s_fnPtr =>
    intro _ _ _ _ _ _ τ_fn _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ e
    intros
    intro k a r _
    cases τ_fn <;> simp [Ty.replaceDead, Ty.mapOptLifetimes] at e
    cases r
  case s_symbolicElim => rintro _ _ _ _ _ _ _ rfl rfl - _ k a r _; cases r
  case s_symbolicSubtype => rintro _ _ _ _ _ _ _ _ rfl rfl - - - _ k a r _; cases r
  case s_ifThenElse =>
    rintro _ _ _ _ _ _ _ _ _ _ rfl rfl - - ih₀ ih₁ hm k a r hk
    cases r with
    | ite₀ r => exact Tr.lift (fun _ => .ite₀) (ih₀ hm k a r hk)
    | ite₁ r => exact Tr.lift (fun _ => .ite₁) (ih₁ hm k a r hk)
  case s_variants =>
    rintro _ _ _ _ _ _ _ _ _ V V' _ rfl rfl - - - - - - hsub hlenυ - rfl - - ih hm k a r hk
    cases r with
    | variants hV hmem r =>
      obtain ⟨m, hm'⟩ := Variants.exists_lookup_of_mem hV
      have hne : Variants.lookup V' m ≠ Option.none := hsub m (by rw [hm']; exact Option.some_ne_none _)
      obtain ⟨υs', hm''⟩ := Option.ne_none_iff_exists'.mp hne
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hmem
      have hi' : i < υs'.length := (hlenυ m _ υs' ⟨hm', hm''⟩) ▸ hi
      rcases ih m _ υs' ⟨hm', hm''⟩ i hi hi' hm _ a r (by omega) with ⟨k', hk', r'⟩ | h
      · exact .inl ⟨k' + 1, by omega, .variants (Variants.lookup_mem hm'') (List.getElem_mem hi') r'⟩
      · exact .inr h
  case s_consVariants =>
    rintro _ _ _ _ _ _ _ _ _ _ _ rfl rfl - - hn - _ k a r _
    cases r with
    | cons hmem r => exact .inl ⟨_, le_rfl, .variants (Variants.lookup_mem hn) hmem r⟩
  case s_variantsCons =>
    rintro _ _ _ _ _ _ _ m _ _ _ _ V rfl rfl - - - - hn hnone hlenυ - ih hm k a r hk
    cases r with
    | variants hV hmem r =>
      obtain ⟨m', hm'⟩ := Variants.exists_lookup_of_mem hV
      by_cases heq : m' = m
      · subst heq
        rw [hn] at hm'; cases hm'
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hmem
        rcases ih i hi hm _ a r (by omega) with ⟨k', hk', r'⟩ | h
        · exact .inl ⟨k' + 1, by omega, .cons (List.getElem_mem (by omega)) r'⟩
        · exact .inr h
      · rw [hnone m' heq] at hm'; cases hm'
  case s_variantsAdt =>
    rintro _ _ _ _ _ T T_d _ _ τs' V _ rfl rfl hd - - hlτ' - - rfl hlenυ - ih hm k a r hk
    cases r with
    | variants hV hmem r =>
      obtain ⟨m, hm'⟩ := Variants.exists_lookup_of_mem hV
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hmem
      have hi' : i < (T_d.ctor m).fields.length := (hlenυ m _ hm') ▸ hi
      rcases ih m _ hm' i hi hi' hm _ a r (by omega) with ⟨k', hk', r'⟩ | h
      · obtain ⟨b, k₁, k₂, hk12, r₁, r₂⟩ := r'.of_subst rfl rfl
        have hυ := field_mem_types (T_d.ctor m) i hi'
        obtain ⟨j, hj, hn, -⟩ := rch_variance hD r₁ rfl (hD.ctor_wfVariance hd m hυ) (by decide)
        subst hn
        rw [substParams_tyVars_name (hD.lookup_nodup hd).2 hj (by omega)] at r₂
        exact .inl ⟨k₁ + k₂ + 1, by omega, .adt hd hυ hj r₁ (by omega) r₂⟩
      · exact .inr h
  case s_sharedBot => intro _ _ m; intros; subst_vars; contradiction
  case s_sharedMutBorrowDeadRight => intro _ _ m; intros; subst_vars; contradiction
  case s_sharedShrBorrowDeadRight => intro _ _ m; intros; subst_vars; contradiction
  case s_sharedMutLoanRight => intro _ _ m; intros; subst_vars; contradiction
  case s_sharedShrLoanLeft => intro _ _ m; intros; subst_vars; contradiction
  case s_sharedResLoan => intro _ _ m; intros; subst_vars; contradiction
  case s_sharedResLoanActivate => intro _ _ m; intros; subst_vars; contradiction
  case v_covariant => rintro _ _ _ _ - ih hm -; exact ih hm
  case v_contravariant => rintro _ _ _ _ - - - hv; exact absurd rfl hv
  case v_invariant => rintro _ _ _ _ - - ih - hm -; exact ih hm
  case f_subtype =>
    rintro _ _ _ _ _ - - ihS ihF k a r hk
    rcases ihS (by decide) k a r hk with ⟨k', hk', r'⟩ | h
    · exact ihF k' a r' (hk'.trans hk)
    · exact h
  case f_var => rintro _ _ _ _ _ rfl hb k a r _; cases r; exact hb
  case f_box =>
    rintro _ _ _ _ _ rfl - ih k a r hk
    cases r with | box r => exact ih k a r hk
  case f_lit => rintro _ _ _ _ _ rfl k a r _; cases r
  case f_bot => rintro _ _ _ _ _ rfl k a r _; cases r
  case f_fnPtr => rintro _ _ _ _ _ _ _ _ rfl k a r _; cases r
  case f_tuple =>
    rintro _ _ _ _ _ rfl - ih k a r hk
    cases r with
    | tuple hmem r =>
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hmem
      exact ih i hi k a r hk
  case f_mutBorrow =>
    rintro _ _ _ _ _ _ _ rfl - - - ih k a r hk
    cases r with | mutBorrow r => exact ih k a r hk
  case f_shrBorrow => rintro _ _ _ _ _ _ rfl k a r _; cases r
  case f_resBorrow =>
    rintro _ _ _ _ _ _ _ _ rfl - ih k a r hk
    cases r with | resBorrow r => exact ih k a (.mutBorrow r) hk
  case f_mutLoan =>
    rintro _ _ _ _ _ _ rfl - - ih k a r hk
    cases r with | mutLoan r => exact ih k a r hk
  case f_shrLoan =>
    rintro _ _ _ _ _ _ rfl - - ih k a r hk
    cases r with | shrLoan r => exact ih k a r hk
  case f_resLoan =>
    rintro _ _ _ _ _ _ _ _ _ rfl - - ih₁ ih₂ k a r hk
    cases r with
    | resLoanC r => exact ih₁ k a (.mutBorrow r) hk
    | resLoanF r => exact ih₂ k a (.mutLoan r) hk
  case f_adt =>
    rintro _ _ _ _ _ T_d _ _ rfl hd - - - - ih k a r hk
    cases r with
    | adt hd' hυ hj r₁ hj' r₂ =>
      obtain rfl := hd.unique hd'
      obtain ⟨hc, hF⟩ := forg_field hD hd hυ
      have hf := IH _ (by omega) hF _ _ r₁ le_rfl
      exact ih _ hj' (varIsForget_of hD hd hj hf) _ a r₂ (by omega)
  case f_cons =>
    rintro _ _ _ _ _ _ _ _ _ rfl - - - - - ih k a r hk
    cases r with
    | cons hmem r =>
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hmem
      exact ih i hi _ a r (by omega)
  case f_struct =>
    rintro _ _ _ _ _ T_d αs τs _ rfl hd - hlenτ hc1 rfl - ih k a r hk
    cases r with
    | adt hd' hυ hj r₁ hj' r₂ =>
      obtain rfl := hd.unique hd'
      obtain rfl := types_ctor_zero hc1 hυ
      obtain ⟨i, hi, rfl⟩ := mem_types hυ
      have r₃ := r₁.subst (σ := T_d.substParams αs τs) rfl
        (by rw [substParams_tyVars_name (hD.lookup_nodup hd).2 hj hj']; exact r₂)
      exact ih i hi _ a r₃ (by omega)
  case f_symbolic => rintro _ _ _ _ _ _ rfl k a r _; cases r
  case f_ifThenElse =>
    rintro _ _ _ _ _ _ _ rfl - - ih₀ ih₁ k a r hk
    cases r with
    | ite₀ r => exact ih₀ k a r hk
    | ite₁ r => exact ih₁ k a r hk
  case f_variants =>
    rintro _ _ _ _ _ _ _ _ rfl - - - - - ih k a r hk
    cases r with
    | variants hV hmem r =>
      obtain ⟨m, hm'⟩ := Variants.exists_lookup_of_mem hV
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hmem
      exact ih m _ hm' i hi _ a r (by omega)

theorem rch_forget (hD : D.WellFormed) {Γ : LftCtx} {Α : LftSet} {inside : Bool} {τ : Ty} {k : Nat} {a : String}
    (h : Forgettable D Δ Γ Α inside τ) (r : Rch D k τ (.var a)) : TyVarForget Δ a :=
  rch_forget_le hD k h k a r le_rfl

/-- A variable a field reaches is forget-marked. -/
theorem OwnedVar.forget (hD : D.WellFormed) {T : String} {T_d : TypeDecl} (hd : D.HasTypeDecl T T_d) {j : Nat}
    (h : OwnedVar D T_d j) : T_d.varIsForget j = true := by
  obtain ⟨hj, n, k, υ, hυ, r⟩ := h
  obtain ⟨hc, hF⟩ := forg_field hD hd hυ
  exact varIsForget_of hD hd hj (rch_forget hD hF r)

end Forget

section Settle
variable {W A : Type} [Worlds W A] {D : DeclCtx}

theorem mem_foldl_lifetimes {τs : List Ty} {τ : Ty} (h : τ ∈ τs) {β : Lifetime} (hβ : β ∈ τ.lifetimes) :
    β ∈ τs.foldl (fun acc τ => acc ∪ τ.lifetimes) ∅ := by
  have key : ∀ (l : List Ty) (acc : Finset Lifetime),
      β ∈ l.foldl (fun acc τ => acc ∪ τ.lifetimes) acc ↔ β ∈ acc ∨ ∃ τ ∈ l, β ∈ τ.lifetimes := by
    intro l
    induction l with
    | nil => simp
    | cons x l ih => intro acc; simp [List.foldl_cons, ih, or_assoc]
  exact (key τs ∅).2 (.inr ⟨τ, h, hβ⟩)

theorem gd_none {w : W} {lft : Option Lifetime → A} {α : Option Lifetime} (hN : α ≠ Option.none)
    (hL : ∀ β, α = some β → dead w (lft (some β)) = false) : dead w (lft α) = false := by
  obtain ⟨β, rfl⟩ := Option.ne_none_iff_exists'.1 hN
  exact hL β rfl

end Settle

end BorrowCheck.BL.Sound
