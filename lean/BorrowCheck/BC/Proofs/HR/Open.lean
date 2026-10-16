/-
  BorrowCheck.BC.Proofs.HR.Open — commuting the opening of a binder with
  shifting and with instantiating a declaration, and the lifetimes made live by
  opening a binder without constraints. Proof-only.
-/
module

public import BorrowCheck.BC.Proofs.HR.OpenPrelude
public import BorrowCheck.BC.Proofs.HR.DeclExtend

@[expose] public section

namespace BorrowCheck.BC

/-! ### Commutation lemmas -/

/-- Opening below a shift, or shifting an opened lifetime. -/
theorem LftVar.openLft_shift {c k : Nat} (hc : c ≤ k) (a : List (Option Lifetime))
    (x : Option LftVar) :
    (x.map (LftVar.shift c)).bind (LftVar.openLft (k + 1) a) =
      (x.bind (LftVar.openLft k a)).map (LftVar.shift c) := by
  rcases x with _ | ⟨γ⟩ | ⟨d, i⟩
  · rfl
  · rfl
  · by_cases hcd : c ≤ d
    · by_cases hd : d = k
      · subst hd
        rcases ha : a[i]? with _ | e
        · simp [LftVar.shift, LftVar.openLft, ha, hcd]
        · rcases e with _ | e
          · simp [LftVar.shift, LftVar.openLft, ha, hcd, LftVar.ofOpt]
          · simp [LftVar.shift, LftVar.openLft, ha, hcd, LftVar.ofOpt]
      · simp [LftVar.shift, LftVar.openLft, hcd, hd]
    · have hd : d ≠ k := by omega
      have hd1 : d ≠ k + 1 := by omega
      simp [LftVar.shift, LftVar.openLft, hcd, hd, hd1]

theorem Value.openLft_shiftLft_comm (a : List (Option Lifetime)) (τ : Value) :
    ∀ {c k : Nat}, c ≤ k →
      (τ.shiftLft c).openLft (k + 1) a = (τ.openLft k a).shiftLft c := by
  have hlist : ∀ (τs : List Value), (∀ τ ∈ τs, ∀ {c k : Nat}, c ≤ k →
      (τ.shiftLft c).openLft (k + 1) a = (τ.openLft k a).shiftLft c) →
      ∀ {c k : Nat}, c ≤ k → (τs.map (Value.shiftLft c)).map (Value.openLft (k + 1) a) =
        (τs.map (Value.openLft k a)).map (Value.shiftLft c) := by
    intro τs ih c k hc
    simp only [List.map_map]
    exact List.map_congr_left (fun τ hτ => ih τ hτ hc)
  induction τ using Value.induct with
  | lit | var | symbolic => intro c k _; simp only [Value.shiftLft, Value.openLft]
  | tuple τs ih => intro c k hc; simp only [Value.shiftLft, Value.openLft, hlist τs ih hc]
  | mutBorrow α p q ihp ihq =>
      intro c k hc
      simp only [Value.shiftLft, Value.openLft, LftVar.openLft_shift hc, ihp hc, ihq hc]
  | shrBorrow α τ ih =>
      intro c k hc; simp only [Value.shiftLft, Value.openLft, LftVar.openLft_shift hc, ih hc]
  | mutLoan α τ ih =>
      intro c k hc; simp only [Value.shiftLft, Value.openLft, LftVar.openLft_shift hc, ih hc]
  | shrLoan α τ ih =>
      intro c k hc; simp only [Value.shiftLft, Value.openLft, LftVar.openLft_shift hc, ih hc]
  | resLoan α p q β f ihp ihq ihf =>
      intro c k hc
      simp only [Value.shiftLft, Value.openLft, LftVar.openLft_shift hc, ihp hc, ihq hc, ihf hc]
  | resBorrow α p β f ihp ihf =>
      intro c k hc
      simp only [Value.shiftLft, Value.openLft, LftVar.openLft_shift hc, ihp hc, ihf hc]
  | box τ ih => intro c k hc; simp only [Value.shiftLft, Value.openLft, ih hc]
  | adt T αs τs ih =>
      intro c k hc
      simp only [Value.shiftLft, Value.openLft, hlist τs ih hc, List.map_map,
        Function.comp_def, LftVar.openLft_shift hc]
  | cons T n τs υs ihτ ihυ =>
      intro c k hc
      simp only [Value.shiftLft, Value.openLft, hlist τs ihτ hc, hlist υs ihυ hc]
  | bot τ ih => intro c k hc; simp only [Value.shiftLft, Value.openLft, ih hc]
  | fnPtr n C τs τ ihs ih =>
      intro c k hc
      have hc1 : c + 1 ≤ k + 1 := by omega
      simp only [Value.shiftLft, Value.openLft, hlist τs ihs hc1, ih hc1,
        LftVarConstraint.openLft, LftVarConstraint.shift, List.map_map, Function.comp_def,
        LftVar.openLft_shift hc1]
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro c k hc; simp only [Value.shiftLft, Value.openLft, ih₀ hc, ih₁ hc]

/-! ### Instantiation -/

private theorem TypeDecl.tyArg_map_open {T_d : TypeDecl} {τs : List Value}
    {e : Value → Value} {a : String} :
    T_d.tyArg (τs.map e) a = (T_d.tyArg τs a).map e := by
  cases h : T_d.typeVars.findIdx? (fun b => b.name = a) with
  | none => simp [TypeDecl.tyArg, h]
  | some j => simp [TypeDecl.tyArg, h, List.getElem?_map]


/-- Instantiating a lifetime closed under `A` commutes with opening a binder
    that does not enclose it. -/
theorem LftVar.openLft_substLftVar {T_d : TypeDecl} {A : List Nat} {k : Nat}
    (hk : A.length ≤ k) (a : List (Option Lifetime))
    {αs : List (Option LftVar)} {α : Option LftVar} (h : LftVar.ClosedIn A α) :
    (T_d.substLftVar αs α).bind (LftVar.openLft k a) =
      T_d.substLftVar (αs.map (·.bind (LftVar.openLft k a))) α := by
  rcases α with _ | ⟨γ⟩ | ⟨d, i⟩
  · rfl
  · exact TypeDecl.lftArg_map (f := (·.bind (LftVar.openLft k a))) rfl
  · have hd : d < A.length := by
      simp only [LftVar.ClosedIn] at h
      cases hA : A[d]? with
      | none => rw [hA] at h; exact h.elim
      | some m => exact (List.getElem?_eq_some_iff.mp hA).1
    simp [TypeDecl.substLftVar, LftVar.openLft, show d ≠ k by omega]

/-- `Value.openLft_substDecl`, for a type closed under `A`. -/
private theorem Value.openLft_substDecl_closedIn (T_d : TypeDecl) (a : List (Option Lifetime))
    (f : Value) :
    ∀ (A : List Nat) (k : Nat) (αs : List (Option LftVar)) (τs : List Value), f.ClosedIn A →
      A.length ≤ k →
      (f.substDecl T_d αs τs).openLft k a =
        f.substDecl T_d (αs.map (·.bind (LftVar.openLft k a))) (τs.map (Value.openLft k a)) := by
  have hlist : ∀ (fs : List Value),
      (∀ f ∈ fs, ∀ (A : List Nat) (k : Nat) (αs : List (Option LftVar)) (τs : List Value),
        f.ClosedIn A → A.length ≤ k →
        (f.substDecl T_d αs τs).openLft k a =
          f.substDecl T_d (αs.map (·.bind (LftVar.openLft k a))) (τs.map (Value.openLft k a))) →
      ∀ (A : List Nat) (k : Nat) (αs : List (Option LftVar)) (τs : List Value),
      Values.ClosedIn A fs → A.length ≤ k →
      (fs.map (Value.substDecl T_d αs τs)).map (Value.openLft k a) =
        fs.map (Value.substDecl T_d (αs.map (·.bind (LftVar.openLft k a)))
          (τs.map (Value.openLft k a))) := by
    intro fs ih A k αs τs h hk
    rw [Values.LC_iff] at h
    simp only [List.map_map]
    exact List.map_congr_left (fun f hf => ih f hf A k αs τs (h f hf) hk)
  induction f using Value.induct with
  | lit | symbolic => intro A k αs τs _ _; simp only [Value.substDecl, Value.openLft]
  | var b =>
      intro A k αs τs _ _
      simp only [Value.substDecl, TypeDecl.tyArg_map_open]
      cases T_d.tyArg τs b with
      | none => simp only [Option.getD_none, Option.map_none, Value.openLft]
      | some τ => simp only [Option.getD_some, Option.map_some]
  | tuple fs ih =>
      intro A k αs τs h hk
      simp only [Value.ClosedIn] at h
      simp only [Value.substDecl, Value.openLft, hlist fs ih A k αs τs h hk]
  | mutBorrow α p c ihp ihc =>
      intro A k αs τs h hk
      simp only [Value.ClosedIn] at h
      simp only [Value.substDecl, Value.openLft, LftVar.openLft_substLftVar hk a h.1,
        ihp A k αs τs h.2.1 hk, ihc A k αs τs h.2.2 hk]
  | shrBorrow α τ ih =>
      intro A k αs τs h hk
      simp only [Value.ClosedIn] at h
      simp only [Value.substDecl, Value.openLft, LftVar.openLft_substLftVar hk a h.1,
        ih A k αs τs h.2 hk]
  | mutLoan α τ ih =>
      intro A k αs τs h hk
      simp only [Value.ClosedIn] at h
      simp only [Value.substDecl, Value.openLft, LftVar.openLft_substLftVar hk a h.1,
        ih A k αs τs h.2 hk]
  | shrLoan α τ ih =>
      intro A k αs τs h hk
      simp only [Value.ClosedIn] at h
      simp only [Value.substDecl, Value.openLft, LftVar.openLft_substLftVar hk a h.1,
        ih A k αs τs h.2 hk]
  | resLoan α p c β f ihp ihc ihf =>
      intro A k αs τs h hk
      simp only [Value.ClosedIn] at h
      simp only [Value.substDecl, Value.openLft, LftVar.openLft_substLftVar hk a h.1,
        LftVar.openLft_substLftVar hk a h.2.2.2.1, ihp A k αs τs h.2.1 hk,
        ihc A k αs τs h.2.2.1 hk, ihf A k αs τs h.2.2.2.2 hk]
  | resBorrow α p β f ihp ihf =>
      intro A k αs τs h hk
      simp only [Value.ClosedIn] at h
      simp only [Value.substDecl, Value.openLft, LftVar.openLft_substLftVar hk a h.1,
        LftVar.openLft_substLftVar hk a h.2.2.1, ihp A k αs τs h.2.1 hk,
        ihf A k αs τs h.2.2.2 hk]
  | box τ ih =>
      intro A k αs τs h hk
      simp only [Value.ClosedIn] at h
      simp only [Value.substDecl, Value.openLft, ih A k αs τs h hk]
  | adt U βs fs ih =>
      intro A k αs τs h hk
      simp only [Value.ClosedIn] at h
      simp only [Value.substDecl, Value.openLft, hlist fs ih A k αs τs h.2 hk, List.map_map,
        Function.comp_def]
      congr 1
      exact List.map_congr_left (fun β hβ => LftVar.openLft_substLftVar hk a (h.1 β hβ))
  | cons U m fs gs ihf ihg =>
      intro A k αs τs h hk
      simp only [Value.ClosedIn] at h
      simp only [Value.substDecl, Value.openLft, hlist fs ihf A k αs τs h.1 hk,
        hlist gs ihg A k αs τs h.2 hk]
  | bot τ ih =>
      intro A k αs τs h hk
      simp only [Value.ClosedIn] at h
      simp only [Value.substDecl, Value.openLft, ih A k αs τs h hk]
  | fnPtr n C fs τ ihs ih =>
      intro A k αs τs h hk
      simp only [Value.ClosedIn] at h
      have hk1 : (n :: A).length ≤ k + 1 := by simp only [List.length_cons]; omega
      have hαs : (αs.map (·.map (LftVar.shift 0))).map (·.bind (LftVar.openLft (k + 1) a)) =
          (αs.map (·.bind (LftVar.openLft k a))).map (·.map (LftVar.shift 0)) := by
        simp only [List.map_map]
        exact List.map_congr_left (fun α _ => LftVar.openLft_shift (Nat.zero_le k) a α)
      have hτs : (τs.map (Value.shiftLft 0)).map (Value.openLft (k + 1) a) =
          (τs.map (Value.openLft k a)).map (Value.shiftLft 0) := by
        simp only [List.map_map]
        exact List.map_congr_left (fun τ _ => Value.openLft_shiftLft_comm a τ (Nat.zero_le k))
      simp only [Value.substDecl, Value.openLft, hlist fs ihs (n :: A) (k + 1) _ _ h.2.1 hk1,
        ih (n :: A) (k + 1) _ _ h.2.2 hk1, hαs, hτs, LftVarConstraint.openLft,
        TypeDecl.substConstraints, List.map_map, Function.comp_def]
      congr 1
      refine List.map_congr_left (fun c hc => ?_)
      rw [LftVar.openLft_substLftVar hk1 a (h.1 c hc).1,
        LftVar.openLft_substLftVar hk1 a (h.1 c hc).2, hαs]
      simp only [List.map_map, Function.comp_def]
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro A k αs τs h hk
      simp only [Value.ClosedIn] at h
      simp only [Value.substDecl, Value.openLft, ih₀ A k αs τs h.1 hk, ih₁ A k αs τs h.2 hk]

/-- Instantiating a locally closed declared type commutes with opening a
    binder that does not enclose it. -/
theorem Value.openLft_substDecl (T_d : TypeDecl) (a : List (Option Lifetime)) (f : Value) :
    ∀ (A : List Nat) (k : Nat) (αs : List (Option LftVar)) (τs : List Value), f.Closed →
      A.length ≤ k →
      (f.substDecl T_d αs τs).openLft k a =
        f.substDecl T_d (αs.map (·.bind (LftVar.openLft k a))) (τs.map (Value.openLft k a)) :=
  fun _ k αs τs h _ =>
    Value.openLft_substDecl_closedIn T_d a f [] k αs τs h (Nat.zero_le k)

/-! ### Opening a binder without constraints -/

/-- `Ξ ∪ {β⃗, ∅}` only makes `β⃗` live. -/
theorem LftCtx.extend_nil_live (Ξ : LftCtx) (βs : List Lifetime) :
    ∀ a, a ∈ (Ξ.extend βs []).live ↔ a ∈ Ξ.live ∨ a ∈ βs := by
  intro a
  rw [LftCtx.extend_eq_killSet]
  simp [LftCtx.killSet, LftCtx.extendKilled, LftCtx.mem_extendPre_live]

end BorrowCheck.BC

end
