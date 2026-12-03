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
    (x.map (LftVar.shift c)).bind (LftVar.open a (k + 1)) =
      (x.bind (LftVar.open a k)).map (LftVar.shift c) := by
  rcases x with _ | ⟨γ⟩ | ⟨d, i⟩
  · rfl
  · rfl
  · by_cases hcd : c ≤ d
    · by_cases hd : d = k
      · subst hd
        rcases ha : a[i]? with _ | e
        · simp [LftVar.shift, LftVar.open, ha, hcd]
        · rcases e with _ | e
          · simp [LftVar.shift, LftVar.open, ha, hcd, LftVar.ofOpt]
          · simp [LftVar.shift, LftVar.open, ha, hcd, LftVar.ofOpt]
      · simp [LftVar.shift, LftVar.open, hcd, hd]
    · have hd : d ≠ k := by omega
      have hd1 : d ≠ k + 1 := by omega
      simp [LftVar.shift, LftVar.open, hcd, hd, hd1]

theorem Ty.openLft_shiftLft_comm (a : List (Option Lifetime)) (τ : Ty) :
    ∀ {c k : Nat}, c ≤ k →
      (τ.shiftLft c).open a (k + 1) = (τ.open a k).shiftLft c := by
  have hlist : ∀ (τs : List Ty), (∀ τ ∈ τs, ∀ {c k : Nat}, c ≤ k →
      (τ.shiftLft c).open a (k + 1) = (τ.open a k).shiftLft c) →
      ∀ {c k : Nat}, c ≤ k → (τs.map (Ty.shiftLft c)).map (Ty.open a (k + 1)) =
        (τs.map (Ty.open a k)).map (Ty.shiftLft c) := by
    intro τs ih c k hc
    simp only [List.map_map]
    exact List.map_congr_left (fun τ hτ => ih τ hτ hc)
  induction τ using Ty.induct with
  | lit | var | symbolic => intro c k _; simp only [Ty.shiftLft, Ty.open]
  | tuple τs ih => intro c k hc; simp only [Ty.shiftLft, Ty.open, hlist τs ih hc]
  | mutBorrow α p q ihp ihq =>
      intro c k hc
      simp only [Ty.shiftLft, Ty.open, LftVar.openLft_shift hc, ihp hc, ihq hc]
  | shrBorrow α τ ih =>
      intro c k hc; simp only [Ty.shiftLft, Ty.open, LftVar.openLft_shift hc, ih hc]
  | mutLoan α τ ih =>
      intro c k hc; simp only [Ty.shiftLft, Ty.open, LftVar.openLft_shift hc, ih hc]
  | shrLoan α τ ih =>
      intro c k hc; simp only [Ty.shiftLft, Ty.open, LftVar.openLft_shift hc, ih hc]
  | resLoan α p q β f ihp ihq ihf =>
      intro c k hc
      simp only [Ty.shiftLft, Ty.open, LftVar.openLft_shift hc, ihp hc, ihq hc, ihf hc]
  | resBorrow α p β f ihp ihf =>
      intro c k hc
      simp only [Ty.shiftLft, Ty.open, LftVar.openLft_shift hc, ihp hc, ihf hc]
  | box τ ih => intro c k hc; simp only [Ty.shiftLft, Ty.open, ih hc]
  | adt T αs τs ih =>
      intro c k hc
      simp only [Ty.shiftLft, Ty.open, hlist τs ih hc, List.map_map,
        Function.comp_def, LftVar.openLft_shift hc]
  | cons T n τs υs ihτ ihυ =>
      intro c k hc
      simp only [Ty.shiftLft, Ty.open, hlist τs ihτ hc, hlist υs ihυ hc]
  | bot τ ih => intro c k hc; simp only [Ty.shiftLft, Ty.open, ih hc]
  | fnPtr n C τs τ ihs ih =>
      intro c k hc
      have hc1 : c + 1 ≤ k + 1 := by omega
      simp only [Ty.shiftLft, Ty.open, hlist τs ihs hc1, ih hc1,
        LftVarConstraint.open, LftVarConstraint.shift, List.map_map, Function.comp_def,
        LftVar.openLft_shift hc1]
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro c k hc; simp only [Ty.shiftLft, Ty.open, ih₀ hc, ih₁ hc]
  | variants T τs V ihτ ihV =>
      intro c k hc
      rw [Ty.shiftLft_variants, Ty.open_variants, Ty.open_variants, Ty.shiftLft_variants,
        hlist τs ihτ hc, Variants.map_optMap_comm fun υs hυs => hlist υs (ihV υs hυs) hc]

/-! ### Instantiation -/

private theorem TypeDecl.tyArg_map_open {T_d : TypeDecl} {τs : List Ty}
    {e : Ty → Ty} {a : String} :
    T_d.tyArg (τs.map e) a = (T_d.tyArg τs a).map e := by
  cases h : T_d.typeVars.findIdx? (fun b => b.name = a) with
  | none => simp [TypeDecl.tyArg, h]
  | some j => simp [TypeDecl.tyArg, h, List.getElem?_map]


/-- Instantiating a lifetime closed under `A` commutes with opening a binder
    that does not enclose it. -/
theorem LftVar.openLft_substLftVar {T_d : TypeDecl} {A : List Nat} {k : Nat}
    (hk : A.length ≤ k) (a : List (Option Lifetime))
    {αs : List (Option LftVar)} {α : Option LftVar} (h : LftVar.ClosedIn A α) :
    (T_d.substLftVar αs α).bind (LftVar.open a k) =
      T_d.substLftVar (αs.map (·.bind (LftVar.open a k))) α := by
  rcases α with _ | ⟨γ⟩ | ⟨d, i⟩
  · rfl
  · exact TypeDecl.lftArg_map (f := (·.bind (LftVar.open a k))) rfl
  · have hd : d < A.length := by
      simp only [LftVar.ClosedIn] at h
      obtain ⟨hd, -⟩ := h
      exact hd
    simp [TypeDecl.substLftVar, LftVar.open, show d ≠ k by omega]

/-- `Ty.openLft_substDecl`, for a type closed under `A`. -/
private theorem Ty.openLft_substDecl_closedIn (T_d : TypeDecl) (a : List (Option Lifetime))
    (f : Ty) :
    ∀ (A : List Nat) (k : Nat) (αs : List (Option LftVar)) (τs : List Ty), f.ClosedIn A →
      A.length ≤ k →
      (f.substDecl T_d αs τs).open a k =
        f.substDecl T_d (αs.map (·.bind (LftVar.open a k))) (τs.map (Ty.open a k)) := by
  have hlist : ∀ (fs : List Ty),
      (∀ f ∈ fs, ∀ (A : List Nat) (k : Nat) (αs : List (Option LftVar)) (τs : List Ty),
        f.ClosedIn A → A.length ≤ k →
        (f.substDecl T_d αs τs).open a k =
          f.substDecl T_d (αs.map (·.bind (LftVar.open a k))) (τs.map (Ty.open a k))) →
      ∀ (A : List Nat) (k : Nat) (αs : List (Option LftVar)) (τs : List Ty),
      Tys.ClosedIn A fs → A.length ≤ k →
      (fs.map (Ty.substDecl T_d αs τs)).map (Ty.open a k) =
        fs.map (Ty.substDecl T_d (αs.map (·.bind (LftVar.open a k)))
          (τs.map (Ty.open a k))) := by
    intro fs ih A k αs τs h hk
    rw [Tys.LC_iff] at h
    simp only [List.map_map]
    exact List.map_congr_left (fun f hf => ih f hf A k αs τs (h f hf) hk)
  induction f using Ty.induct with
  | lit | symbolic => intro A k αs τs _ _; simp only [Ty.substDecl, Ty.open]
  | var b =>
      intro A k αs τs _ _
      simp only [Ty.substDecl, TypeDecl.tyArg_map_open]
      cases T_d.tyArg τs b with
      | none => simp only [Option.getD_none, Option.map_none, Ty.open]
      | some τ => simp only [Option.getD_some, Option.map_some]
  | tuple fs ih =>
      intro A k αs τs h hk
      simp only [Ty.ClosedIn] at h
      simp only [Ty.substDecl, Ty.open, hlist fs ih A k αs τs h hk]
  | mutBorrow α p c ihp ihc =>
      intro A k αs τs h hk
      simp only [Ty.ClosedIn] at h
      simp only [Ty.substDecl, Ty.open, LftVar.openLft_substLftVar hk a h.1,
        ihp A k αs τs h.2.1 hk, ihc A k αs τs h.2.2 hk]
  | shrBorrow α τ ih =>
      intro A k αs τs h hk
      simp only [Ty.ClosedIn] at h
      simp only [Ty.substDecl, Ty.open, LftVar.openLft_substLftVar hk a h.1,
        ih A k αs τs h.2 hk]
  | mutLoan α τ ih =>
      intro A k αs τs h hk
      simp only [Ty.ClosedIn] at h
      simp only [Ty.substDecl, Ty.open, LftVar.openLft_substLftVar hk a h.1,
        ih A k αs τs h.2 hk]
  | shrLoan α τ ih =>
      intro A k αs τs h hk
      simp only [Ty.ClosedIn] at h
      simp only [Ty.substDecl, Ty.open, LftVar.openLft_substLftVar hk a h.1,
        ih A k αs τs h.2 hk]
  | resLoan α p c β f ihp ihc ihf =>
      intro A k αs τs h hk
      simp only [Ty.ClosedIn] at h
      simp only [Ty.substDecl, Ty.open, LftVar.openLft_substLftVar hk a h.1,
        LftVar.openLft_substLftVar hk a h.2.2.2.1, ihp A k αs τs h.2.1 hk,
        ihc A k αs τs h.2.2.1 hk, ihf A k αs τs h.2.2.2.2 hk]
  | resBorrow α p β f ihp ihf =>
      intro A k αs τs h hk
      simp only [Ty.ClosedIn] at h
      simp only [Ty.substDecl, Ty.open, LftVar.openLft_substLftVar hk a h.1,
        LftVar.openLft_substLftVar hk a h.2.2.1, ihp A k αs τs h.2.1 hk,
        ihf A k αs τs h.2.2.2 hk]
  | box τ ih =>
      intro A k αs τs h hk
      simp only [Ty.ClosedIn] at h
      simp only [Ty.substDecl, Ty.open, ih A k αs τs h hk]
  | adt U βs fs ih =>
      intro A k αs τs h hk
      simp only [Ty.ClosedIn] at h
      simp only [Ty.substDecl, Ty.open, hlist fs ih A k αs τs h.2 hk, List.map_map,
        Function.comp_def]
      congr 1
      exact List.map_congr_left (fun β hβ => LftVar.openLft_substLftVar hk a (h.1 β hβ))
  | cons U m fs gs ihf ihg =>
      intro A k αs τs h hk
      simp only [Ty.ClosedIn] at h
      simp only [Ty.substDecl, Ty.open, hlist fs ihf A k αs τs h.1 hk,
        hlist gs ihg A k αs τs h.2 hk]
  | bot τ ih =>
      intro A k αs τs h hk
      simp only [Ty.ClosedIn] at h
      simp only [Ty.substDecl, Ty.open, ih A k αs τs h hk]
  | fnPtr n C fs τ ihs ih =>
      intro A k αs τs h hk
      simp only [Ty.ClosedIn] at h
      have hk1 : (n :: A).length ≤ k + 1 := by simp only [List.length_cons]; omega
      have hαs : (αs.map (·.map (LftVar.shift 0))).map (·.bind (LftVar.open a (k + 1))) =
          (αs.map (·.bind (LftVar.open a k))).map (·.map (LftVar.shift 0)) := by
        simp only [List.map_map]
        exact List.map_congr_left (fun α _ => LftVar.openLft_shift (Nat.zero_le k) a α)
      have hτs : (τs.map (Ty.shiftLft 0)).map (Ty.open a (k + 1)) =
          (τs.map (Ty.open a k)).map (Ty.shiftLft 0) := by
        simp only [List.map_map]
        exact List.map_congr_left (fun τ _ => Ty.openLft_shiftLft_comm a τ (Nat.zero_le k))
      simp only [Ty.substDecl, Ty.open, hlist fs ihs (n :: A) (k + 1) _ _ h.2.1 hk1,
        ih (n :: A) (k + 1) _ _ h.2.2 hk1, hαs, hτs, LftVarConstraint.open,
        TypeDecl.substConstraints, List.map_map, Function.comp_def]
      congr 1
      refine List.map_congr_left (fun c hc => ?_)
      rw [LftVar.openLft_substLftVar hk1 a (h.1 c hc).1,
        LftVar.openLft_substLftVar hk1 a (h.1 c hc).2, hαs]
      simp only [List.map_map, Function.comp_def]
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro A k αs τs h hk
      simp only [Ty.ClosedIn] at h
      simp only [Ty.substDecl, Ty.open, ih₀ A k αs τs h.1 hk, ih₁ A k αs τs h.2 hk]
  | variants U fs V ihf ihV =>
      intro A k αs τs h hk
      simp only [Ty.ClosedIn] at h
      rw [Ty.substDecl_variants, Ty.open_variants, Ty.substDecl_variants,
        hlist fs ihf A k αs τs h.1 hk, Variants.map_optMap_map]
      congr 1
      exact Variants.map_optMap_congr fun υs hυs => by
        rw [← List.map_map]
        exact hlist υs (ihV υs hυs) A k αs τs (Tys.LC_iff.mpr (Variants.LC_iff.mp h.2 υs hυs)) hk

/-- Instantiating a locally closed declared type commutes with opening a
    binder that does not enclose it. -/
theorem Ty.openLft_substDecl (T_d : TypeDecl) (a : List (Option Lifetime)) (f : Ty) :
    ∀ (A : List Nat) (k : Nat) (αs : List (Option LftVar)) (τs : List Ty), f.Closed →
      A.length ≤ k →
      (f.substDecl T_d αs τs).open a k =
        f.substDecl T_d (αs.map (·.bind (LftVar.open a k))) (τs.map (Ty.open a k)) :=
  fun _ k αs τs h _ =>
    Ty.openLft_substDecl_closedIn T_d a f [] k αs τs h (Nat.zero_le k)

/-! ### Opening a binder without constraints -/

/-- `Ξ ∪ {β⃗, ∅}` only makes `β⃗` live. -/
theorem LftCtx.extend_nil_live (Ξ : LftCtx) (βs : List Lifetime) :
    ∀ a, a ∈ (Ξ.extend βs []).live ↔ a ∈ Ξ.live ∨ a ∈ βs := by
  intro a
  rw [LftCtx.extend_eq_killSet]
  simp [LftCtx.kill, LftCtx.extendKilled, LftCtx.mem_extendPre_live]

end BorrowCheck.BC

end
