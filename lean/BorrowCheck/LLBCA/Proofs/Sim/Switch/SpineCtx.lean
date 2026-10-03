/-
  One-hole contexts along the physical spine BC's access traverses.

  `SpineCtx` describes the position of the leaf a symbolic SWITCH refines: the
  ancestors are boxes, mutable borrows, fake mutable loans, shared loans,
  pending reserved loans, tuple fields and constructor-application fields.
  Plugging two leaves gives two values related by `LeafSwap`, an actual
  `Write`, and, for a subtype step at the leaf, a subtype step of the root.
-/
module

public import BorrowCheck.LLBCA.Proofs.Sim.Switch.LeafSwap
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.ViewUpdate.ViewUpdatePreserve
import all BorrowCheck.LLBCA.Proofs.Sim.Refinement.ViewUpdate.ViewUpdatePreserve

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

open private subtype_set_fields Read.loanSet_subset
  from BorrowCheck.LLBCA.Proofs.Sim.Refinement.ViewUpdate.ViewUpdatePreserve

inductive SpineCtx where
  | hole
  | box (C : SpineCtx)
  | mutBorrow (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p : BC.Value)
      (C : SpineCtx)
  | fakeMutLoan (α : Option Lifetime) (C : SpineCtx)
  | shrLoan (vis : Bool) (ℓ : LoanId) (α : Option Lifetime) (C : SpineCtx)
  | resLoan (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p : BC.Value)
      (vis : Bool) (β₀ : Lifetime) (β : Option Lifetime) (τ_f : BC.Value)
      (τs : List BC.Value) (C : SpineCtx)
  | tuple (vs : List Value) (i : Nat) (C : SpineCtx)
  | adt (T : String) (n : Nat) (αs : Option (List (Option Lifetime)))
      (τs : List BC.Value) (vs : List Value) (i : Nat) (C : SpineCtx)

namespace SpineCtx

def plug : SpineCtx → Value → Value
  | .hole, x => x
  | .box C, x => .box (C.plug x)
  | .mutBorrow ℓ α₀ α τ_p C, x => .mutBorrow ℓ α₀ α τ_p (C.plug x)
  | .fakeMutLoan α C, x => .fakeMutLoan α (C.plug x)
  | .shrLoan vis ℓ α C, x => .shrLoan vis ℓ α (C.plug x)
  | .resLoan ℓ α₀ α τ_p vis β₀ β τ_f τs C, x =>
      .resLoan true ℓ α₀ α τ_p (C.plug x) vis β₀ β τ_f τs
  | .tuple vs i C, x => .tuple (vs.set i (C.plug x))
  | .adt T n αs τs vs i C, x => .adt T n true αs τs (vs.set i (C.plug x))

def path : SpineCtx → PathElems
  | .hole => []
  | .box C | .mutBorrow _ _ _ _ C => .deref :: C.path
  | .fakeMutLoan _ C | .shrLoan _ _ _ C | .resLoan _ _ _ _ _ _ _ _ _ C => .loan :: C.path
  | .tuple _ i C | .adt _ _ _ _ _ i C => .field i :: C.path

/-- Every selected field exists. -/
def Valid : SpineCtx → Prop
  | .hole => True
  | .box C | .mutBorrow _ _ _ _ C | .fakeMutLoan _ C | .shrLoan _ _ _ C
  | .resLoan _ _ _ _ _ _ _ _ _ C => C.Valid
  | .tuple vs i C | .adt _ _ _ _ vs i C => i < vs.length ∧ C.Valid

theorem read {x : Value} : ∀ {C : SpineCtx}, C.Valid → Read (C.plug x) C.path x
  | .hole, _ => .base rfl rfl
  | .box _, hC => .derefBox rfl rfl (read hC)
  | .mutBorrow .., hC => .derefMutBorrow rfl rfl (read hC)
  | .fakeMutLoan .., hC => .fakeMutLoan rfl rfl (read hC)
  | .shrLoan .., hC => .shrLoan rfl rfl (read hC)
  | .resLoan .., hC => .resLoan rfl rfl (read hC)
  | .tuple _ _ _, hC => .fieldTuple rfl (List.getElem?_set_self hC.1) rfl (read hC.2)
  | .adt .., hC => .fieldAdt rfl (List.getElem?_set_self hC.1) rfl (read hC.2)

theorem write {x y : Value} : ∀ {C : SpineCtx}, C.Valid →
    Write (C.plug x) C.path y (C.plug y)
  | .hole, _ => .base rfl rfl
  | .box _, hC => .derefBox rfl rfl rfl (write hC)
  | .mutBorrow .., hC => .derefMutBorrow rfl rfl rfl (write hC)
  | .fakeMutLoan .., hC => .fakeMutLoan rfl rfl rfl (write hC)
  | .shrLoan .., hC => .shrLoan rfl rfl rfl (write hC)
  | .resLoan .., hC => .resLoan rfl rfl rfl (write hC)
  | .tuple _ _ _, hC => .fieldTuple rfl (List.getElem?_set_self hC.1) rfl
      (by simp only [plug, List.set_set]) (write hC.2)
  | .adt .., hC => .fieldAdt rfl (List.getElem?_set_self hC.1) rfl
      (by simp only [plug, List.set_set]) (write hC.2)

theorem cycleFreePath {x : Value} : ∀ {C : SpineCtx}, C.Valid →
    (C.plug x).CycleFreePath C.path
  | .hole, _ => trivial
  | .box _, hC => ⟨trivial, fun c hc => by
      cases Option.some.inj hc
      exact cycleFreePath hC⟩
  | .mutBorrow .., hC => ⟨trivial, fun c hc => by
      cases Option.some.inj hc
      exact cycleFreePath hC⟩
  | .fakeMutLoan .., hC => ⟨trivial, fun c hc => by
      cases Option.some.inj hc
      exact cycleFreePath hC⟩
  | .shrLoan .., hC => ⟨trivial, fun c hc => by
      cases Option.some.inj hc
      exact cycleFreePath hC⟩
  | .resLoan .., hC => ⟨trivial, fun c hc => by
      simp only [plug, Value.childAt] at hc
      cases Option.some.inj hc
      exact cycleFreePath hC⟩
  | .tuple _ _ _, hC => ⟨trivial, fun c hc => by
      simp only [plug, Value.childAt, List.getElem?_set_self hC.1] at hc
      cases Option.some.inj hc
      exact cycleFreePath hC.2⟩
  | .adt .., hC => ⟨trivial, fun c hc => by
      simp only [plug, Value.childAt, List.getElem?_set_self hC.1] at hc
      cases Option.some.inj hc
      exact cycleFreePath hC.2⟩

theorem toBC_congr {x y : Value} (h : x.toBC = y.toBC) :
    ∀ C : SpineCtx, (C.plug x).toBC = (C.plug y).toBC
  | .hole => h
  | .box C => by simp only [plug, Value.toBC, toBC_congr h C]
  | .mutBorrow _ _ _ _ C => by simp only [plug, Value.toBC, toBC_congr h C]
  | .fakeMutLoan _ C => by simp only [plug, Value.toBC, toBC_congr h C]
  | .shrLoan vis _ _ C => by
      cases vis with
      | false => simp only [plug, Value.toBC, toBC_congr h C]
      | true => simp only [plug, Value.toBC, toBC_congr h C]
  | .resLoan _ _ _ _ _ _ _ _ _ C => by simp only [plug, Value.toBC, toBC_congr h C]
  | .tuple _ _ C => by simp only [plug, Value.toBC, List.map_set, toBC_congr h C]
  | .adt _ _ _ _ _ _ C => by simp only [plug, Value.toBC, List.map_set, toBC_congr h C]

private theorem cons_compat_adt {D : BC.DeclCtx} {T : String} {n : Nat}
    {τs : List BC.Value} {T_d : BC.TypeDecl} {zs : List Value}
    (hT : D.HasTypeDecl T T_d) (hn : n < T_d.constructors.length)
    (hl : zs.length =
      (T_d.fieldTypes n (List.replicate T_d.lifetimes.length none) τs).length)
    (hc : ∀ k (hk : k < zs.length)
      (hk' : k < (T_d.fieldTypes n (List.replicate T_d.lifetimes.length none) τs).length),
      BC.Compat D zs[k].toBC
        (T_d.fieldTypes n (List.replicate T_d.lifetimes.length none) τs)[k]) :
    BC.Compat D (BC.Value.cons T n τs (zs.map Value.toBC))
      (.adt T (List.replicate T_d.lifetimes.length none) τs) := by
  refine .consAdt rfl rfl hT (by simp) rfl (fun _ _ => .refl rfl) hn rfl
    (by simpa using hl) ?_
  intro k hk
  have hk₁ : k < zs.length := by simpa using hk
  simpa only [List.getElem_map] using hc k hk₁ (hl ▸ hk₁)

/-- Plugging two layout-compatible leaves into a context of a well-formed
    value gives two values related by `LeafSwap`. -/
theorem swap {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} (hD : D.WellFormed)
    {x y : Value} (hxy : BC.Compat D x.toBC y.toBC) :
    ∀ {C : SpineCtx}, C.Valid → ∀ {Α : BC.LftSet} {ad : Bool},
      (C.plug x).WellFormed D Δ Γ Α ad → LeafSwap D x y (C.plug x) (C.plug y)
  | .hole, _, _, _, _ => .here
  | .box C, hC, _, _, hw => .box (swap hD hxy (C := C) hC hw)
  | .mutBorrow _ _ _ _ C, hC, _, _, hw => .mutBorrow (swap hD hxy (C := C) hC hw.2.2.1)
  | .fakeMutLoan _ C, hC, _, _, hw => .fakeMutLoan (swap hD hxy (C := C) hC hw)
  | .shrLoan _ _ _ C, hC, _, _, hw => .shrLoan (swap hD hxy (C := C) hC hw.2)
  | .resLoan _ _ _ _ _ _ _ τ_f τs C, hC, _, _, hw => by
      have hs := swap hD hxy (C := C) hC hw.2.2.2.1
      have cXY := hs.compat hxy
      obtain ⟨-, -, -, -, hcp, hpf, hseq, -, -, -, hfwf, -⟩ := hw
      have hlatest : BC.Compat D τ_f (latestFuture τ_f τs) :=
        (subtypeSequence.baseToLatest hD hfwf hseq).toCompat hD hfwf
      have cXL : BC.Compat D (C.plug x).toBC (latestFuture τ_f τs) :=
        BC.Compat.trans hcp (hpf.trans hlatest)
      refine .resLoan hs ?_
      simp only [Value.toBC]
      exact .resLoan rfl (.symm hcp) cXL
        (.symm (.resLoan rfl ((BC.Compat.symm hcp).trans cXY) (cXY.symm.trans cXL) cXY.symm))
  | .tuple vs i C, hC, _, _, hw => by
      have hwi := Values.WellFormed.get hw i (by simpa using hC.1)
      simp only [List.getElem_set_self] at hwi
      exact .tuple (List.getElem?_set_self hC.1) (by rw [List.set_set])
        (swap hD hxy (C := C) hC.2 hwi)
  | .adt T n αs τs vs i C, hC, _, _, hw => by
      obtain ⟨⟨T_d, hT, hcons, -, -, hn, hf⟩, hvs, -⟩ := hw
      have hwi := Values.WellFormed.get hvs i (by simpa using hC.1)
      simp only [List.getElem_set_self] at hwi
      have hs := swap hD hxy (C := C) hC.2 hwi
      have cXY := hs.compat hxy
      have hnone : αs = none := hcons.mp rfl
      subst hnone
      obtain ⟨hl, hc, -⟩ := hf _ rfl
      refine .adt (List.getElem?_set_self hC.1) (by rw [List.set_set]) hs ?_
      simp only [Value.toBC]
      have hX := cons_compat_adt (n := n) (τs := τs) hT hn hl hc
      have hY := cons_compat_adt (n := n) (τs := τs) (zs := vs.set i (C.plug y)) hT hn
        (by simpa using hl) (by
          intro k hk hk'
          by_cases hik : i = k
          · subst hik
            have h := hc i (by simpa using hC.1) hk'
            simp only [List.getElem_set_self] at h ⊢
            exact cXY.symm.trans h
          · have h := hc k (by simpa using hk) hk'
            simp only [List.getElem_set_ne hik] at h ⊢
            exact h)
      exact hX.trans hY.symm

/-- A subtype step at the leaf lifts to the plugged values. -/
theorem subtype {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {x y : Value}
    (hxy : ∀ (Α : BC.LftSet) (Λ : Finset LoanId), Subtype D Δ Γ Α Λ x y) :
    ∀ {C : SpineCtx}, C.Valid → ∀ {Α : BC.LftSet} {Λ : Finset LoanId},
      (C.plug x).WellFormed D Δ Γ Α → (C.plug x).loanSet ⊆ Λ →
      Subtype D Δ Γ Α Λ (C.plug x) (C.plug y)
  | .hole, _, Α, Λ, _, _ => hxy Α Λ
  | .box C, hC, _, _, hw, hvalid =>
      .box rfl rfl (subtype hxy (C := C) hC hw (by simpa [plug, Value.loanSet, Value.loans] using hvalid))
  | .mutBorrow ℓ _ _ _ C, hC, _, Λ, hw, hvalid => by
      have hid : ℓ ∈ Λ := hvalid (by simp [plug, Value.loanSet, Value.loans])
      have hv : (C.plug x).loanSet ⊆ Λ := by
        intro j hj
        exact hvalid (by simpa only [plug, Value.loanSet_mutBorrow] using
          Finset.mem_insert_of_mem hj)
      have hs := subtype hxy (C := C) hC hw.2.2.1 hv
      exact .mutBorrow rfl rfl (.refl rfl) (.refl rfl)
        (by simpa only [Finset.insert_eq_of_mem hid] using hs)
  | .fakeMutLoan _ C, hC, _, _, hw, hvalid =>
      .fakeMutLoan rfl rfl (.refl rfl)
        (subtype hxy (C := C) hC hw (by simpa [plug, Value.loanSet, Value.loans] using hvalid))
  | .shrLoan vis ℓ α C, hC, _, Λ, hw, hvalid => by
      have hid : ℓ ∈ Λ := hvalid (by simp [plug, Value.loanSet, Value.loans])
      have hinnerRead : Read (.shrLoan vis ℓ α (C.plug x)) [.loan] (C.plug x) :=
        .shrLoan rfl rfl (.base rfl rfl)
      have hs := subtype hxy (C := C) hC hw.2 (hinnerRead.loanSet_subset.trans hvalid)
      refine .shrLoan rfl rfl (.refl rfl) ?_ ?_
      · intro hhidden
        rcases hw.1 hhidden with ⟨hfalse, -⟩ | ⟨β, hβ, hle, -⟩
        · cases hfalse
        · exact Or.inr ⟨β, hβ, hle⟩
      · simpa only [Finset.insert_eq_of_mem hid] using hs
  | .resLoan ℓ α₀ α τ_p vis β₀ β τ_f τs C, hC, _, Λ, hw, hvalid => by
      have hid : ℓ ∈ Λ := hvalid (by simp [plug, Value.loanSet, Value.loans])
      have hinnerRead : Read (.resLoan true ℓ α₀ α τ_p (C.plug x) vis β₀ β τ_f τs) [.loan]
          (C.plug x) :=
        .resLoan rfl rfl (.base rfl rfl)
      have hs := subtype hxy (C := C) hC hw.2.2.2.1 (hinnerRead.loanSet_subset.trans hvalid)
      refine .resLoan rfl rfl (.refl rfl) (.refl rfl) (.refl rfl)
        (by simpa only [Finset.insert_eq_of_mem hid] using hs) (List.prefix_refl _)
        hw.2.2.2.2.2.2.1 (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
        (fun h => absurd h (by decide)) hw.2.2.2.2.2.2.2.2.1
  | .tuple vs i C, hC, _, Λ, hw, hvalid => by
      have hget : (vs.set i (C.plug x))[i]? = some (C.plug x) := List.getElem?_set_self hC.1
      have hwi := Values.WellFormed.get hw i (by simpa using hC.1)
      simp only [List.getElem_set_self] at hwi
      have hinnerRead : Read (.tuple (vs.set i (C.plug x))) [.field i] (C.plug x) :=
        .fieldTuple rfl hget rfl (.base rfl rfl)
      have hs := subtype hxy (C := C) hC.2 hwi (hinnerRead.loanSet_subset.trans hvalid)
      have h := subtype_set_fields hget hvalid hs
      simp only [List.set_set] at h
      exact .tuple rfl rfl (by simp) h
  | .adt T n αs τs vs i C, hC, _, Λ, hw, hvalid => by
      have hget : (vs.set i (C.plug x))[i]? = some (C.plug x) := List.getElem?_set_self hC.1
      have hwi := Values.WellFormed.get hw.2.1 i (by simpa using hC.1)
      simp only [List.getElem_set_self] at hwi
      have hinnerRead : Read (.adt T n true αs τs (vs.set i (C.plug x))) [.field i]
          (C.plug x) :=
        .fieldAdt rfl hget rfl (.base rfl rfl)
      have hs := subtype hxy (C := C) hC.2 hwi (hinnerRead.loanSet_subset.trans hvalid)
      have hvalid' : (Value.tuple (vs.set i (C.plug x))).loanSet ⊆ Λ := by
        simpa only [plug, Value.loanSet, Value.loans] using hvalid
      have h := subtype_set_fields hget hvalid' hs
      simp only [List.set_set] at h
      obtain ⟨_, _, hshape, -⟩ := hw.1
      refine .adt rfl rfl hshape hshape rfl (fun _ _ => .refl rfl) ?_ (by simp) h
        (fun h => absurd h (by decide))
      intro xs ys hx hy
      cases hx.symm.trans hy
      exact .refl rfl

end SpineCtx

end BorrowCheck.LLBCA

end
