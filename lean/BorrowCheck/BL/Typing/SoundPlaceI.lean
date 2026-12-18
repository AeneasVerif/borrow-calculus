module

public import BorrowCheck.BL.Typing.RuleAllI

@[expose] public noncomputable section

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
set_option linter.unusedVariables false

/-! L6: BC's place judgement has its meaning from the proved step lemmas, at `noDerefShr` off shared loans; the
    place oracle of BC's derivations. -/

namespace BorrowCheck.BL.RulesI

variable [Adts]

open BorrowCheck.BC FromBC BorrowCheck.BL.Clock BorrowCheck.BL.RawI BorrowCheck.BL.IslandsI
open BorrowCheck.PL.Logic (PLHeapGS WpGS)
open Iris Iris.BI

variable {GF : BundledGFunctors} [PLHeapGS GF] [WpGS GF] {D : DeclCtx} [AdtsDecls D] [PLDecls D]
  [IslandsTok GF CI] [IslandsIdxTok0 GF CI] [IslandsExTok GF] [IslandsTokBind GF CI] [LeafI GF BCK]
  [IslandsG GF CI interpI] [IslandsIdxTok GF CI interpI] [IslandsO GF CI interpI]
  [IslandsOpenTriv GF CI interpI] [IslandsEx GF CI interpI]
  [IslandsIdx GF CI interpI] [IslandsIdxW GF CI interpI] [IslandsIdxHead GF CI interpI] [IslandsFin GF CI interpI]

/-- BC's places have their meaning, from the proved step lemmas only; at `noDerefShr` off shared loans
    (through a shared loan it is the open field `enterShrLoanNds`, believed false). -/
theorem placeProj_sound (hE : ClExists GF CI interpI) {Γ : LftCtx} {τ τ' : Ty}
    {P : List Proj} {k : Capa} {Pi : PathElems} (h : Ty.PlaceProj Γ τ P k τ' Pi) (hF : τ.Formed D)
    (hs : k = .noDerefShr → NoShrAlong τ Pi) :
    SemPlaceI GF D Γ τ P k τ' Pi := by
  induction h using Ty.PlaceProj.rec with
  | @base τ ps ps' k h₁ h₂ =>
    rcases capa_deref_or k with ⟨β, rfl⟩ | hd
    · subst h₁ h₂; exact placeRef_base
    · exact placeI_base h₁ h₂ hd
  | @derefBox v τ τ' ps P ps' Pi k h₁ h₂ h₃ hp ih =>
    have ih := ih (by subst h₁; cases hF; assumption) (fun e => by subst h₁ h₃; exact hs e)
    rcases capa_deref_or k with ⟨β, rfl⟩ | hd
    · subst h₁ h₂ h₃; exact placeRef_derefBoxAny (Pi := Pi) hE ih
    by_cases hk : k = .immut
    · subst hk; exact placeI_derefBox_immut hE h₁ h₂ h₃ hp ih
    · exact placeI_derefBox hE hk h₁ h₂ h₃ hp ih hd
  | @derefMutBorrow v τ' α τ_p τ_c ps P ps' Pi k h₁ h₂ h₃ hp hk ih =>
    have ih := ih (by subst h₁; cases hF; assumption) (fun e => by subst h₁ h₃; exact hs e)
    rcases capa_deref_or k with ⟨β, rfl⟩ | hd
    · subst h₁ h₂ h₃
      have hle : LftLe Γ (some β) (some α) := by
        rcases hk with hk | ⟨γ, e, hle⟩
        · simp at hk
        · cases e; exact hle
      exact placeRef_derefMutBorrow (Pi := Pi) hE hle ih
    · exact placeI_derefMutBorrow hE h₁ h₂ h₃ hp hk ih hd
  | @derefShrBorrow v τ τ' α ps P ps' Pi k h₁ h₂ h₃ hp hk ih =>
    have ih := ih (by subst h₁; cases hF; assumption) (fun e => by rcases hk with rfl | ⟨_, rfl, _⟩ <;> cases e)
    rcases hk with rfl | ⟨β, rfl, hle⟩
    · exact placeI_derefShrBorrow_immut hE h₁ h₂ h₃ hp ih
    · subst h₁ h₂ h₃; exact placeRef_derefShrBorrow (Pi := Pi) hE hle ih
  | @enterMutLoan v τ τ' α P ps' Pi k h₁ h₂ hdd hp ih =>
    have ih := ih (by subst h₁; cases hF; assumption) (fun e => by subst h₁ h₂; exact hs e)
    rcases capa_deref_or k with ⟨β, rfl⟩ | hd
    · subst h₁ h₂; exact placeRef_enterMutLoan (Pi := Pi) hdd ih
    · exact placeI_enterMutLoan h₁ h₂ hdd hp ih hd
  | @enterShrLoan v τ τ' α P ps' Pi k h₁ h₂ hk hp ih =>
    by_cases hk' : k = .immut
    · subst hk'
      exact placeI_enterShrLoan_immut h₁ h₂ hp (ih (by subst h₁; cases hF; assumption) (fun e => by cases e))
    cases k with
    | deref β =>
      subst h₁ h₂
      exact placeRef_enterShrLoan (Pi := Pi) (ih (by cases hF; assumption) (fun e => by cases e))
    | noDerefShr => subst h₁ h₂; exact (hs rfl).elim
    | _ => simp_all
  | @enterResLoan v τ τ_p τ_c τ_f α β P ps' Pi k h₁ h₂ hα hk hp ih =>
    have ih := ih (by subst h₁; cases hF; assumption) (fun e => by subst h₁ h₂; exact hs e)
    have hsh : τ_c.shape = τ_f.shape := by subst h₁; exact Inv.enterResLoan_shape_of_formed hF
    rcases capa_deref_or k with ⟨γ, rfl⟩ | hnd
    · have hle : LftLe Γ (some γ) α := by
        rcases hk with hk | ⟨δ, e, hle⟩
        · simp at hk
        · cases e; exact hle
      subst h₁ h₂; exact placeRef_enterResLoan (Pi := Pi) hsh hle ih
    by_cases hi : k = .immut
    · subst hi; exact placeI_enterResLoan_immut hsh h₁ h₂ hα ih
    have hk' : k = .mut ∨ k = .noDerefShr := by
      rcases hk with hk | ⟨γ, e, -⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hk
        rcases hk with hk | hk | hk
        · exact .inl hk
        · exact absurd hk hi
        · exact .inr hk
      · exact absurd e (hnd γ)
    exact placeI_enterResLoan_mut hE hk' hsh h₁ h₂ hα hp ih
  | @fieldTuple v τ' τs i ps P ps' Pi k h₁ h₂ h₃ hi hp ih =>
    have ih := ih (by subst h₁; cases hF with | tuple h => exact h _ (List.getElem_mem hi))
      (fun e => by subst h₁ h₃; exact hs e hi)
    rcases capa_deref_or k with ⟨β, rfl⟩ | hd
    · subst h₁ h₂ h₃; exact placeRef_fieldTupleX (Pi := Pi) hi ih
    · exact placeI_fieldTuple h₁ h₂ h₃ hi hp ih hd
  | @fieldCons v τ' T n τs υs f ps P ps' Pi k h₁ h₂ h₃ hf hp ih =>
    have ih := ih (by subst h₁; cases hF with | cons _ h => exact h _ (List.getElem_mem hf))
      (fun e => by subst h₁ h₃; exact hs e hf)
    rcases capa_deref_or k with ⟨β, rfl⟩ | hd
    · subst h₁ h₂ h₃; exact placeRef_fieldCons (Pi := Pi) hf ih
    by_cases hk : k = .immut
    · subst hk; exact placeI_fieldCons_immut h₁ h₂ h₃ hf hp ih
    · exact placeI_fieldCons h₁ h₂ h₃ hf hp ih hk hd

/-- The oracle's derivations: BC's, and at `noDerefShr` off shared loans. -/
def Ty.PlaceProjOk (Γ : LftCtx) (τ : Ty) (P : List Proj) (k : Capa) (τ' : Ty) (Pi : PathElems) :
    Prop :=
  match k with
  | .noDerefShr => Ty.PlaceProj Γ τ P .noDerefShr τ' Pi ∧ NoShrAlong τ Pi
  | k => Ty.PlaceProj Γ τ P k τ' Pi

def Env.PlaceProjOk (Γ : LftCtx) (Ω : Env) (p : Place) (k : Capa) (τ' : Ty) (π : Path) : Prop :=
  match k with
  | .noDerefShr => Env.PlaceProj Γ Ω p .noDerefShr τ' π ∧ Env.NoShrAt Ω π
  | k => Env.PlaceProj Γ Ω p k τ' π

theorem Ty.PlaceProjOk.out {Γ : LftCtx} {τ τ' : Ty} {P : List Proj} {k : Capa} {Pi : PathElems}
    (h : Ty.PlaceProjOk Γ τ P k τ' Pi) :
    Ty.PlaceProj Γ τ P k τ' Pi ∧ (k = .noDerefShr → NoShrAlong τ Pi) := by
  cases k <;> first | exact ⟨h.1, fun _ => h.2⟩ | exact ⟨h, fun e => by cases e⟩

theorem Env.PlaceProjOk.out {Γ : LftCtx} {Ω : Env} {p : Place} {k : Capa} {τ' : Ty} {π : Path}
    (h : Env.PlaceProjOk Γ Ω p k τ' π) :
    Env.PlaceProj Γ Ω p k τ' π ∧ (k = .noDerefShr → Env.NoShrAt Ω π) := by
  cases k <;> first | exact ⟨h.1, fun _ => h.2⟩ | exact ⟨h, fun e => by cases e⟩

/-- The oracle of BC's derivations, sound from the proved step lemmas only. -/
def PlaceOracle.ofBC (hW : D.WellFormed) (hE : ClExists GF CI interpI) : PlaceOracle GF D where
  tok := Ty.PlaceProjOk
  tokBC := fun h => h.out.1
  tokSound := fun h hF => placeProj_sound hE h.out.1 hF h.out.2
  ok := Env.PlaceProjOk
  toBC := fun h => h.out.1
  sound := fun h hΩ => by
    obtain ⟨⟨e₁, e₂, hx, hl, htp⟩, hs⟩ := h.out
    obtain ⟨y, hy⟩ := Inv.lookup_mem hl
    exact ⟨_, _, _, _, _, e₁, e₂, hx, hl, htp,
      placeProj_sound hE htp (hΩ _ _ hy) (fun e => by subst e₂; exact hs e _ hl)⟩
  mutOfImmut := envPlaceProj_mut_of_immut

end BorrowCheck.BL.RulesI
