module

public import BorrowCheck.BL.Typing.RuleAllI

@[expose] public noncomputable section

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
set_option linter.unusedVariables false

/-! The fragment of BC's place judgement: each rule at the capabilities where its step lemma is proved, with the
    condition `PlaceLawsI.of_open` decides on; its soundness without any open field. -/

namespace BorrowCheck.BC

/-- `Ty.PlaceProj` on its proved instances. -/
inductive Ty.PlaceProjF (D : DeclCtx) (Γ : LftCtx) :
    Ty → List Proj → Capa → Ty → PathElems → Prop where
  | base : ∀ {τ : Ty} {ps : List Proj} {ps' : PathElems} {k : Capa},
      ps = [] → ps' = [] → Ty.PlaceProjF D Γ τ ps k τ ps'
  | derefBox : ∀ {v τ τ' : Ty} {ps P : List Proj} {ps' Pi : PathElems} {k : Capa},
      v = .box τ → ps = Proj.deref :: P → ps' = PathElem.deref :: Pi →
      Ty.PlaceProjF D Γ τ P k τ' Pi → Ty.PlaceProjF D Γ v ps k τ' ps'
  | derefMutBorrow : ∀ {v τ' : Ty} {α : Lifetime} {τ_p τ_c : Ty} {ps P : List Proj} {ps' Pi : PathElems} {k : Capa},
      v = .mutBorrow (some α) τ_p τ_c → ps = Proj.deref :: P → ps' = PathElem.deref :: Pi →
      Ty.PlaceProjF D Γ τ_c P k τ' Pi →
      (k ∈ ({Capa.mut, .immut, .noDerefShr} : Finset Capa) ∨ ∃ β, k = .deref β ∧ LftLe Γ (some β) (some α)) →
      Ty.PlaceProjF D Γ v ps k τ' ps'
  | derefShrBorrow : ∀ {v τ τ' : Ty} {α : Lifetime} {ps P : List Proj} {ps' Pi : PathElems} {k : Capa},
      v = .shrBorrow (some α) τ → ps = Proj.deref :: P → ps' = PathElem.deref :: Pi →
      Ty.PlaceProjF D Γ τ P k τ' Pi → (k = .immut ∨ ∃ β, k = .deref β ∧ LftLe Γ (some β) (some α)) →
      Ty.PlaceProjF D Γ v ps k τ' ps'
  | enterMutLoan : ∀ {v τ τ' : Ty} {α : Option Lifetime} {P : List Proj} {ps' Pi : PathElems} {k : Capa},
      v = .mutLoan α τ → ps' = PathElem.loan :: Pi → LftDead Γ α →
      Ty.PlaceProjF D Γ τ P k τ' Pi → Ty.PlaceProjF D Γ v P k τ' ps'
  | enterShrLoan : ∀ {v τ τ' : Ty} {α : Option Lifetime} {P : List Proj} {ps' Pi : PathElems} {k : Capa},
      v = .shrLoan α τ → ps' = PathElem.loan :: Pi → k ≠ .mut →
      Ty.PlaceProjF D Γ τ P k τ' Pi → Ty.PlaceProjF D Γ v P k τ' ps'
  | enterResLoan : ∀ {v τ τ_p τ_c τ_f : Ty} {α β : Option Lifetime} {P : List Proj} {ps' Pi : PathElems} {k : Capa},
      v = .resLoan α τ_p τ_c β τ_f → ps' = PathElem.loan :: Pi → LftLiveOpt Γ α →
      (k ∈ ({Capa.mut, .immut, .noDerefShr} : Finset Capa) ∨ ∃ γ, k = .deref γ ∧ LftLe Γ (some γ) α) →
      Ty.PlaceProjF D Γ τ_c P k τ Pi → Ty.PlaceProjF D Γ v P k τ ps'
  | fieldTuple : ∀ {v τ' : Ty} {τs : List Ty} {i : Nat} {ps P : List Proj} {ps' Pi : PathElems} {k : Capa},
      v = .tuple τs → ps = Proj.tupleField i :: P → ps' = PathElem.field i :: Pi → (hi : i < τs.length) →
      Ty.PlaceProjF D Γ τs[i] P k τ' Pi → Ty.PlaceProjF D Γ v ps k τ' ps'
  | fieldCons : ∀ {v τ' : Ty} {T : String} {n : Nat} {τs υs : List Ty} {f : Nat} {ps P : List Proj}
      {ps' Pi : PathElems} {k : Capa},
      v = .cons T n τs υs → ps = Proj.consField T n f :: P → ps' = PathElem.field f :: Pi → (hf : f < υs.length) →
      Ty.PlaceProjF D Γ υs[f] P k τ' Pi → Ty.PlaceProjF D Γ v ps k τ' ps'

/-- `Env.PlaceProj` (Place-Base) over the fragment. -/
inductive Env.PlaceProjF (D : DeclCtx) (Γ : LftCtx) (Ω : Env) (p : Place) (k : Capa)
    (τ' : Ty) (π : Path) : Prop where
  | base : ∀ {x : String} {P : List Proj} {i : Nat} {τ : Ty} {Pi : PathElems},
      p = ⟨x, P⟩ → π = ⟨i, Pi⟩ → Ω.pos x = some i → Ω.lookup i = some τ →
      Ty.PlaceProjF D Γ τ P k τ' Pi → Env.PlaceProjF D Γ Ω p k τ' π

theorem Ty.PlaceProjF.toBC {D : DeclCtx} {Γ : LftCtx} {τ τ' : Ty} {P : List Proj} {k : Capa}
    {Pi : PathElems} (h : Ty.PlaceProjF D Γ τ P k τ' Pi) : Ty.PlaceProj Γ τ P k τ' Pi := by
  induction h with
  | base h₁ h₂ => exact .base h₁ h₂
  | derefBox h₁ h₂ h₃ _ ih => exact .derefBox h₁ h₂ h₃ ih
  | derefMutBorrow h₁ h₂ h₃ _ hk ih => exact .derefMutBorrow h₁ h₂ h₃ ih hk
  | derefShrBorrow h₁ h₂ h₃ _ hk ih => exact .derefShrBorrow h₁ h₂ h₃ ih hk
  | enterMutLoan h₁ h₂ hd _ ih => exact .enterMutLoan h₁ h₂ hd ih
  | enterShrLoan h₁ h₂ hk _ ih => exact .enterShrLoan h₁ h₂ hk ih
  | enterResLoan h₁ h₂ hα hk _ ih => exact .enterResLoan h₁ h₂ hα hk ih
  | fieldTuple h₁ h₂ h₃ hi _ ih => exact .fieldTuple h₁ h₂ h₃ hi ih
  | fieldCons h₁ h₂ h₃ hf _ ih => exact .fieldCons h₁ h₂ h₃ hf ih

theorem Env.PlaceProjF.toBC {D : DeclCtx} {Γ : LftCtx} {Ω : Env} {p : Place} {k : Capa}
    {τ' : Ty} {π : Path} (h : Env.PlaceProjF D Γ Ω p k τ' π) : Env.PlaceProj Γ Ω p k τ' π := by
  obtain ⟨h₁, h₂, hx, hl, hp⟩ := h
  exact .base h₁ h₂ hx hl hp.toBC

/-- The fragment's place judgement is BC's. -/
theorem Ty.PlaceProj.toF (D : DeclCtx) {Γ : LftCtx} {τ τ' : Ty} {P : List Proj} {k : Capa} {Pi : PathElems}
    (h : Ty.PlaceProj Γ τ P k τ' Pi) : Ty.PlaceProjF D Γ τ P k τ' Pi := by
  induction h using Ty.PlaceProj.rec with
  | base h₁ h₂ => exact .base h₁ h₂
  | derefBox h₁ h₂ h₃ _ ih => exact .derefBox h₁ h₂ h₃ ih
  | derefMutBorrow h₁ h₂ h₃ _ hk ih => exact .derefMutBorrow h₁ h₂ h₃ ih hk
  | derefShrBorrow h₁ h₂ h₃ _ hk ih => exact .derefShrBorrow h₁ h₂ h₃ ih hk
  | enterMutLoan h₁ h₂ hd _ ih => exact .enterMutLoan h₁ h₂ hd ih
  | enterShrLoan h₁ h₂ hm _ ih => exact .enterShrLoan h₁ h₂ hm ih
  | enterResLoan h₁ h₂ hα hk _ ih => exact .enterResLoan h₁ h₂ hα hk ih
  | fieldTuple h₁ h₂ h₃ hi _ ih => exact .fieldTuple h₁ h₂ h₃ hi ih
  | fieldCons h₁ h₂ h₃ hf _ ih => exact .fieldCons h₁ h₂ h₃ hf ih

theorem Env.PlaceProj.toF (D : DeclCtx) {Γ : LftCtx} {Ω : Env} {p : Place} {k : Capa} {τ' : Ty} {π : Path}
    (h : Env.PlaceProj Γ Ω p k τ' π) : Env.PlaceProjF D Γ Ω p k τ' π := by
  obtain ⟨h₁, h₂, hx, hl, hp⟩ := h
  exact .base h₁ h₂ hx hl (hp.toF D)

end BorrowCheck.BC

namespace BorrowCheck.BL.RulesI

variable [Adts]

open BorrowCheck.BC FromBC BorrowCheck.BL.Clock BorrowCheck.BL.RawI BorrowCheck.BL.IslandsI
open BorrowCheck.PL.Logic (PLHeapGS WpGS)
open Iris Iris.BI

/-- Without a shared reference or a shared loan on the way, a fragment projection at `immut` is one at `mut`. -/
theorem placeProjF_mut_of_immut {D : DeclCtx} {Γ : LftCtx} {τ τ' : Ty} {P : List Proj} {Pi : PathElems}
    (h : Ty.PlaceProjF D Γ τ P .immut τ' Pi) (hs : NoShrAlong τ Pi) : Ty.PlaceProjF D Γ τ P .mut τ' Pi := by
  generalize hk : Capa.immut = k at h
  induction h with
  | base h₁ h₂ => exact .base h₁ h₂
  | derefBox h₁ h₂ h₃ _ ih =>
    subst h₁ h₃; exact .derefBox rfl h₂ rfl (ih hs hk)
  | derefMutBorrow h₁ h₂ h₃ _ _ ih =>
    subst h₁ h₃; exact .derefMutBorrow rfl h₂ rfl (ih hs hk) (.inl (by simp))
  | derefShrBorrow h₁ _ h₃ => subst h₁ h₃; exact hs.elim
  | enterMutLoan h₁ h₂ hd _ ih => subst h₁ h₂; exact .enterMutLoan rfl rfl hd (ih hs hk)
  | enterShrLoan h₁ h₂ => subst h₁ h₂; exact hs.elim
  | enterResLoan h₁ h₂ hα _ _ ih => subst h₁ h₂; exact .enterResLoan rfl rfl hα (.inl (by simp)) (ih hs hk)
  | fieldTuple h₁ h₂ h₃ hi _ ih =>
    subst h₁ h₃
    exact .fieldTuple rfl h₂ rfl hi (ih (hs hi) hk)
  | fieldCons h₁ h₂ h₃ hf _ ih =>
    subst h₁ h₃; exact .fieldCons rfl h₂ rfl hf (ih (hs hf) hk)

theorem envPlaceProjF_mut_of_immut {D : DeclCtx} {Γ : LftCtx} {Ω : Env} {p : Place} {τ : Ty} {π : Path}
    (h : Env.PlaceProjF D Γ Ω p .immut τ π) (hs : Env.NoShrAt Ω π) : Env.PlaceProjF D Γ Ω p .mut τ π := by
  obtain ⟨e₁, e₂, hx, hl, htp⟩ := h
  subst e₂
  exact .base e₁ rfl hx hl (placeProjF_mut_of_immut htp (hs _ hl))

variable {GF : BundledGFunctors} [PLHeapGS GF] [WpGS GF] {D : DeclCtx} [AdtsDecls D] [PLDecls D]
  [IslandsTok GF CI] [IslandsIdxTok0 GF CI] [LeafI GF BCK] [IslandsG GF CI interpI] [IslandsIdxTok GF CI interpI] [IslandsO GF CI interpI] [IslandsIdx GF CI interpI] [IslandsIdxW GF CI interpI] [IslandsIdxHead GF CI interpI] [IslandsFin GF CI interpI]

/-- The fragment's places have their meaning, from the proved step lemmas only; at `noDerefShr` off shared loans
    (through a shared loan it is the open field `enterShrLoanNds`, believed false). -/
theorem placeProjF_sound (hE : ClExists GF CI interpI) {Γ : LftCtx} {τ τ' : Ty}
    {P : List Proj} {k : Capa} {Pi : PathElems} (h : Ty.PlaceProjF D Γ τ P k τ' Pi) (hF : τ.Formed D)
    (hs : k = .noDerefShr → NoShrAlong τ Pi) :
    SemPlaceI GF D Γ τ P k τ' Pi := by
  induction h with
  | @base τ ps ps' k h₁ h₂ =>
    rcases capa_deref_or k with ⟨β, rfl⟩ | hd
    · subst h₁ h₂; exact placeRef_base
    · exact placeI_base h₁ h₂ hd
  | @derefBox v τ τ' ps P ps' Pi k h₁ h₂ h₃ hp ih =>
    have ih := ih (by subst h₁; cases hF; assumption) (fun e => by subst h₁ h₃; exact hs e)
    rcases capa_deref_or k with ⟨β, rfl⟩ | hd
    · subst h₁ h₂ h₃; exact placeRef_derefBoxAny (Pi := Pi) hE ih
    by_cases hk : k = .immut
    · subst hk; exact placeI_derefBox_immut hE h₁ h₂ h₃ hp.toBC ih
    · exact placeI_derefBox hE hk h₁ h₂ h₃ hp.toBC ih hd
  | @derefMutBorrow v τ' α τ_p τ_c ps P ps' Pi k h₁ h₂ h₃ hp hk ih =>
    have ih := ih (by subst h₁; cases hF; assumption) (fun e => by subst h₁ h₃; exact hs e)
    rcases capa_deref_or k with ⟨β, rfl⟩ | hd
    · subst h₁ h₂ h₃
      have hle : LftLe Γ (some β) (some α) := by
        rcases hk with hk | ⟨γ, e, hle⟩
        · simp at hk
        · cases e; exact hle
      exact placeRef_derefMutBorrow (Pi := Pi) hE hle ih
    · exact placeI_derefMutBorrow hE h₁ h₂ h₃ hp.toBC hk ih hd
  | @derefShrBorrow v τ τ' α ps P ps' Pi k h₁ h₂ h₃ hp hk ih =>
    have ih := ih (by subst h₁; cases hF; assumption) (fun e => by rcases hk with rfl | ⟨_, rfl, _⟩ <;> cases e)
    rcases hk with rfl | ⟨β, rfl, hle⟩
    · exact placeI_derefShrBorrow_immut hE h₁ h₂ h₃ hp.toBC ih
    · subst h₁ h₂ h₃; exact placeRef_derefShrBorrow (Pi := Pi) hE hle ih
  | @enterMutLoan v τ τ' α P ps' Pi k h₁ h₂ hdd hp ih =>
    have ih := ih (by subst h₁; cases hF; assumption) (fun e => by subst h₁ h₂; exact hs e)
    rcases capa_deref_or k with ⟨β, rfl⟩ | hd
    · subst h₁ h₂; exact placeRef_enterMutLoan (Pi := Pi) hdd ih
    · exact placeI_enterMutLoan h₁ h₂ hdd hp.toBC ih hd
  | @enterShrLoan v τ τ' α P ps' Pi k h₁ h₂ hk hp ih =>
    by_cases hk' : k = .immut
    · subst hk'
      exact placeI_enterShrLoan_immut h₁ h₂ hp.toBC (ih (by subst h₁; cases hF; assumption) (fun e => by cases e))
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
    exact placeI_enterResLoan_mut hE hk' hsh h₁ h₂ hα hp.toBC ih
  | @fieldTuple v τ' τs i ps P ps' Pi k h₁ h₂ h₃ hi hp ih =>
    have ih := ih (by subst h₁; cases hF with | tuple h => exact h _ (List.getElem_mem hi))
      (fun e => by subst h₁ h₃; exact hs e hi)
    rcases capa_deref_or k with ⟨β, rfl⟩ | hd
    · subst h₁ h₂ h₃; exact placeRef_fieldTupleX (Pi := Pi) hi ih
    · exact placeI_fieldTuple h₁ h₂ h₃ hi hp.toBC ih hd
  | @fieldCons v τ' T n τs υs f ps P ps' Pi k h₁ h₂ h₃ hf hp ih =>
    have ih := ih (by subst h₁; cases hF with | cons _ h => exact h _ (List.getElem_mem hf))
      (fun e => by subst h₁ h₃; exact hs e hf)
    rcases capa_deref_or k with ⟨β, rfl⟩ | hd
    · subst h₁ h₂ h₃; exact placeRef_fieldCons (Pi := Pi) hf ih
    by_cases hk : k = .immut
    · subst hk; exact placeI_fieldCons_immut h₁ h₂ h₃ hf hp.toBC ih
    · exact placeI_fieldCons h₁ h₂ h₃ hf hp.toBC ih hk hd

/-- The oracle's derivations: the fragment's, and at `noDerefShr` off shared loans. -/
def Ty.PlaceProjFN (D : DeclCtx) (Γ : LftCtx) (τ : Ty) (P : List Proj) (k : Capa) (τ' : Ty) (Pi : PathElems) :
    Prop :=
  match k with
  | .noDerefShr => Ty.PlaceProjF D Γ τ P .noDerefShr τ' Pi ∧ NoShrAlong τ Pi
  | k => Ty.PlaceProjF D Γ τ P k τ' Pi

def Env.PlaceProjFN (D : DeclCtx) (Γ : LftCtx) (Ω : Env) (p : Place) (k : Capa) (τ' : Ty) (π : Path) : Prop :=
  match k with
  | .noDerefShr => Env.PlaceProjF D Γ Ω p .noDerefShr τ' π ∧ Env.NoShrAt Ω π
  | k => Env.PlaceProjF D Γ Ω p k τ' π

theorem Ty.PlaceProjFN.out {Γ : LftCtx} {τ τ' : Ty} {P : List Proj} {k : Capa} {Pi : PathElems}
    (h : Ty.PlaceProjFN D Γ τ P k τ' Pi) :
    Ty.PlaceProjF D Γ τ P k τ' Pi ∧ (k = .noDerefShr → NoShrAlong τ Pi) := by
  cases k <;> first | exact ⟨h.1, fun _ => h.2⟩ | exact ⟨h, fun e => by cases e⟩

theorem Env.PlaceProjFN.out {Γ : LftCtx} {Ω : Env} {p : Place} {k : Capa} {τ' : Ty} {π : Path}
    (h : Env.PlaceProjFN D Γ Ω p k τ' π) :
    Env.PlaceProjF D Γ Ω p k τ' π ∧ (k = .noDerefShr → Env.NoShrAt Ω π) := by
  cases k <;> first | exact ⟨h.1, fun _ => h.2⟩ | exact ⟨h, fun e => by cases e⟩

/-- The oracle of the fragment: its own derivations, sound from the proved step lemmas only. -/
def PlaceOracle.ofFrag (hW : D.WellFormed) (hE : ClExists GF CI interpI) : PlaceOracle GF D where
  tok := Ty.PlaceProjFN D
  tokBC := fun h => h.out.1.toBC
  tokSound := fun h hF => placeProjF_sound hE h.out.1 hF h.out.2
  ok := Env.PlaceProjFN D
  toBC := fun h => h.out.1.toBC
  sound := fun h hΩ => by
    obtain ⟨⟨e₁, e₂, hx, hl, htp⟩, hs⟩ := h.out
    obtain ⟨y, hy⟩ := Inv.lookup_mem hl
    exact ⟨_, _, _, _, _, e₁, e₂, hx, hl, htp.toBC,
      placeProjF_sound hE htp (hΩ _ _ hy) (fun e => by subst e₂; exact hs e _ hl)⟩
  mutOfImmut := envPlaceProjF_mut_of_immut

end BorrowCheck.BL.RulesI
