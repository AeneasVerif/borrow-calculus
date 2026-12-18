module

public import BorrowCheck.BL.Typing.InvShape
public import BorrowCheck.BL.Typing.RuleMatchI
public import BorrowCheck.BL.Typing.RuleRefBoxI
public import BorrowCheck.BL.Sem.ShrNarrowLoc
public import BorrowCheck.BL.Sem.OwnRefResLoc

@[expose] public noncomputable section

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
set_option linter.unusedVariables false

/-! L6: `match` through one shared reference — the parts that stand: the inner projection, its narrowing path,
    and the agreement of the place a narrowing read reaches with the place PL evaluates. -/

namespace BorrowCheck.BL.RulesI

variable [Adts]

open BorrowCheck.BC FromBC BorrowCheck.BL.Clock BorrowCheck.BL.RawI BorrowCheck.BL.IslandsI
open BorrowCheck.PL.Logic (PLHeapGS WpGS stateInterp)
open Iris Iris.BI

/-- A projection below a shared reference through tuple fields, constructor fields, boxes, shared and mutable
    references, ended mutable loans, shared loans and reserved loans, with its path in BC and its narrowing path. -/
inductive InnerPath (Γ : LftCtx) : Ty → List Proj → PathElems → Ty → List NStep → Prop
  | base {τ : Ty} : InnerPath Γ τ [] [] τ []
  | field {τs : List Ty} {i : Nat} {P : List Proj} {Pi : PathElems} {τ' : Ty} {p : List NStep}
      (hi : i < τs.length) : InnerPath Γ τs[i] P Pi τ' p →
      InnerPath Γ (.tuple τs) (.tupleField i :: P) (.field i :: Pi) τ' (.field i :: p)
  | cons {Tn : String} {n : Nat} {τs υs : List Ty} {f : Nat} {P : List Proj} {Pi : PathElems} {τ' : Ty}
      {p : List NStep} (hf : f < υs.length) : InnerPath Γ υs[f] P Pi τ' p →
      InnerPath Γ (.cons Tn n τs υs) (.consField Tn n f :: P) (.field f :: Pi) τ' (.cfield n f :: p)
  | box {τ : Ty} {P : List Proj} {Pi : PathElems} {τ' : Ty} {p : List NStep} :
      InnerPath Γ τ P Pi τ' p → InnerPath Γ (.box τ) (.deref :: P) (.deref :: Pi) τ' (.box :: p)
  | shr {α : Lifetime} {τ : Ty} {P : List Proj} {Pi : PathElems} {τ' : Ty} {p : List NStep} :
      InnerPath Γ τ P Pi τ' p →
      InnerPath Γ (.shrBorrow (some (LftVar.free α)) τ) (.deref :: P) (.deref :: Pi) τ' (.box :: p)
  | «mut» {α : Lifetime} {τ_p τ_c : Ty} {P : List Proj} {Pi : PathElems} {τ' : Ty} {p : List NStep} :
      InnerPath Γ τ_c P Pi τ' p →
      InnerPath Γ (.mutBorrow (some (LftVar.free α)) τ_p τ_c) (.deref :: P) (.deref :: Pi) τ' (.box :: p)
  | mutLoan {α : Option Lifetime} {τ : Ty} {P : List Proj} {Pi : PathElems} {τ' : Ty} {p : List NStep} :
      LftDead Γ α → InnerPath Γ τ P Pi τ' p → InnerPath Γ (.mutLoan (LftVar.ofOpt α) τ) P (.loan :: Pi) τ' p
  | shrLoan {α : Option Lifetime} {τ : Ty} {P : List Proj} {Pi : PathElems} {τ' : Ty} {p : List NStep} :
      InnerPath Γ τ P Pi τ' p → InnerPath Γ (.shrLoan (LftVar.ofOpt α) τ) P (.loan :: Pi) τ' p
  | resLoan {α β : Option Lifetime} {τ_p τ_c τ_f : Ty} {P : List Proj} {Pi : PathElems} {τ' : Ty} {p : List NStep} :
      LftLiveOpt Γ α → InnerPath Γ τ_c P Pi τ' p →
      InnerPath Γ (.resLoan (LftVar.ofOpt α) τ_p τ_c (LftVar.ofOpt β) τ_f) P (.loan :: Pi) τ' p

/-- The proved condition of `match` through shared references, at the scrutinee's type `τ`: the path is a prefix
    focused at `mut` (so crossing no shared reference nor shared loan) ending at a cell `&α τ_r`, then
    `deref`, then an inner projection to `τ` through tuple fields, constructor fields, boxes, further shared
    references and mutable references, ended mutable loans, shared loans and reserved loans. -/
def MatchShrOk (ok : LftCtx → Env → Place → Capa → Ty → Path → Prop) (D : DeclCtx) (Γ : LftCtx) (Ω : Env)
    (p : Place) (π : Path) (τ : Ty) : Prop :=
  (∃ (P₁ P₂ : List Proj) (π₁ : Path) (Pi₂ : PathElems) (α : Lifetime) (τ_r : Ty) (ns : List NStep),
    p.projs = P₁ ++ Proj.deref :: P₂ ∧ π = ⟨π₁.pos, π₁.projs ++ PathElem.deref :: Pi₂⟩ ∧
    ok Γ Ω ⟨p.var, P₁⟩ .mut (.shrBorrow (some (LftVar.free α)) τ_r) π₁ ∧
    InnerPath Γ τ_r P₂ Pi₂ τ ns)

theorem declAlts_tags_nodup {A : Type} (T_d : TypeDecl) (ss : List Shape) (sks : List Ty) (a₀ : A) (cs : List A)
    (σs : List (Share A BCLeaf Shape)) : ((declAlts T_d ss sks a₀ cs σs).map Prod.fst).Nodup := by
  have : (declAlts T_d ss sks a₀ cs σs).map Prod.fst = List.range T_d.constructors.length := by
    apply List.ext_getElem <;> simp [declAlts]
  rw [this]; exact List.nodup_range

/-- L1: the inner projection to a declared type with a constructor is a nom-last narrowing path of the share. -/
theorem innerPath_narrowPathL {D : DeclCtx} [AdtsDecls D] {ι : Interp CAtom} {T : String} {T_d : TypeDecl}
    {αs : List (Option Lifetime)} {τs : List Ty} (hT : D.HasTypeDecl T T_d) (hne : T_d.constructors ≠ [])
    (hz : ∀ C ∈ T_d.constructors, C.exists = [])
    {τ : Ty} {P : List Proj} {Pi : PathElems} {ns : List NStep}
    {Γ₀ : LftCtx} (h : InnerPath Γ₀ τ P Pi (.adt T (αs.map LftVar.ofOpt) τs) ns) (hF : τ.Formed D) :
    (shareIn ι τ).NarrowPathL ns := by
  generalize e : Ty.adt T (αs.map LftVar.ofOpt) τs = τa at h
  induction h with
  | base =>
    subst e
    rw [shareIn_adt']
    refine .nom ?_ ?_ ?_
    · rw [unfoldEx_shareIn_adt hT, declAltsEx_allZero_iff]; exact hz
    · rw [unfold_shareIn_adt hT αs τs hz]
      unfold declAlts
      simpa using hne
    · rw [unfold_shareIn_adt hT αs τs hz]
      exact declAlts_tags_nodup ..
  | @field τs' i _ _ _ _ hi _ ih =>
    rw [shareIn_tuple]
    have hi' : i < (τs'.map (shareIn ι)).length := by simpa using hi
    refine .field hi' ?_
    rw [List.getElem_map]
    exact ih ((Ty.Formed.tuple_iff _).1 hF _ (List.getElem_mem hi)) e
  | @cons Tn n τs' υs f _ _ _ _ hf _ ih =>
    rw [shareIn_cons]
    have hf' : f < (υs.map (shareIn ι)).length := by simpa using hf
    refine .cfield hf' ?_
    rw [List.getElem_map]
    exact ih (((Ty.Formed.cons_iff ..).1 hF).2 _ (List.getElem_mem hf)) e
  | @box τ' _ _ _ _ _ ih =>
    rw [shareIn_box]
    exact .box rfl (pinOf_shareIn ι τ') (ih ((Ty.Formed.box_iff _).1 hF) e)
  | shr _ ih =>
    rw [shareIn_shrBorrow]
    exact .shr rfl (ih ((Ty.Formed.shrBorrow_iff ..).1 hF) e)
  | «mut» _ ih =>
    rw [shareIn_mutBorrow]
    exact .edit rfl (ih ((Ty.Formed.mutBorrow_iff ..).1 hF).2 e)
  | mutLoan _ _ ih =>
    rw [shareIn_mutLoan]
    exact .ended (ih ((Ty.Formed.mutLoan_iff ..).1 hF) e)
  | shrLoan _ ih =>
    rw [shareIn_shrLoan]
    exact .shown (ih ((Ty.Formed.shrLoan_iff ..).1 hF) e)
  | resLoan _ _ ih =>
    rw [shareIn_resLoan (Inv.enterResLoan_shape_of_formed hF)]
    exact .owner (ih ((Ty.Formed.resLoan_iff ..).1 hF).2.1 e)

theorem write_box_inv' {τ τn τo : Ty} {Pi : PathElems} (h : Ty.Write (.box τ) (.deref :: Pi) τn τo) :
    ∃ τ₁, τo = .box τ₁ ∧ Ty.Write τ Pi τn τ₁ := by
  cases h <;> simp_all

theorem write_cons_inv' {v : Ty} {ps : PathElems} {Tn : String} {n : Nat} {τs υs : List Ty} {i : Nat}
    {τn τo : Ty} {Pi : PathElems} (h : Ty.Write v ps τn τo) (hv : v = .cons Tn n τs υs) (hp : ps = .field i :: Pi) :
    ∃ τ₁, ∃ hi : i < υs.length, τo = .cons Tn n τs (υs.set i τ₁) ∧ Ty.Write υs[i] Pi τn τ₁ := by
  cases h with
  | fieldCons e₁ e₂ e₃ e₄ e₅ =>
    subst e₃ e₄
    simp only [List.cons.injEq, PathElem.field.injEq] at hp
    obtain ⟨rfl, rfl⟩ := hp
    rw [e₁] at hv
    simp only [Ty.cons.injEq] at hv
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hv
    obtain ⟨hi, e⟩ := List.getElem?_eq_some_iff.mp e₂
    exact ⟨_, hi, rfl, e ▸ e₅⟩
  | _ => simp_all

theorem write_shrBorrow_inv {α : Option LftVar} {τ τn τo : Ty} {Pi : PathElems}
    (h : Ty.Write (.shrBorrow α τ) (.deref :: Pi) τn τo) : ∃ τ₁, τo = .shrBorrow α τ₁ ∧ Ty.Write τ Pi τn τ₁ := by
  cases h <;> simp_all

theorem write_mutBorrow_inv'' {α : Option LftVar} {τ_p τ_c τn τo : Ty} {Pi : PathElems}
    (h : Ty.Write (.mutBorrow α τ_p τ_c) (.deref :: Pi) τn τo) :
    ∃ τ₁, τo = .mutBorrow α τ_p τ₁ ∧ Ty.Write τ_c Pi τn τ₁ := by
  cases h <;> simp_all

theorem write_shrLoan_inv {α : Option LftVar} {τ τn τo : Ty} {Pi : PathElems}
    (h : Ty.Write (.shrLoan α τ) (.loan :: Pi) τn τo) : ∃ τ₁, τo = .shrLoan α τ₁ ∧ Ty.Write τ Pi τn τ₁ := by
  cases h <;> simp_all

theorem write_resLoan_inv {α β : Option LftVar} {τ_p τ_c τ_f τn τo : Ty} {Pi : PathElems}
    (h : Ty.Write (.resLoan α τ_p τ_c β τ_f) (.loan :: Pi) τn τo) :
    ∃ τ₁, τo = .resLoan α τ_p τ₁ β τ_f ∧ Ty.Write τ_c Pi τn τ₁ := by
  cases h <;> simp_all

theorem innerPath_write_shape {τ τa τn τ' : Ty} {P : List Proj} {Pi : PathElems} {ns : List NStep}
    {Γ₀ : LftCtx} (h : InnerPath Γ₀ τ P Pi τa ns) (hw : Ty.Write τ Pi τn τ') (hs : τn.shape = τa.shape) : τ'.shape = τ.shape := by
  induction h generalizing τ' with
  | base => rw [write_nil_inv hw]; exact hs
  | @field τs i _ _ _ _ hi _ ih =>
    obtain ⟨τ₁, _hi, rfl, hw'⟩ := write_tuple_inv hw rfl rfl
    have := ih hw' hs
    simp only [Ty.shape, List.map_set, this]
    rw [show τs[i].shape = (τs.map Ty.shape)[i]'(by simpa using hi) from (List.getElem_map ..).symm,
      List.set_getElem_self]
  | @cons Tn n τs υs f _ _ _ _ hf _ ih =>
    obtain ⟨τ₁, _hi, rfl, hw'⟩ := write_cons_inv' hw rfl rfl
    simp [Ty.shape]
  | box _ ih =>
    obtain ⟨τ₁, rfl, hw'⟩ := write_box_inv' hw
    simp [Ty.shape, ih hw' hs]
  | shr _ ih =>
    obtain ⟨τ₁, rfl, hw'⟩ := write_shrBorrow_inv hw
    simp [Ty.shape, ih hw' hs]
  | «mut» _ ih =>
    obtain ⟨τ₁, rfl, hw'⟩ := write_mutBorrow_inv'' hw
    simp [Ty.shape, ih hw' hs]
  | mutLoan _ _ ih =>
    obtain ⟨τ₁, rfl, hw'⟩ := write_mutLoan_inv' hw
    simp [Ty.shape, ih hw' hs]
  | shrLoan _ ih =>
    obtain ⟨τ₁, rfl, hw'⟩ := write_shrLoan_inv hw
    simp [Ty.shape, ih hw' hs]
  | resLoan _ _ ih =>
    obtain ⟨τ₁, rfl, hw'⟩ := write_resLoan_inv hw
    simp [Ty.shape, ih hw' hs]

/-- A write below a place splits at the place: the write of the place's new type there. -/
theorem placeProj_write_split {Γ : LftCtx} {τ υ : Ty} {P : List Proj} {k : Capa} {Pi : PathElems}
    (hp : Ty.PlaceProj Γ τ P k υ Pi) :
    ∀ {Q : PathElems} {τn τ' : Ty}, Ty.Write τ (Pi ++ Q) τn τ' → ∃ υ', Ty.Write υ Q τn υ' ∧ Ty.Write τ Pi υ' τ' := by
  induction hp using Ty.PlaceProj.rec with
  | base _ h2 => subst h2; intro Q τn τ' hw; exact ⟨τ', hw, .empty rfl⟩
  | derefBox h1 _ h3 _ ih =>
    subst h1 h3; intro Q τn τ' hw
    rw [List.cons_append] at hw
    obtain ⟨τ₁, rfl, hw'⟩ := write_box_inv' hw
    obtain ⟨υ', h₁, h₂⟩ := ih hw'
    exact ⟨υ', h₁, .derefBox rfl rfl rfl h₂⟩
  | derefMutBorrow h1 _ h3 _ _ ih =>
    subst h1 h3; intro Q τn τ' hw
    rw [List.cons_append] at hw
    obtain ⟨τ₁, rfl, hw'⟩ := write_mutBorrow_inv'' hw
    obtain ⟨υ', h₁, h₂⟩ := ih hw'
    exact ⟨υ', h₁, .mutBorrow (α := some _) rfl rfl rfl h₂⟩
  | derefShrBorrow h1 _ h3 _ _ ih =>
    subst h1 h3; intro Q τn τ' hw
    rw [List.cons_append] at hw
    obtain ⟨τ₁, rfl, hw'⟩ := write_shrBorrow_inv hw
    obtain ⟨υ', h₁, h₂⟩ := ih hw'
    exact ⟨υ', h₁, .shrBorrow (α := some _) rfl rfl rfl h₂⟩
  | enterMutLoan h1 h2 _ _ ih =>
    subst h1 h2; intro Q τn τ' hw
    rw [List.cons_append] at hw
    obtain ⟨τ₁, rfl, hw'⟩ := write_mutLoan_inv' hw
    obtain ⟨υ', h₁, h₂⟩ := ih hw'
    exact ⟨υ', h₁, .mutLoan rfl rfl rfl h₂⟩
  | enterShrLoan h1 h2 _ _ ih =>
    subst h1 h2; intro Q τn τ' hw
    rw [List.cons_append] at hw
    obtain ⟨τ₁, rfl, hw'⟩ := write_shrLoan_inv hw
    obtain ⟨υ', h₁, h₂⟩ := ih hw'
    exact ⟨υ', h₁, .shrLoan rfl rfl rfl h₂⟩
  | enterResLoan h1 h2 _ _ _ ih =>
    subst h1 h2; intro Q τn τ' hw
    rw [List.cons_append] at hw
    obtain ⟨τ₁, rfl, hw'⟩ := write_resLoan_inv hw
    obtain ⟨υ', h₁, h₂⟩ := ih hw'
    exact ⟨υ', h₁, .resLoan rfl rfl rfl h₂⟩
  | fieldTuple h1 _ h3 hi _ ih =>
    subst h1 h3; intro Q τn τ' hw
    rw [List.cons_append] at hw
    obtain ⟨τ₁, _hi, rfl, hw'⟩ := write_tuple_inv hw rfl rfl
    obtain ⟨υ', h₁, h₂⟩ := ih hw'
    exact ⟨υ', h₁, .fieldTuple rfl rfl rfl hi h₂⟩
  | fieldCons h1 _ h3 hf _ ih =>
    subst h1 h3; intro Q τn τ' hw
    rw [List.cons_append] at hw
    obtain ⟨τ₁, _hi, rfl, hw'⟩ := write_cons_inv' hw rfl rfl
    obtain ⟨υ', h₁, h₂⟩ := ih hw'
    exact ⟨υ', h₁, .fieldCons rfl rfl rfl hf h₂⟩

theorem envPlaceProj_write_split {Γ : LftCtx} {Ω Ω' : Env} {p : Place} {k : Capa} {υ τn : Ty} {π₁ : Path}
    {Q : PathElems} (hp : Env.PlaceProj Γ Ω p k υ π₁) (hw : Env.Write Ω ⟨π₁.pos, π₁.projs ++ Q⟩ τn Ω') :
    ∃ υ', Ty.Write υ Q τn υ' ∧ Env.Write Ω π₁ υ' Ω' := by
  obtain ⟨-, rfl, -, hl, htp⟩ := hp
  obtain ⟨e, rfl, hl', hw'⟩ := hw
  simp only [Path.mk.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  rw [hl] at hl'
  cases hl'
  obtain ⟨υ', h₁, h₂⟩ := placeProj_write_split htp hw'
  exact ⟨υ', h₁, .base rfl rfl hl h₂⟩

theorem narrowAt_ptr_inv {b : BC.Shape} {σ U' : Share CAtom BCK BC.Shape} {p : List NStep} {k : Nat}
    (hnr : ∀ π a L, π ≠ .none → π ≠ .show → σ ≠ .life π a (.none L)) (h : (Share.ptr b σ).NarrowAt (.box :: p) k U') :
    ∃ σ', σ.NarrowAt p k σ' ∧ U' = .ptr b σ' := by
  cases h with
  | box h => exact ⟨_, h, rfl⟩
  | shr h => exact absurd rfl (hnr _ _ _ (by simp) (by simp))
  | edit h => exact absurd rfl (hnr _ _ _ (by simp) (by simp))

theorem innerPath_notRead {Γ₀ : LftCtx} {ι : Interp CAtom} {τ τa : Ty} {P : List Proj} {Pi : PathElems}
    {p : List NStep} (hin : InnerPath Γ₀ τ P Pi τa p)
    (ha : ∀ π a L, π ≠ .none → π ≠ .show → shareIn ι τa ≠ .life π a (.none L)) :
    ∀ π a L, π ≠ .none → π ≠ .show → shareIn ι τ ≠ .life π a (.none L) := by
  cases hin with
  | base => exact ha
  | field => intro X a L _ _ h; rw [shareIn_tuple] at h; cases h
  | cons => intro X a L _ _ h; rw [shareIn_cons] at h; cases h
  | box => intro X a L _ _ h; rw [shareIn_box] at h; cases h
  | shr => intro X a L _ _ h; rw [shareIn_shrBorrow] at h; cases h
  | «mut» => intro X a L _ _ h; rw [shareIn_mutBorrow] at h; cases h
  | mutLoan => intro X a L h₁ _ h; rw [shareIn_mutLoan] at h; exact h₁ (Share.life.inj h).1.symm
  | shrLoan => intro X a L _ h₂ h; rw [shareIn_shrLoan] at h; exact h₂ (Share.life.inj h).1.symm
  | @resLoan _ _ _ τ_c τ_f =>
    intro X a L _ _ h
    by_cases hs : τ_c.shape = τ_f.shape
    · rw [shareIn_resLoan hs] at h; cases (Share.life.inj h).2.2
    · rw [shareIn_resLoan_ne hs] at h
      generalize ι.layoutOf τ_c = L' at h
      cases L' <;> simp [Share.absurdOf] at h

theorem adt_notRead {ι : Interp CAtom} {T : String} {αs : List (Option Lifetime)} {τs : List Ty} :
    ∀ π a L, π ≠ .none → π ≠ .show → shareIn ι (.adt T (αs.map LftVar.ofOpt) τs) ≠ .life π a (.none L) := by
  intro X a L _ _ h; rw [shareIn_adt'] at h; cases h

theorem readAtom_variant_nil {b : BC.Shape} {alts : List (Nat × List (Share CAtom BCK BC.Shape))} {a : CAtom}
    (h : (Share.variant b alts).ReadAtom [] a) : False := by
  generalize e : ([] : List NStep) = p at h
  cases h with
  | cfield => cases e

theorem readAtom_adt {ι : Interp CAtom} {T : String} {αs : List (Option Lifetime)} {τs : List Ty} {a : CAtom} :
    ¬ (shareIn ι (.adt T (αs.map LftVar.ofOpt) τs)).ReadAtom [] a := by
  intro h
  rw [shareIn_adt'] at h
  cases h with
  | nom h => exact readAtom_variant_nil h

/-- The references and reserved owners an inner path crosses are at the atoms of its live lifetimes. -/
theorem innerPath_readAtom {D : DeclCtx} {Γ₀ : LftCtx} {ι : Interp CAtom} {τ : Ty} {T : String}
    {αs : List (Option Lifetime)} {τs : List Ty} {P : List Proj} {Pi : PathElems}
    {ns : List NStep} (hin : InnerPath Γ₀ τ P Pi (.adt T (αs.map LftVar.ofOpt) τs) ns)
    (hv : τ.allLifetimes (LftValidV Γ₀)) (hF : τ.Formed D) {a : CAtom} :
    (shareIn ι τ).ReadAtom ns a → ∃ β, LftLive Γ₀ β ∧ ι.lft (some β) = a := by
  revert hv hF
  generalize e : Ty.adt T (αs.map LftVar.ofOpt) τs = τa at hin
  induction hin with
  | base => intro _ _; subst e; exact fun h => (readAtom_adt h).elim
  | @field τs i _ _ _ _ hi _ ih =>
    intro hv hF h
    simp only [Ty.allLifetimes] at hv
    rw [shareIn_tuple] at h
    cases h with
    | field h' h =>
      rw [List.getElem_map] at h
      exact ih e (hv _ (List.getElem_mem hi)) ((Ty.Formed.tuple_iff _).1 hF _ (List.getElem_mem hi)) h
  | @cons Tn n τs υs f _ _ _ _ hf _ ih =>
    intro hv hF h
    simp only [Ty.allLifetimes] at hv
    rw [shareIn_cons] at h
    cases h with
    | cfield h' h =>
      rw [List.getElem_map] at h
      exact ih e (hv _ (List.getElem_mem hf)) (((Ty.Formed.cons_iff ..).1 hF).2 _ (List.getElem_mem hf)) h
  | box hin ih =>
    intro hv hF h
    simp only [Ty.allLifetimes] at hv
    rw [shareIn_box] at h
    have ha := innerPath_notRead (ι := ι) hin (e ▸ adt_notRead)
    generalize hs : shareIn ι _ = σ at h
    cases h with
    | here => exact absurd hs (ha _ _ _ (by simp) (by simp))
    | shr _ => exact absurd hs (ha _ _ _ (by simp) (by simp))
    | box h => subst hs; exact ih e hv ((Ty.Formed.box_iff _).1 hF) h
    | editHere => exact absurd hs (ha _ _ _ (by simp) (by simp))
    | edit _ => exact absurd hs (ha _ _ _ (by simp) (by simp))
  | @shr β _ _ _ _ _ _ ih =>
    intro hv hF h
    simp only [Ty.allLifetimes] at hv
    rw [shareIn_shrBorrow] at h
    cases h with
    | here => exact ⟨β, LftValidV_free.1 hv.1, rfl⟩
    | shr h => exact ih e hv.2 ((Ty.Formed.shrBorrow_iff ..).1 hF) h
    | box h => cases h
  | @«mut» β _ _ _ _ _ _ _ ih =>
    intro hv hF h
    simp only [Ty.allLifetimes] at hv
    rw [shareIn_mutBorrow] at h
    cases h with
    | editHere => exact ⟨β, LftValidV_free.1 hv.1, rfl⟩
    | edit h => exact ih e hv.2.2 ((Ty.Formed.mutBorrow_iff ..).1 hF).2 h
    | box h =>
      cases h with
      | ownerHere => exact ⟨β, LftValidV_free.1 hv.1, rfl⟩
      | owner h => exact ih e hv.2.2 ((Ty.Formed.mutBorrow_iff ..).1 hF).2 h
  | mutLoan _ _ ih =>
    intro hv hF h
    simp only [Ty.allLifetimes] at hv
    rw [shareIn_mutLoan] at h
    cases h with
    | ended h => exact ih e hv.2 ((Ty.Formed.mutLoan_iff ..).1 hF) h
  | shrLoan _ ih =>
    intro hv hF h
    simp only [Ty.allLifetimes] at hv
    rw [shareIn_shrLoan] at h
    cases h with
    | shown h => exact ih e hv.2 ((Ty.Formed.shrLoan_iff ..).1 hF) h
  | @resLoan α _ _ _ _ _ _ _ _ hα _ ih =>
    intro hv hF h
    simp only [Ty.allLifetimes] at hv
    rw [shareIn_resLoan (Inv.enterResLoan_shape_of_formed hF)] at h
    cases h with
    | ownerHere =>
      cases α with
      | none => exact hα.elim
      | some α => exact ⟨α, hα, rfl⟩
    | owner h => exact ih e hv.2.2.1 ((Ty.Formed.resLoan_iff ..).1 hF).2.1 h

theorem loanAtom_variant_nil {b : BC.Shape} {alts : List (Nat × List (Share CAtom BCK BC.Shape))} {a : CAtom}
    (h : (Share.variant b alts).LoanAtom [] a) : False := by
  generalize e : ([] : List NStep) = p at h
  cases h with
  | cfield => cases e

theorem loanAtom_adt {ι : Interp CAtom} {T : String} {αs : List (Option Lifetime)} {τs : List Ty} {a : CAtom} :
    ¬ (shareIn ι (.adt T (αs.map LftVar.ofOpt) τs)).LoanAtom [] a := by
  intro h
  rw [shareIn_adt'] at h
  cases h with
  | nom h => exact loanAtom_variant_nil h

/-- The lenders an inner path crosses are at the atoms of its ended lifetimes. -/
theorem innerPath_loanAtom {D : DeclCtx} {Γ₀ : LftCtx} {ι : Interp CAtom} {τ : Ty} {T : String}
    {αs : List (Option Lifetime)} {τs : List Ty} {P : List Proj} {Pi : PathElems} {ns : List NStep}
    (hin : InnerPath Γ₀ τ P Pi (.adt T (αs.map LftVar.ofOpt) τs) ns) (hF : τ.Formed D) {a : CAtom} :
    (shareIn ι τ).LoanAtom ns a → ∃ α, LftDead Γ₀ α ∧ ι.lft α = a := by
  revert hF
  generalize e : Ty.adt T (αs.map LftVar.ofOpt) τs = τa at hin
  induction hin with
  | base => intro _; subst e; exact fun h => (loanAtom_adt h).elim
  | @field τs i _ _ _ _ hi _ ih =>
    intro hF h
    rw [shareIn_tuple] at h
    cases h with
    | field h' h =>
      rw [List.getElem_map] at h
      exact ih e ((Ty.Formed.tuple_iff _).1 hF _ (List.getElem_mem hi)) h
  | @cons Tn n τs υs f _ _ _ _ hf _ ih =>
    intro hF h
    rw [shareIn_cons] at h
    cases h with
    | cfield h' h =>
      rw [List.getElem_map] at h
      exact ih e (((Ty.Formed.cons_iff ..).1 hF).2 _ (List.getElem_mem hf)) h
  | box hin ih =>
    intro hF h
    rw [shareIn_box] at h
    generalize hs : shareIn ι _ = σ at h
    cases h with
    | shr _ => exact absurd hs (innerPath_notRead hin (e ▸ adt_notRead) _ _ _ (by simp) (by simp))
    | box h => subst hs; exact ih e ((Ty.Formed.box_iff _).1 hF) h
    | edit _ => exact absurd hs (innerPath_notRead hin (e ▸ adt_notRead) _ _ _ (by simp) (by simp))
  | shr _ ih =>
    intro hF h
    rw [shareIn_shrBorrow] at h
    cases h with
    | shr h => exact ih e ((Ty.Formed.shrBorrow_iff ..).1 hF) h
    | box h => cases h
  | «mut» _ ih =>
    intro hF h
    rw [shareIn_mutBorrow] at h
    cases h with
    | edit h => exact ih e ((Ty.Formed.mutBorrow_iff ..).1 hF).2 h
    | box h => cases h with | owner h => exact ih e ((Ty.Formed.mutBorrow_iff ..).1 hF).2 h
  | @mutLoan α _ _ _ _ _ hd _ ih =>
    intro hF h
    rw [shareIn_mutLoan] at h
    cases h with
    | here => exact ⟨α, hd, by simp⟩
    | ended h => exact ih e ((Ty.Formed.mutLoan_iff ..).1 hF) h
  | shrLoan _ ih =>
    intro hF h
    rw [shareIn_shrLoan] at h
    cases h with
    | shown h => exact ih e ((Ty.Formed.shrLoan_iff ..).1 hF) h
  | resLoan _ _ ih =>
    intro hF h
    rw [shareIn_resLoan (Inv.enterResLoan_shape_of_formed hF)] at h
    cases h with
    | owner h => exact ih e ((Ty.Formed.resLoan_iff ..).1 hF).2.1 h

/-- The reference narrowed along the inner projection is at the share of BC's written type. -/
theorem narrowAt_write {D : DeclCtx} [AdtsDecls D] (hD : D.WellFormed) {ι : Interp CAtom} {T : String}
    {T_d : TypeDecl} {αs : List (Option Lifetime)} {τs : List Ty} (hT : D.HasTypeDecl T T_d)
    (hlen : τs.length = T_d.typeVars.length) (hz : ∀ C ∈ T_d.constructors, C.exists = [])
    {k : Nat} {τ : Ty} {P : List Proj} {Pi : PathElems}
    {ns : List NStep} {Γ₀ : LftCtx} (h : InnerPath Γ₀ τ P Pi (.adt T (αs.map LftVar.ofOpt) τs) ns) (hF : τ.Formed D) :
    ∀ {U' : Share CAtom BCK BC.Shape} {τ' : Ty}, (shareIn ι τ).NarrowAt ns k U' →
      Ty.Write τ Pi (.cons T k τs ((T_d.ctor k).types.map (Ty.subst (T_d.substParams αs τs)))) τ' →
      U' = shareIn ι τ' := by
  revert hF
  generalize e : Ty.adt T (αs.map LftVar.ofOpt) τs = τa at h
  induction h with
  | base =>
    subst e
    intro hF U' τ' hN hW
    rw [write_nil_inv hW]
    rw [shareIn_adt'] at hN
    generalize eU : Leaf.unfold (Shape.adt T (τs.map ι.shapeOf)) (.args (ι.argSks τs)) (ι.lft none :: αs.map ι.lft ++ ι.argAtoms τs) (τs.map (shareIn ι)) = alts
    have ealts : alts = instAlts ι T_d αs τs := by rw [← eU, unfold_shareIn_adt hT αs τs hz, declAlts_eq hD hT hlen]
    cases hN with
    | nom _ hN =>
    rw [eU] at hN
    cases hN with
    | here hm =>
    rw [ealts] at hm
    unfold instAlts at hm
    obtain ⟨i, hi, e'⟩ := List.mem_iff_getElem.1 hm
    simp only [List.length_mapIdx] at hi
    simp only [List.getElem_mapIdx, Prod.mk.injEq] at e'
    obtain ⟨rfl, rfl⟩ := e'
    have hc : T_d.ctor i = T_d.constructors[i] := by simp [TypeDecl.ctor, List.getElem?_eq_getElem hi]
    rw [shareIn_cons, hc, List.map_map]
    rfl
  | @field τs₀ i _ _ _ _ hi _ ih =>
    intro hF U' τ' hN hW
    rw [shareIn_tuple] at hN
    obtain ⟨τ₁, _hi, rfl, hw'⟩ := write_tuple_inv hW rfl rfl
    cases hN with
    | field h' hN' =>
    rw [List.getElem_map] at hN'
    rw [ih e ((Ty.Formed.tuple_iff _).1 hF _ (List.getElem_mem hi)) hN' hw', shareIn_tuple, List.map_set]
  | @cons Tn n τs₀ υs f _ _ _ _ hf _ ih =>
    intro hF U' τ' hN hW
    rw [shareIn_cons] at hN
    obtain ⟨τ₁, _hi, rfl, hw'⟩ := write_cons_inv' hW rfl rfl
    cases hN with
    | cfield h' hN' =>
    rw [List.getElem_map] at hN'
    rw [ih e (((Ty.Formed.cons_iff ..).1 hF).2 _ (List.getElem_mem hf)) hN' hw', shareIn_cons, List.map_set]
  | box hin ih =>
    intro hF U' τ' hN hW
    rw [shareIn_box] at hN
    obtain ⟨τ₁, rfl, hw'⟩ := write_box_inv' hW
    obtain ⟨σ', hN', rfl⟩ := narrowAt_ptr_inv (innerPath_notRead hin (e ▸ adt_notRead)) hN
    subst e
    rw [ih rfl ((Ty.Formed.box_iff _).1 hF) hN' hw', shareIn_box, shapeOf_eq (ι := ι) (innerPath_write_shape hin hw' (by simp [Ty.shape]))]
  | shr hin ih =>
    intro hF U' τ' hN hW
    rw [shareIn_shrBorrow] at hN
    obtain ⟨τ₁, rfl, hw'⟩ := write_shrBorrow_inv hW
    cases hN with
    | box hN' => cases hN'
    | shr hN' =>
    subst e
    have hsh := innerPath_write_shape hin hw' (by simp [Ty.shape])
    rw [ih rfl ((Ty.Formed.shrBorrow_iff ..).1 hF) hN' hw', shareIn_shrBorrow, shapeOf_eq (ι := ι) hsh, layoutOf_eq (ι := ι) hsh]
  | «mut» hin ih =>
    intro hF U' τ' hN hW
    rw [shareIn_mutBorrow] at hN
    obtain ⟨τ₁, rfl, hw'⟩ := write_mutBorrow_inv'' hW
    subst e
    have hsh := innerPath_write_shape hin hw' (by simp [Ty.shape])
    cases hN with
    | box hN' =>
      cases hN' with
      | owner hN' =>
        rw [ih rfl ((Ty.Formed.mutBorrow_iff ..).1 hF).2 hN' hw', shareIn_mutBorrow, shapeOf_eq (ι := ι) hsh,
          layoutOf_eq (ι := ι) hsh]
    | edit hN' =>
    rw [ih rfl ((Ty.Formed.mutBorrow_iff ..).1 hF).2 hN' hw', shareIn_mutBorrow, shapeOf_eq (ι := ι) hsh, layoutOf_eq (ι := ι) hsh]
  | mutLoan _ hin ih =>
    intro hF U' τ' hN hW
    rw [shareIn_mutLoan] at hN
    obtain ⟨τ₁, rfl, hw'⟩ := write_mutLoan_inv' hW
    cases hN with
    | ended hN' => rw [ih e ((Ty.Formed.mutLoan_iff ..).1 hF) hN' hw', shareIn_mutLoan]
  | shrLoan hin ih =>
    intro hF U' τ' hN hW
    rw [shareIn_shrLoan] at hN
    obtain ⟨τ₁, rfl, hw'⟩ := write_shrLoan_inv hW
    cases hN with
    | shown hN' => rw [ih e ((Ty.Formed.shrLoan_iff ..).1 hF) hN' hw', shareIn_shrLoan]
  | resLoan _ hin ih =>
    intro hF U' τ' hN hW
    have hs := Inv.enterResLoan_shape_of_formed hF
    rw [shareIn_resLoan hs] at hN
    obtain ⟨τ₁, rfl, hw'⟩ := write_resLoan_inv hW
    have hs' : τ₁.shape = _ := (innerPath_write_shape hin hw' (by subst e; simp [Ty.shape])).trans hs
    cases hN with
    | owner hN' => rw [ih e ((Ty.Formed.resLoan_iff ..).1 hF).2.1 hN' hw', shareIn_resLoan hs']

theorem narrowAt_ctor_lt {D : DeclCtx} [AdtsDecls D] (hD : D.WellFormed) {ι : Interp CAtom} {T : String}
    {T_d : TypeDecl} {αs : List (Option Lifetime)} {τs : List Ty} (hT : D.HasTypeDecl T T_d)
    (hlen : τs.length = T_d.typeVars.length) (hz : ∀ C ∈ T_d.constructors, C.exists = [])
    {k : Nat} {τ : Ty} {P : List Proj} {Pi : PathElems}
    {ns : List NStep} {Γ₀ : LftCtx} (h : InnerPath Γ₀ τ P Pi (.adt T (αs.map LftVar.ofOpt) τs) ns) (hF : τ.Formed D) :
    ∀ {U' : Share CAtom BCK BC.Shape}, (shareIn ι τ).NarrowAt ns k U' → k < T_d.constructors.length := by
  revert hF
  generalize e : Ty.adt T (αs.map LftVar.ofOpt) τs = τa at h
  induction h with
  | base =>
    subst e
    intro hF U' hN
    rw [shareIn_adt'] at hN
    generalize eU : Leaf.unfold (Shape.adt T (τs.map ι.shapeOf)) (.args (ι.argSks τs)) (ι.lft none :: αs.map ι.lft ++ ι.argAtoms τs) (τs.map (shareIn ι)) = alts
    have ealts : alts = instAlts ι T_d αs τs := by rw [← eU, unfold_shareIn_adt hT αs τs hz, declAlts_eq hD hT hlen]
    cases hN with
    | nom _ hN =>
    rw [eU] at hN
    cases hN with
    | here hm =>
    rw [ealts] at hm
    unfold instAlts at hm
    obtain ⟨i, hi, e'⟩ := List.mem_iff_getElem.1 hm
    simp only [List.length_mapIdx] at hi
    simp only [List.getElem_mapIdx, Prod.mk.injEq] at e'
    obtain ⟨rfl, -⟩ := e'
    exact hi
  | field hi _ ih =>
    intro hF U' hN
    rw [shareIn_tuple] at hN
    cases hN with
    | field h' hN' => rw [List.getElem_map] at hN'; exact ih e ((Ty.Formed.tuple_iff _).1 hF _ (List.getElem_mem hi)) hN'
  | cons hf _ ih =>
    intro hF U' hN
    rw [shareIn_cons] at hN
    cases hN with
    | cfield h' hN' => rw [List.getElem_map] at hN'; exact ih e (((Ty.Formed.cons_iff ..).1 hF).2 _ (List.getElem_mem hf)) hN'
  | box hin ih =>
    intro hF U' hN
    rw [shareIn_box] at hN
    obtain ⟨σ', hN', rfl⟩ := narrowAt_ptr_inv (innerPath_notRead hin (e ▸ adt_notRead)) hN
    exact ih e ((Ty.Formed.box_iff _).1 hF) hN'
  | shr _ ih =>
    intro hF U' hN
    rw [shareIn_shrBorrow] at hN
    cases hN with
    | box hN' => cases hN'
    | shr hN' => exact ih e ((Ty.Formed.shrBorrow_iff ..).1 hF) hN'
  | «mut» _ ih =>
    intro hF U' hN
    rw [shareIn_mutBorrow] at hN
    cases hN with
    | box hN' => cases hN' with | owner hN' => exact ih e ((Ty.Formed.mutBorrow_iff ..).1 hF).2 hN'
    | edit hN' => exact ih e ((Ty.Formed.mutBorrow_iff ..).1 hF).2 hN'
  | mutLoan _ _ ih =>
    intro hF U' hN
    rw [shareIn_mutLoan] at hN
    cases hN with
    | ended hN' => exact ih e ((Ty.Formed.mutLoan_iff ..).1 hF) hN'
  | shrLoan _ ih =>
    intro hF U' hN
    rw [shareIn_shrLoan] at hN
    cases hN with
    | shown hN' => exact ih e ((Ty.Formed.shrLoan_iff ..).1 hF) hN'
  | resLoan _ _ ih =>
    intro hF U' hN
    rw [shareIn_resLoan (Inv.enterResLoan_shape_of_formed hF)] at hN
    cases hN with
    | owner hN' => exact ih e ((Ty.Formed.resLoan_iff ..).1 hF).2.1 hN'

variable {GF : BundledGFunctors} [PLHeapGS GF] [WpGS GF] {D : DeclCtx} [AdtsDecls D] [PLDecls D]

/-- The projections of an inner path and its narrowing steps. -/
inductive InnerProj : List Proj → List NStep → Prop
  | nil : InnerProj [] []
  | field {i : Nat} {P : List Proj} {p : List NStep} : InnerProj P p → InnerProj (.tupleField i :: P) (.field i :: p)
  | cons {Tn : String} {n f : Nat} {P : List Proj} {p : List NStep} :
      InnerProj P p → InnerProj (.consField Tn n f :: P) (.cfield n f :: p)
  | box {P : List Proj} {p : List NStep} : InnerProj P p → InnerProj (.deref :: P) (.box :: p)

theorem InnerPath.proj {τ τ' : Ty} {P : List Proj} {Pi : PathElems} {ns : List NStep}
    {Γ₀ : LftCtx} (h : InnerPath Γ₀ τ P Pi τ' ns) : InnerProj P ns := by
  induction h with
  | base => exact .nil
  | field _ _ ih => exact .field ih
  | cons _ _ ih => exact .cons ih
  | box _ ih => exact .box ih
  | shr _ ih => exact .box ih
  | «mut» _ ih => exact .box ih
  | mutLoan _ _ ih => exact ih
  | shrLoan _ ih => exact ih
  | resLoan _ _ ih => exact ih

/-- AGREEMENT: in one state, the place a narrowing read reaches along `ns` is the place PL's evaluation of the
    inner projection reaches. -/
theorem reach_placeEval {S : PL.State} {ℓ ℓk : PLoc} {ns : List NStep}
    (hR : RawI.Reach (GF := GF) (Loc := PLoc) (Val := PL.Value) (B := BC.Shape) S ℓ ns ℓk) :
    ∀ {P : List Proj} {v₀ w : PL.Value} {π' : PL.Path}, InnerProj P ns → PL.StateRead S ℓ.path v₀ →
      PL.PlaceEval D S ℓ.path v₀ P w π' → π' = ℓk.path := by
  induction hR with
  | nil =>
    intro P v₀ w π' hI hr he
    cases hI
    cases he with
    | base _ _ e => exact e
    | deref _ e => cases e
    | fieldTuple _ _ e => cases e
    | fieldAdt _ _ e => cases e
  | @field ℓ ℓk i p _ ih =>
    intro P v₀ w π' hI hr he
    cases hI with
    | field hI =>
    cases he with
    | base e => cases e
    | deref _ e => cases e
    | fieldAdt _ _ e => cases e
    | @fieldTuple _ _ _ _ vs i' _ _ ev hi e he' =>
      cases e
      subst ev
      exact ih hI (PL.HeapRead.append hr (.fieldTuple rfl hi rfl (.empty rfl rfl))) he'
  | @cfield ℓ ℓk n i p _ ih =>
    intro P v₀ w π' hI hr he
    cases hI with
    | cons hI =>
    cases he with
    | base e => cases e
    | deref _ e => cases e
    | fieldTuple _ _ e => cases e
    | @fieldAdt _ _ _ _ T' n' i' τs vs _ _ ev hi e he' =>
      cases e
      subst ev
      exact ih hI (PL.HeapRead.append hr (.fieldAdt rfl hi rfl (.empty rfl rfl))) he'
  | @box ℓ ℓ' ℓk v b L p hrd hptr _ ih =>
    intro P v₀ w π' hI hr he
    cases hI with
    | box hI =>
    cases he with
    | base e => cases e
    | fieldTuple _ _ e => cases e
    | fieldAdt _ _ e => cases e
    | deref ev e hrb _ _ he' =>
      cases e
      obtain rfl := PL.StateRead.deterministic hr hrd.read
      obtain ⟨τ₀, τ₁, rfl, -⟩ := hptr
      cases ev
      exact ih hI hrb he'

/-- PL's evaluation of `P₁ ++ Q` passes through the place of `P₁`. -/
theorem placeEval_split {S : PL.State} {Q : List Proj} :
    ∀ {P₁ : List Proj} {π : PL.Path} {v w : PL.Value} {π' : PL.Path}, PL.PlaceEval D S π v (P₁ ++ Q) w π' →
      ∃ v₁ π₁, PL.PlaceEval D S π v P₁ v₁ π₁ ∧ PL.PlaceEval D S π₁ v₁ Q w π'
  | [], _, _, _, _, h => ⟨_, _, .base rfl rfl rfl, h⟩
  | e :: P₁, π, v, w, π', h => by
    cases h with
    | base e' => simp at e'
    | deref ev e' hr hp hc h' =>
      simp only [List.cons_append, List.cons.injEq] at e'
      obtain ⟨rfl, rfl⟩ := e'
      obtain ⟨v₁, π₁, h₁, h₂⟩ := placeEval_split h'
      exact ⟨v₁, π₁, .deref ev rfl hr hp hc h₁, h₂⟩
    | fieldTuple ev hi e' h' =>
      simp only [List.cons_append, List.cons.injEq] at e'
      obtain ⟨rfl, rfl⟩ := e'
      obtain ⟨v₁, π₁, h₁, h₂⟩ := placeEval_split h'
      exact ⟨v₁, π₁, .fieldTuple ev hi rfl h₁, h₂⟩
    | fieldAdt ev hi e' h' =>
      simp only [List.cons_append, List.cons.injEq] at e'
      obtain ⟨rfl, rfl⟩ := e'
      obtain ⟨v₁, π₁, h₁, h₂⟩ := placeEval_split h'
      exact ⟨v₁, π₁, .fieldAdt ev hi rfl h₁, h₂⟩

/-- AGREEMENT at the place: PL's evaluation of `P₁ ++ deref :: P₂`, whose prefix holds a pointer to `ℓ₁`, reaches
    the place a narrowing read reached from `ℓ₁`. -/
theorem place_shr_agree {S : PL.State} {x : String} {P₁ P₂ : List Proj} {ns : List NStep} {ℓ₁ ℓk : PLoc}
    {w : PL.Value} {π' : PL.Path} (hpl : PL.Place D S ⟨x, P₁ ++ Proj.deref :: P₂⟩ w π')
    (hpre : ∀ v₁ π₁, PL.Place D S ⟨x, P₁⟩ v₁ π₁ → ∃ τ, v₁ = .ptr ℓ₁.path τ)
    (hR : RawI.Reach (GF := GF) (Loc := PLoc) (Val := PL.Value) (B := BC.Shape) S ℓ₁ ns ℓk) (hI : InnerProj P₂ ns) :
    π' = ℓk.path := by
  obtain ⟨e, hx, hr, he⟩ := hpl
  simp only [BC.Place.mk.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  obtain ⟨v₁, π₁, h₁, h₂⟩ := placeEval_split he
  obtain ⟨τ, rfl⟩ := hpre v₁ π₁ (.base rfl hx hr h₁)
  cases h₂ with
  | base e => cases e
  | fieldTuple _ _ e => cases e
  | fieldAdt _ _ e => cases e
  | deref ev e hrb _ _ h₃ =>
    cases e
    cases ev
    exact reach_placeEval hR hI hrb h₃

section RefCell

variable [IslandsTok GF CI] [IslandsIdxTok0 GF CI] [IslandsExTok GF] [IslandsTokBind GF CI] [LeafI GF BCK]
  [IslandsG GF CI interpI] [IslandsIdxTok GF CI interpI] [IslandsO GF CI interpI]
  [IslandsOpenTriv GF CI interpI] [IslandsEx GF CI interpI]
  [IslandsIdx GF CI interpI] [IslandsIdxW GF CI interpI] [IslandsIdxHead GF CI interpI] [IslandsFin GF CI interpI]

/-- A declared type (with no existential constructors) seen: the head of its constructor observed in the state. -/
theorem seen_look_nom {b : BC.Shape} {ats : List CAtom} {σs : List (Share CAtom BCK BC.Shape)} (S : PL.State)
    (hz : NomAlt.allZero (Leaf.unfoldEx b kc ats σs) = true) :
    LookS (GF := GF) D S (fun ℓ => ∃ T n τs vs, PL.Logic.StateReadC S ℓ.path ℓ.kind.tags (.adt T n τs vs))
      (.nom b kc ats σs) := by
  intro Bk ℓ
  have h1 : emp ⊢@{tProp GF CI} leF ((.nom b kc ats σs : Share CAtom BCK BC.Shape), ℓ) (.variant b (Leaf.unfold b kc ats σs), ℓ) :=
    leF_of_spec (GF := GF) (fun _ => nom_leHf_unfold hz) rfl
  have h2 : emp ⊢@{tProp GF CI} leF ((.variant b (Leaf.unfold b kc ats σs) : Share CAtom BCK BC.Shape), ℓ) (.nom b kc ats σs, ℓ) :=
    leF_of_spec (GF := GF) (fun _ => unfold_leHf_nom hz) rfl
  iintro ⟨HS, H⟩
  ihave H := (seen_sub (GF := GF) (Loc := PLoc) (Bk := Bk) (σ := .nom b kc ats σs) (σ' := .variant b (Leaf.unfold b kc ats σs))
    (ℓ := ℓ)) $$ [H]
  · isplitl []; iapply h1; iempintro; iexact H
  imod (seen_tag (GF := GF) (Loc := PLoc) (Bk := Bk) (b := b) (alts := Leaf.unfold b kc ats σs) (ℓ := ℓ)) $$ H with
    ⟨%n', %τs', %hm, Hc, Hback⟩
  ihave ⟨%hc, HS, Hc⟩ := obs_and (K := BCK) (B := BC.Shape) (obs_cnode (K := BCK) (B := BC.Shape) (ℓ := ℓ) (S := S)
    (b := b) (n := n') (m := τs'.length)) $$ [HS Hc]
  · iframe HS Hc
  obtain ⟨v, vs, -, ⟨T, τs, rfl, -⟩, hr⟩ := hc
  ihave H := Hback $$ Hc
  imodintro
  iexists ⟨(), T, n', τs, vs, hr⟩
  iframe HS
  iapply (seen_sub (GF := GF) (Loc := PLoc) (Bk := Bk) (σ := .variant b (Leaf.unfold b kc ats σs)) (σ' := .nom b kc ats σs)
    (ℓ := ℓ))
  isplitl []; iapply h2; iempintro; iexact H

/-- A declared type without constructors is never seen. -/
theorem seen_look_void {b : BC.Shape} {ats : List CAtom} {σs : List (Share CAtom BCK BC.Shape)} (S : PL.State)
    (hz : NomAlt.allZero (Leaf.unfoldEx b kc ats σs) = true)
    (h : Leaf.unfold b kc ats σs = []) : LookS (GF := GF) D S (fun _ => False) (.nom b kc ats σs) := by
  intro Bk ℓ
  have h1 : emp ⊢@{tProp GF CI} leF ((.nom b kc ats σs : Share CAtom BCK BC.Shape), ℓ) (.variant b [], ℓ) := by
    rw [← h]; exact leF_of_spec (GF := GF) (fun _ => nom_leHf_unfold hz) rfl
  exact (sep_elim_right.trans ((emp_sep.2.trans (sep_mono_left h1)).trans seen_sub)).trans
    ((seen_void (GF := GF)).trans (IslandsG.upd_mono false_elim))

/-- A live reference owned at a place is a reference there. -/
theorem own_ref {U : Share CAtom BCK BC.Shape} {a : CAtom} {L : Layout BC.Shape} {ℓ : PLoc} :
    Timed.alive a.atom ∗ RawI.ownI (GF := GF) (.life (.read U) a (.none L)) ℓ ⊢@{tProp GF CI} upd (shrI U a.atom ℓ) := by
  iintro ⟨#Ha, HO⟩
  imod (own_refRes (U := U) (a := a) (L := L) (ℓ := ℓ)) $$ [HO] with ⟨%ρ, %ρ', %a', %Zs, %Ds, %hρ, #Hl, #HL, HR⟩
  · isplitl []; iexact Ha; iexact HO
  imodintro
  iapply (ResCore.rawI_read_unfR (GF := GF) (ρ := ρ) (ρ' := ρ') (U := U) (a := a) (a' := a') (L := L) (ℓ := ℓ) hρ.2)
  isplitl []; iexact Ha; isplitl []; iexact Hl; isplitl []; iexact HL; iexact HR

/-- THE REFERENCE CELL OPENED: the pointer, the reference at the referent, and the way back at any referent. -/
theorem own_refCell {U : Share CAtom BCK BC.Shape} {a : CAtom} {L : Layout BC.Shape} {b : BC.Shape} {ℓ : PLoc}
    {g : Option ℚ} :
    Timed.alive a.atom ∗ RawI.ownO (GF := GF) g (.ptr b (.life (.read U) a (.none L))) ℓ ⊢@{tProp GF CI}
      upd iprop(∃ ℓ₁ : PLoc, Timed.liftI (Mem.ptr ℓ b ℓ₁ L) ∗ shrI U a.atom ℓ₁ ∗
        ∀ U' : Share CAtom BCK BC.Shape, Timed.liftI (Mem.ptr ℓ b ℓ₁ L) -∗ shrI U' a.atom ℓ₁ -∗
          RawI.ownO g (.ptr b (.life (.read U') a (.none L))) ℓ) := by
  have e : (Share.life (.read U) a (.none L) : Share CAtom BCK BC.Shape).layout = L := by simp [Share.layout]
  iintro ⟨#Ha, HO⟩
  imod (focus_ptr_xO (GF := GF) (g := g) (b := b) (τ := .life (.read U) a (.none L)) (ℓ := ℓ)) $$ [HO] with ⟨%ℓ₁, Hp, HI, HW⟩
  · isplitl []
    · iapply (solidN_read (GF := GF) (Loc := PLoc) (K := BCK) (B := BC.Shape) (U := U) (a := a) (L := L)); iexact Ha
    · iexact HO
  imod (own_ref (U := U) (a := a) (L := L) (ℓ := ℓ₁)) $$ [HI] with #HS
  · isplitl []; iexact Ha; iexact HI
  imodintro
  rw [e]
  iexists ℓ₁
  isplitl [Hp]; iexact Hp
  isplitl []; iexact HS
  iintro %U' Hp HS'
  iapply HW $$ %(.life (.read U') a (.none L)) %⟨rfl, rfl⟩ Hp
  iapply (ownP_weaken (GF := GF) (Loc := PLoc) (K := BCK) (τ := .life (.read U') a (.none L)) (ℓ := ℓ₁))
  iapply (ownP_read_intro (GF := GF) (U := U') (a := a) (L := L) (ℓ := ℓ₁))
  iexact HS'

end RefCell

section MatchShr

variable [IslandsTok GF CI] [IslandsIdxTok0 GF CI] [IslandsExTok GF] [IslandsTokBind GF CI] [LeafI GF BCK]
  [IslandsG GF CI interpI] [IslandsIdxTok GF CI interpI] [IslandsO GF CI interpI]
  [IslandsOpenTriv GF CI interpI] [IslandsEx GF CI interpI]
  [IslandsIdx GF CI interpI] [IslandsIdxW GF CI interpI] [IslandsIdxHead GF CI interpI] [IslandsFin GF CI interpI]
  {hD : D.WellFormed}

open Timed in
theorem lives_openDead {ι : Interp CAtom} {Γ : LftCtx} :
    Lives (GF := GF) (C := CI) ι Γ ⊢@{tProp GF CI} iprop(□ (∀ a, ⌜liveIn ι Γ a⌝ → Timed.openable a) ∗
      □ (∀ a, ⌜∃ α, LftDead Γ α ∧ (ι.lft α).atom = a⌝ → †a)) := by
  unfold Lives
  iintro ⟨#H, #H'⟩
  isplitl []
  · imodintro
    iintro %a %⟨β, hβ, e⟩
    subst e
    iapply H; ipureintro; exact hβ
  · imodintro
    iintro %a %⟨α, hα, e⟩
    subst e
    iapply H'; ipureintro; exact hα

open Timed in
theorem lives_liveDead {ι : Interp CAtom} {Γ : LftCtx} :
    Lives (GF := GF) (C := CI) ι Γ ⊢@{tProp GF CI} iprop(□ (∀ a, ⌜liveIn ι Γ a⌝ → Timed.alive a) ∗
      □ (∀ a, ⌜∃ α, LftDead Γ α ∧ (ι.lft α).atom = a⌝ → †a)) := by
  unfold Lives
  iintro ⟨#H, #H'⟩
  isplitl []
  · imodintro
    iintro %a %⟨β, hβ, e⟩
    subst e
    iapply (Timed.openable_alive (a := (ι.lft (some β)).atom) : _ ⊢@{tProp GF CI} _)
    iapply H; ipureintro; exact hβ
  · imodintro
    iintro %a %⟨α, hα, e⟩
    subst e
    iapply H'; ipureintro; exact hα

/-- `Eval-Match` at a declared type without constructors: the place is never seen, PL's branch is never taken. -/
theorem stmtI_matchAdtVoid (O : PlaceOracle GF D) (hE : ClExists GF CI interpI)
    {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} {s : Statement} {Out : Set Outcome} {p : Place}
    {π : Path} {T : String} {τs : List Ty} {T_d : TypeDecl} {branches : PartialMap Nat Block}
    {αs : List (Option Lifetime)}
    (h₁ : s = .match p branches) (hp : O.ok Γ Ω p .immut (.adt T (αs.map LftVar.ofOpt) τs) π)
    (hT : D.HasTypeDecl T T_d) (hemp : T_d.constructors = []) :
    SemSI GF D hD Δ Γ Ω s Out := by
  subst h₁
  intro E σ' ι F J hA hAdm hok
  simp only [Statement.subst]
  refine PL.Logic.wp_match_dep (R := fun _ => iprop(False)) (fun S => ?_) (fun c b hbc => false_elim)
  unfold plFrame
  iintro HS ⟨HC, ⟨Hc, %hn, #HLf⟩, HCl⟩
  imod (env_lookI O hE hp hok.ok hn (envSolid_of_agree hA Ω) S (by
      have hz0 : ∀ C ∈ T_d.constructors, C.exists = [] := fun _ h => by simp [hemp] at h
      rw [shareIn_adt']
      refine seen_look_void (GF := GF) (D := D) S (by rw [unfoldEx_shareIn_adt hT, declAltsEx_allZero_iff]; exact hz0) ?_
      rw [unfold_shareIn_adt hT αs τs hz0]
      unfold declAlts
      simp [hemp])) $$ [HS HCl] with ⟨%hr, HS, HCl⟩
  · iframe
  exact (hr.elim fun _ h => h.2.elim)

/-- `Eval-Match` at a declared type through one shared reference (`MatchShrOk`): PL's branch is read at
    `immut`; the reference cell is opened, the reference narrowed by `shr_narrowX` at the constructor read, and the
    cell closed at BC's written type. -/
theorem stmtI_matchAdtShr (O : PlaceOracle GF D) (hE : ClExists GF CI interpI)
    {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} {s : Statement} {Out : Set Outcome} {p : Place}
    {π : Path} {T : String} {τs : List Ty} {T_d : TypeDecl} {branches : PartialMap Nat Block}
    {αs : List (Option Lifetime)} {σ : Subst} {Ωs : (k : Nat) → k ∈ branches → Env}
    {Outs : (k : Nat) → k ∈ branches → Set Outcome}
    (h₁ : s = .match p branches) (hp : O.ok Γ Ω p .immut (.adt T (αs.map LftVar.ofOpt) τs) π)
    (hT : D.HasTypeDecl T T_d) (hz : ∀ C ∈ T_d.constructors, C.exists = [])
    (hcov : ∀ n < T_d.constructors.length, n ∈ branches) (hσ : σ = T_d.substParams αs τs)
    (hw : ∀ k (hk : k ∈ branches), Env.Write Ω π (.cons T k τs ((T_d.ctor k).types.map (Ty.subst σ))) (Ωs k hk))
    (hsub : ∀ k (hk : k ∈ branches), Outs k hk ⊆ Out)
    (hb : ∀ k (hk : k ∈ branches), SemBI GF D hD Δ Γ (Ωs k hk) branches[k] (Outs k hk))
    (hms : MatchShrOk O.ok D Γ Ω p π (.adt T (αs.map LftVar.ofOpt) τs))
    (hwf : ∀ k (hk : k ∈ branches), Env.WellFormed D Δ (Ωs k hk)) :
    SemSI GF D hD Δ Γ Ω s Out := by
  by_cases hne' : T_d.constructors = []
  · exact stmtI_matchAdtVoid O hE h₁ hp hT hne'
  subst h₁ hσ
  obtain ⟨P₁, P₂, π₁, Pi₂, α, τ_r, ns, hpP, hπ, hp₁, hin⟩ := hms
  intro E σ' ι F J hA hAdm hok
  have hvr : (Ty.shrBorrow (some (LftVar.free α)) τ_r).allLifetimes (LftValidV Γ) :=
    Inv.envAll_placeProj hok.1 (O.toBC hp₁)
  simp only [Ty.allLifetimes] at hvr
  have hα : LftLive Γ α := LftValidV_free.1 hvr.1
  have hlen : τs.length = T_d.typeVars.length :=
    (((Ty.Formed.adt_iff ..).1 (Inv.placeProj_formed hok.2.1 (O.toBC hp))).1 T_d hT).2.symm
  have hFr : τ_r.Formed D := (Ty.Formed.shrBorrow_iff ..).1 (Inv.placeProj_formed hok.2.1 (O.toBC hp₁))
  have hnp : (shareIn ι τ_r).NarrowPathL ns := innerPath_narrowPathL hT hne' hz hin hFr
  simp only [Statement.subst]
  refine PL.Logic.wp_match_dep (R := fun c => iprop(∃ hc : c ∈ branches, ▷ ContractsI GF D hD ∗
      plFrame D σ' E (Ωs c hc) ∗ ClG ι F Γ iprop(envOwnI GF D (envLoc E) ι (Ωs c hc) ∗ J))) (fun S => ?_) (fun c b hbc => ?_)
  rotate_left
  · iintro ⟨%hc, H⟩
    rw [substCtorBranches_get?' hc, Option.some.injEq] at hbc
    subst hbc
    exact (hb c hc E σ' ι F J hA hAdm ⟨Inv.envAll_write hok.1 (Inv.matchCons_valid (Inv.envAll_placeProj hok.1 (O.toBC hp))) (hw c hc),
      Inv.matchCons_formed hD hok.2.1 (O.toBC hp) hT (hw c hc), hwf c hc⟩).trans
      (wpB_monoI (postI_mono (hsub c hc)))
  unfold plFrame
  iintro HS ⟨HC, ⟨Hc, %hn, #HLf⟩, HCl⟩
  imod (env_lookI O hE hp hok.ok hn (envSolid_of_agree hA Ω) S (by
      rw [shareIn_adt']; exact seen_look_nom (GF := GF) (D := D) S
        (by rw [unfoldEx_shareIn_adt hT, declAltsEx_allZero_iff]; exact hz))) $$ [HS HCl] with ⟨%hr, HS, HCl⟩
  · iframe
  icases +keep PL.Logic.curEnv_agree (D := D) $$ HS Hc with %hEnv
  obtain ⟨ℓ', hR', T', n, τs', vs', hrd⟩ := hr
  have hpl := hR' _ hrd hEnv
  imod (env_focusI_with O hp₁ hok.ok hn (envSolid_of_agree hA Ω) (envShapes_of_agree hA hok.wf)) $$ HCl with HCl
  ihave HCl := clG_lives $$ HCl
  ihave HCl := clG_mono (sep_mono_left (lives_liveDead.trans (readLiveN_of (GF := GF) (Loc := PLoc) (P := liveIn ι Γ)
    (U := shareIn ι τ_r) (p := ns)
    (fun a h => (innerPath_readAtom hin hvr.2 hFr h).imp fun _ ⟨hβ, e⟩ => ⟨hβ, congrArg catom e⟩)
    (fun a h => (innerPath_loanAtom hin hFr h).imp fun _ ⟨hα, e⟩ => ⟨hα, congrArg catom e⟩)))) $$ HCl
  ihave HCl := clG_alive hα $$ HCl
  have eB : ∀ τ₀ : Ty, shareIn ι (.shrBorrow (some (LftVar.free α)) τ₀) = .ptr (.shrBorrow (ι.shapeOf τ₀))
      (.life (.read (shareIn ι τ₀)) (ι.lft (some α)) (.none (ι.layoutOf τ₀))) := fun τ₀ => by
    rw [shareIn_shrBorrow]; rfl
  have hA1 : iprop(Timed.alive (ι.lft (some α)).atom ∗ readLiveN (GF := GF) (Loc := PLoc) (shareIn ι τ_r) ns ∗
      ((∃ (ℓc : PLoc) (X : IProp GF) (g : Option ℚ), ⌜LeadsTo D E ⟨p.var, P₁⟩ ℓc X⌝ ∧ (Timed.liftI X ∗
        RawI.ownO g (shareIn ι (.shrBorrow (some (LftVar.free α)) τ_r)) ℓc ∗
        ∀ (τn : Ty) (Ω' : Env), ⌜Env.Write Ω π₁ τn Ω' ∧ ι.layoutOf τn = ι.layoutOf (.shrBorrow (some (LftVar.free α)) τ_r) ∧
          τn.shape = (Ty.shrBorrow (some (LftVar.free α)) τ_r).shape⌝ →
          Timed.liftI X -∗ RawI.ownO g (shareIn ι τn) ℓc -∗ upd (envOwnI GF D (envLoc E) ι Ω'))) ∗ J)) ⊢
      ∃ z : {z : PLoc × IProp GF × Option ℚ // LeadsTo D E ⟨p.var, P₁⟩ z.1 z.2.1}, upd (interp := interpI) iprop(
        ∃ ℓ₁ : PLoc, Timed.liftI z.1.2.1 ∗ Timed.liftI (Mem.ptr z.1.1 (.shrBorrow (ι.shapeOf τ_r)) ℓ₁ (ι.layoutOf τ_r)) ∗
          (Timed.alive (ι.lft (some α)).atom ∗ readLiveN (GF := GF) (Loc := PLoc) (shareIn ι τ_r) ns ∗
            shrI (shareIn ι τ_r) (ι.lft (some α)).atom ℓ₁) ∗
          (∀ U' : Share CAtom BCK BC.Shape, Timed.liftI (Mem.ptr z.1.1 (.shrBorrow (ι.shapeOf τ_r)) ℓ₁ (ι.layoutOf τ_r)) -∗
            shrI U' (ι.lft (some α)).atom ℓ₁ -∗ RawI.ownO z.1.2.2 (.ptr (.shrBorrow (ι.shapeOf τ_r))
              (.life (.read U') (ι.lft (some α)) (.none (ι.layoutOf τ_r)))) z.1.1) ∗
          ((∀ (τn : Ty) (Ω' : Env), ⌜Env.Write Ω π₁ τn Ω' ∧
            ι.layoutOf τn = ι.layoutOf (.shrBorrow (some (LftVar.free α)) τ_r) ∧
            τn.shape = (Ty.shrBorrow (some (LftVar.free α)) τ_r).shape⌝ →
            Timed.liftI z.1.2.1 -∗ RawI.ownO z.1.2.2 (shareIn ι τn) z.1.1 -∗ upd (envOwnI GF D (envLoc E) ι Ω')) ∗ J)) := by
    iintro ⟨#Ha, #Hf, ⟨%ℓc, %X, %g, %hX, HX, HO, HW⟩, HJ⟩
    iexists ⟨(ℓc, X, g), hX⟩
    rw [eB]
    imod (own_refCell (GF := GF) (U := shareIn ι τ_r) (a := ι.lft (some α)) (L := ι.layoutOf τ_r)
      (b := .shrBorrow (ι.shapeOf τ_r)) (ℓ := ℓc) (g := g)) $$ [HO] with ⟨%ℓ₁, Hp, #Hs, HB⟩
    · isplitl []; iexact Ha; iexact HO
    imodintro
    iexists ℓ₁
    iframe HX Hp HB HW HJ
    isplitl []; iexact Ha; isplitl []; iexact Hf; iexact Hs
  ihave HCl := clG_mono hA1 $$ HCl
  icases clG_existsU hE $$ HCl with ⟨%z, HCl⟩
  imod clG_run $$ HCl with HCl
  icases clG_exists hE $$ HCl with ⟨%ℓ₁, HCl⟩
  obtain ⟨⟨ℓc, X, g⟩, hX⟩ := z
  icases clG_embed.1 $$ HCl with ⟨HX, HCl⟩
  icases clG_embed.1 $$ HCl with ⟨Hp, HCl⟩
  icases +keep (ptr_deref (D := D) (S := S)) $$ HS Hp with %hptr
  icases +keep (hX S _ (fun v => ∃ τ, v = .ptr ℓ₁.path τ) (by
      iintro HS' Hp'
      icases ptr_deref (D := D) (S := S) $$ HS' Hp' with %h
      ipureintro
      obtain ⟨τ, τ', h1, -, -⟩ := h
      exact ⟨_, h1, τ, rfl⟩)) $$ HS Hc HX Hp with %hpre
  have hpre' : ∀ v₁ π₁', PL.Place D S ⟨p.var, P₁⟩ v₁ π₁' → ∃ τ, v₁ = .ptr ℓ₁.path τ := by
    intro v₁ π₁' h
    obtain ⟨v₀, h₀, τ, rfl⟩ := hpre
    obtain ⟨rfl, -⟩ := PL.Place.deterministic h₀ h
    exact ⟨τ, rfl⟩
  ihave HCl := (clG_embed (R := stateInterp D S)).mpr $$ [HS HCl]
  · iframe
  ihave HCl := clG_open.mp $$ HCl
  have hA2 : ∀ J' : tProp GF CI, iprop(RdI ∗ (Timed.liftI (stateInterp D S) ∗ ((Timed.alive (ι.lft (some α)).atom ∗
      readLiveN (GF := GF) (Loc := PLoc) (shareIn ι τ_r) ns ∗ shrI (shareIn ι τ_r) (ι.lft (some α)).atom ℓ₁) ∗ J'))) ⊢
      upd (interp := interpI) iprop(∃ y : {y : Nat × Share CAtom BCK BC.Shape × PLoc × PL.Value //
        (shareIn ι τ_r).NarrowAt ns y.1 y.2.1 ∧
        RawI.Reach (GF := GF) (Loc := PLoc) (Val := PL.Value) (B := BC.Shape) S ℓ₁ ns y.2.2.1 ∧
        PL.Logic.StateReadC S y.2.2.1.path y.2.2.1.kind.tags y.2.2.2 ∧ ∃ T₀ τs₀ vs₀, y.2.2.2 = .adt T₀ y.1 τs₀ vs₀},
        RdI ∗ (Timed.liftI (stateInterp D S) ∗ (shrI y.1.2.1 (ι.lft (some α)).atom ℓ₁ ∗ J'))) := by
    intro J'
    iintro ⟨HRd, HSI, ⟨#Ha, #Hf, #Hs⟩, HJ⟩
    imod (shr_narrowX (GF := GF) (Loc := PLoc) (Val := PL.Value) (K := BCK) (B := BC.Shape) (S := S)
      (U := shareIn ι τ_r) (a := ι.lft (some α)) (ℓ := ℓ₁) hnp) $$ [HSI HRd] with
      ⟨%k, %U', %ℓk, %v, %vs, %b', %⟨hN, hRch, hrv, hcon⟩, HSI, HU, HRd⟩
    · iframe HSI HRd; isplitl []; iexact Ha; isplitl []; iexact Hf; iexact Hs
    obtain ⟨T₀, τs₀, rfl, _hc⟩ := hcon
    imodintro
    iexists ⟨(k, U', ℓk, _), hN, hRch, hrv, T₀, τs₀, vs, rfl⟩
    iframe
  ihave HCl := clGo_mono (hA2 _) $$ HCl
  imod clGo_run $$ HCl with HCl
  icases clGo_exists hE $$ HCl with ⟨%y, HCl⟩
  obtain ⟨⟨k, U', ℓk, v⟩, hN, hRch, hrv, T₀, τs₀, vs₀, hv⟩ := y
  simp only at hN hRch hrv hv
  subst hv
  have hpP' : p = ⟨p.var, P₁ ++ Proj.deref :: P₂⟩ := by
    obtain ⟨x, ps⟩ := p
    simp only at hpP
    rw [hpP]
  have hpath : ℓ'.path = ℓk.path := place_shr_agree (hpP' ▸ hpl) hpre' hRch hin.proj
  obtain ⟨-, hvv⟩ := PL.Logic.StateReadC.deterministic hrd (hpath ▸ hrv)
  simp only [PL.Value.adt.injEq] at hvv
  obtain ⟨-, rfl, -, -⟩ := hvv
  have hkl := narrowAt_ctor_lt hD hT hlen hz hin hFr hN
  have hc : n ∈ branches := hcov n hkl
  have hwn := hw n hc
  rw [hπ] at hwn
  obtain ⟨υ', hυ, hW₁⟩ := envPlaceProj_write_split (O.toBC hp₁) hwn
  obtain ⟨τ_r', rfl, hW₂⟩ := write_shrBorrow_inv hυ
  have hU := narrowAt_write hD hT hlen hz hin hFr hN hW₂
  subst hU
  have hsh : τ_r'.shape = τ_r.shape := innerPath_write_shape hin hW₂ (by simp [Ty.shape])
  have eO : RawI.ownO (GF := GF) g (.ptr (.shrBorrow (ι.shapeOf τ_r))
      (.life (.read (shareIn ι τ_r')) (ι.lft (some α)) (.none (ι.layoutOf τ_r)))) ℓc =
      RawI.ownO g (shareIn ι (.shrBorrow (some (LftVar.free α)) τ_r')) ℓc := by
    rw [eB, shapeOf_eq (ι := ι) hsh, layoutOf_eq (ι := ι) hsh]
  ihave HCl := clG_open.mpr $$ HCl
  icases clG_embed.1 $$ HCl with ⟨HS, HCl⟩
  ihave HCl := clG_embed.2 $$ [Hp HCl]
  · isplitl [Hp]; iexact Hp; iexact HCl
  ihave HCl := clG_embed.2 $$ [HX HCl]
  · isplitl [HX]; iexact HX; iexact HCl
  ihave HCl := clG_mono (Q := upd (interp := interpI) iprop(envOwnI GF D (envLoc E) ι (Ωs n hc) ∗ J)) (by
    iintro ⟨HX, Hp, HU, HB, HW, HJ⟩
    ihave HO := HB $$ %(shareIn ι τ_r') Hp HU
    rw [eO]
    ihave HE := HW $$ %(.shrBorrow (some (LftVar.free α)) τ_r') %(Ωs n hc)
      %⟨hW₁, layoutOf_eq (ι := ι) (by simp [Ty.shape, hsh]), by simp [Ty.shape, hsh]⟩ HX HO
    imod HE
    imodintro
    iframe) $$ HCl
  imod clG_run $$ HCl with HCl
  imodintro
  iexists n
  isplitr
  · ipureintro
    exact ⟨⟨T', τs', vs', _, hpl⟩, _, substCtorBranches_get?' hc⟩
  iframe HS
  iexists hc
  iframe
  isplitr
  · ipureintro
    intro x τ hm
    have hx : x ∈ (Ωs n hc).bindings.map Prod.fst := List.mem_map_of_mem (f := Prod.fst) hm
    rw [Inv.write_names (hw _ hc)] at hx
    obtain ⟨⟨_, τ'⟩, hm', rfl⟩ := List.mem_map.1 hx
    exact hn _ τ' hm'
  · iapply (frameLaid_mono (Inv.write_shapes (O.toBC hp) (by simp [Ty.shape]) (hw _ hc))) $$ HLf

end MatchShr

end BorrowCheck.BL.RulesI
