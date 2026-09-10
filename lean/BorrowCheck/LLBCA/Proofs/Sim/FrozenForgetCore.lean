module

public import Mathlib.Data.Set.Finite.Basic
public import BorrowCheck.LLBCA.Proofs.Sim.FrozenForget
public import BorrowCheck.LLBCA.Proofs.Sim.Invariant
public import BorrowCheck.LLBCA.Proofs.Sim.BorrowDep
public import BorrowCheck.BC.EvalStatement

@[expose] public section

namespace BorrowCheck.BC.FrozenForgetCountermodel

def wrapperDecl : TypeDecl where
  lifetimes := []
  typeVars := [⟨"a", .covariant⟩]
  constructors := [⟨[.bot (.var "a")]⟩]
  move := none
  forget := none
  «end» := [false]
  lifetimeConstraints := ∅

def atomDecl : TypeDecl where
  lifetimes := [⟨⟨"l"⟩, .covariant⟩]
  typeVars := []
  constructors := []
  move := none
  forget := none
  «end» := []
  lifetimeConstraints := ∅

def declarations : DeclCtx where
  types := fun name =>
    if name = "T" then some wrapperDecl else
    if name = "U" then some atomDecl else none
  funs := fun _ => none

theorem declaration_cases {name : String} {T_d : TypeDecl}
    (h : declarations.HasTypeDecl name T_d) :
    (name = "T" ∧ T_d = wrapperDecl) ∨
    (name = "U" ∧ T_d = atomDecl) := by
  simp only [DeclCtx.HasTypeDecl, declarations] at h
  split at h
  · exact .inl ⟨by assumption, Option.some.inj h.symm⟩
  · split at h
    · exact .inr ⟨by assumption, Option.some.inj h.symm⟩
    · contradiction

def atom (α : Option Lifetime) : BC.Value :=
  .cons "U" 1 [α] [] []

/-- Layouts containing the undeclared constructor number are rigid, even
    though the constructor subtyping rule still compares their headers. -/
def Raw (α : Option Lifetime) : BC.Value → Prop
  | .cons name n αs τs υs =>
      name = "U" ∧ n = 1 ∧ αs = [α] ∧ τs = [] ∧ υs = []
  | .mutLoan _ τ | .shrLoan _ τ | .bot τ => Raw α τ
  | _ => False

theorem Raw.compat {a b : BC.Value} (h : Compat declarations a b)
    (α : Option Lifetime) : Raw α a ↔ Raw α b := by
  induction h with
  | refl he => subst he; rfl
  | symm h ih => exact ih.symm
  | trans h₁ h₂ ih₁ ih₂ => exact ih₁.trans ih₂
  | tuple ha hb hlen hargs ih =>
      subst ha; subst hb
      rfl
  | mutBorrow ha hb hp hc ihp ihc =>
      subst ha; subst hb
      rfl
  | shrBorrow ha hb hτ ih =>
      subst ha; subst hb
      rfl
  | box ha hb hτ ih =>
      subst ha; subst hb
      rfl
  | mutLoan ha hτ ih => subst ha; exact ih
  | shrLoan ha hτ ih => subst ha; exact ih
  | bot ha hτ ih => subst ha; exact ih
  | adt ha hb hlenα hlenτ hargs ih =>
      subst ha; subst hb
      rfl
  | consAdt ha hb hd hheader hn hfields hlen hargs ihh ih =>
      subst ha; subst hb
      rcases declaration_cases hd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp [Raw]
      · simp [atomDecl] at hn

theorem Raw.unique {a : BC.Value} {α β : Option Lifetime}
    (hα : Raw α a) (hβ : Raw β a) : α = β := by
  cases a with
  | cons name n αs τs υs =>
      exact List.cons.inj (hα.2.2.1.symm.trans hβ.2.2.1) |>.1
  | mutLoan γ a | shrLoan γ a | bot a => exact Raw.unique (a := a) hα hβ
  | lit | var | tuple | mutBorrow | shrBorrow | box | adt =>
      exact hα.elim
termination_by sizeOf a

/-- Active atoms, or their ADT headers, possibly under loans. -/
def Active (header : Bool) (α : Option Lifetime) : BC.Value → Prop
  | .adt name αs τs =>
      header = true ∧ name = "U" ∧ αs = [α] ∧ τs = []
  | .cons name n αs τs υs =>
      header = false ∧ name = "U" ∧ n = 1 ∧ αs = [α] ∧ τs = [] ∧ υs = []
  | .mutLoan _ τ | .shrLoan _ τ => Active header α τ
  | _ => False

theorem Active.raw {α : Option Lifetime} {a : BC.Value}
    (h : Active false α a) : Raw α a := by
  cases a with
  | cons name n αs τs υs => exact h.2
  | mutLoan β a | shrLoan β a => exact Active.raw (a := a) h
  | adt name αs τs => exact Bool.noConfusion h.1
  | lit | var | tuple | mutBorrow | shrBorrow | box | bot => exact h.elim
termination_by sizeOf a

theorem Active.not_forget {Γ : BC.LftCtx} {Α : LftSet} {inside header : Bool}
    {α : Option Lifetime} {a : BC.Value}
    (ha : Active header α a)
    (h : Forgettable declarations BC.TyVarCtx.empty Γ Α inside a) : False := by
  cases h with
  | var he hc hi => exact hc.elim
  | box he hτ => subst he; exact ha.elim
  | tuple he hτ => subst he; exact ha.elim
  | lit he => subst he; exact ha.elim
  | mutBorrow he hp hc => subst he; exact ha.elim
  | shrBorrow he => subst he; exact ha.elim
  | @mutLoan _ _ _ _ β τ he hτ hi =>
      subst he; exact Active.not_forget (a := τ) ha hτ
  | @shrLoan _ _ _ _ β τ he hτ hi =>
      subst he; exact Active.not_forget (a := τ) ha hτ
  | adt he hd hlenα hlenτ hf hi hl hargs =>
      rcases declaration_cases hd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp [wrapperDecl] at hf
      · simp [atomDecl] at hf
  | cons he hd hlenα hlenτ hn hlenυ hargs =>
      subst he
      rcases declaration_cases hd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp [Active] at ha
      · simp [atomDecl] at hn
  | struct he hd hlenα hlenτ hone hfields hargs =>
      subst he
      rcases declaration_cases hd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp [Active] at ha
      · simp [atomDecl] at hone
  | bot he => subst he; exact ha.elim
termination_by sizeOf a

theorem Active.subtype {Γ : BC.LftCtx} {Α : LftSet} {a b : BC.Value}
    (h : Subtype declarations BC.TyVarCtx.empty Γ Α a b) :
    ∀ {header α}, Active header α a →
      ∃ β, Active header β b ∧ LftLe Γ β α := by
  refine Subtype.rec
    (motive_1 := fun Γ Α a b _ => ∀ {header α}, Active header α a →
      ∃ β, Active header β b ∧ LftLe Γ β α)
    (motive_2 := fun _ _ _ _ _ => True)
    (motive_3 := fun _ _ _ _ _ => True)
    ?refl ?trans ?mutBorrow ?shrBorrow ?mutLoan ?shrLoan ?subsumed
    ?box ?tuple ?bot ?mutDead ?shrDead ?mutLeft ?shrLeft
    ?mutRight ?mutSame ?shrRight ?adt ?cons ?consAdt ?adtStruct
    ?cov ?contra ?inv
    ?fVar ?fBox ?fTuple ?fLit ?fMutBorrow ?fShrBorrow
    ?fMutLoan ?fShrLoan ?fAdt ?fCons ?fStruct ?fBot h
  case refl =>
      intro Γ Α a b he header α ha
      subst he
      exact ⟨α, ha, .refl rfl⟩
  case trans =>
      intro Γ Α a b c hab hbc ihab ihbc header α ha
      obtain ⟨β, hb, hβα⟩ := ihab ha
      obtain ⟨γ, hc, hγβ⟩ := ihbc hb
      exact ⟨γ, hc, .trans hγβ hβα⟩
  case mutBorrow =>
      intro Γ Α a b α β p p' c c' he hf hl hp hc ihp ihc mode γ ha
      subst he
      exact ha.elim
  case shrBorrow =>
      intro Γ Α a b α β c c' he hf hl hc mode γ ha
      subst he
      exact ha.elim
  case mutLoan =>
      intro Γ Α a b α β c c' he hf hl hc ih mode γ ha
      subst he; subst hf
      exact ih ha
  case shrLoan =>
      intro Γ Α a b α β c c' he hf hl hc ih mode γ ha
      subst he; subst hf
      exact ih ha
  case subsumed =>
      intro Γ Α a b α β c c' he hf hm hl hc ih mode γ ha
      subst he; subst hf
      exact ih ha
  case box =>
      intro Γ Α a b c c' he hf hc ih mode γ ha
      subst he
      exact ha.elim
  case tuple =>
      intro Γ Α a b cs cs' he hf hlen hc ih mode γ ha
      subst he
      exact ha.elim
  case bot =>
      intro Γ Α a b c d he hf hc hd ih mode γ ha
      subst he
      exact (Active.not_forget ha hc).elim
  case mutDead =>
      intro Γ Α a b α p c he hd hf hpc hcomp ih mode γ ha
      exact (Active.not_forget ha hf).elim
  case shrDead =>
      intro Γ Α a b α c he hd hf hcomp ih mode γ ha
      exact (Active.not_forget ha hf).elim
  case mutLeft =>
      intro Γ Α a b α c c' he hf hd hc ih mode γ ha
      subst he; subst hf
      exact ih ha
  case shrLeft =>
      intro Γ Α a b α c c' he hf hd hc ih mode γ ha
      subst he; subst hf
      exact ih ha
  case mutRight =>
      intro Γ Α a b α c c' he hf hc hforget ih ihf mode γ ha
      subst he
      exact (Active.not_forget ha hforget).elim
  case mutSame =>
      intro Γ Α a b α c c' he hf hc ih mode γ ha
      subst he; subst hf
      exact ih ha
  case shrRight =>
      intro Γ Α a b α c c' he hf hc ih mode γ ha
      subst he; subst hf
      exact ih ha
  case adt =>
      intro Γ Α a b T T_d αs βs τs υs he hf hd hlenα hl hlenτ ht ih mode γ ha
      subst he; subst hf
      obtain ⟨rfl, rfl, rfl, rfl⟩ := ha
      rcases declaration_cases hd with ⟨hT, hdecl⟩ | ⟨hT, rfl⟩
      · contradiction
      · obtain ⟨β, rfl⟩ := List.length_eq_one_iff.mp hlenα.symm
        have hυ : υs = [] := List.length_eq_zero_iff.mp hlenτ.symm
        subst υs
        refine ⟨β, ⟨rfl, rfl, rfl, rfl⟩, ?_⟩
        exact hl 0 (by simp)
  case cons =>
      intro Γ Α a b T n αs βs τs υs fs gs he hf hh hlen hfields ihh ih mode γ ha
      subst he; subst hf
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := ha
      obtain ⟨β, hb, hβ⟩ := ihh (header := true) (α := γ) ⟨rfl, rfl, rfl, rfl⟩
      obtain ⟨ht, hn, rfl, rfl⟩ := hb
      have hgs : gs = [] := List.length_eq_zero_iff.mp hlen.symm
      subst gs
      exact ⟨β, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hβ⟩
  case consAdt =>
      intro Γ Α a b T T_d n αs βs τs υs fs fields he hf hd hh hn hefields hlen
        hfields ihh ih mode γ ha
      subst he
      have hT := ha.2.1
      subst T
      rcases declaration_cases hd with ⟨hT, hdecl⟩ | ⟨hT, rfl⟩
      · contradiction
      · simp [atomDecl] at hn
  case adtStruct =>
      intro Γ Α a b T T_d αs βs τs υs fs fields he hf hd hone hh hefields hlen
        hfields ihh ih mode γ ha
      subst he
      have hT := ha.2.1
      subst T
      rcases declaration_cases hd with ⟨hT, hdecl⟩ | ⟨hT, rfl⟩
      · contradiction
      · simp [atomDecl] at hone
  case cov | contra | inv | fVar | fBox | fTuple | fLit | fMutBorrow | fShrBorrow
    | fMutLoan | fShrLoan | fAdt | fCons | fStruct | fBot =>
      intros
      trivial

def Dormant (α : Option Lifetime) : BC.Value → Prop
  | .bot τ => Raw α τ
  | .mutLoan _ τ | .shrLoan _ τ => Dormant α τ
  | _ => False

theorem Dormant.raw {α : Option Lifetime} {a : BC.Value}
    (h : Dormant α a) : Raw α a := by
  cases a with
  | bot τ => exact h
  | mutLoan β a | shrLoan β a => exact Dormant.raw (a := a) h
  | lit | var | tuple | mutBorrow | shrBorrow | box | adt | cons => exact h.elim
termination_by sizeOf a

theorem Dormant.subtype {Γ : BC.LftCtx} {Α : LftSet} {a b : BC.Value}
    (h : Subtype declarations BC.TyVarCtx.empty Γ Α a b) :
    ∀ {α}, Dormant α a → Dormant α b := by
  refine Subtype.rec
    (motive_1 := fun _ _ a b _ => ∀ {α}, Dormant α a → Dormant α b)
    (motive_2 := fun _ _ _ _ _ => True)
    (motive_3 := fun _ _ _ _ _ => True)
    ?refl ?trans ?mutBorrow ?shrBorrow ?mutLoan ?shrLoan ?subsumed
    ?box ?tuple ?bot ?mutDead ?shrDead ?mutLeft ?shrLeft
    ?mutRight ?mutSame ?shrRight ?adt ?cons ?consAdt ?adtStruct
    ?cov ?contra ?inv
    ?fVar ?fBox ?fTuple ?fLit ?fMutBorrow ?fShrBorrow
    ?fMutLoan ?fShrLoan ?fAdt ?fCons ?fStruct ?fBot h
  case refl =>
      intro Γ Α a b he α ha
      subst he
      exact ha
  case trans =>
      intro Γ Α a b c hab hbc ihab ihbc α ha
      exact ihbc (ihab ha)
  case mutBorrow =>
      intro Γ Α a b α β p p' c c' he hf hl hp hc ihp ihc γ ha
      subst he
      exact ha.elim
  case shrBorrow =>
      intro Γ Α a b α β c c' he hf hl hc γ ha
      subst he
      exact ha.elim
  case mutLoan =>
      intro Γ Α a b α β c c' he hf hl hc ih γ ha
      subst he; subst hf
      exact ih ha
  case shrLoan =>
      intro Γ Α a b α β c c' he hf hl hc ih γ ha
      subst he; subst hf
      exact ih ha
  case subsumed =>
      intro Γ Α a b α β c c' he hf hm hl hc ih γ ha
      subst he; subst hf
      exact ih ha
  case box =>
      intro Γ Α a b c c' he hf hc ih γ ha
      subst he
      exact ha.elim
  case tuple =>
      intro Γ Α a b cs cs' he hf hlen hc ih γ ha
      subst he
      exact ha.elim
  case bot =>
      intro Γ Α a b c d he hf hc hd ih γ ha
      subst he; subst hf
      exact (Raw.compat hd γ).mpr ha.raw
  case mutDead =>
      intro Γ Α a b α p c he hd hf hpc hcomp ih γ ha
      exact ((Raw.compat hcomp γ).mp ha.raw).elim
  case shrDead =>
      intro Γ Α a b α c he hd hf hcomp ih γ ha
      exact ((Raw.compat hcomp γ).mp ha.raw).elim
  case mutLeft =>
      intro Γ Α a b α c c' he hf hd hc ih γ ha
      subst he; subst hf
      exact ih ha
  case shrLeft =>
      intro Γ Α a b α c c' he hf hd hc ih γ ha
      subst he; subst hf
      exact ih ha
  case mutRight =>
      intro Γ Α a b α c c' he hf hc hforget ih ihf γ ha
      subst he; subst hf
      exact ih ha
  case mutSame =>
      intro Γ Α a b α c c' he hf hc ih γ ha
      subst he; subst hf
      exact ih ha
  case shrRight =>
      intro Γ Α a b α c c' he hf hc ih γ ha
      subst he; subst hf
      exact ih ha
  case adt =>
      intro Γ Α a b T T_d αs βs τs υs he hf hd hlenα hl hlenτ ht ih γ ha
      subst he
      exact ha.elim
  case cons =>
      intro Γ Α a b T n αs βs τs υs fs gs he hf hh hlen hfields ihh ih γ ha
      subst he
      exact ha.elim
  case consAdt =>
      intro Γ Α a b T T_d n αs βs τs υs fs fields he hf hd hh hn hefields hlen
        hfields ihh ih γ ha
      subst he
      exact ha.elim
  case adtStruct =>
      intro Γ Α a b T T_d αs βs τs υs fs fields he hf hd hone hh hefields hlen
        hfields ihh ih γ ha
      subst he
      exact ha.elim
  case cov | contra | inv | fVar | fBox | fTuple | fLit | fMutBorrow | fShrBorrow
    | fMutLoan | fShrLoan | fAdt | fCons | fStruct | fBot =>
      intros
      trivial

def SafeHeader (Γ : BC.LftCtx) (name : String)
    (αs : List (Option Lifetime)) (τs : List BC.Value) : Prop :=
  name = "T" ∧ αs = [] ∧ ∃ a, τs = [a] ∧
    ∃ α, Active false α a ∧ LftDead Γ α

theorem SafeHeader.mono {Γ Γ' : BC.LftCtx} (hle : Ctx.Le Γ Γ')
    {name : String} {αs : List (Option Lifetime)} {τs : List BC.Value}
    (h : SafeHeader Γ name αs τs) : SafeHeader Γ' name αs τs := by
  obtain ⟨hname, hlfts, a, hargs, α, ha, hd⟩ := h
  exact ⟨hname, hlfts, a, hargs, α, ha, hle.lftDead hd⟩

def Safe (Γ : BC.LftCtx) : BC.Value → Prop
  | .adt name αs τs => SafeHeader Γ name αs τs
  | .cons name n αs τs fs =>
      SafeHeader Γ name αs τs ∧ n = 0 ∧
        ∃ f, fs = [f] ∧ ∃ α, Dormant α f ∧ LftDead Γ α
  | .mutLoan α τ | .shrLoan α τ => Safe (Γ.kill α) τ
  | .bot _ => True
  | _ => False
termination_by structural τ => τ

theorem Safe.mono {Γ Γ' : BC.LftCtx} (hle : Ctx.Le Γ Γ')
    {a : BC.Value} (h : Safe Γ a) : Safe Γ' a := by
  cases a with
  | adt name αs τs => exact SafeHeader.mono hle h
  | cons name n αs τs fs =>
      obtain ⟨hh, hn, f, hfs, α, hf, hd⟩ := h
      exact ⟨SafeHeader.mono hle hh, hn,
        f, hfs, α, hf, hle.lftDead hd⟩
  | mutLoan α a | shrLoan α a => exact Safe.mono (a := a) (hle.kill α) h
  | bot => trivial
  | lit | var | tuple | mutBorrow | shrBorrow | box => exact h.elim
termination_by sizeOf a

def wrapperShape : Shape := .adt "T" [.adt "U" []]

theorem killed (Γ : BC.LftCtx) (α : Option Lifetime) :
    LftDead (Γ.kill α) α := by
  cases α with
  | none => exact .empty
  | some α => exact .mem (by simp [LftLive, LftCtx.kill])

theorem Safe.subtype {Γ : BC.LftCtx} {Α : LftSet} {a b : BC.Value}
    (h : Subtype declarations BC.TyVarCtx.empty Γ Α a b) :
    ∀ {Ξ}, Ctx.Le Γ Ξ → (∀ α ∈ Α, LftDead Ξ α) →
      a.shape = wrapperShape → Safe Ξ a → Safe Ξ b := by
  refine Subtype.rec
    (motive_1 := fun Γ Α a b _ => ∀ {Ξ}, Ctx.Le Γ Ξ →
      (∀ α ∈ Α, LftDead Ξ α) →
      a.shape = wrapperShape → Safe Ξ a → Safe Ξ b)
    (motive_2 := fun _ _ _ _ _ => True)
    (motive_3 := fun _ _ _ _ _ => True)
    ?refl ?trans ?mutBorrow ?shrBorrow ?mutLoan ?shrLoan ?subsumed
    ?box ?tuple ?bot ?mutDead ?shrDead ?mutLeft ?shrLeft
    ?mutRight ?mutSame ?shrRight ?adt ?cons ?consAdt ?adtStruct
    ?cov ?contra ?inv
    ?fVar ?fBox ?fTuple ?fLit ?fMutBorrow ?fShrBorrow
    ?fMutLoan ?fShrLoan ?fAdt ?fCons ?fStruct ?fBot h
  case refl =>
      intro Γ Α a b he Ξ hΓ hΑ hshape ha
      subst he
      exact ha
  case trans =>
      intro Γ Α a b c hab hbc ihab ihbc Ξ hΓ hΑ hshape ha
      exact ihbc hΓ hΑ (hab.toShape.symm.trans hshape) (ihab hΓ hΑ hshape ha)
  case mutBorrow =>
      intro Γ Α a b α β p p' c c' he hf hl hp hc ihp ihc Ξ hΓ hΑ hshape ha
      subst he
      exact ha.elim
  case shrBorrow =>
      intro Γ Α a b α β c c' he hf hl hc Ξ hΓ hΑ hshape ha
      subst he
      exact ha.elim
  case mutLoan =>
      intro Γ Α a b α β c c' he hf hl hc ih Ξ hΓ hΑ hshape ha
      subst he; subst hf
      simp only [Value.shape] at hshape
      exact ih (hΓ.trans (Ctx.Le.kill_self Ξ β))
        (fun γ hγ => (hΑ γ hγ).kill_mono β) hshape
        (ha.mono (Ctx.Le.kill_le (hΓ.lftLe hl)))
  case shrLoan =>
      intro Γ Α a b α β c c' he hf hl hc ih Ξ hΓ hΑ hshape ha
      subst he; subst hf
      simp only [Value.shape] at hshape
      refine ih (hΓ.trans (Ctx.Le.kill_self Ξ β)) ?_ hshape
        (ha.mono (Ctx.Le.kill_le (hΓ.lftLe hl)))
      intro γ hγ
      rcases Finset.mem_insert.mp hγ with rfl | hγ
      · exact killed Ξ γ
      · exact (hΑ γ hγ).kill_mono β
  case subsumed =>
      intro Γ Α a b α β c c' he hf hm hl hc ih Ξ hΓ hΑ hshape ha
      subst he; subst hf
      simp only [Value.shape] at hshape
      exact ih hΓ hΑ hshape
        (ha.mono (Ctx.Le.kill_dead (.leDead (hΑ β hm) (hΓ.lftLe hl))))
  case box =>
      intro Γ Α a b c c' he hf hc ih Ξ hΓ hΑ hshape ha
      subst he
      exact ha.elim
  case tuple =>
      intro Γ Α a b cs cs' he hf hlen hc ih Ξ hΓ hΑ hshape ha
      subst he
      exact ha.elim
  case bot =>
      intro Γ Α a b c d he hf hc hd ih Ξ hΓ hΑ hshape ha
      subst hf
      trivial
  case mutDead =>
      intro Γ Α a b α p c he hd hf hpc hcomp ih Ξ hΓ hΑ hshape ha
      have hbad := hcomp.toShape
      rw [hshape] at hbad
      simp [wrapperShape, Value.shape] at hbad
  case shrDead =>
      intro Γ Α a b α c he hd hf hcomp ih Ξ hΓ hΑ hshape ha
      have hbad := hcomp.toShape
      rw [hshape] at hbad
      simp [wrapperShape, Value.shape] at hbad
  case mutLeft =>
      intro Γ Α a b α c c' he hf hd hc ih Ξ hΓ hΑ hshape ha
      subst he; subst hf
      simp only [Value.shape] at hshape
      exact ih hΓ hΑ hshape (ha.mono (Ctx.Le.kill_dead (hΓ.lftDead hd)))
  case shrLeft =>
      intro Γ Α a b α c c' he hf hd hc ih Ξ hΓ hΑ hshape ha
      subst he; subst hf
      simp only [Value.shape] at hshape
      exact ih hΓ hΑ hshape (ha.mono (Ctx.Le.kill_dead (hΓ.lftDead hd)))
  case mutRight =>
      intro Γ Α a b α c c' he hf hc hforget ih ihf Ξ hΓ hΑ hshape ha
      subst he; subst hf
      exact ih (hΓ.kill α) (fun γ hγ => (hΑ γ hγ).kill_mono α)
        hshape (ha.mono (Ctx.Le.kill_self Ξ α))
  case mutSame =>
      intro Γ Α a b α c c' he hf hc ih Ξ hΓ hΑ hshape ha
      subst he; subst hf
      exact ih (hΓ.trans (Ctx.Le.kill_self Ξ α))
        (fun γ hγ => (hΑ γ hγ).kill_mono α)
        hshape (ha.mono (Ctx.Le.kill_self Ξ α))
  case shrRight =>
      intro Γ Α a b α c c' he hf hc ih Ξ hΓ hΑ hshape ha
      subst he; subst hf
      refine ih (hΓ.trans (Ctx.Le.kill_self Ξ α)) ?_
        hshape (ha.mono (Ctx.Le.kill_self Ξ α))
      intro γ hγ
      rcases Finset.mem_insert.mp hγ with rfl | hγ
      · exact killed Ξ γ
      · exact (hΑ γ hγ).kill_mono α
  case adt =>
      intro Γ Α a b T T_d αs βs τs υs he hf hd hlenα hl hlenτ ht ih
        Ξ hΓ hΑ hshape ha
      subst he; subst hf
      obtain ⟨rfl, rfl, u, rfl, α, hu, hα⟩ := ha
      rcases declaration_cases hd with ⟨hT, rfl⟩ | ⟨hT, hdecl⟩
      · have hβs : βs = [] := List.length_eq_zero_iff.mp hlenα.symm
        subst βs
        obtain ⟨v, rfl⟩ := List.length_eq_one_iff.mp hlenτ.symm
        have huv : Subtype declarations BC.TyVarCtx.empty Γ ∅ u v := by
          have hv := ht 0 (by simp)
          cases hv with
          | covariant hs => exact hs
        obtain ⟨β, hv, hβα⟩ := Active.subtype huv hu
        exact ⟨rfl, rfl, v, rfl, β, hv, .leDead hα (hΓ.lftLe hβα)⟩
      · contradiction
  case cons =>
      intro Γ Α a b T n αs βs τs υs fs gs he hf hh hlen hfields ihh ih
        Ξ hΓ hΑ hshape ha
      subst he; subst hf
      simp only [Value.shape] at hshape
      obtain ⟨hhead, rfl, f, rfl, α, hfield, hα⟩ := ha
      obtain ⟨g, rfl⟩ := List.length_eq_one_iff.mp hlen.symm
      exact ⟨ihh hΓ hΑ (by simpa only [Value.shape] using hshape) hhead, rfl, g, rfl, α,
        Dormant.subtype (hfields 0 (by simp)) hfield, hα⟩
  case consAdt =>
      intro Γ Α a b T T_d n αs βs τs υs fs fields he hf hd hh hn hefields hlen
        hfields ihh ih Ξ hΓ hΑ hshape ha
      subst he; subst hf
      exact ihh hΓ hΑ (by simpa only [Value.shape] using hshape) ha.1
  case adtStruct =>
      intro Γ Α a b T T_d αs βs τs υs fs fields he hf hd hone hh hefields hlen
        hfields ihh ih Ξ hΓ hΑ hshape ha
      subst he; subst hf
      have hhead := ihh hΓ hΑ hshape ha
      obtain ⟨rfl, rfl, u, rfl, α, hu, hα⟩ := ha
      rcases declaration_cases hd with ⟨hT, rfl⟩ | ⟨hT, hdecl⟩
      · have hefields' : fields = [.bot u] := by
          simpa [TypeDecl.fieldTypes, TypeDecl.ctor, wrapperDecl,
            Value.substDecl, TypeDecl.tyArg] using hefields.symm
        clear hefields
        subst fields
        obtain ⟨f, rfl⟩ := List.length_eq_one_iff.mp hlen.symm
        exact ⟨hhead, rfl, f, rfl, α,
          Dormant.subtype (hfields 0 (by simp)) (Active.raw hu), hα⟩
      · contradiction
  case cov | contra | inv | fVar | fBox | fTuple | fLit | fMutBorrow | fShrBorrow
    | fMutLoan | fShrLoan | fAdt | fCons | fStruct | fBot =>
      intros
      trivial

theorem declarations_wf : declarations.WellFormed := by
  constructor
  · intro T T_d hd
    rcases declaration_cases hd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp [TypeDecl.Consistent, wrapperDecl, Value.allLifetimes,
          Value.typeVars, Value.noEmptyLifetime, TypeDecl.boundLifetimes,
          TypeDecl.boundTypeVars]
      · intro C hC i hi
        simp only [wrapperDecl, List.mem_singleton] at hC
        subst C
        have hi0 : i = 0 := by simpa using hi
        subst i
        simp [TypeDecl.boundTyVarCtx,
          TypeDecl.boundTypeVars, wrapperDecl]
      · intro C hC τ hτ
        simp only [wrapperDecl, List.mem_singleton] at hC
        subst C
        simp only [List.mem_singleton] at hτ
        subst τ
        exact .bot rfl
      · simp [TypeDecl.WfMoveable, wrapperDecl]
      · simp [TypeDecl.WfForgettable, wrapperDecl]
      · simp [TypeDecl.WfLftConstraints, wrapperDecl, WfEndable]
    · simp [TypeDecl.WellFormed, TypeDecl.Consistent, TypeDecl.WellFormedCtors,
        TypeDecl.WfVarianceCond, TypeDecl.WfMoveable, TypeDecl.WfForgettable,
        TypeDecl.WfLftConstraints, atomDecl]
  · intro f f_d hd
    simp [DeclCtx.HasFunDecl, declarations] at hd

def sourceCtx : BC.LftCtx :=
  ⟨{⟨"a"⟩, ⟨"b"⟩}, {⟨"a"⟩}, ∅⟩

def targetCtx : BC.LftCtx :=
  ⟨{⟨"a"⟩, ⟨"b"⟩}, {⟨"a"⟩, ⟨"b"⟩}, ∅⟩

def Alive (Γ : BC.LftCtx) (α : Option Lifetime) : Prop :=
  ∃ a, α = some a ∧ a ∈ Γ.live

theorem diagonal_order {Γ : BC.LftCtx}
    (hdiag : ∀ c ∈ Γ.constraints, c.shorter = c.longer)
    {α β : Option Lifetime} (h : LftLe Γ α β) :
    Alive Γ α → α = β := by
  refine LftLe.rec
    (motive_1 := fun α β _ => Alive Γ α → α = β)
    (motive_2 := fun α _ => ¬ Alive Γ α)
    ?refl ?assum ?trans ?deadLe ?mem ?empty ?leDead h
  case refl => intro α β he ha; exact he
  case assum => intro a b hc ha; exact congrArg some (hdiag _ hc)
  case trans =>
      intro α β γ hαβ hβγ ihαβ ihβγ ha
      have he := ihαβ ha
      exact he.trans (ihβγ (he ▸ ha))
  case deadLe => intro α β hd ih ha; exact (ih ha).elim
  case mem =>
      intro a hn ha
      obtain ⟨b, he, hb⟩ := ha
      cases Option.some.inj he
      exact hn hb
  case empty =>
      rintro ⟨a, he, ha⟩
      contradiction
  case leDead =>
      intro α β hd hl ihd ihl ha
      exact ihd ((ihl ha) ▸ ha)

theorem diagonal_valid {Γ : BC.LftCtx}
    (hfrozen : Γ.frozen ⊆ Γ.live)
    (hdiag : ∀ c ∈ Γ.constraints, c.shorter = c.longer) : Γ.Valid := by
  refine ⟨hfrozen, ?_⟩
  intro α β hα hle
  have he := Option.some.inj (diagonal_order hdiag hle ⟨α, rfl, hα⟩)
  exact he ▸ hα

theorem source_valid : sourceCtx.Valid :=
  diagonal_valid (by simp [sourceCtx]) (by simp [sourceCtx])

theorem target_valid : targetCtx.Valid :=
  diagonal_valid Set.Subset.rfl (by simp [targetCtx])

theorem context_le : sourceCtx.Le targetCtx := by
  refine ⟨fun _ h => h, ?_, ?_⟩
  · simp [sourceCtx, targetCtx]
  · intro α β h
    exact (Ctx.Le.of_subset (Γ := sourceCtx) (Γ' := targetCtx)
      (by simp [sourceCtx, targetCtx]) (fun _ hn => .mem hn)).lftLe h

def current : BC.Value := .adt "T" [] [atom (some ⟨"a"⟩)]

def promise : BC.Value :=
  .cons "T" 0 [] [atom (some ⟨"a"⟩)] [.bot (atom (some ⟨"b"⟩))]

def concretization : BC.Value :=
  .mutBorrow (some ⟨"a"⟩) promise current

theorem current_forget (Γ : BC.LftCtx) (inside : Bool) :
    Forgettable declarations BC.TyVarCtx.empty Γ ∅ inside current := by
  refine .struct rfl (T_d := wrapperDecl) (by simp [DeclCtx.HasTypeDecl, declarations])
    rfl rfl rfl rfl ?_
  intro k hk
  have hk0 : k = 0 := by simpa [TypeDecl.fieldTypes, TypeDecl.ctor, wrapperDecl] using hk
  subst k
  apply Forgettable.bot (τ := atom (some ⟨"a"⟩))
  simp [TypeDecl.fieldTypes, TypeDecl.ctor, wrapperDecl, Value.substDecl, TypeDecl.tyArg]

theorem atom_subtype {Γ : BC.LftCtx} {Α : LftSet} {α β : Option Lifetime}
    (hle : LftLe Γ β α) :
    Subtype declarations BC.TyVarCtx.empty Γ Α (atom α) (atom β) := by
  refine .cons rfl rfl ?_ rfl (by simp)
  refine .adt rfl rfl (T_d := atomDecl)
    (by simp [DeclCtx.HasTypeDecl, declarations]) rfl ?_ rfl (by simp)
  intro i hi
  have hi0 : i = 0 := by simpa using hi
  subst i
  exact hle

theorem current_promise_subtype :
    Subtype declarations BC.TyVarCtx.empty
      (sourceCtx.frozenOnly.kill (some ⟨"a"⟩)) ∅ current promise := by
  have ha : LftDead (sourceCtx.frozenOnly.kill (some ⟨"a"⟩)) (some ⟨"a"⟩) :=
    killed _ _
  have hb : LftDead (sourceCtx.frozenOnly.kill (some ⟨"a"⟩)) (some ⟨"b"⟩) :=
    .mem (by simp [sourceCtx, LftCtx.frozenOnly, LftCtx.kill, LftLive])
  have hheader {α β : Option Lifetime}
      (hβα : LftLe (sourceCtx.frozenOnly.kill (some ⟨"a"⟩)) β α) :
      Subtype declarations BC.TyVarCtx.empty
        (sourceCtx.frozenOnly.kill (some ⟨"a"⟩)) ∅
        (.adt "T" [] [atom α]) (.adt "T" [] [atom β]) := by
    refine .adt rfl rfl (T_d := wrapperDecl)
      (by simp [DeclCtx.HasTypeDecl, declarations]) rfl (by simp) rfl ?_
    intro j hj
    have hj0 : j = 0 := by simpa using hj
    subst j
    exact .covariant (atom_subtype hβα)
  refine .transRule (hheader (.deadLe hb)) ?_
  refine .adtStruct rfl rfl (T_d := wrapperDecl)
    (by simp [DeclCtx.HasTypeDecl, declarations]) rfl
    (hheader (.deadLe ha)) rfl rfl ?_
  intro k hk
  have hk0 : k = 0 := by simpa [TypeDecl.fieldTypes, TypeDecl.ctor, wrapperDecl] using hk
  subst k
  exact .refl (by simp [TypeDecl.fieldTypes, TypeDecl.ctor, wrapperDecl,
    Value.substDecl, TypeDecl.tyArg])

theorem source_forget (inside : Bool) :
    Forgettable declarations BC.TyVarCtx.empty sourceCtx.frozenOnly ∅ inside concretization :=
  .mutBorrow rfl current_promise_subtype (current_forget _ true)

theorem concretization_frozen : concretization.AllFrozen sourceCtx := by
  simp [concretization, promise, current, atom, Value.AllFrozen,
    LftFrozenOpt, sourceCtx]

theorem concretization_concrete : concretization.hasNoVariable := by
  simp [concretization, promise, current, atom, Value.hasNoVariable]

theorem concretization_not_wellFormed :
    ¬ concretization.WellFormed declarations BC.TyVarCtx.empty := by
  intro h
  rw [concretization, Value.WellFormed] at h
  have hc : current.WellFormed declarations BC.TyVarCtx.empty := h.2.2
  rw [current, Value.WellFormed] at hc
  have ha := hc.2 _ (List.mem_singleton_self _)
  rw [atom, Value.WellFormed] at ha
  obtain ⟨T_d, hd, hn, hlen, hfields⟩ := ha.2.1
  rcases declaration_cases hd with ⟨hname, he⟩ | ⟨hname, rfl⟩
  · contradiction
  · simp [atomDecl] at hn

theorem target_not_forget (inside : Bool) :
    ¬ Forgettable declarations BC.TyVarCtx.empty targetCtx.frozenOnly ∅ inside concretization := by
  intro h
  have hsub :
      Subtype declarations BC.TyVarCtx.empty
        (targetCtx.frozenOnly.kill (some ⟨"a"⟩)) ∅ current promise := by
    cases h with
    | mutBorrow he hs hf =>
        simp only [concretization, Value.mutBorrow.injEq] at he
        obtain ⟨rfl, rfl, rfl⟩ := he
        exact hs
    | var he hc hi => exact hc.elim
    | box he hf | tuple he hf | lit he | shrBorrow he | mutLoan he hf hi
      | shrLoan he hf hi | adt he hd hl ht hc hi hf hargs
      | cons he hd hl ht hn hf hargs | struct he hd hl ht hn hf hargs | bot he =>
        simp [concretization] at he
  have hs : Safe (targetCtx.frozenOnly.kill (some ⟨"a"⟩)) promise :=
    Safe.subtype hsub (Ctx.Le.refl _) (by simp)
      (by simp [current, atom, wrapperShape, Value.shape])
      ⟨rfl, rfl, atom (some ⟨"a"⟩), rfl, some ⟨"a"⟩,
        ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, killed _ _⟩
  obtain ⟨hh, hn, f, hf, α, hα, hd⟩ := hs
  have hf' : f = .bot (atom (some ⟨"b"⟩)) := (List.cons.inj hf).1.symm
  subst f
  have heα := Raw.unique (a := atom (some ⟨"b"⟩)) hα ⟨rfl, rfl, rfl, rfl, rfl⟩
  subst α
  have hdiag : ∀ c ∈ (targetCtx.frozenOnly.kill (some ⟨"a"⟩)).constraints,
      c.shorter = c.longer := by
    intro c hc
    exact Option.some.inj
      (diagonal_order (Γ := targetCtx) (by simp [targetCtx]) hc.2.2
        ⟨c.shorter, rfl, hc.1⟩)
  have himpossible := diagonal_order hdiag (LftLe.deadLe (β := none) hd)
    ⟨⟨"b"⟩, rfl, by simp [targetCtx, LftCtx.frozenOnly, LftCtx.kill]⟩
  contradiction

end BorrowCheck.BC.FrozenForgetCountermodel

namespace BorrowCheck.LLBCA.FrozenForgetCountermodel

open BorrowCheck.BC.FrozenForgetCountermodel

def typeVars : TyVarCtx where
  types := fun name => if name = "unused" then some concretization else none
  constraints := {⟨"unused", .forget false⟩}

theorem lookup_eq {name : String} {τ : BC.Value}
    (h : typeVars.types name = some τ) : τ = concretization := by
  simp only [typeVars] at h
  split at h
  · exact Option.some.inj h.symm
  · contradiction

private theorem empty_read_false {π : Path} {v : Value}
    (h : EnvRead ⟨[]⟩ π v) : False := by
  cases h with
  | base hlook hread => simp [Env.lookup, Env.bindings] at hlook

/-- The pre-strengthening Δ conditions, retained only to state the historical
    counterexample. This is not the current type-variable context invariant. -/
structure LegacyTyVarCtxWellFormed (Γ : BC.LftCtx) : Prop where
  concrete : ∀ {name τ}, typeVars.types name = some τ → τ.hasNoVariable
  frozen : ∀ {name τ}, typeVars.types name = some τ → τ.AllFrozen Γ
  copy : ∀ {name}, TyVarCopy typeVars name →
    ∃ τ, typeVars.types name = some τ ∧ BC.Copyable BC.TyVarCtx.empty τ
  move : ∀ {name}, TyVarMove typeVars name →
    ∃ τ, typeVars.types name = some τ ∧ τ.isMoveable declarations BC.TyVarCtx.empty
  forget : ∀ {name inside}, TyVarForget typeVars name inside →
    ∃ τ, typeVars.types name = some τ ∧
      BC.Forgettable declarations BC.TyVarCtx.empty Γ.frozenOnly ∅ inside τ

theorem legacy_typeVars_wellFormed : LegacyTyVarCtxWellFormed sourceCtx where
  concrete := fun h => lookup_eq h ▸ concretization_concrete
  frozen := fun h => lookup_eq h ▸ concretization_frozen
  copy := by
    intro name h
    simp [TyVarCopy, BC.TyVarCopy, TyVarCtx.toBC, typeVars] at h
  move := by
    intro name h
    simp [TyVarMove, BC.TyVarMove, TyVarCtx.toBC, typeVars] at h
  forget := by
    intro name inside h
    simp only [TyVarForget, BC.TyVarForget, TyVarCtx.toBC, typeVars,
      Set.mem_singleton_iff, BC.TyVarConstraint.mk.injEq,
      BC.TyVarCapability.forget.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨concretization, by simp [typeVars], source_forget false⟩

theorem typeVars_not_wellFormed (Γ : BC.LftCtx) :
    ¬ TyVarCtx.WellFormed declarations typeVars Γ := by
  intro h
  exact concretization_not_wellFormed
    (h.typesWf (name := "unused") (by simp [typeVars]))

/-- The empty runtime environment remains legitimate; the old counterexample
    fails only at its unused type-variable context, not its runtime values. -/
theorem runtime_invariant :
    Env.SimInvariant declarations TyVarCtx.empty sourceCtx [] ⟨[]⟩ := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · rw [Env.consAnonList_nil]
    refine
      { declsWf := declarations_wf
        tyVarsWf := TyVarCtx.WellFormed.empty _ _
        bindingsWf := ?_
        mlToMb := fun hr => (empty_read_false hr).elim
        mbToMl := fun hr => (empty_read_false hr).elim
        cmlToCmb := fun hr => (empty_read_false hr).elim
        cmbToCml := fun hr => (empty_read_false hr).elim
        loanUnique := fun hr _ _ _ => (empty_read_false hr).elim
        borrowUnique := fun hr _ _ _ => (empty_read_false hr).elim
        sbToSl := fun hr => (empty_read_false hr).elim
        lftWf := source_valid
        allLive := ?_ }
    · intro p hp
      cases hp
    · intro p hp
      cases hp
  · intro b v hb
    cases hb
  · simp [Env.OuterFramesFrozen, Env.outFrames, Env.bindings]
  · rw [Env.consAnonList_nil]
    intro π vis ℓ α τ_f τs hr
    exact (empty_read_false hr).elim

theorem source_acyclic : (Env.mk []).BorrowDepAcyclic := by
  have hdep : ∀ {ℓ ℓ' n}, BorrowDep ⟨[]⟩ ℓ ℓ' n → False := by
    intro ℓ ℓ' n h
    induction h with
    | single h =>
        cases h with
        | borrow hr hb hi ht hn => exact empty_read_false hr
        | loan hr hb hi ht hn => exact empty_read_false hr
    | trans hn h₁ h₂ ih₁ ih₂ => exact ih₁
  intro ℓ n h
  exact (hdep h).elim

theorem declarations_borrowCheck :
    ∀ f f_d, declarations.HasFunDecl f f_d → f_d.BorrowChecks declarations := by
  intro f f_d h
  simp [BC.DeclCtx.HasFunDecl, declarations] at h

theorem contexts_finite :
    sourceCtx.live.Finite ∧ sourceCtx.frozen.Finite ∧ sourceCtx.constraints.Finite ∧
    targetCtx.live.Finite ∧ targetCtx.frozen.Finite ∧ targetCtx.constraints.Finite := by
  simp [sourceCtx, targetCtx]

theorem empty_environment_subtype :
    BC.EnvSubtype declarations typeVars.toBC sourceCtx ⟨[]⟩ ⟨[]⟩ := .nil

theorem target_environment_live : BC.Env.AllValidLifetimes targetCtx ⟨[]⟩ := by
  intro p hp
  cases hp

theorem break_body :
    BC.EvalBlock declarations typeVars.toBC targetCtx ⟨[]⟩ [.break 0]
      {.state (.break 0) targetCtx ⟨[]⟩} := by
  apply BC.EvalBlock.seq (cont := fun o => {o}) rfl
    Relation.ReflTransGen.refl (.break rfl rfl)
  · intro o ho Γ_o Ω_o heq
    have ho' : o = .state (.break 0) targetCtx ⟨[]⟩ := ho
    rw [ho'] at heq
    cases heq
  · intro o ho hnot
    rfl
  · ext o
    simp

theorem loop_evaluation :
    BC.EvalStmt declarations typeVars.toBC sourceCtx ⟨[]⟩
      (.loop [.break 0]) {.state .unit targetCtx ⟨[]⟩} := by
  apply BC.EvalStmt.loop rfl context_le empty_environment_subtype
    target_valid target_environment_live break_body
  · intro o ho r Γ' Ω' heq
    have ho' : o = .state (.break 0) targetCtx ⟨[]⟩ := ho
    rw [ho'] at heq
    cases heq
    intro h
    cases h
  · intro o ho Γ' Ω' heq
    have ho' : o = .state (.break 0) targetCtx ⟨[]⟩ := ho
    rw [ho'] at heq
    cases heq
  · ext o
    simp [BC.Outcome.lift]

theorem target_invariant_impossible (held : List Value) (Ω : Env) :
    ¬ Env.SimInvariant declarations typeVars targetCtx held Ω := by
  intro h
  have hconstraint : TyVarForget typeVars "unused" false := by
    simp [TyVarForget, BC.TyVarForget, TyVarCtx.toBC, typeVars]
  obtain ⟨τ, hτ, hf⟩ := h.core.wellFormedAndLive.tyVarsWf.forget hconstraint
  have he := lookup_eq hτ
  subst τ
  exact target_not_forget false hf

/-- Historical failure under the old Δ conditions, with valid finite contexts
    and an actual BC loop derivation. The strengthened invariant rejects this
    unused, malformed concretization through its `typesWf` clause. -/
theorem legacy_frozen_forget_transport_counterexample :
    declarations.WellFormed ∧
    (∀ f f_d, declarations.HasFunDecl f f_d → f_d.BorrowChecks declarations) ∧
    Env.SimInvariant declarations TyVarCtx.empty sourceCtx [] ⟨[]⟩ ∧
    LegacyTyVarCtxWellFormed sourceCtx ∧
    (¬ TyVarCtx.WellFormed declarations typeVars sourceCtx) ∧
    (Env.mk []).BorrowDepAcyclic ∧
    sourceCtx.Valid ∧ targetCtx.Valid ∧ sourceCtx.Le targetCtx ∧
    sourceCtx.live.Finite ∧ sourceCtx.frozen.Finite ∧ sourceCtx.constraints.Finite ∧
    targetCtx.live.Finite ∧ targetCtx.frozen.Finite ∧ targetCtx.constraints.Finite ∧
    BC.EvalStmt declarations typeVars.toBC sourceCtx ⟨[]⟩
      (.loop [.break 0]) {.state .unit targetCtx ⟨[]⟩} ∧
    TyVarForget typeVars "unused" false ∧
    typeVars.types "unused" = some concretization ∧
    concretization.hasNoVariable ∧ concretization.AllFrozen sourceCtx ∧
    BC.Forgettable declarations BC.TyVarCtx.empty sourceCtx.frozenOnly ∅ false
      concretization ∧
    (¬ BC.Forgettable declarations BC.TyVarCtx.empty targetCtx.frozenOnly ∅ false
      concretization) ∧
    ∀ held Ω, ¬ Env.SimInvariant declarations typeVars targetCtx held Ω := by
  obtain ⟨hsl, hsf, hsc, htl, htf, htc⟩ := contexts_finite
  exact ⟨declarations_wf, declarations_borrowCheck, runtime_invariant,
    legacy_typeVars_wellFormed, typeVars_not_wellFormed _, source_acyclic,
    source_valid, target_valid, context_le, hsl, hsf, hsc, htl, htf, htc,
    loop_evaluation, by simp [TyVarForget, BC.TyVarForget, TyVarCtx.toBC, typeVars],
    by simp [typeVars], concretization_concrete, concretization_frozen,
    source_forget false, target_not_forget false, target_invariant_impossible⟩

end BorrowCheck.LLBCA.FrozenForgetCountermodel

end
