module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.DeepBot
public import BorrowCheck.BC.Proofs.TransFree
public import BorrowCheck.BC.Proofs.MergeCompat

/-!
# The upward shape of the landing walk along a subtyping (K11″ K-EC, DK11-7, K″-4)

`Value.StructAtD.botPrefix_of_subtype`: if the landing walk (`lt = true`) of the type `τ` along the
value `w` reaches a ⊥ at `S`, `S` is readable in `w` and no live reservation lies on it
(`Value.NoLiveResAlong`, the side condition D4 of `reports/bc3-design-k11.md` §K″0, endpoint
included), then for every trans-free supertype `σ` of `τ` the landing walk of `σ` along `w` reaches
a ⊥ at a prefix of `S`.

The proof is by induction on the trans-free derivation. The walk is first *peeled*
(`Value.StructAtD.peel`): its value-level steps (loans, conditional values) keep the type, and
the first type-directed step (`Value.StructAtDHead`) is inverted at the source's shape. The
right rules wrap the target at the walk's root: Subtype-MutableLoan-Right(-Forget) and
Subtype-SharedLoan-Right by type-level loan steps, Subtype-Bot at `[]`, the focused
reservation rules by `tyResLoan` (no node on the path holds a live reservation) and
`resBorrow`. The absorbers B6/B7 (`resLoanCur` against an activation, the focused left rules) are
excluded by the side condition.

The variance case Subtype-Adt (a walk entering a declared field under other type arguments) compares
the field types by `BC.TypeDecl.fieldTypes_subtype` and `BC.Subtype.toTransFree` (a new derivation),
so the statement is proved by induction on the path length around the derivation induction
(`botPrefix_step`); it needs `D.WellFormed` and the source type well formed. Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx}

/-- Proof-only: the value-level steps of a walk (they keep the walked type). -/
inductive Value.WalkChainD (lt : Bool) : Value → PathElems → Value → Prop
  | nil {v : Value} : Value.WalkChainD lt v [] v
  | loan {v w v' : Value} {P : PathElems} :
      v.childAt .loan = some w → (lt = false → v.FoldedSpineAlong [.loan]) → ¬ v.IsLiveRes →
      Value.WalkChainD lt w P v' → Value.WalkChainD lt v (.loan :: P) v'
  | ite {s : SymbolicId} {b : Bool} {w : Value} {τ_i_0 τ' : BC.Ty} {P : PathElems}
      {v' : Value} :
      Value.WalkChainD lt w P v' →
      Value.WalkChainD lt (.ifThenElse s b w τ_i_0 τ') (.ifThenElse :: P) v'

/-- Proof-only: a walk whose first step is type-directed (not a value-level loan or conditional
    step). -/
inductive Value.StructAtDHead (D : BC.DeclCtx) (lt : Bool) :
    Value → BC.Ty → PathElems → BC.Ty → Prop
  | nil {v : Value} {τ : BC.Ty} : Value.StructAtDHead D lt v τ [] τ
  | tyIte {v : Value} {s : SymbolicId} {τ₀ τ₁ A₀ A₁ : BC.Ty} {P : PathElems} :
      lt = true → v.childAt .ifThenElse = none →
      Value.StructAtD D lt v τ₀ P (.bot A₀) → Value.StructAtD D lt v τ₁ P (.bot A₁) →
      Value.StructAtDHead D lt v (.ifThenElse s τ₀ τ₁) P (.bot A₀)
  | botBelow {v : Value} {A : BC.Ty} {P : PathElems} :
      lt = true → Value.StructAtDHead D lt v (.bot A) P (.bot A)
  | tyMutLoan {v : Value} {α : Option BC.LftVar} {τ u : BC.Ty} {P : PathElems} :
      lt = true → Value.StructAtD D lt v τ P u → Value.StructAtDHead D lt v (.mutLoan α τ) P u
  | tyShrLoan {v : Value} {α : Option BC.LftVar} {τ u : BC.Ty} {P : PathElems} :
      lt = true → Value.StructAtD D lt v τ P u → Value.StructAtDHead D lt v (.shrLoan α τ) P u
  | tyMutLoanE {v : Value} {τ u : BC.Ty} {P : PathElems} :
      Value.StructAtD D lt v τ P u → Value.StructAtDHead D lt v (.mutLoan none τ) P u
  | tyShrLoanE {v : Value} {τ u : BC.Ty} {P : PathElems} :
      Value.StructAtD D lt v τ P u → Value.StructAtDHead D lt v (.shrLoan none τ) P u
  | tyResLoan {v : Value} {α : Option BC.LftVar} {τ_p τ_c : BC.Ty} {β : Option BC.LftVar}
      {τ_f u : BC.Ty} {P : PathElems} :
      lt = true → ¬ v.HoldsLiveRes → Value.StructAtD D lt v τ_f P u →
      Value.StructAtDHead D lt v (.resLoan α τ_p τ_c β τ_f) P u
  | resLoanCur {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τp : BC.Ty} {w : Value}
      {vis : Bool} {β₀ : Lifetime} {β : Option Lifetime} {τf : BC.Ty} {τs : List BC.Ty}
      {α' : Option BC.LftVar} {τ_p τ_c : BC.Ty} {β' : Option BC.LftVar} {τ_f u : BC.Ty}
      {P : PathElems} :
      lt = true → Value.StructAtD D lt w τ_c P u →
      Value.StructAtDHead D lt (.resLoan true ℓ α₀ α τp w vis β₀ β τf τs)
        (.resLoan α' τ_p τ_c β' τ_f) (.loan :: P) u
  | ite {s : SymbolicId} {b : Bool} {w : Value} {τ_i_0 τ' τ₀ τ₁ u : BC.Ty} {P : PathElems} :
      Value.StructAtD D lt w (if b then τ₀ else τ₁) P u →
      Value.StructAtDHead D lt (.ifThenElse s b w τ_i_0 τ') (.ifThenElse s τ₀ τ₁)
        (.ifThenElse :: P) u
  | box {w : Value} {τ u : BC.Ty} {P : PathElems} :
      Value.StructAtD D lt w τ P u → Value.StructAtDHead D lt (.box w) (.box τ) (.deref :: P) u
  | mutBorrow {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τp0 τp : BC.Ty} {w : Value}
      {β : Option BC.LftVar} {τ_p τ_c u : BC.Ty} {P : PathElems} :
      Value.StructAtD D lt w τ_c P u →
      Value.StructAtDHead D lt (.mutBorrow ℓ α₀ α τp0 τp w) (.mutBorrow β τ_p τ_c)
        (.deref :: P) u
  | resBorrow {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τp0 τp : BC.Ty} {w : Value}
      {α' : Option BC.LftVar} {τ_c : BC.Ty} {β : Option BC.LftVar} {τ_f u : BC.Ty}
      {P : PathElems} :
      lt = true → Value.StructAtD D lt w τ_c P u →
      Value.StructAtDHead D lt (.mutBorrow ℓ α₀ α τp0 τp w) (.resBorrow α' τ_c β τ_f)
        (.deref :: P) u
  | tuple {ws : List Value} {τs : List BC.Ty} {i : Nat} {w : Value} {τ u : BC.Ty}
      {P : PathElems} :
      ws[i]? = some w → τs[i]? = some τ → Value.StructAtD D lt w τ P u →
      Value.StructAtDHead D lt (.tuple ws) (.tuple τs) (.field i :: P) u
  | cons {T : String} {n : Nat} {c : Bool} {h : Option AdtHeader} {τs' : List BC.Ty}
      {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool}
      {τs υs : List BC.Ty} {k : Nat} {w : Value} {υ u : BC.Ty} {P : PathElems} :
      vs[k]? = some w → υs[k]? = some υ → Value.StructAtD D lt w υ P u →
      Value.StructAtDHead D lt (.adt T n c h τs' vs ηs ζ φ) (.cons T n τs υs) (.field k :: P) u
  | adt {T : String} {n : Nat} {c : Bool} {h : Option AdtHeader} {τs' : List BC.Ty}
      {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool} {T_d : BC.TypeDecl}
      {αsT : List (Option Lifetime)} {τsT : List BC.Ty} {k : Nat} {w : Value}
      {τ u : BC.Ty} {P : PathElems} :
      D.HasTypeDecl T T_d → vs[k]? = some w →
      (T_d.fieldTypesExists n αsT τsT (if c then [] else ηs.map some))[k]? = some τ →
      Value.StructAtD D lt w τ P u →
      Value.StructAtDHead D lt (.adt T n c h τs' vs ηs ζ φ)
        (.adt T (αsT.map BC.LftVar.ofOpt) τsT) (.field k :: P) u

namespace Value.StructAtDHead

variable {lt : Bool} {v : Value} {S : PathElems} {A : BC.Ty}

theorem toStructAtD {τ u : BC.Ty} (h : Value.StructAtDHead D lt v τ S u) :
    Value.StructAtD D lt v τ S u := by
  cases h with
  | nil => exact .nil
  | tyIte h1 h2 h3 h4 => exact .tyIte h1 h2 h3 h4
  | botBelow h1 => exact .botBelow h1
  | tyMutLoan h1 h2 => exact .tyMutLoan h1 h2
  | tyShrLoan h1 h2 => exact .tyShrLoan h1 h2
  | tyMutLoanE h1 => exact .tyMutLoanE h1
  | tyShrLoanE h1 => exact .tyShrLoanE h1
  | tyResLoan h1 h2 h3 => exact .tyResLoan h1 h2 h3
  | resLoanCur h1 h2 => exact .resLoanCur h1 h2
  | ite h1 => exact .ite h1
  | box h1 => exact .box h1
  | mutBorrow h1 => exact .mutBorrow h1
  | resBorrow h1 h2 => exact .resBorrow h1 h2
  | tuple h1 h2 h3 => exact .tuple h1 h2 h3
  | cons h1 h2 h3 => exact .cons h1 h2 h3
  | adt h1 h2 h3 h4 => exact .adt h1 h2 h3 h4

theorem inv_mutLoan {α : Option BC.LftVar} {τ : BC.Ty}
    (h : Value.StructAtDHead D lt v (.mutLoan α τ) S (.bot A)) :
    Value.StructAtD D lt v τ S (.bot A) := by
  cases h with
  | tyMutLoan _ h => exact h
  | tyMutLoanE h => exact h

theorem inv_shrLoan {α : Option BC.LftVar} {τ : BC.Ty}
    (h : Value.StructAtDHead D lt v (.shrLoan α τ) S (.bot A)) :
    Value.StructAtD D lt v τ S (.bot A) := by
  cases h with
  | tyShrLoan _ h => exact h
  | tyShrLoanE h => exact h

theorem inv_resLoan {α β : Option BC.LftVar} {τ_p τ_c τ_f : BC.Ty}
    (h : Value.StructAtDHead D lt v (.resLoan α τ_p τ_c β τ_f) S (.bot A)) :
    (¬ v.HoldsLiveRes ∧ Value.StructAtD D lt v τ_f S (.bot A)) ∨ v.IsLiveRes := by
  cases h with
  | tyResLoan _ h1 h2 => exact .inl ⟨h1, h2⟩
  | resLoanCur => exact .inr trivial

theorem inv_mutBorrow {β : Option BC.LftVar} {τ_p τ_c : BC.Ty}
    (h : Value.StructAtDHead D lt v (.mutBorrow β τ_p τ_c) S (.bot A)) :
    ∃ (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τp0 τp : BC.Ty) (c : Value)
      (P : PathElems), v = .mutBorrow ℓ α₀ α τp0 τp c ∧ S = .deref :: P ∧
      Value.StructAtD D lt c τ_c P (.bot A) := by
  cases h with
  | mutBorrow h => exact ⟨_, _, _, _, _, _, _, rfl, rfl, h⟩

theorem inv_resBorrow {α β : Option BC.LftVar} {τ_c τ_f : BC.Ty}
    (h : Value.StructAtDHead D lt v (.resBorrow α τ_c β τ_f) S (.bot A)) :
    ∃ (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τp0 τp : BC.Ty) (c : Value)
      (P : PathElems), v = .mutBorrow ℓ α₀ α τp0 τp c ∧ S = .deref :: P ∧
      Value.StructAtD D lt c τ_c P (.bot A) := by
  cases h with
  | resBorrow _ h => exact ⟨_, _, _, _, _, _, _, rfl, rfl, h⟩

theorem inv_box {τ : BC.Ty} (h : Value.StructAtDHead D lt v (.box τ) S (.bot A)) :
    ∃ (c : Value) (P : PathElems), v = .box c ∧ S = .deref :: P ∧
      Value.StructAtD D lt c τ P (.bot A) := by
  cases h with
  | box h => exact ⟨_, _, rfl, rfl, h⟩

theorem inv_tuple {τs : List BC.Ty}
    (h : Value.StructAtDHead D lt v (.tuple τs) S (.bot A)) :
    ∃ (ws : List Value) (i : Nat) (c : Value) (τ : BC.Ty) (P : PathElems),
      v = .tuple ws ∧ S = .field i :: P ∧ ws[i]? = some c ∧ τs[i]? = some τ ∧
      Value.StructAtD D lt c τ P (.bot A) := by
  cases h with
  | tuple h1 h2 h3 => exact ⟨_, _, _, _, _, rfl, rfl, h1, h2, h3⟩

theorem inv_cons {T : String} {n : Nat} {τs υs : List BC.Ty}
    (h : Value.StructAtDHead D lt v (.cons T n τs υs) S (.bot A)) :
    ∃ (c : Bool) (hd : Option AdtHeader) (τs' : List BC.Ty) (vs : List Value)
      (ηs : List Lifetime) (ζ : Option Lifetime) (φ : Bool) (k : Nat) (w : Value) (υ : BC.Ty)
      (P : PathElems), v = .adt T n c hd τs' vs ηs ζ φ ∧ S = .field k :: P ∧ vs[k]? = some w ∧
      υs[k]? = some υ ∧ Value.StructAtD D lt w υ P (.bot A) := by
  cases h with
  | cons h1 h2 h3 => exact ⟨_, _, _, _, _, _, _, _, _, _, _, rfl, rfl, h1, h2, h3⟩

theorem inv_adt {T : String} {αs : List (Option BC.LftVar)} {τs : List BC.Ty}
    (h : Value.StructAtDHead D lt v (.adt T αs τs) S (.bot A)) :
    ∃ (n : Nat) (c : Bool) (hd : Option AdtHeader) (τs' : List BC.Ty) (vs : List Value)
      (ηs : List Lifetime) (ζ : Option Lifetime) (φ : Bool) (T_d : BC.TypeDecl)
      (αsT : List (Option Lifetime)) (k : Nat) (w : Value) (τ : BC.Ty) (P : PathElems),
      v = .adt T n c hd τs' vs ηs ζ φ ∧ αs = αsT.map BC.LftVar.ofOpt ∧ S = .field k :: P ∧
      D.HasTypeDecl T T_d ∧ vs[k]? = some w ∧
      (T_d.fieldTypesExists n αsT τs (if c then [] else ηs.map some))[k]? = some τ ∧
      Value.StructAtD D lt w τ P (.bot A) := by
  cases h with
  | adt h1 h2 h3 h4 =>
      exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl, rfl, rfl, h1, h2, h3, h4⟩

theorem inv_ite {s : SymbolicId} {τ₀ τ₁ : BC.Ty}
    (h : Value.StructAtDHead D lt v (.ifThenElse s τ₀ τ₁) S (.bot A)) :
    (v.childAt .ifThenElse = none ∧ ∃ A₀ A₁, Value.StructAtD D lt v τ₀ S (.bot A₀) ∧
        Value.StructAtD D lt v τ₁ S (.bot A₁)) ∨
      ∃ (b : Bool) (w : Value) (τ_i_0 τ' : BC.Ty) (P : PathElems),
        v = .ifThenElse s b w τ_i_0 τ' ∧ S = .ifThenElse :: P ∧
        Value.StructAtD D lt w (if b then τ₀ else τ₁) P (.bot A) := by
  cases h with
  | tyIte _ h2 h3 h4 => exact .inl ⟨h2, _, _, h3, h4⟩
  | ite h1 => exact .inr ⟨_, _, _, _, _, rfl, rfl, h1⟩

end Value.StructAtDHead

namespace Value.WalkChainD

variable {lt : Bool}

theorem wrap {v v' : Value} {S₀ : PathElems} (h : Value.WalkChainD lt v S₀ v') {σ u : BC.Ty}
    {S₁ : PathElems} (hs : Value.StructAtD D lt v' σ S₁ u) :
    Value.StructAtD D lt v σ (S₀ ++ S₁) u := by
  induction h with
  | nil => exact hs
  | loan hc hsp hnl _ ih => exact .vLoan hc hsp hnl (ih hs)
  | ite _ ih => exact .vIte (ih hs)

theorem read {v v' : Value} {S₀ : PathElems} (h : Value.WalkChainD lt v S₀ v') :
    Read v S₀ v' := by
  induction h with
  | nil => exact .base rfl rfl
  | loan hc _ _ _ ih => exact Read.cons_iff.mpr ⟨_, hc, ih⟩
  | ite _ ih => exact Read.cons_iff.mpr ⟨_, rfl, ih⟩

end Value.WalkChainD

/-- **Peeling a walk**: its value-level steps, then a type-directed first step. -/
theorem Value.StructAtD.peel {lt : Bool} {v : Value} {τ u : BC.Ty} {S : PathElems}
    (h : Value.StructAtD D lt v τ S u) :
    ∃ (S₀ : PathElems) (v' : Value) (S' : PathElems), S = S₀ ++ S' ∧
      Value.WalkChainD lt v S₀ v' ∧ Value.StructAtDHead D lt v' τ S' u := by
  induction h with
  | nil => exact ⟨[], _, _, rfl, .nil, .nil⟩
  | tyIte h1 h2 h3 h4 => exact ⟨[], _, _, rfl, .nil, .tyIte h1 h2 h3 h4⟩
  | botBelow h1 => exact ⟨[], _, _, rfl, .nil, .botBelow h1⟩
  | tyMutLoan h1 h2 => exact ⟨[], _, _, rfl, .nil, .tyMutLoan h1 h2⟩
  | tyShrLoan h1 h2 => exact ⟨[], _, _, rfl, .nil, .tyShrLoan h1 h2⟩
  | tyMutLoanE h1 => exact ⟨[], _, _, rfl, .nil, .tyMutLoanE h1⟩
  | tyShrLoanE h1 => exact ⟨[], _, _, rfl, .nil, .tyShrLoanE h1⟩
  | tyResLoan h1 h2 h3 => exact ⟨[], _, _, rfl, .nil, .tyResLoan h1 h2 h3⟩
  | resLoanCur h1 h2 => exact ⟨[], _, _, rfl, .nil, .resLoanCur h1 h2⟩
  | ite h1 => exact ⟨[], _, _, rfl, .nil, .ite h1⟩
  | vIte _ ih =>
      obtain ⟨S₀, v', S', rfl, hc, hh⟩ := ih
      exact ⟨.ifThenElse :: S₀, v', S', rfl, .ite hc, hh⟩
  | vLoan hc hsp hnl _ ih =>
      obtain ⟨S₀, v', S', rfl, hch, hh⟩ := ih
      exact ⟨.loan :: S₀, v', S', rfl, .loan hc hsp hnl hch, hh⟩
  | box h1 => exact ⟨[], _, _, rfl, .nil, .box h1⟩
  | mutBorrow h1 => exact ⟨[], _, _, rfl, .nil, .mutBorrow h1⟩
  | resBorrow h1 h2 => exact ⟨[], _, _, rfl, .nil, .resBorrow h1 h2⟩
  | tuple h1 h2 h3 => exact ⟨[], _, _, rfl, .nil, .tuple h1 h2 h3⟩
  | cons h1 h2 h3 => exact ⟨[], _, _, rfl, .nil, .cons h1 h2 h3⟩
  | adt h1 h2 h3 h4 => exact ⟨[], _, _, rfl, .nil, .adt h1 h2 h3 h4⟩

/-- A landing walk to ⊥ extends to any longer path (`botBelow` past the ⊥). -/
theorem Value.StructAtD.append_bot {v : Value} {τ B : BC.Ty} {P : PathElems}
    (h : Value.StructAtD D true v τ P (.bot B)) (R : PathElems) :
    Value.StructAtD D true v τ (P ++ R) (.bot B) := by
  generalize hu : BC.Ty.bot B = u at h
  induction h generalizing R B with
  | nil => subst hu; exact .botBelow rfl
  | tyIte h1 h2 _ _ ih3 ih4 =>
      cases hu
      exact .tyIte h1 h2 (ih3 R rfl) (ih4 R (B := _) rfl)
  | botBelow h1 => exact .botBelow h1
  | tyMutLoan h1 _ ih => exact .tyMutLoan h1 (ih R hu)
  | tyShrLoan h1 _ ih => exact .tyShrLoan h1 (ih R hu)
  | tyMutLoanE _ ih => exact .tyMutLoanE (ih R hu)
  | tyShrLoanE _ ih => exact .tyShrLoanE (ih R hu)
  | tyResLoan h1 h2 _ ih => exact .tyResLoan h1 h2 (ih R hu)
  | resLoanCur h1 _ ih => exact .resLoanCur h1 (ih R hu)
  | ite _ ih => exact .ite (ih R hu)
  | vIte _ ih => exact .vIte (ih R hu)
  | vLoan hc hsp hnl _ ih => exact .vLoan hc hsp hnl (ih R hu)
  | box _ ih => exact .box (ih R hu)
  | mutBorrow _ ih => exact .mutBorrow (ih R hu)
  | resBorrow h1 _ ih => exact .resBorrow h1 (ih R hu)
  | tuple h1 h2 _ ih => exact .tuple h1 h2 (ih R hu)
  | cons h1 h2 _ ih => exact .cons h1 h2 (ih R hu)
  | adt h1 h2 h3 _ ih => exact .adt h1 h2 h3 (ih R hu)

/-- Proof-only: the path `S` is readable in `w` and carries no live reservation (D4). -/
def Value.WalkOk (w : Value) (S : PathElems) : Prop :=
  (∃ z, Read w S z) ∧ w.NoLiveResAlong S

/-- Proof-only: the landing walk of `σ` along `w` reaches a ⊥ at a prefix of `S`. -/
def Value.BotPrefixAt (D : BC.DeclCtx) (w : Value) (σ : BC.Ty) (S : PathElems) : Prop :=
  ∃ (S₁ S₂ : PathElems) (B : BC.Ty), S = S₁ ++ S₂ ∧ Value.StructAtD D true w σ S₁ (.bot B)

/-- A node above which every node of a read path is no live reservation, and whose endpoint holds
    none, holds none. -/
theorem Value.not_holdsLiveRes_of_read {z : Value} :
    ∀ {y : Value} {R : PathElems}, Read y R z →
      (∀ R₁ R₂ x, R = R₁ ++ R₂ → Read y R₁ x → ¬ x.IsLiveRes) → ¬ z.HoldsLiveRes →
      ¬ y.HoldsLiveRes
  | y, [], hr, _, hz => by
      cases Read.det hr (.base rfl rfl)
      exact hz
  | y, e :: R, hr, hl, hz => by
      obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
      have ihc : ¬ c.HoldsLiveRes := Value.not_holdsLiveRes_of_read hrc
        (fun R₁ R₂ x hR hx => hl (e :: R₁) R₂ x (by rw [hR]; rfl)
          (Read.cons_iff.mpr ⟨c, hc, hx⟩)) hz
      intro hy
      cases y with
      | resLoan res =>
          cases res with
          | true => exact hl [] (e :: R) _ rfl (.base rfl rfl) trivial
          | false => exact hy
      | shrLoan =>
          cases e with
          | loan =>
              simp only [Value.childAt, Option.some.injEq] at hc
              subst hc
              exact ihc hy
          | var | deref | bot | cycle | field | ifThenElse => simp [Value.childAt] at hc
      | fakeMutLoan =>
          cases e with
          | loan =>
              simp only [Value.childAt, Option.some.injEq] at hc
              subst hc
              exact ihc hy
          | var | deref | bot | cycle | field | ifThenElse => simp [Value.childAt] at hc
      | ifThenElse =>
          cases e with
          | ifThenElse =>
              simp only [Value.childAt, Option.some.injEq] at hc
              subst hc
              exact ihc hy
          | var | deref | bot | cycle | field | loan => simp [Value.childAt] at hc
      | lit | var | tuple | mutLoan | cyclicMutLoan | mutBorrow | deadMutBorrow
      | pinnedMutBorrow | cyclicMutBorrow | virtualMutLoan | shrBorrow | deadShrBorrow
      | activatedResLoan | activatedResBorrow | resBorrow | cyclicResLoan | cyclicResBorrow
      | box | adt | bot | fnPtr => exact hy

namespace Value.WalkOk

variable {w : Value} {S : PathElems}

theorem drop {S₀ S' : PathElems} {v' : Value} (h : w.WalkOk (S₀ ++ S')) (hr : Read w S₀ v') :
    v'.WalkOk S' := by
  obtain ⟨⟨z, hz⟩, hl, he⟩ := h
  obtain ⟨y, hy, hyz⟩ := Read.split hz
  cases Read.det hr hy
  refine ⟨⟨z, hyz⟩, fun S₁ S₂ x hS hx => hl (S₀ ++ S₁) S₂ x (by rw [hS, List.append_assoc])
    (Read.append hr hx), fun x hx => he x (Read.append hr hx)⟩

theorem notLive {S₀ S' : PathElems} {y : Value} (h : w.WalkOk S) (hS : S = S₀ ++ S')
    (hr : Read w S₀ y) : ¬ y.IsLiveRes :=
  h.2.1 S₀ S' y hS hr

theorem noHolds {S₀ S' : PathElems} {y : Value} (h : w.WalkOk S) (hS : S = S₀ ++ S')
    (hr : Read w S₀ y) : ¬ y.HoldsLiveRes := by
  subst hS
  have hd := h.drop hr
  obtain ⟨⟨z, hz⟩, hl, he⟩ := hd
  exact Value.not_holdsLiveRes_of_read hz hl (he z hz)

end Value.WalkOk

namespace Value.BotPrefixAt

variable {w : Value} {S : PathElems}

theorem of_walk {σ A : BC.Ty} (h : Value.StructAtD D true w σ S (.bot A)) :
    w.BotPrefixAt D σ S :=
  ⟨S, [], A, (List.append_nil S).symm, h⟩

theorem bot (B : BC.Ty) : w.BotPrefixAt D (.bot B) S :=
  ⟨[], S, B, rfl, .nil⟩

theorem mutLoan {σ : BC.Ty} (α : Option BC.LftVar) (h : w.BotPrefixAt D σ S) :
    w.BotPrefixAt D (.mutLoan α σ) S := by
  obtain ⟨S₁, S₂, B, hS, hw⟩ := h
  exact ⟨S₁, S₂, B, hS, .tyMutLoan rfl hw⟩

theorem shrLoan {σ : BC.Ty} (α : Option BC.LftVar) (h : w.BotPrefixAt D σ S) :
    w.BotPrefixAt D (.shrLoan α σ) S := by
  obtain ⟨S₁, S₂, B, hS, hw⟩ := h
  exact ⟨S₁, S₂, B, hS, .tyShrLoan rfl hw⟩

theorem chain {S₀ : PathElems} {v' : Value} {σ : BC.Ty}
    (hc : Value.WalkChainD true w S₀ v') (h : v'.BotPrefixAt D σ S) :
    w.BotPrefixAt D σ (S₀ ++ S) := by
  obtain ⟨S₁, S₂, B, rfl, hw⟩ := h
  exact ⟨S₀ ++ S₁, S₂, B, (List.append_assoc _ _ _).symm, hc.wrap hw⟩

/-- Subtype-ReservedLoan-Right: the future type's walk at the reservation type. -/
theorem resLoan {α β : Option BC.LftVar} {τ_p τ_c τ_f : BC.Ty} (hok : w.WalkOk S)
    (h : w.BotPrefixAt D (.mutLoan β τ_f) S) :
    w.BotPrefixAt D (.resLoan α τ_p τ_c β τ_f) S := by
  obtain ⟨S₁, S₂, B, rfl, hw⟩ := h
  obtain ⟨S₀, v', S', rfl, hc, hh⟩ := hw.peel
  have hnh := hok.noHolds (S₀ := S₀) (S' := S' ++ S₂) (by simp) hc.read
  exact ⟨S₀ ++ S', S₂, B, rfl, hc.wrap (.tyResLoan rfl hnh hh.inv_mutLoan)⟩

/-- Subtype-ReservedBorrow-Right: the current's walk at the reserved-borrow type. -/
theorem resBorrow {α β : Option BC.LftVar} {τ_p τ_f : BC.Ty}
    (h : w.BotPrefixAt D (.mutBorrow β τ_f τ_p) S) :
    w.BotPrefixAt D (.resBorrow α τ_p β τ_f) S := by
  obtain ⟨S₁, S₂, B, rfl, hw⟩ := h
  obtain ⟨S₀, v', S', rfl, hc, hh⟩ := hw.peel
  obtain ⟨_, _, _, _, _, c, P, rfl, rfl, hP⟩ := hh.inv_mutBorrow
  exact ⟨S₀ ++ .deref :: P, S₂, B, rfl, hc.wrap (.resBorrow rfl hP)⟩

end Value.BotPrefixAt

/-- The field types of a constructor without existentials ignore the existential instances. -/
private theorem fieldTypes_exist_irrel {T_d : BC.TypeDecl} {n : Nat} (hex : T_d.ctorExists n = [])
    (αs : List (Option Lifetime)) (τs : List BC.Ty) (γs γs' : List (Option Lifetime)) :
    T_d.fieldTypesExists n αs τs γs = T_d.fieldTypesExists n αs τs γs' := by
  rw [BC.TypeDecl.fieldTypes_of_ctorExists_nil hex, BC.TypeDecl.fieldTypes_of_ctorExists_nil hex]

/-- A constructor index with a field is a constructor of the declaration. -/
private theorem lt_of_fieldTypes_getElem {T_d : BC.TypeDecl} {n k : Nat}
    {αs : List (Option Lifetime)} {τs : List BC.Ty} {γs : List (Option Lifetime)}
    {τ : BC.Ty} (h : (T_d.fieldTypesExists n αs τs γs)[k]? = some τ) :
    n < T_d.constructors.length := by
  by_contra hn
  have hempty : T_d.ctor n = ⟨none, [], []⟩ := by
    simp only [BC.TypeDecl.ctor,
      List.getElem?_eq_none (show T_d.constructors.length ≤ n by omega), Option.getD_none]
  simp [BC.TypeDecl.fieldTypes_eq_substDecl, BC.TypeDecl.fieldTypesExists_eq_substDecl, hempty] at h

/-- TODO(merge-v?): residue of `botPrefix_step` at Subtype-MutableBorrow-Dead-Right and
    Subtype-SharedBorrow-Dead-Right (new upstream rules): a forgettable `τ` below a dead borrow
    type `σ`. Verdict: FALSE as stated. Counterexample: `τ = ⊥ A` (Forgettable-Bot), `w` a bottom
    value, `S = []` (`StructAtD.nil`), `σ = &α mut (P | C)` with `α` dead: `w.BotPrefixAt D σ []`
    needs `StructAtD D true w σ [] (⊥ B)`, i.e. `σ = ⊥ B`. What is owed: the consumers of
    `Value.StructAtD.botPrefix_of_subtype` must exclude (or handle) a dead borrow target, e.g. by
    a `BotPrefixAt` disjunct for a dead borrow type on the path. -/
private theorem botPrefix_deadRight_residue {Δ : BC.TyVarCtx} {Γ : BC.LftCtx} {Α : BC.LftSet}
    {τ σ : BC.Ty} {β : Option Lifetime} {w : Value} {S : PathElems} {A : BC.Ty}
    (hσ : (∃ P C, σ = .mutBorrow β P C) ∨ ∃ P, σ = .shrBorrow β P)
    (hdead : BC.LftDead Γ β) (hf : BC.Forgettable D Δ Γ Α false τ) (hwf : τ.WellFormed D Δ)
    (hw : Value.StructAtD D true w τ S (.bot A)) (hok : w.WalkOk S) :
    w.BotPrefixAt D σ S := by
  sorry

/-- The induction step of `Value.StructAtD.botPrefix_of_subtype`, by induction on the trans-free
    derivation, for paths of length at most `N`, given the statement for shorter paths (`hout`,
    used by Subtype-Adt: its field types are compared by a new derivation). -/
private theorem botPrefix_step {Δ : BC.TyVarCtx} (hD : D.WellFormed) (N : Nat)
    (hout : ∀ {Γ : BC.LftCtx} {Α : BC.LftSet} {τ σ : BC.Ty}, BC.SubtypeTF D Δ Γ Α τ σ →
      ∀ {w : Value} {S : PathElems} {A : BC.Ty}, S.length < N → τ.WellFormed D Δ →
      Value.StructAtD D true w τ S (.bot A) → w.WalkOk S → w.BotPrefixAt D σ S)
    {Γ : BC.LftCtx} {Α : BC.LftSet} {τ σ : BC.Ty} (h : BC.SubtypeTF D Δ Γ Α τ σ) :
    ∀ {w : Value} {S : PathElems} {A : BC.Ty}, S.length ≤ N → τ.WellFormed D Δ →
      Value.StructAtD D true w τ S (.bot A) → w.WalkOk S → w.BotPrefixAt D σ S := by
  induction h using BC.SubtypeTF.rec (motive_2 := fun _ _ _ _ _ => True) with
  | refl he =>
      intro w S A _ _ hw _
      subst he
      exact .of_walk hw
  | literalValue hs _ | symbolicElim hs _ | symbolicSubtype hs _ _ _ | symbolicLeft hs _ _
  | shrBorrow hs _ _ _ | fnPtr hs _ _ =>
      intro w S A _ _ hw _
      subst hs
      obtain ⟨_, _, _, -, -, hh⟩ := hw.peel
      cases hh
  | @ifThenElse Γ Α v₀ v₁ τ₀ τ₁ τ'₀ τ'₁ s hs ho _ _ ih₀ ih₁ =>
      intro w S A hS hwf hw hok
      subst hs ho
      obtain ⟨-, hwf₀, hwf₁⟩ := BC.Ty.WellFormed.ifThenElse_iff.mp hwf
      obtain ⟨S₀, v', S', rfl, hc, hh⟩ := hw.peel
      simp only [List.length_append] at hS
      have hok' := hok.drop hc.read
      refine Value.BotPrefixAt.chain hc ?_
      rcases hh.inv_ite with ⟨hnc, A₀, A₁, h₀, h₁⟩ | ⟨b, c, τi, τ', P, rfl, rfl, hP⟩
      · obtain ⟨P₀, R₀, B₀, hP₀, hw₀⟩ := ih₀ (by omega) hwf₀ h₀ hok'
        obtain ⟨P₁, R₁, B₁, hP₁, hw₁⟩ := ih₁ (by omega) hwf₁ h₁ hok'
        rcases List.append_eq_append_iff.mp (hP₀.symm.trans hP₁) with
          ⟨a', rfl, -⟩ | ⟨c', rfl, -⟩
        · exact ⟨P₀ ++ a', R₁, B₀, hP₁, .tyIte rfl hnc (hw₀.append_bot a') hw₁⟩
        · exact ⟨P₁ ++ c', R₀, B₀, hP₀, .tyIte rfl hnc hw₀ (hw₁.append_bot c')⟩
      · have hokc := hok'.drop (S₀ := [.ifThenElse]) (Read.cons_iff.mpr ⟨c, rfl, .base rfl rfl⟩)
        simp only [List.length_cons] at hS
        have key : c.BotPrefixAt D (if b then τ'₀ else τ'₁) P := by
          cases b with
          | true => exact ih₀ (by omega) hwf₀ hP hokc
          | false => exact ih₁ (by omega) hwf₁ hP hokc
        obtain ⟨P₁, R, B, rfl, hw'⟩ := key
        exact ⟨.ifThenElse :: P₁, R, B, rfl, .ite hw'⟩
  | @mutBorrow Γ Α v₀ v₁ α β τ_p τ'_p τ_c τ'_c hs ho _ _ _ _ _ ihc =>
      intro w S A hS hwf hw hok
      subst hs ho
      obtain ⟨S₀, v', S', rfl, hc, hh⟩ := hw.peel
      have hok' := hok.drop hc.read
      refine Value.BotPrefixAt.chain hc ?_
      obtain ⟨_, _, _, _, _, c, P, rfl, rfl, hP⟩ := hh.inv_mutBorrow
      simp only [List.length_append, List.length_cons] at hS
      obtain ⟨P₁, R, B, rfl, hw'⟩ :=
        ihc (by omega) (BC.Ty.WellFormed.mutBorrow_iff.mp hwf).2.2.1 hP
          (hok'.drop (S₀ := [.deref]) (Read.cons_iff.mpr ⟨c, rfl, .base rfl rfl⟩))
      exact ⟨.deref :: P₁, R, B, rfl, .mutBorrow hw'⟩
  | @mutLoan Γ Α v₀ v₁ α β τ₀ τ₁ hs ho _ _ ih =>
      intro w S A hS hwf hw hok
      subst hs ho
      obtain ⟨S₀, v', S', rfl, hc, hh⟩ := hw.peel
      simp only [List.length_append] at hS
      exact Value.BotPrefixAt.chain hc ((ih (by omega) (BC.Ty.WellFormed.mutLoan_iff.mp hwf).1
        hh.inv_mutLoan (hok.drop hc.read)).mutLoan _)
  | @shrLoan Γ Α v₀ v₁ α β τ₀ τ₁ hs ho _ _ ih =>
      intro w S A hS hwf hw hok
      subst hs ho
      obtain ⟨S₀, v', S', rfl, hc, hh⟩ := hw.peel
      simp only [List.length_append] at hS
      exact Value.BotPrefixAt.chain hc ((ih (by omega) (BC.Ty.WellFormed.shrLoan_iff.mp hwf).1
        hh.inv_shrLoan (hok.drop hc.read)).shrLoan _)
  | @resLoan Γ Α v₀ v₁ α α' β β' τ_p τ'_p τ_c τ'_c τ_f τ'_f hs ho _ _ _ _ _ _ _ _ ihf =>
      intro w S A hS hwf hw hok
      subst hs ho
      obtain ⟨S₀, v', S', rfl, hc, hh⟩ := hw.peel
      simp only [List.length_append] at hS
      have hok' := hok.drop hc.read
      refine Value.BotPrefixAt.chain hc ?_
      rcases hh.inv_resLoan with ⟨hnh, hP⟩ | hl
      · obtain ⟨P₁, R, B, rfl, hw'⟩ :=
          ihf (by omega) (BC.Ty.WellFormed.resLoan_iff.mp hwf).2.2.2.2.1 hP hok'
        exact ⟨P₁, R, B, rfl, .tyResLoan rfl hnh hw'⟩
      · exact absurd hl (hok'.notLive (S₀ := []) rfl (.base rfl rfl))
  | @resBorrow Γ Α v₀ v₁ α α' β β' τ_p τ'_p τ_f τ'_f hs ho _ _ _ _ _ ihp _ =>
      intro w S A hS hwf hw hok
      subst hs ho
      obtain ⟨S₀, v', S', rfl, hc, hh⟩ := hw.peel
      have hok' := hok.drop hc.read
      refine Value.BotPrefixAt.chain hc ?_
      obtain ⟨_, _, _, _, _, c, P, rfl, rfl, hP⟩ := hh.inv_resBorrow
      simp only [List.length_append, List.length_cons] at hS
      obtain ⟨P₁, R, B, rfl, hw'⟩ :=
        ihp (by omega) (BC.Ty.WellFormed.resBorrow_iff.mp hwf).2.1 hP
          (hok'.drop (S₀ := [.deref]) (Read.cons_iff.mpr ⟨c, rfl, .base rfl rfl⟩))
      exact ⟨.deref :: P₁, R, B, rfl, .resBorrow rfl hw'⟩
  | @resLoanLeft Γ Α v₀ v₁ α β τ_p τ_c τ_f e hs _ _ _ _ _ _ _ ih =>
      intro w S A hS hwf hw hok
      subst hs
      obtain ⟨S₀, v', S', rfl, hc, hh⟩ := hw.peel
      have hwm : (BC.Ty.mutLoan (↑β) τ_f).WellFormed D Δ :=
        BC.Ty.WellFormed.mutLoan_iff.mpr ⟨(BC.Ty.WellFormed.resLoan_iff.mp hwf).2.2.2.2.1,
          by simp⟩
      rcases hh.inv_resLoan with ⟨-, hP⟩ | hl
      · exact ih hS hwm (hc.wrap (.tyMutLoan rfl hP)) hok
      · exact absurd hl (hok.notLive (S' := S') rfl hc.read)
  | @resBorrowLeft Γ Α v₀ v₁ α β τ_p τ_f hs _ _ ih =>
      intro w S A hS hwf hw hok
      subst hs
      obtain ⟨S₀, v', S', rfl, hc, hh⟩ := hw.peel
      obtain ⟨hcp, hwp, hwf', -, hβ⟩ := BC.Ty.WellFormed.resBorrow_iff.mp hwf
      have hwm : (BC.Ty.mutBorrow (↑β) τ_f τ_p).WellFormed D Δ :=
        BC.Ty.WellFormed.mutBorrow_iff.mpr ⟨hcp.symm, hwf', hwp, hβ⟩
      obtain ⟨_, _, _, _, _, c, P, rfl, rfl, hP⟩ := hh.inv_resBorrow
      exact ih hS hwm (hc.wrap (.mutBorrow hP)) hok
  | @resLoanRight Γ Α v₀ v₁ α β τ_p τ_c τ_f ho _ _ _ _ _ _ ih =>
      intro w S A hS hwf hw hok
      subst ho
      exact (ih hS hwf hw hok).resLoan hok
  | @resBorrowRight Γ Α v₀ v₁ α β τ_p τ_f ho _ _ ih =>
      intro w S A hS hwf hw hok
      subst ho
      exact (ih hS hwf hw hok).resBorrow
  | @shrLoanSubsumed Γ Α v₀ v₁ α β τ₀ τ₁ hs ho _ _ _ ih =>
      intro w S A hS hwf hw hok
      subst hs ho
      obtain ⟨S₀, v', S', rfl, hc, hh⟩ := hw.peel
      exact ih hS (BC.Ty.WellFormed.shrLoan_iff.mp hwf).1 (hc.wrap hh.inv_shrLoan) hok
  | @box Γ Α v₀ v₁ τ₀ τ₁ hs ho _ ih =>
      intro w S A hS hwf hw hok
      subst hs ho
      obtain ⟨S₀, v', S', rfl, hc, hh⟩ := hw.peel
      have hok' := hok.drop hc.read
      refine Value.BotPrefixAt.chain hc ?_
      obtain ⟨c, P, rfl, rfl, hP⟩ := hh.inv_box
      simp only [List.length_append, List.length_cons] at hS
      obtain ⟨P₁, R, B, rfl, hw'⟩ :=
        ih (by omega) (BC.Ty.WellFormed.box_iff.mp hwf) hP
          (hok'.drop (S₀ := [.deref]) (Read.cons_iff.mpr ⟨c, rfl, .base rfl rfl⟩))
      exact ⟨.deref :: P₁, R, B, rfl, .box hw'⟩
  | @tuple Γ Α v₀ v₁ τs τs' hs ho hlen _ ih =>
      intro w S A hS hwf hw hok
      subst hs ho
      obtain ⟨S₀, v', S', rfl, hc, hh⟩ := hw.peel
      have hok' := hok.drop hc.read
      refine Value.BotPrefixAt.chain hc ?_
      obtain ⟨ws, i, c, τ, P, rfl, rfl, hwi, hτi, hP⟩ := hh.inv_tuple
      obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hτi
      have hi' : i < τs'.length := hlen ▸ hi
      simp only [List.length_append, List.length_cons] at hS
      obtain ⟨P₁, R, B, rfl, hw'⟩ := ih i hi (by omega)
        (BC.Ty.WellFormed.tuple_iff.mp hwf _ (List.getElem_mem hi)) hP
        (hok'.drop (S₀ := [.field i]) (Read.cons_iff.mpr ⟨c, by simpa [Value.childAt] using hwi,
          .base rfl rfl⟩))
      exact ⟨.field i :: P₁, R, B, rfl, .tuple hwi (List.getElem?_eq_getElem hi') hw'⟩
  | bot _ ho _ _ _ =>
      intro w S A _ _ _ _
      subst ho
      exact .bot _
  | mutBorrowDeadRight ho hdead hf _ _ =>
      intro w S A _ hwf hw hok
      subst ho
      exact botPrefix_deadRight_residue (.inl ⟨_, _, rfl⟩) hdead hf hwf hw hok
  | shrBorrowDeadRight ho hdead hf _ =>
      intro w S A _ hwf hw hok
      subst ho
      exact botPrefix_deadRight_residue (.inr ⟨_, rfl⟩) hdead hf hwf hw hok
  | @mutLoanDeadLeft Γ Α v₀ v₁ α τ₀ τ₁ hs ho _ _ ih =>
      intro w S A hS hwf hw hok
      subst hs ho
      obtain ⟨S₀, v', S', rfl, hc, hh⟩ := hw.peel
      exact ih hS (BC.Ty.WellFormed.mutLoan_iff.mp hwf).1 (hc.wrap hh.inv_mutLoan) hok
  | @shrLoanDeadLeft Γ Α v₀ v₁ α τ₀ τ₁ hs ho _ _ ih =>
      intro w S A hS hwf hw hok
      subst hs ho
      obtain ⟨S₀, v', S', rfl, hc, hh⟩ := hw.peel
      exact ih hS (BC.Ty.WellFormed.shrLoan_iff.mp hwf).1 (hc.wrap hh.inv_shrLoan) hok
  | @mutLoanRightForget Γ Α v₀ v₁ α τ₀ τ₁ hs ho _ _ ih =>
      intro w S A hS hwf hw hok
      subst hs ho
      exact (ih hS hwf hw hok).mutLoan _
  | @mutLoanRight Γ Α v₀ v₁ α τ₀ τ₁ hs ho _ ih =>
      intro w S A hS hwf hw hok
      subst hs ho
      exact (ih hS hwf hw hok).mutLoan _
  | @shrLoanRight Γ Α v₀ v₁ α τ₀ τ₁ hs ho _ ih =>
      intro w S A hS hwf hw hok
      subst hs ho
      exact (ih hS hwf hw hok).shrLoan _
  | @adt Γ Α v₀ v₁ T T_d αs αs' τs τs' hs ho hd hlenα hα hlenτ hτ hcall hwf' _ _ =>
      intro w S A hS hwf hw hok
      subst hs ho
      obtain ⟨S₀, v', S', rfl, hc, hh⟩ := hw.peel
      have hok' := hok.drop hc.read
      refine Value.BotPrefixAt.chain hc ?_
      obtain ⟨n, cb, hd', τs₀, vs, ηs, ζ, φ, T_d', αsT, k, c, τ, P, rfl, hαs, rfl, hd'', hvk, hτk,
        hP⟩ := hh.inv_adt
      cases hd.unique hd''
      have hαe : αs = αsT := BC.LftVar.map_ofOpt_inj.mp hαs
      subst hαe
      simp only [List.length_append, List.length_cons] at hS
      obtain ⟨⟨T_dw, hdw, -, hlenw⟩, hargs, -⟩ := BC.Ty.WellFormed.adt_iff.mp hwf
      cases hd.unique hdw
      have hargs' : ∀ v ∈ τs', v.WellFormed D Δ := fun v hv => by
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv
        exact hwf' j hj
      have hok₀ : BC.SubstWfOk D T_d Δ τs τs' :=
        ⟨hD, hlenw, hlenw.trans hlenτ, fun v hv => (hargs v hv).toL,
          fun v hv => (hargs' v hv).toL,
          List.ext_getElem (by simpa using hlenτ) fun j hj _ => by
            simp only [List.getElem_map]
            exact (hτ j (by simpa using hj)).toSubtypeV.toShape,
          fun v hv => (hargs v hv).closed, fun v hv => (hargs' v hv).closed⟩
      obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.mp hτk
      have hsub := BC.TypeDecl.fieldTypesExists_subtype (Α := ∅) (n := n)
        (γs := if cb then [] else ηs.map some) (hD.consistent hd) (hD.wfVarianceCond hd)
        (hD.wellFormedCtors hd) (hD.wfCall hd) hok₀ hlenα hα hlenτ
        (fun j hj => by
          by_cases hc : T_d.varIsCall j = true
          · simpa only [BC.TypeDecl.adtMode, hc, ↓reduceIte] using hcall j hj hc
          · simpa only [BC.TypeDecl.adtMode, hc, Bool.false_eq_true, ↓reduceIte] using
              (hτ j hj).toSubtypeV)
        hargs hargs' k hk
      have hwk := BC.TypeDecl.fieldTypesExists_wellFormed_of_args hD hd hlenw hargs k hk
      obtain ⟨P₁, R, B, rfl, hw'⟩ := hout (BC.Subtype.toTransFree hD hwk hsub) (by omega) hwk hP
        (hok'.drop (S₀ := [.field k]) (Read.cons_iff.mpr ⟨c, by simpa [Value.childAt] using hvk,
          .base rfl rfl⟩))
      exact ⟨.field k :: P₁, R, B, rfl, .adt hd hvk (List.getElem?_eq_getElem _) hw'⟩
  | @cons Γ Α v₀ v₁ T n τs τs' υs υs' hs ho _ _ hlenυ _ _ ih =>
      intro w S A hS hwf hw hok
      subst hs ho
      obtain ⟨S₀, v', S', rfl, hc, hh⟩ := hw.peel
      have hok' := hok.drop hc.read
      refine Value.BotPrefixAt.chain hc ?_
      obtain ⟨cb, hd, τs₀, vs, ηs, ζ, φ, k, c, υ, P, rfl, rfl, hvk, hυk, hP⟩ := hh.inv_cons
      obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.mp hυk
      have hk' : k < υs'.length := hlenυ ▸ hk
      simp only [List.length_append, List.length_cons] at hS
      obtain ⟨P₁, R, B, rfl, hw'⟩ := ih k hk (by omega)
        ((BC.Ty.WellFormed.cons_iff.mp hwf).2.2 _ (List.getElem_mem hk)) hP
        (hok'.drop (S₀ := [.field k]) (Read.cons_iff.mpr ⟨c, by simpa [Value.childAt] using hvk,
          .base rfl rfl⟩))
      exact ⟨.field k :: P₁, R, B, rfl, .cons hvk (List.getElem?_eq_getElem hk') hw'⟩
  | @consAdt Γ Α v₀ v₁ T T_d n αs' τs τs' υs τf _ hs ho hd _ _ _ _ _ hex hτf hlenυ _ ih =>
      intro w S A hS hwf hw hok
      subst hs ho
      obtain ⟨S₀, v', S', rfl, hc, hh⟩ := hw.peel
      have hok' := hok.drop hc.read
      refine Value.BotPrefixAt.chain hc ?_
      obtain ⟨cb, hd', τs₀, vs, ηs, ζ, φ, k, c, υ, P, rfl, rfl, hvk, hυk, hP⟩ := hh.inv_cons
      obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.mp hυk
      have hk' : k < τf.length := hlenυ ▸ hk
      simp only [List.length_append, List.length_cons] at hS
      obtain ⟨P₁, R, B, rfl, hw'⟩ := ih k hk (by omega)
        ((BC.Ty.WellFormed.cons_iff.mp hwf).2.2 _ (List.getElem_mem hk)) hP
        (hok'.drop (S₀ := [.field k]) (Read.cons_iff.mpr ⟨c, by simpa [Value.childAt] using hvk,
          .base rfl rfl⟩))
      refine ⟨.field k :: P₁, R, B, rfl, .adt hd hvk ?_ hw'⟩
      rw [BC.TypeDecl.fieldTypes_of_ctorExists_nil hex, hτf]
      exact List.getElem?_eq_getElem hk'
  | @adtStruct Γ Α v₀ v₁ T T_d αs τs τs' υs τf _ hs ho hd _ hone hex _ _ hτf hlen _ _ _ ih =>
      intro w S A hS hwf hw hok
      subst hs ho
      obtain ⟨S₀, v', S', rfl, hc, hh⟩ := hw.peel
      have hok' := hok.drop hc.read
      refine Value.BotPrefixAt.chain hc ?_
      obtain ⟨n, cb, hd', τs₀, vs, ηs, ζ, φ, T_d', αsT, k, c, τ, P, rfl, hαs, rfl, hd'', hvk, hτk,
        hP⟩ := hh.inv_adt
      cases hd.unique hd''
      have hαe : αs = αsT := BC.LftVar.map_ofOpt_inj.mp hαs
      subst hαe
      have hn : n = 0 := by have := lt_of_fieldTypes_getElem hτk; omega
      subst hn
      rw [BC.TypeDecl.fieldTypes_of_ctorExists_nil hex] at hτk
      have hwk := BC.TypeDecl.fieldTypes_wellFormed (n := 0) hD hd hwf
      rw [hτf] at hτk hwk
      obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.mp hτk
      have hk' : k < υs.length := hlen ▸ hk
      simp only [List.length_append, List.length_cons] at hS
      obtain ⟨P₁, R, B, rfl, hw'⟩ := ih k hk (by omega) (hwk k hk) hP
        (hok'.drop (S₀ := [.field k]) (Read.cons_iff.mpr ⟨c, by simpa [Value.childAt] using hvk,
          .base rfl rfl⟩))
      exact ⟨.field k :: P₁, R, B, rfl, .cons hvk (List.getElem?_eq_getElem hk') hw'⟩
  | @adtStructAdt Γ Α v₀ v₁ T T_d αs αs' τs τs' _ hs ho hd hone hex _ _ _ _ _ _ _ ih =>
      intro w S A hS hwf hw hok
      subst hs ho
      obtain ⟨S₀, v', S', rfl, hc, hh⟩ := hw.peel
      have hok' := hok.drop hc.read
      refine Value.BotPrefixAt.chain hc ?_
      obtain ⟨n, cb, hd', τs₀, vs, ηs, ζ, φ, T_d', αsT, k, c, τ, P, rfl, hαs, rfl, hd'', hvk, hτk,
        hP⟩ := hh.inv_adt
      cases hd.unique hd''
      have hαe : αs = αsT := BC.LftVar.map_ofOpt_inj.mp hαs
      subst hαe
      have hn : n = 0 := by have := lt_of_fieldTypes_getElem hτk; omega
      subst hn
      rw [BC.TypeDecl.fieldTypes_of_ctorExists_nil hex] at hτk
      have hwk := BC.TypeDecl.fieldTypes_wellFormed (n := 0) hD hd hwf
      obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.mp hτk
      simp only [List.length_append, List.length_cons] at hS
      obtain ⟨P₁, R, B, rfl, hw'⟩ := ih k hk (by omega) (hwk k hk) hP
        (hok'.drop (S₀ := [.field k]) (Read.cons_iff.mpr ⟨c, by simpa [Value.childAt] using hvk,
          .base rfl rfl⟩))
      refine ⟨.field k :: P₁, R, B, rfl, .adt hd hvk ?_ hw'⟩
      rw [BC.TypeDecl.fieldTypes_of_ctorExists_nil hex]
      exact List.getElem?_eq_getElem _
  | covariant _ _ | contravariant _ _ | invariant _ _ _ _ => trivial

/-- **The upward shape of the landing walk** (K-EC, DK11-7 with D4): along a trans-free subtyping
    `τ ≤ σ` of a well-formed `τ`, a landing walk of `τ` along `w` reaching a ⊥ at a readable path
    `S` without live reservation reaches a ⊥ under `σ` at a prefix of `S`. -/
theorem Value.StructAtD.botPrefix_of_subtype {Δ : BC.TyVarCtx} (hD : D.WellFormed)
    {Γ : BC.LftCtx} {Α : BC.LftSet} {τ σ : BC.Ty} (h : BC.SubtypeTF D Δ Γ Α τ σ)
    (hwf : τ.WellFormed D Δ) {w : Value} {S : PathElems} {A : BC.Ty}
    (hw : Value.StructAtD D true w τ S (.bot A)) (hok : w.WalkOk S) :
    w.BotPrefixAt D σ S := by
  have key : ∀ N, ∀ {Γ : BC.LftCtx} {Α : BC.LftSet} {τ σ : BC.Ty},
      BC.SubtypeTF D Δ Γ Α τ σ → ∀ {w : Value} {S : PathElems} {A : BC.Ty}, S.length ≤ N →
      τ.WellFormed D Δ → Value.StructAtD D true w τ S (.bot A) → w.WalkOk S →
      w.BotPrefixAt D σ S := by
    intro N
    induction N with
    | zero =>
        intro Γ Α τ σ h
        exact botPrefix_step hD 0 (fun {_ _ _ _} _ {_ _ _} hS => absurd hS (Nat.not_lt_zero _)) h
    | succ N ih =>
        intro Γ Α τ σ h
        exact botPrefix_step hD (N + 1) (fun {_ _ _ _} h' {_ _ _} hS => ih h' (by omega)) h
  exact key S.length h le_rfl hwf hw hok

/-- A readable, live-reservation-free path stays so on its prefixes. -/
theorem Value.WalkOk.prefix {w : Value} {S₁ S₂ : PathElems} (h : w.WalkOk (S₁ ++ S₂)) :
    w.WalkOk S₁ := by
  obtain ⟨z, hz⟩ := h.1
  obtain ⟨y, hy, -⟩ := Read.split hz
  exact ⟨⟨y, hy⟩, fun A B x hS hx => h.2.1 A (B ++ S₂) x (by rw [hS, List.append_assoc]) hx,
    fun x hx => h.noHolds rfl hx⟩

/-- `Value.StructAtD.botPrefix_of_subtype` on a prefix walk. -/
theorem Value.BotPrefixAt.subtype {Δ : BC.TyVarCtx} (hD : D.WellFormed)
    {w : Value} {S : PathElems} {Γ : BC.LftCtx} {Α : BC.LftSet} {τ σ : BC.Ty}
    (h : w.BotPrefixAt D τ S) (hok : w.WalkOk S) (hsub : BC.SubtypeTF D Δ Γ Α τ σ)
    (hwf : τ.WellFormed D Δ) : w.BotPrefixAt D σ S := by
  obtain ⟨S₁, S₂, B, rfl, hw⟩ := h
  obtain ⟨T₁, T₂, B', rfl, hw'⟩ := Value.StructAtD.botPrefix_of_subtype hD hsub hwf hw hok.prefix
  exact ⟨T₁, T₂ ++ S₂, B', by simp, hw'⟩

/-- **EC, the shape part** (`reports/bc3-design-k11.md` §3.2 `promiseCovers_of_endable`, K′1
    `endEntryCover`'s conclusion): an anchor walk of the stored current `C` along the content `w`
    reaching ⊥ at `S₁`, with `C ≤ P` (the `Endable` comparison at the dead header) and `P ≤ τ_p`
    (the anchor's typing of the borrow, trans-free inversion), covers every subject below `S₁`
    by the borrow's promise `τ_p`, when `S₁` is readable and crosses no live reservation (D4). -/
theorem Value.promiseCovers_of_subtypes {Δ : BC.TyVarCtx} (hD : D.WellFormed)
    {w : Value} {S₁ S₂ X : PathElems} {C P τ_p A : BC.Ty} {Γ Γ' : BC.LftCtx}
    {Α Α' : BC.LftSet} (hC : Value.StructAtD D true w C S₁ (.bot A)) (hX : X = S₁ ++ S₂)
    (hok : w.WalkOk S₁) (h₁ : BC.SubtypeTF D Δ Γ Α C P) (h₂ : BC.SubtypeTF D Δ Γ' Α' P τ_p)
    (hwC : C.WellFormed D Δ) (hwP : P.WellFormed D Δ) :
    Value.PromiseCovers D w τ_p X := by
  obtain ⟨T₁, T₂, B, hS, hw⟩ := ((Value.BotPrefixAt.of_walk hC).subtype hD hok h₁ hwC).subtype
    hD hok h₂ hwP
  exact ⟨T₁, T₂ ++ S₂, B, by rw [hX, hS, List.append_assoc], hw⟩

/-- Proof-only (r56): **`C` transfers its landing ⊥ to `P`**: every landing walk of `C` reaching ⊥
    at a readable, live-reservation-free path reaches ⊥ under `P` at a prefix. Implied by
    `C ≤ P` (`Value.BotTransfer.of_subtype`), and strictly weaker: a declared field
    `&'a mut (⊥(T) | T)` with a non-forgettable argument for `T` has no `C ≤ P` but transfers. -/
def Value.BotTransfer (D : BC.DeclCtx) (C P : BC.Ty) : Prop :=
  ∀ (w : Value) (S : PathElems) (A : BC.Ty), Value.StructAtD D true w C S (.bot A) →
    w.WalkOk S → w.BotPrefixAt D P S

/-- A trans-free subtyping of a well-formed source transfers the landing ⊥. -/
theorem Value.BotTransfer.of_subtype {Δ : BC.TyVarCtx} (hD : D.WellFormed) {Γ : BC.LftCtx}
    {Α : BC.LftSet} {C P : BC.Ty} (h : BC.SubtypeTF D Δ Γ Α C P) (hwC : C.WellFormed D Δ) :
    Value.BotTransfer D C P :=
  fun _ _ _ hw hok => Value.StructAtD.botPrefix_of_subtype hD h hwC hw hok

end BorrowCheck.LLBCA

end
