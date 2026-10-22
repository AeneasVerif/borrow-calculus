/-
  BorrowCheck.BC.Proofs.LayoutEquivalentSubtyping — values differing only in
  their layout annotations (`Value.LayoutEquivalent`), and their subtyping in
  both directions when the source is closed outside its layout annotations.
-/
module

public import BorrowCheck.BC.Proofs.Symbols
public import BorrowCheck.BC.Proofs.SymbolsCompat
public import BorrowCheck.BC.Proofs.SubstDecl
public import BorrowCheck.BC.Proofs.ToShared
public import BorrowCheck.BC.Proofs.HR.LCv
public import BorrowCheck.BC.Proofs.HR.Open
public import BorrowCheck.BC.Proofs.CallableShape
public import BorrowCheck.BC.Proofs.CallableShapeSubst

@[expose] public section

namespace BorrowCheck.BC

/-- Unfold the recursive well-formedness of a value at its head constructor. -/
local macro "unfold_wfr" hs:(ppSpace colGt ident)+ : tactic =>
  `(tactic| simp only [Value.WellFormedL.tuple_iff, Value.WellFormedL.mutBorrow_iff,
    Value.WellFormedL.shrBorrow_iff, Value.WellFormedL.mutLoan_iff,
    Value.WellFormedL.shrLoan_iff, Value.WellFormedL.box_iff,
    Value.WellFormedL.resLoan_iff, Value.WellFormedL.resBorrow_iff,
    Value.WellFormedL.bot_iff, Value.WellFormedL.ifThenElse_iff,
    Value.WellFormedL.adt_iff, Value.WellFormedL.cons_iff] at $hs*)

/- This proof-only relation changes layout annotations without changing semantic
   symbols, guards, lifetimes, or constructor selections. -/
inductive Value.LayoutEquivalent (D : DeclCtx) : Value → Value → Prop where
  | refl {v w} : v = w → LayoutEquivalent D v w
  | tuple {v w vs ws} :
      v = .tuple vs → w = .tuple ws →
      (hlen : vs.length = ws.length) →
      (∀ i (hi : i < vs.length), LayoutEquivalent D vs[i] ws[i]) →
      LayoutEquivalent D v w
  | mutBorrow {v w α p p' c c'} :
      v = .mutBorrow α p c → w = .mutBorrow α p' c' →
      LayoutEquivalent D p p' → LayoutEquivalent D c c' →
      LayoutEquivalent D v w
  | shrBorrow {v w α a b} :
      v = .shrBorrow α a → w = .shrBorrow α b →
      LayoutEquivalent D a b → LayoutEquivalent D v w
  | mutLoan {v w α a b} :
      v = .mutLoan α a → w = .mutLoan α b →
      LayoutEquivalent D a b → LayoutEquivalent D v w
  | shrLoan {v w α a b} :
      v = .shrLoan α a → w = .shrLoan α b →
      LayoutEquivalent D a b → LayoutEquivalent D v w
  | resBorrow {v w α β p p' f f'} :
      v = .resBorrow α p β f → w = .resBorrow α p' β f' →
      LayoutEquivalent D p p' → LayoutEquivalent D f f' →
      LayoutEquivalent D v w
  | resLoan {v w α β p p' c c' f f'} :
      v = .resLoan α p c β f → w = .resLoan α p' c' β f' →
      LayoutEquivalent D p p' → LayoutEquivalent D c c' →
      LayoutEquivalent D f f' →
      LayoutEquivalent D v w
  | box {v w a b} :
      v = .box a → w = .box b →
      LayoutEquivalent D a b → LayoutEquivalent D v w
  | adt {v w T T_d αs vs ws} :
      v = .adt T αs vs → w = .adt T αs ws →
      D.HasTypeDecl T T_d →
      (hlen : vs.length = ws.length) →
      (∀ i (hi : i < vs.length), LayoutEquivalent D vs[i] ws[i]) →
      LayoutEquivalent D v w
  | cons {v w T n ts us vs ws} :
      v = .cons T n ts vs → w = .cons T n us ws →
      (hlenτ : ts.length = us.length) →
      (∀ i (hi : i < ts.length), Compat D ts[i] us[i]) →
      (hlen : vs.length = ws.length) →
      (∀ i (hi : i < vs.length), LayoutEquivalent D vs[i] ws[i]) →
      LayoutEquivalent D v w
  | bot {v w a b} :
      v = .bot a → w = .bot b →
      Compat D a b → LayoutEquivalent D v w
  /- The components of function pointers are compared after opening the binder,
     at every choice of opening lifetimes (as `Compat-FnPtr` does): under the
     binder the layout annotations are not closed, and compatibility is only
     meaningful between closed types. -/
  | fnPtr {v w n C τs τs' τ τ'} :
      v = .fnPtr n C τs τ → w = .fnPtr n C τs' τ' →
      (hlen : τs.length = τs'.length) →
      (∀ βs : List Lifetime, βs.length = n → ∀ i (hi : i < τs.length),
        LayoutEquivalent D (τs[i].openBody (βs.map some)) (τs'[i].openBody (βs.map some))) →
      (∀ βs : List Lifetime, βs.length = n →
        LayoutEquivalent D (τ.openBody (βs.map some)) (τ'.openBody (βs.map some))) →
      LayoutEquivalent D v w
  | ifThenElse {v w s v₀ v₁ w₀ w₁} :
      v = .ifThenElse s v₀ v₁ → w = .ifThenElse s w₀ w₁ →
      LayoutEquivalent D v₀ w₀ → LayoutEquivalent D v₁ w₁ →
      LayoutEquivalent D v w

/-- Opening a binder fixes a closed lifetime. -/
private theorem LftVar.bind_openLft_of_closed {y : Option LftVar} (h : LftVar.ClosedIn [] y)
    (j : Nat) (a : List (Option Lifetime)) : y.bind (LftVar.openLft j a) = y := by
  rcases y with _ | ⟨γ⟩ | ⟨d, i⟩
  · rfl
  · rfl
  · simp [LftVar.ClosedIn] at h

/-- Opening a binder keeps closed constraints closed after opening an inner one. -/
private theorem LftVarConstraint.closed_openBody_openLft {γs : List (Option Lifetime)}
    {C : List LftVarConstraint} (h : LftVarConstraint.Closed (LftVarConstraint.openBody γs C))
    (k : Nat) (βs : List (Option Lifetime)) :
    LftVarConstraint.Closed
      (LftVarConstraint.openBody γs (LftVarConstraint.openLft (k + 1) βs C)) := by
  intro c hc
  simp only [LftVarConstraint.openBody, LftVarConstraint.openLft, List.map_map,
    List.mem_map, Function.comp_apply] at hc
  obtain ⟨c₀, hc₀, rfl⟩ := hc
  have h₀ := h ⟨c₀.shorter.bind (LftVar.openLft 0 γs), c₀.longer.bind (LftVar.openLft 0 γs)⟩
    (by
      simp only [LftVarConstraint.openBody, LftVarConstraint.openLft, List.mem_map]
      exact ⟨c₀, hc₀, rfl⟩)
  simp only at h₀ ⊢
  rw [LftVar.openLft_comm (by omega : k + 1 ≠ 0), LftVar.openLft_comm (by omega : k + 1 ≠ 0),
    LftVar.bind_openLft_of_closed h₀.1, LftVar.bind_openLft_of_closed h₀.2]
  exact h₀

private theorem TypeDecl.ctor_fields_closed {D : DeclCtx} (hD : D.WellFormed)
    {T : String} {T_d : TypeDecl} (hd : D.HasTypeDecl T T_d) (n : Nat)
    {f : Value} (hf : f ∈ (T_d.ctor n).fields) : f.Closed := by
  have hctor : T_d.ctor n ∈ T_d.constructors := by
    simp only [TypeDecl.ctor] at hf ⊢
    cases hn : T_d.constructors[n]? with
    | none => rw [hn] at hf; simp at hf
    | some Ctor => simpa using List.mem_of_getElem? hn
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hf
  exact ((hD.1 T T_d hd).2.1 _ hctor i hi).closed

/-- The field types of a declared constructor commute with opening a binder. -/
theorem TypeDecl.openLft_fieldTypes {D : DeclCtx} (hD : D.WellFormed) {T : String}
    {T_d : TypeDecl} (hd : D.HasTypeDecl T T_d) (n : Nat) (αs : List (Option Lifetime))
    (τs : List Value) (βs : List (Option Lifetime)) (k : Nat) :
    (T_d.fieldTypes n αs τs).map (Value.openLft k βs) =
      T_d.fieldTypes n αs (τs.map (Value.openLft k βs)) := by
  simp only [TypeDecl.fieldTypes, List.map_map]
  refine List.map_congr_left (fun f hf => ?_)
  simp only [Function.comp_apply]
  rw [Value.openLft_substDecl T_d βs f [] k _ τs (TypeDecl.ctor_fields_closed hD hd n hf)
    (Nat.zero_le k), LftVar.map_bind_openLft_map_ofOpt]

/-- Compatibility is preserved by opening a binder. -/
theorem Compat.openLft' {D : DeclCtx} (hD : D.WellFormed) {a b : Value} (h : Compat D a b) :
    ∀ (k : Nat) (βs : List (Option Lifetime)), Compat D (a.openLft k βs) (b.openLft k βs) := by
  induction h with
  | refl he => subst he; intro k βs; exact .refl rfl
  | symm _ ih => intro k βs; exact (ih k βs).symm
  | trans _ _ ih₁ ih₂ => intro k βs; exact (ih₁ k βs).trans (ih₂ k βs)
  | tuple he₀ he₁ hlen _ ih =>
      subst he₀; subst he₁
      intro k βs
      simp only [Value.openLft]
      refine .tuple rfl rfl (by simpa only [List.length_map] using hlen) (fun i hi => ?_)
      simp only [List.getElem_map]
      exact ih i (by simpa only [List.length_map] using hi) k βs
  | @literalValue _ _ lit he₀ he₁ =>
      subst he₀; subst he₁
      intro k βs
      cases lit with
      | bool b =>
          simp only [Value.openLft, Literal.Val.toType]
          exact .literalValue (lit := .bool b) rfl rfl
      | u32 m =>
          simp only [Value.openLft, Literal.Val.toType]
          exact .literalValue (lit := .u32 m) rfl rfl
      | i32 m =>
          simp only [Value.openLft, Literal.Val.toType]
          exact .literalValue (lit := .i32 m) rfl rfl
  | mutBorrow he₀ he₁ _ _ ihp ihc =>
      subst he₀; subst he₁
      intro k βs
      simp only [Value.openLft, LftVar.bind_openLft_monadLift, LftVar.bind_openLft_monadLift]
      exact .mutBorrow rfl rfl (ihp k βs) (ihc k βs)
  | shrBorrow he₀ he₁ _ ih =>
      subst he₀; subst he₁
      intro k βs
      simp only [Value.openLft, LftVar.bind_openLft_monadLift, LftVar.bind_openLft_monadLift]
      exact .shrBorrow rfl rfl (ih k βs)
  | box he₀ he₁ _ ih =>
      subst he₀; subst he₁
      intro k βs
      simp only [Value.openLft]
      exact .box rfl rfl (ih k βs)
  | mutLoan he₀ _ ih =>
      subst he₀
      intro k βs
      simp only [Value.openLft, LftVar.bind_openLft_monadLift, LftVar.bind_openLft_monadLift]
      exact .mutLoan rfl (ih k βs)
  | shrLoan he₀ _ ih =>
      subst he₀
      intro k βs
      simp only [Value.openLft, LftVar.bind_openLft_monadLift, LftVar.bind_openLft_monadLift]
      exact .shrLoan rfl (ih k βs)
  | resBorrow he₀ _ ih =>
      subst he₀
      intro k βs
      simp only [Value.openLft, LftVar.bind_openLft_monadLift, LftVar.bind_openLft_monadLift]
      exact .resBorrow rfl (by simpa only [Value.openLft, LftVar.bind_openLft_monadLift, LftVar.map_bind_openLft_map_ofOpt, LftVar.bind_openLft_monadLift, LftVar.map_bind_openLft_map_ofOpt] using ih k βs)
  | resLoan he₀ _ _ _ ih₁ ih₂ ih₃ =>
      subst he₀
      intro k βs
      simp only [Value.openLft, LftVar.bind_openLft_monadLift, LftVar.bind_openLft_monadLift]
      exact .resLoan rfl (ih₁ k βs) (ih₂ k βs) (ih₃ k βs)
  | bot he₀ _ ih =>
      subst he₀
      intro k βs
      simp only [Value.openLft]
      exact .bot rfl (ih k βs)
  | adt he₀ he₁ hlenα hlen _ ih =>
      subst he₀; subst he₁
      intro k βs
      simp only [Value.openLft, LftVar.map_bind_openLft_map_ofOpt, LftVar.map_bind_openLft_map_ofOpt]
      refine .adt rfl rfl (by simpa only [List.length_map] using hlenα)
        (by simpa only [List.length_map] using hlen) (fun j hj => ?_)
      simp only [List.getElem_map]
      exact ih j (by simpa only [List.length_map] using hj) k βs
  | @consAdt _ _ T T_d n αs' τs τs' υs τf he₀ he₁ hd hlα hlenτ _ hn hf hlenυ _ iht ihυ =>
      subst he₀; subst he₁; subst hf
      intro k βs
      have hfo := TypeDecl.openLft_fieldTypes hD hd n αs' τs' βs k
      simp only [Value.openLft, LftVar.map_bind_openLft_map_ofOpt, LftVar.map_bind_openLft_map_ofOpt]
      refine .consAdt rfl rfl hd (by simpa only [List.length_map] using hlα)
        (by simpa only [List.length_map] using hlenτ) (fun j hj => ?_) hn rfl ?_ (fun j hj => ?_)
      · simp only [List.getElem_map]
        exact iht j (by simpa only [List.length_map] using hj) k βs
      · rw [← hfo, List.length_map, List.length_map]
        exact hlenυ
      · have hj' : j < υs.length := by simpa only [List.length_map] using hj
        have hj'' : j < (T_d.fieldTypes n αs' τs').length := hlenυ ▸ hj'
        have hget : (T_d.fieldTypes n αs'
            (τs'.map (Value.openLft k βs)))[j]'(by rw [← hfo, List.length_map]; exact hj'') =
            (T_d.fieldTypes n αs' τs')[j].openLft k βs := by
          simp only [← hfo, List.getElem_map]
        rw [List.getElem_map, hget]
        exact ihυ j hj' k βs
  | @fnPtr _ _ _ _ _ _ τs _ _ _ _ _ he₀ he₁ hγ hγ' hlen hC hC' _ _ ihs ih =>
      subst he₀; subst he₁
      intro k βs
      simp only [Value.openLft]
      refine .fnPtr rfl rfl hγ hγ' (by simpa only [List.length_map] using hlen)
        (LftVarConstraint.closed_openBody_openLft hC k βs)
        (LftVarConstraint.closed_openBody_openLft hC' k βs) (fun i hi => ?_) ?_
      · have hi' : i < τs.length := by simpa only [List.length_map] using hi
        simp only [List.getElem_map, Value.openBody]
        rw [Value.openLft_comm _ _ _ (by omega : k + 1 ≠ 0),
          Value.openLft_comm _ _ _ (by omega : k + 1 ≠ 0)]
        exact ihs i hi' (k + 1) βs
      · simp only [Value.openBody]
        rw [Value.openLft_comm _ _ _ (by omega : k + 1 ≠ 0),
          Value.openLft_comm _ _ _ (by omega : k + 1 ≠ 0)]
        exact ih (k + 1) βs
  | symbolic he₀ _ ih =>
      subst he₀
      intro k βs
      simp only [Value.openLft]
      exact .symbolic rfl (by simpa only [Value.openLft, LftVar.bind_openLft_monadLift, LftVar.map_bind_openLft_map_ofOpt, LftVar.bind_openLft_monadLift, LftVar.map_bind_openLft_map_ofOpt] using ih k βs)
  | ifThenElse he₀ _ _ ih₀ ih₁ =>
      subst he₀
      intro k βs
      simp only [Value.openLft]
      exact .ifThenElse rfl (ih₀ k βs) (ih₁ k βs)

/-- Layout equivalence is preserved by opening a binder. -/
theorem Value.LayoutEquivalent.openLft' {D : DeclCtx} (hD : D.WellFormed) {v w : Value}
    (h : LayoutEquivalent D v w) :
    ∀ (k : Nat) (βs : List (Option Lifetime)),
      LayoutEquivalent D (v.openLft k βs) (w.openLft k βs) := by
  induction h with
  | refl he => subst he; intro k βs; exact .refl rfl
  | tuple he₀ he₁ hlen _ ih =>
      subst he₀; subst he₁
      intro k βs
      simp only [Value.openLft]
      refine .tuple rfl rfl (by simpa only [List.length_map] using hlen) (fun i hi => ?_)
      simp only [List.getElem_map]
      exact ih i (by simpa only [List.length_map] using hi) k βs
  | mutBorrow he₀ he₁ _ _ ihp ihc =>
      subst he₀; subst he₁
      intro k βs
      simp only [Value.openLft]
      exact .mutBorrow rfl rfl (ihp k βs) (ihc k βs)
  | shrBorrow he₀ he₁ _ ih =>
      subst he₀; subst he₁
      intro k βs
      simp only [Value.openLft]
      exact .shrBorrow rfl rfl (ih k βs)
  | mutLoan he₀ he₁ _ ih =>
      subst he₀; subst he₁
      intro k βs
      simp only [Value.openLft]
      exact .mutLoan rfl rfl (ih k βs)
  | shrLoan he₀ he₁ _ ih =>
      subst he₀; subst he₁
      intro k βs
      simp only [Value.openLft]
      exact .shrLoan rfl rfl (ih k βs)
  | resBorrow he₀ he₁ _ _ ihp ihf =>
      subst he₀; subst he₁
      intro k βs
      simp only [Value.openLft]
      exact .resBorrow rfl rfl (ihp k βs) (ihf k βs)
  | resLoan he₀ he₁ _ _ _ ihp ihc ihf =>
      subst he₀; subst he₁
      intro k βs
      simp only [Value.openLft]
      exact .resLoan rfl rfl (ihp k βs) (ihc k βs) (ihf k βs)
  | box he₀ he₁ _ ih =>
      subst he₀; subst he₁
      intro k βs
      simp only [Value.openLft]
      exact .box rfl rfl (ih k βs)
  | adt he₀ he₁ hd hlen _ ih =>
      subst he₀; subst he₁
      intro k βs
      simp only [Value.openLft]
      refine .adt rfl rfl hd (by simpa only [List.length_map] using hlen) (fun i hi => ?_)
      simp only [List.getElem_map]
      exact ih i (by simpa only [List.length_map] using hi) k βs
  | cons he₀ he₁ hlenτ ht hlen _ ih =>
      subst he₀; subst he₁
      intro k βs
      simp only [Value.openLft]
      refine .cons rfl rfl (by simpa only [List.length_map] using hlenτ) (fun i hi => ?_)
        (by simpa only [List.length_map] using hlen) (fun i hi => ?_)
      · simp only [List.getElem_map]
        exact Compat.openLft' hD (ht i (by simpa only [List.length_map] using hi)) k βs
      · simp only [List.getElem_map]
        exact ih i (by simpa only [List.length_map] using hi) k βs
  | bot he₀ he₁ hc =>
      subst he₀; subst he₁
      intro k βs
      simp only [Value.openLft]
      exact .bot rfl rfl (Compat.openLft' hD hc k βs)
  | fnPtr he₀ he₁ hlen _ _ ihs ih =>
      subst he₀; subst he₁
      intro k βs
      simp only [Value.openLft]
      refine .fnPtr rfl rfl (by simpa only [List.length_map] using hlen)
        (fun γs hγ i hi => ?_) (fun γs hγ => ?_)
      · simp only [List.getElem_map, Value.openBody]
        rw [Value.openLft_comm _ _ _ (by omega : k + 1 ≠ 0),
          Value.openLft_comm _ _ _ (by omega : k + 1 ≠ 0)]
        exact ihs γs hγ i (by simpa only [List.length_map] using hi) (k + 1) βs
      · simp only [Value.openBody]
        rw [Value.openLft_comm _ _ _ (by omega : k + 1 ≠ 0),
          Value.openLft_comm _ _ _ (by omega : k + 1 ≠ 0)]
        exact ih γs hγ (k + 1) βs
  | ifThenElse he₀ he₁ _ _ ih₀ ih₁ =>
      subst he₀; subst he₁
      intro k βs
      simp only [Value.openLft]
      exact .ifThenElse rfl rfl (ih₀ k βs) (ih₁ k βs)

/-- A renaming sending a list of distinct lifetimes to any list of the same length,
    and agreeing with a given renaming elsewhere. -/
theorem Lifetime.exists_renaming_list {ηs γs : List Lifetime} (hnd : ηs.Nodup)
    (hlen : ηs.length = γs.length) (ρ : Lifetime → Lifetime) :
    ∃ ρ' : Lifetime → Lifetime, (∀ x, x ∉ ηs → ρ' x = ρ x) ∧ ηs.map ρ' = γs := by
  classical
  refine ⟨fun x => if h : x ∈ ηs then
      γs[ηs.idxOf x]'(by rw [← hlen]; exact List.idxOf_lt_length_iff.mpr h) else ρ x,
    fun x hx => by simp only [hx, dite_false], ?_⟩
  apply List.ext_getElem (by simp [hlen])
  intro i h₁ h₂
  simp only [List.getElem_map, dif_pos (List.getElem_mem _)]
  congr 1
  exact hnd.idxOf_getElem i _

/-- Opening a renamed function-pointer component at arbitrary lifetimes is
    renaming its opening at fresh lifetimes. -/
private theorem Value.substLifetimes_openBody_fresh {ρ ρ' : Lifetime → Lifetime}
    {ηs γs : List Lifetime} (hρ' : ∀ x, x ∉ ηs → ρ' x = ρ x) (hmap : ηs.map ρ' = γs)
    {x : Value} (hx : ∀ a ∈ x.allLifetimes, a ∉ ηs) :
    (x.substLifetimes ρ).openBody (γs.map some) =
      (x.openBody (ηs.map some)).substLifetimes ρ' := by
  rw [Value.substLifetimes_openBody, hmap,
    Value.substLifetimes_congr x (fun a ha => hρ' a (hx a ha))]

/-- **Layout equivalence is preserved by renaming the free lifetimes.** -/
theorem Value.LayoutEquivalent.substLifetimes {D : DeclCtx} {v w : Value}
    (h : LayoutEquivalent D v w) :
    ∀ ρ : Lifetime → Lifetime, LayoutEquivalent D (v.substLifetimes ρ) (w.substLifetimes ρ) := by
  induction h with
  | refl he => subst he; intro ρ; exact .refl rfl
  | tuple he₀ he₁ hlen _ ih =>
      subst he₀; subst he₁
      intro ρ
      simp only [Value.substLifetimes]
      refine .tuple rfl rfl (by simpa only [List.length_map] using hlen) (fun i hi => ?_)
      simp only [List.getElem_map]
      exact ih i (by simpa only [List.length_map] using hi) ρ
  | mutBorrow he₀ he₁ _ _ ihp ihc =>
      subst he₀; subst he₁
      intro ρ
      simp only [Value.substLifetimes]
      exact .mutBorrow rfl rfl (ihp ρ) (ihc ρ)
  | shrBorrow he₀ he₁ _ ih =>
      subst he₀; subst he₁
      intro ρ
      simp only [Value.substLifetimes]
      exact .shrBorrow rfl rfl (ih ρ)
  | mutLoan he₀ he₁ _ ih =>
      subst he₀; subst he₁
      intro ρ
      simp only [Value.substLifetimes]
      exact .mutLoan rfl rfl (ih ρ)
  | shrLoan he₀ he₁ _ ih =>
      subst he₀; subst he₁
      intro ρ
      simp only [Value.substLifetimes]
      exact .shrLoan rfl rfl (ih ρ)
  | resBorrow he₀ he₁ _ _ ihp ihf =>
      subst he₀; subst he₁
      intro ρ
      simp only [Value.substLifetimes]
      exact .resBorrow rfl rfl (ihp ρ) (ihf ρ)
  | resLoan he₀ he₁ _ _ _ ihp ihc ihf =>
      subst he₀; subst he₁
      intro ρ
      simp only [Value.substLifetimes]
      exact .resLoan rfl rfl (ihp ρ) (ihc ρ) (ihf ρ)
  | box he₀ he₁ _ ih =>
      subst he₀; subst he₁
      intro ρ
      simp only [Value.substLifetimes]
      exact .box rfl rfl (ih ρ)
  | adt he₀ he₁ hd hlen _ ih =>
      subst he₀; subst he₁
      intro ρ
      simp only [Value.substLifetimes]
      refine .adt rfl rfl hd (by simpa only [List.length_map] using hlen) (fun i hi => ?_)
      simp only [List.getElem_map]
      exact ih i (by simpa only [List.length_map] using hi) ρ
  | cons he₀ he₁ hlenτ ht hlen _ ih =>
      subst he₀; subst he₁
      intro ρ
      simp only [Value.substLifetimes]
      refine .cons rfl rfl (by simpa only [List.length_map] using hlenτ) (fun i hi => ?_)
        (by simpa only [List.length_map] using hlen) (fun i hi => ?_)
      · simp only [List.getElem_map]
        exact Compat.substLifetimes ρ (ht i (by simpa only [List.length_map] using hi))
      · simp only [List.getElem_map]
        exact ih i (by simpa only [List.length_map] using hi) ρ
  | bot he₀ he₁ hc =>
      subst he₀; subst he₁
      intro ρ
      simp only [Value.substLifetimes]
      exact .bot rfl rfl (Compat.substLifetimes ρ hc)
  | @fnPtr _ _ n C τs τs' τ τ' he₀ he₁ hlen _ _ ihs ih =>
      subst he₀; subst he₁
      intro ρ
      obtain ⟨ηs, hlenη, hnd, hfr⟩ := Lifetime.exists_fresh_list
        ((Value.fnPtr n C τs τ).allLifetimes ∪ (Value.fnPtr n C τs' τ').allLifetimes) n
      have hcomp : ∀ (X : List Value) (y : Value), ∀ x ∈ X,
          ∀ a ∈ x.allLifetimes, a ∈ (Value.fnPtr n C X y).allLifetimes := by
        intro X y x hx a ha
        simp only [Value.allLifetimes, Finset.mem_union]
        exact Or.inl (Or.inr (Values.mem_foldl_allLifetimes hx ha))
      have hret : ∀ (X : List Value) (y : Value), ∀ a ∈ y.allLifetimes,
          a ∈ (Value.fnPtr n C X y).allLifetimes := by
        intro X y a ha
        simp only [Value.allLifetimes, Finset.mem_union]
        exact Or.inr ha
      have hfr₀ : ∀ a, a ∈ (Value.fnPtr n C τs τ).allLifetimes → a ∉ ηs :=
        fun a ha haη => hfr a haη (Finset.mem_union_left _ ha)
      have hfr₁ : ∀ a, a ∈ (Value.fnPtr n C τs' τ').allLifetimes → a ∉ ηs :=
        fun a ha haη => hfr a haη (Finset.mem_union_right _ ha)
      simp only [Value.substLifetimes]
      refine .fnPtr rfl rfl (by simpa only [List.length_map] using hlen)
        (fun γs hγ i hi => ?_) (fun γs hγ => ?_)
      · obtain ⟨ρ', hρ', hmap⟩ := Lifetime.exists_renaming_list hnd (hlenη.trans hγ.symm) ρ
        have hi' : i < τs.length := by simpa only [List.length_map] using hi
        simp only [List.getElem_map]
        rw [Value.substLifetimes_openBody_fresh hρ' hmap
            (fun a ha => hfr₀ a (hcomp _ _ _ (List.getElem_mem hi') a ha)),
          Value.substLifetimes_openBody_fresh hρ' hmap
            (fun a ha => hfr₁ a (hcomp _ _ _ (List.getElem_mem (hlen ▸ hi')) a ha))]
        exact ihs ηs hlenη i hi' ρ'
      · obtain ⟨ρ', hρ', hmap⟩ := Lifetime.exists_renaming_list hnd (hlenη.trans hγ.symm) ρ
        rw [Value.substLifetimes_openBody_fresh hρ' hmap (fun a ha => hfr₀ a (hret _ _ a ha)),
          Value.substLifetimes_openBody_fresh hρ' hmap (fun a ha => hfr₁ a (hret _ _ a ha))]
        exact ih ηs hlenη ρ'
  | ifThenElse he₀ he₁ _ _ ih₀ ih₁ =>
      subst he₀; subst he₁
      intro ρ
      simp only [Value.substLifetimes]
      exact .ifThenElse rfl rfl (ih₀ ρ) (ih₁ ρ)

/-- The function-pointer rule of layout equivalence from its components opened at
    some lifetimes fresh for both pointers. -/
theorem Value.LayoutEquivalent.fnPtr_fresh {D : DeclCtx} {n : Nat}
    {C : List LftVarConstraint} {τs τs' : List Value} {τ τ' : Value}
    (hlen : τs.length = τs'.length) (ηs : List Lifetime) (hlenη : ηs.length = n)
    (hnd : ηs.Nodup)
    (hfr : ∀ a ∈ ηs, a ∉ (Value.fnPtr n C τs τ).allLifetimes ∪
      (Value.fnPtr n C τs' τ').allLifetimes)
    (hs : ∀ i (hi : i < τs.length), LayoutEquivalent D (τs[i].openBody (ηs.map some))
      ((τs'[i]'(hlen ▸ hi)).openBody (ηs.map some)))
    (hτ : LayoutEquivalent D (τ.openBody (ηs.map some)) (τ'.openBody (ηs.map some))) :
    LayoutEquivalent D (.fnPtr n C τs τ) (.fnPtr n C τs' τ') := by
  have hcomp : ∀ (X : List Value) (y : Value), ∀ x ∈ X,
      ∀ a ∈ x.allLifetimes, a ∈ (Value.fnPtr n C X y).allLifetimes := by
    intro X y x hx a ha
    simp only [Value.allLifetimes, Finset.mem_union]
    exact Or.inl (Or.inr (Values.mem_foldl_allLifetimes hx ha))
  have hret : ∀ (X : List Value) (y : Value), ∀ a ∈ y.allLifetimes,
      a ∈ (Value.fnPtr n C X y).allLifetimes := by
    intro X y a ha
    simp only [Value.allLifetimes, Finset.mem_union]
    exact Or.inr ha
  have hfr₀ : ∀ a, a ∈ (Value.fnPtr n C τs τ).allLifetimes → a ∉ ηs :=
    fun a ha haη => hfr a haη (Finset.mem_union_left _ ha)
  have hfr₁ : ∀ a, a ∈ (Value.fnPtr n C τs' τ').allLifetimes → a ∉ ηs :=
    fun a ha haη => hfr a haη (Finset.mem_union_right _ ha)
  have hid : ∀ x : Value, x.substLifetimes id = x := fun x =>
    Value.substLifetimes_eq_self (fun _ _ => rfl)
  refine .fnPtr rfl rfl hlen (fun γs hγ i hi => ?_) (fun γs hγ => ?_)
  · obtain ⟨ρ', hρ', hmap⟩ := Lifetime.exists_renaming_list hnd (hlenη.trans hγ.symm) id
    have h₀ := Value.substLifetimes_openBody_fresh hρ' hmap
      (fun a ha => hfr₀ a (hcomp _ _ _ (List.getElem_mem hi) a ha))
    have h₁ := Value.substLifetimes_openBody_fresh hρ' hmap
      (fun a ha => hfr₁ a (hcomp _ _ _ (List.getElem_mem (hlen ▸ hi)) a ha))
    rw [hid] at h₀ h₁
    rw [h₀, h₁]
    exact (hs i hi).substLifetimes ρ'
  · obtain ⟨ρ', hρ', hmap⟩ := Lifetime.exists_renaming_list hnd (hlenη.trans hγ.symm) id
    have h₀ := Value.substLifetimes_openBody_fresh hρ' hmap (fun a ha => hfr₀ a (hret _ _ a ha))
    have h₁ := Value.substLifetimes_openBody_fresh hρ' hmap (fun a ha => hfr₁ a (hret _ _ a ha))
    rw [hid] at h₀ h₁
    rw [h₀, h₁]
    exact hτ.substLifetimes ρ'

/-- Layout equivalence of well-formed values is preserved by opening a binder. -/
theorem Value.LayoutEquivalent.openLft {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    (βs : List (Option Lifetime)) {v w : Value} (h : LayoutEquivalent D v w) :
    v.WellFormedL D Δ → w.WellFormedL D Δ →
      ∀ k, LayoutEquivalent D (v.openLft k βs) (w.openLft k βs) :=
  fun _ _ k => h.openLft' hD k βs

/-- Mapping the optional free lifetimes does not change the number of nodes. -/
theorem Value.nodes_mapOptLifetimes (g : Option Lifetime → Option Lifetime) (τ : Value) :
    (τ.mapOptLifetimes g).nodes = τ.nodes := by
  apply Value.rec
    (motive_1 := fun τ => (τ.mapOptLifetimes g).nodes = τ.nodes)
    (motive_2 := fun τs => Values.nodes (τs.map (Value.mapOptLifetimes g)) = Values.nodes τs)
    (t := τ)
  case lit | var | symbolic => intros; simp only [Value.mapOptLifetimes, Value.nodes]
  case tuple =>
    intro τs ih
    simp only [Value.mapOptLifetimes, Value.nodes, ih]
  case mutBorrow =>
    intro α p q ihp ihq
    simp only [Value.mapOptLifetimes, Value.nodes, ihp, ihq]
  case shrBorrow | mutLoan | shrLoan | box | bot =>
    intros
    rename_i ih
    simp only [Value.mapOptLifetimes, Value.nodes, ih]
  case resBorrow =>
    intro α p β f ihp ihf
    simp only [Value.mapOptLifetimes, Value.nodes, ihp, ihf]
  case resLoan =>
    intro α p q β f ihp ihq ihf
    simp only [Value.mapOptLifetimes, Value.nodes, ihp, ihq, ihf]
  case adt =>
    intro T αs τs ih
    simp only [Value.mapOptLifetimes, Value.nodes, ih]
  case cons =>
    intro T n τs υs ih ihυ
    simp only [Value.mapOptLifetimes, Value.nodes, ih, ihυ]
  case fnPtr =>
    intro n C τs τ ihs ih
    simp only [Value.mapOptLifetimes, Value.nodes, ihs, ih]
  case ifThenElse =>
    intro s τ₀ τ₁ ih₀ ih₁
    simp only [Value.mapOptLifetimes, Value.nodes, ih₀, ih₁]
  case nil => rfl
  case cons =>
    intro τ τs ih ihs
    simp only [List.map_cons, Values.nodes, ih, ihs]

/-- A map of the optional lifetimes agreeing with `g` outside `ηs` and sending `ηs`
    to `βs`. -/
private theorem Lifetime.exists_mapOpt_list {ηs βs : List Lifetime} (hnd : ηs.Nodup)
    (hlen : ηs.length = βs.length) (g : Option Lifetime → Option Lifetime) :
    ∃ g' : Option Lifetime → Option Lifetime, g' none = g none ∧
      (∀ x, x ∉ ηs → g' (some x) = g (some x)) ∧ (ηs.map some).map g' = βs.map some := by
  classical
  obtain ⟨ρ', -, hmap⟩ := Lifetime.exists_renaming_list hnd hlen id
  refine ⟨fun α => match α with
      | none => g none
      | some x => if x ∈ ηs then some (ρ' x) else g (some x),
    rfl, fun x hx => by simp only [hx, if_false], ?_⟩
  rw [← hmap, List.map_map, List.map_map]
  exact List.map_congr_left (fun x hx => by simp only [Function.comp_apply, hx, if_true])


/-- Opening a mapped function-pointer component at arbitrary lifetimes is mapping
    its opening at fresh lifetimes. -/
private theorem Value.mapOpt_openBody_fresh {g g' : Option Lifetime → Option Lifetime}
    {ηs βs : List Lifetime} (h0 : g' none = g none)
    (hg' : ∀ x, x ∉ ηs → g' (some x) = g (some x))
    (hmap : (ηs.map some).map g' = βs.map some)
    {x : Value} (hx : ∀ a ∈ x.allLifetimes, a ∉ ηs) :
    (x.mapOptLifetimes g).openBody (βs.map some) =
      (x.openBody (ηs.map some)).mapOptLifetimes g' := by
  rw [Value.openBody, Value.openBody, Value.mapOptLifetimes_openLft, hmap,
    Value.mapOptLifetimes_congr h0 x (fun a ha => hg' a (hx a ha))]

/-- Compatibility of closed well-formed values is preserved by mapping the optional
    free lifetimes. -/
private theorem Compat.mapOptLifetimes_of_wf {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    (g : Option Lifetime → Option Lifetime) {a b : Value} (h : Compat D a b)
    (hca : a.ClosedIn []) (hcb : b.ClosedIn []) (hwa : a.WellFormedL D Δ)
    (hwb : b.WellFormedL D Δ) :
    Compat D (a.mapOptLifetimes g) (b.mapOptLifetimes g) :=
  Compat.ofShapeRec ((Value.WellFormedL.mapOptLifetimes_iff hD a g hca).mpr hwa)
    ((Value.WellFormedL.mapOptLifetimes_iff hD b g hcb).mpr hwb)
    ((Value.closedIn_mapOptLifetimes_iff g a).mpr hca)
    ((Value.closedIn_mapOptLifetimes_iff g b).mpr hcb)
    (by rw [Value.shape_mapOptLifetimes, Value.shape_mapOptLifetimes]; exact h.toShape)

/-- **Layout equivalence of closed well-formed values is preserved by mapping the
    optional free lifetimes.** -/
theorem Value.LayoutEquivalent.mapOptLifetimes {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {v w : Value} (h : LayoutEquivalent D v w) :
    ∀ g : Option Lifetime → Option Lifetime, v.ClosedIn [] → w.ClosedIn [] →
      v.WellFormedL D Δ → w.WellFormedL D Δ →
      LayoutEquivalent D (v.mapOptLifetimes g) (w.mapOptLifetimes g) := by
  induction h with
  | refl he => subst he; intro g _ _ _ _; exact .refl rfl
  | @tuple _ _ vs ws he₀ he₁ hlen _ ih =>
      subst he₀; subst he₁
      intro g hlc hlc' hw hw'
      simp only [Value.ClosedIn] at hlc
      unfold_wfr hw hw'
      simp only [Value.mapOptLifetimes]
      refine .tuple rfl rfl (by simpa only [List.length_map] using hlen) (fun i hi => ?_)
      have hi' : i < vs.length := by simpa only [List.length_map] using hi
      simp only [List.getElem_map]
      exact ih i hi' g (by lcv_close) (by lcv_close) (hw _ (List.getElem_mem hi'))
        (hw' _ (List.getElem_mem (by omega)))
  | mutBorrow he₀ he₁ _ _ ihp ihc =>
      subst he₀; subst he₁
      intro g hlc hlc' hw hw'
      simp only [Value.ClosedIn] at hlc
      unfold_wfr hw hw'
      simp only [Value.mapOptLifetimes]
      exact .mutBorrow rfl rfl (ihp g (by lcv_close) (by lcv_close) hw.2.1 hw'.2.1)
        (ihc g (by lcv_close) (by lcv_close) hw.2.2 hw'.2.2)
  | shrBorrow he₀ he₁ _ ih =>
      subst he₀; subst he₁
      intro g hlc hlc' hw hw'
      simp only [Value.ClosedIn] at hlc
      unfold_wfr hw hw'
      simp only [Value.mapOptLifetimes]
      exact .shrBorrow rfl rfl (ih g (by lcv_close) (by lcv_close) hw hw')
  | mutLoan he₀ he₁ _ ih =>
      subst he₀; subst he₁
      intro g hlc hlc' hw hw'
      simp only [Value.ClosedIn] at hlc
      unfold_wfr hw hw'
      simp only [Value.mapOptLifetimes]
      exact .mutLoan rfl rfl (ih g (by lcv_close) (by lcv_close) hw hw')
  | shrLoan he₀ he₁ _ ih =>
      subst he₀; subst he₁
      intro g hlc hlc' hw hw'
      simp only [Value.ClosedIn] at hlc
      unfold_wfr hw hw'
      simp only [Value.mapOptLifetimes]
      exact .shrLoan rfl rfl (ih g (by lcv_close) (by lcv_close) hw hw')
  | resBorrow he₀ he₁ _ _ ihp ihf =>
      subst he₀; subst he₁
      intro g hlc hlc' hw hw'
      simp only [Value.ClosedIn] at hlc
      unfold_wfr hw hw'
      simp only [Value.mapOptLifetimes]
      exact .resBorrow rfl rfl (ihp g (by lcv_close) (by lcv_close) hw.2.1 hw'.2.1)
        (ihf g (by lcv_close) (by lcv_close) hw.2.2 hw'.2.2)
  | resLoan he₀ he₁ _ _ _ ihp ihc ihf =>
      subst he₀; subst he₁
      intro g hlc hlc' hw hw'
      simp only [Value.ClosedIn] at hlc
      unfold_wfr hw hw'
      simp only [Value.mapOptLifetimes]
      exact .resLoan rfl rfl (ihp g (by lcv_close) (by lcv_close) hw.2.2.1 hw'.2.2.1)
        (ihc g (by lcv_close) (by lcv_close) hw.2.2.2.1 hw'.2.2.2.1)
        (ihf g (by lcv_close) (by lcv_close) hw.2.2.2.2 hw'.2.2.2.2)
  | box he₀ he₁ _ ih =>
      subst he₀; subst he₁
      intro g hlc hlc' hw hw'
      simp only [Value.ClosedIn] at hlc
      unfold_wfr hw hw'
      simp only [Value.mapOptLifetimes]
      exact .box rfl rfl (ih g (by lcv_close) (by lcv_close) hw hw')
  | @adt _ _ _ _ _ vs ws he₀ he₁ hd hlen _ ih =>
      subst he₀; subst he₁
      intro g hlc hlc' hw hw'
      simp only [Value.ClosedIn] at hlc
      unfold_wfr hw hw'
      simp only [Value.mapOptLifetimes]
      refine .adt rfl rfl hd (by simpa only [List.length_map] using hlen) (fun i hi => ?_)
      have hi' : i < vs.length := by simpa only [List.length_map] using hi
      simp only [List.getElem_map]
      exact ih i hi' g (by lcv_close) (by lcv_close) (hw.2 _ (List.getElem_mem hi'))
        (hw'.2 _ (List.getElem_mem (by omega)))
  | @cons _ _ _ _ ts us vs ws he₀ he₁ hlenτ ht hlen _ ih =>
      subst he₀; subst he₁
      intro g hlc hlc' hw hw'
      simp only [Value.ClosedIn] at hlc
      unfold_wfr hw hw'
      simp only [Value.mapOptLifetimes]
      refine .cons rfl rfl (by simpa only [List.length_map] using hlenτ) (fun i hi => ?_)
        (by simpa only [List.length_map] using hlen) (fun i hi => ?_)
      · have hi' : i < ts.length := by simpa only [List.length_map] using hi
        simp only [List.getElem_map]
        exact Compat.mapOptLifetimes_of_wf hD g (ht i hi') (by lcv_close) (by lcv_close)
          (hw.1 _ (List.getElem_mem hi')) (hw'.1 _ (List.getElem_mem (by omega)))
      · have hi' : i < vs.length := by simpa only [List.length_map] using hi
        simp only [List.getElem_map]
        exact ih i hi' g (by lcv_close) (by lcv_close) (hw.2.2 _ (List.getElem_mem hi'))
          (hw'.2.2 _ (List.getElem_mem (by omega)))
  | bot he₀ he₁ hc =>
      subst he₀; subst he₁
      intro g hlc hlc' hw hw'
      simp only [Value.ClosedIn] at hlc
      unfold_wfr hw hw'
      simp only [Value.mapOptLifetimes]
      exact .bot rfl rfl (Compat.mapOptLifetimes_of_wf hD g hc (by lcv_close) (by lcv_close) hw hw')
  | @fnPtr _ _ n C τs τs' τ τ' he₀ he₁ hlen _ _ ihs ih =>
      subst he₀; subst he₁
      intro g hlc hlc' hw hw'
      obtain ⟨ηs, hlenη, hnd, hfr⟩ := Lifetime.exists_fresh_list
        ((Value.fnPtr n C τs τ).allLifetimes ∪ (Value.fnPtr n C τs' τ').allLifetimes) n
      have hcomp : ∀ (X : List Value) (y : Value), ∀ x ∈ X,
          ∀ a ∈ x.allLifetimes, a ∈ (Value.fnPtr n C X y).allLifetimes := by
        intro X y x hx a ha
        simp only [Value.allLifetimes, Finset.mem_union]
        exact Or.inl (Or.inr (Values.mem_foldl_allLifetimes hx ha))
      have hret : ∀ (X : List Value) (y : Value), ∀ a ∈ y.allLifetimes,
          a ∈ (Value.fnPtr n C X y).allLifetimes := by
        intro X y a ha
        simp only [Value.allLifetimes, Finset.mem_union]
        exact Or.inr ha
      have hfr₀ : ∀ a, a ∈ (Value.fnPtr n C τs τ).allLifetimes → a ∉ ηs :=
        fun a ha haη => hfr a haη (Finset.mem_union_left _ ha)
      have hfr₁ : ∀ a, a ∈ (Value.fnPtr n C τs' τ').allLifetimes → a ∉ ηs :=
        fun a ha haη => hfr a haη (Finset.mem_union_right _ ha)
      have hw₀ := (Value.WellFormedL.fnPtr_iff_at hD ηs hlenη hlc).mp hw
      have hw₁ := (Value.WellFormedL.fnPtr_iff_at hD ηs hlenη hlc').mp hw'
      have hβ' : (ηs.map some).length = n := by rw [List.length_map]; exact hlenη
      simp only [Value.ClosedIn] at hlc hlc'
      have hlcs := Values.LC_iff.mp hlc.2.1
      have hlcs' := Values.LC_iff.mp hlc'.2.1
      simp only [Value.mapOptLifetimes]
      refine .fnPtr rfl rfl (by simpa only [List.length_map] using hlen)
        (fun βs hβ i hi => ?_) (fun βs hβ => ?_)
      · obtain ⟨g', h0, hg', hmap⟩ := Lifetime.exists_mapOpt_list hnd (hlenη.trans hβ.symm) g
        have hi' : i < τs.length := by simpa only [List.length_map] using hi
        simp only [List.getElem_map]
        rw [Value.mapOpt_openBody_fresh h0 hg' hmap
            (fun a ha => hfr₀ a (hcomp _ _ _ (List.getElem_mem hi') a ha)),
          Value.mapOpt_openBody_fresh h0 hg' hmap
            (fun a ha => hfr₁ a (hcomp _ _ _ (List.getElem_mem (hlen ▸ hi')) a ha))]
        exact ihs ηs hlenη i hi' g'
          (Value.LC_openLft hβ' _ [] (hlcs _ (List.getElem_mem hi')))
          (Value.LC_openLft hβ' _ [] (hlcs' _ (List.getElem_mem (hlen ▸ hi'))))
          (hw₀.2.1 _ (List.getElem_mem hi')) (hw₁.2.1 _ (List.getElem_mem (hlen ▸ hi')))
      · obtain ⟨g', h0, hg', hmap⟩ := Lifetime.exists_mapOpt_list hnd (hlenη.trans hβ.symm) g
        rw [Value.mapOpt_openBody_fresh h0 hg' hmap (fun a ha => hfr₀ a (hret _ _ a ha)),
          Value.mapOpt_openBody_fresh h0 hg' hmap (fun a ha => hfr₁ a (hret _ _ a ha))]
        exact ih ηs hlenη g' (Value.LC_openLft hβ' _ [] hlc.2.2)
          (Value.LC_openLft hβ' _ [] hlc'.2.2) hw₀.2.2 hw₁.2.2
  | ifThenElse he₀ he₁ _ _ ih₀ ih₁ =>
      subst he₀; subst he₁
      intro g hlc hlc' hw hw'
      simp only [Value.ClosedIn] at hlc
      unfold_wfr hw hw'
      simp only [Value.mapOptLifetimes]
      exact .ifThenElse rfl rfl (ih₀ g (by lcv_close) (by lcv_close) hw.2.1 hw'.2.1)
        (ih₁ g (by lcv_close) (by lcv_close) hw.2.2 hw'.2.2)

/-- Inversion of layout equivalence between function pointers. -/
theorem Value.LayoutEquivalent.fnPtr_inv {D : DeclCtx} {n n' : Nat}
    {C C' : List LftVarConstraint} {τs τs' : List Value} {τ τ' : Value}
    (h : LayoutEquivalent D (.fnPtr n C τs τ) (.fnPtr n' C' τs' τ')) :
    ∃ hlen : τs.length = τs'.length,
      (∀ βs : List Lifetime, βs.length = n → ∀ i (hi : i < τs.length),
        LayoutEquivalent D (τs[i].openBody (βs.map some))
          ((τs'[i]'(hlen ▸ hi)).openBody (βs.map some))) ∧
      (∀ βs : List Lifetime, βs.length = n →
        LayoutEquivalent D (τ.openBody (βs.map some)) (τ'.openBody (βs.map some))) := by
  cases h with
  | refl he =>
      cases he
      exact ⟨rfl, fun _ _ _ _ => .refl rfl, fun _ _ => .refl rfl⟩
  | fnPtr he₀ he₁ hlen hs hτ =>
      cases he₀; cases he₁
      exact ⟨hlen, hs, hτ⟩
  | tuple he₀ => cases he₀
  | mutBorrow he₀ => cases he₀
  | shrBorrow he₀ => cases he₀
  | mutLoan he₀ => cases he₀
  | shrLoan he₀ => cases he₀
  | resBorrow he₀ => cases he₀
  | resLoan he₀ => cases he₀
  | box he₀ => cases he₀
  | adt he₀ => cases he₀
  | cons he₀ => cases he₀
  | bot he₀ => cases he₀
  | ifThenElse he₀ => cases he₀

/-- **`callable` is invariant under layout equivalence**: layout annotations
    (`⊥` types, constructor layout arguments) never occur in a `callable` type. -/
theorem Value.LayoutEquivalent.callableShape {D : DeclCtx} {v w : Value}
    (h : LayoutEquivalent D v w) :
    ∀ {Δ : TyVarCtx},
      (v.Callable D Δ → w.Callable D Δ) ∧
        (w.Callable D Δ → v.Callable D Δ) := by
  induction h with
  | refl he =>
    subst he
    intro Δ
    exact ⟨id, id⟩
  | tuple he₀ he₁ hlen _ ih =>
    subst he₀ he₁
    intro Δ
    constructor
    · intro hv
      cases hv with
      | tuple he hs =>
        cases he
        exact .tuple rfl (fun i hi => (ih i (by omega)).1 (hs i (by omega)))
      | _ => cases ‹_ = _›
    · intro hw
      cases hw with
      | tuple he hs =>
        cases he
        exact .tuple rfl (fun i hi => (ih i hi).2 (hs i (by omega)))
      | _ => cases ‹_ = _›
  | mutBorrow he₀ he₁ _ _ ihp ihc =>
    subst he₀ he₁
    intro Δ
    constructor
    · intro hv
      cases hv with
      | mutBorrow he hp hc =>
        cases he
        exact .mutBorrow rfl (ihp.1 hp) (ihc.1 hc)
      | _ => cases ‹_ = _›
    · intro hw
      cases hw with
      | mutBorrow he hp hc =>
        cases he
        exact .mutBorrow rfl (ihp.2 hp) (ihc.2 hc)
      | _ => cases ‹_ = _›
  | shrBorrow he₀ he₁ _ ih =>
    subst he₀ he₁
    intro Δ
    constructor
    · intro hv
      cases hv with
      | shrBorrow he hτ =>
        cases he
        exact .shrBorrow rfl (ih.1 hτ)
      | _ => cases ‹_ = _›
    · intro hw
      cases hw with
      | shrBorrow he hτ =>
        cases he
        exact .shrBorrow rfl (ih.2 hτ)
      | _ => cases ‹_ = _›
  | box he₀ he₁ _ ih =>
    subst he₀ he₁
    intro Δ
    constructor
    · intro hv
      cases hv with
      | box he hτ =>
        cases he
        exact .box rfl (ih.1 hτ)
      | _ => cases ‹_ = _›
    · intro hw
      cases hw with
      | box he hτ =>
        cases he
        exact .box rfl (ih.2 hτ)
      | _ => cases ‹_ = _›
  | adt he₀ he₁ _ hlen _ ih =>
    subst he₀ he₁
    intro Δ
    constructor
    · intro hv
      cases hv with
      | adt he hd hc hτs =>
        cases he
        exact .adt rfl hd hc (fun j hj => (ih j (by omega)).1 (hτs j (by omega)))
      | _ => cases ‹_ = _›
    · intro hw
      cases hw with
      | adt he hd hc hτs =>
        cases he
        exact .adt rfl hd hc (fun j hj => (ih j hj).2 (hτs j (by omega)))
      | _ => cases ‹_ = _›
  | cons he₀ he₁ _ _ hlen _ ih =>
    subst he₀ he₁
    intro Δ
    constructor
    · intro hv
      cases hv with
      | cons he hυ =>
        cases he
        exact .cons rfl (fun k hk => (ih k (by omega)).1 (hυ k (by omega)))
      | _ => cases ‹_ = _›
    · intro hw
      cases hw with
      | cons he hυ =>
        cases he
        exact .cons rfl (fun k hk => (ih k hk).2 (hυ k (by omega)))
      | _ => cases ‹_ = _›
  | fnPtr he₀ he₁ hlen _ _ ihs ih =>
    subst he₀ he₁
    intro Δ
    constructor
    · intro hv
      refine Value.Callable.fnPtr_of_open (fun βs hβ => ⟨fun k hk => ?_, ?_⟩)
      · exact (ihs βs hβ k (by omega)).1 ((hv.fnPtr_open hβ).1 k (by omega))
      · exact (ih βs hβ).1 ((hv.fnPtr_open hβ).2)
    · intro hw
      refine Value.Callable.fnPtr_of_open (fun βs hβ => ⟨fun k hk => ?_, ?_⟩)
      · exact (ihs βs hβ k hk).2 ((hw.fnPtr_open hβ).1 k (by omega))
      · exact (ih βs hβ).2 ((hw.fnPtr_open hβ).2)
  | mutLoan he₀ he₁ _ _ =>
    subst he₀ he₁
    intro Δ
    constructor
    · intro hv
      cases hv with
      | _ => cases ‹_ = _›
    · intro hw
      cases hw with
      | _ => cases ‹_ = _›
  | shrLoan he₀ he₁ _ _ =>
    subst he₀ he₁
    intro Δ
    constructor
    · intro hv
      cases hv with
      | _ => cases ‹_ = _›
    · intro hw
      cases hw with
      | _ => cases ‹_ = _›
  | resBorrow he₀ he₁ _ _ _ _ =>
    subst he₀ he₁
    intro Δ
    constructor
    · intro hv
      cases hv with
      | _ => cases ‹_ = _›
    · intro hw
      cases hw with
      | _ => cases ‹_ = _›
  | resLoan he₀ he₁ _ _ _ _ _ _ =>
    subst he₀ he₁
    intro Δ
    constructor
    · intro hv
      cases hv with
      | _ => cases ‹_ = _›
    · intro hw
      cases hw with
      | _ => cases ‹_ = _›
  | bot he₀ he₁ _ =>
    subst he₀ he₁
    intro Δ
    constructor
    · intro hv
      cases hv with
      | _ => cases ‹_ = _›
    · intro hw
      cases hw with
      | _ => cases ‹_ = _›
  | ifThenElse he₀ he₁ _ _ _ _ =>
    subst he₀ he₁
    intro Δ
    constructor
    · intro hv
      cases hv with
      | _ => cases ‹_ = _›
    · intro hw
      cases hw with
      | _ => cases ‹_ = _›

private theorem Values.map_shape_eq {vs ws : List Value} (hlen : vs.length = ws.length)
    (h : ∀ i (hi : i < vs.length) (hi' : i < ws.length), vs[i].shape = ws[i].shape) :
    vs.map Value.shape = ws.map Value.shape :=
  List.ext_getElem (by simp [hlen]) (fun i h₁ h₂ => by
    simp only [List.getElem_map]
    exact h i (by simpa using h₁) (by simpa using h₂))

/-- **Layout equivalence preserves shapes**: it only changes layout annotations,
    up to compatibility, and the shape forgets them. -/
theorem Value.LayoutEquivalent.shape_eq {D : DeclCtx} {v w : Value}
    (h : LayoutEquivalent D v w) : v.shape = w.shape := by
  induction h with
  | refl he => subst he; rfl
  | tuple hv hw hlen _ ih =>
      subst hv hw
      simp only [Value.shape]
      rw [Values.map_shape_eq hlen (fun i hi _ => ih i hi)]
  | mutBorrow hv hw _ _ ihp ihc =>
      subst hv hw
      simp only [Value.shape, ihp, ihc]
  | shrBorrow hv hw _ ih =>
      subst hv hw
      simp only [Value.shape, ih]
  | mutLoan hv hw _ ih =>
      subst hv hw
      simp only [Value.shape, ih]
  | shrLoan hv hw _ ih =>
      subst hv hw
      simp only [Value.shape, ih]
  | resBorrow hv hw _ _ ihp ihf =>
      subst hv hw
      simp only [Value.shape, ihp, ihf]
  | resLoan hv hw _ _ _ _ ihc _ =>
      subst hv hw
      simp only [Value.shape, ihc]
  | box hv hw _ ih =>
      subst hv hw
      simp only [Value.shape, ih]
  | adt hv hw _ hlen _ ih =>
      subst hv hw
      simp only [Value.shape]
      rw [Values.map_shape_eq hlen (fun i hi _ => ih i hi)]
  | cons hv hw hlenτ hc _ _ _ =>
      subst hv hw
      simp only [Value.shape]
      rw [Values.map_shape_eq hlenτ (fun i hi _ => (hc i hi).toShape)]
  | bot hv hw hc =>
      subst hv hw
      simpa only [Value.shape] using hc.toShape
  | @fnPtr _ _ n C τs τs' τ τ' hv hw hlen _ _ ihs ih =>
      subst hv hw
      obtain ⟨βs, hβ, -, -⟩ := Lifetime.exists_fresh_list ∅ n
      have hopen (x : Value) : (x.openBody (βs.map some)).shape = x.shape :=
        Value.shape_openLft _ x 0
      simp only [Value.shape]
      rw [Values.map_shape_eq hlen (fun i hi _ => by
          rw [← hopen τs[i], ← hopen τs'[i]]
          exact ihs _ hβ i hi),
        ← hopen τ, ← hopen τ', ih _ hβ]
  | ifThenElse hv hw _ _ ih₀ _ =>
      subst hv hw
      simp only [Value.shape, ih₀]

/- One step of the strong induction on `Value.nodes` behind
   `LayoutEquivalent.subtypeRec`: the structural induction handles every case
   but the opened function-pointer bodies, which use `IH`. -/
private theorem Value.LayoutEquivalent.subtypeRec_aux {D : DeclCtx} {v w : Value}
    (hD : D.WellFormed) (N : Nat)
    (IH : ∀ v w : Value, v.nodes < N → LayoutEquivalent D v w →
      ∀ (Δ : TyVarCtx) (Γ : LftCtx) (Α : LftSet),
        v.ClosedIn [] → w.ClosedIn [] → v.WellFormedL D Δ → w.WellFormedL D Δ →
        v.WellFormedCS D Δ → w.WellFormedCS D Δ → Subtype D Δ Γ Α v w ∧ Subtype D Δ Γ Α w v)
    (h : LayoutEquivalent D v w) :
    v.nodes ≤ N → ∀ (Δ : TyVarCtx) (Γ : LftCtx) (Α : LftSet),
      v.ClosedIn [] → w.ClosedIn [] → v.WellFormedL D Δ → w.WellFormedL D Δ →
      v.WellFormedCS D Δ → w.WellFormedCS D Δ → Subtype D Δ Γ Α v w ∧ Subtype D Δ Γ Α w v := by
  induction h with
  | refl he =>
      subst he
      intro _ Δ Γ Α _ _ _ _ _ _
      exact ⟨.refl rfl, .refl rfl⟩
  | @tuple v w vs ws he₀ he₁ hlen hs ih =>
      subst he₀; subst he₁
      intro hN Δ Γ Α hlc hlc' hw hw' hcs hcs'
      simp only [Value.nodes] at hN
      have hb : ∀ i (hi : i < vs.length), vs[i].nodes ≤ N := fun i hi => by
        have := Values.nodes_getElem_le vs i hi
        omega
      simp only [Value.ClosedIn] at hlc
      unfold_wfr hw hw'
      simp only [Value.WellFormedCS.tuple_iff] at hcs hcs'
      constructor
      · refine .tuple rfl rfl hlen ?_
        intro i hi
        exact (ih i hi (hb i hi) Δ Γ Α (by lcv_close) (by lcv_close)
          (hw _ (List.getElem_mem hi)) (hw' _ (List.getElem_mem (by omega)))
          (hcs _ (List.getElem_mem hi)) (hcs' _ (List.getElem_mem (by omega)))).1
      · refine .tuple rfl rfl hlen.symm ?_
        intro i hi
        exact (ih i (by omega) (hb i (by omega)) Δ Γ Α
          (by lcv_close) (by lcv_close)
          (hw _ (List.getElem_mem (by omega))) (hw' _ (List.getElem_mem hi))
          (hcs _ (List.getElem_mem (by omega))) (hcs' _ (List.getElem_mem (by omega)))).2
  | mutBorrow he₀ he₁ hp hc ihp ihc =>
      subst he₀; subst he₁
      intro hN Δ Γ Α hlc hlc' hw hw' hcs hcs'
      have hwfV := Value.WellFormed.iff_closed_L.mpr ⟨hlc, hw, hcs⟩
      have hwfW := Value.WellFormed.iff_closed_L.mpr ⟨hlc', hw', hcs'⟩
      simp only [Value.nodes] at hN
      simp only [Value.ClosedIn] at hlc
      obtain ⟨a, rfl⟩ := LftVar.closed_iff_exists_ofOpt.mp hlc.1
      rw [← LftVar.monadLift_eq_ofOpt]
      unfold_wfr hw hw'
      simp only [Value.WellFormedCS.mutBorrow_iff] at hcs hcs'
      have hp' := ihp (by omega) Δ Γ ∅ (by lcv_close) (by lcv_close) hw.2.1 hw'.2.1 hcs.1 hcs'.1
      exact ⟨.mutBorrow rfl rfl (.refl rfl) hp'.2 (Value.WellFormed.mutBorrow_iff.mp hwfW).2.1
          (ihc (by omega) Δ Γ _ (by lcv_close) (by lcv_close) hw.2.2 hw'.2.2 hcs.2 hcs'.2).1,
        .mutBorrow rfl rfl (.refl rfl) hp'.1 (Value.WellFormed.mutBorrow_iff.mp hwfV).2.1 (ihc (by omega) Δ Γ _ (by lcv_close) (by lcv_close) hw.2.2 hw'.2.2 hcs.2 hcs'.2).2⟩
  | shrBorrow he₀ he₁ hv ih =>
      subst he₀; subst he₁
      intro hN Δ Γ Α hlc hlc' hw hw' hcs hcs'
      simp only [Value.nodes] at hN
      simp only [Value.ClosedIn] at hlc
      obtain ⟨a, rfl⟩ := LftVar.closed_iff_exists_ofOpt.mp hlc.1
      rw [← LftVar.monadLift_eq_ofOpt]
      unfold_wfr hw hw'
      simp only [Value.WellFormedCS.shrBorrow_iff] at hcs hcs'
      have hh := ih (by omega) Δ Γ ∅ (by lcv_close) (by lcv_close) hw hw' hcs hcs'
      exact ⟨.shrBorrow rfl rfl (.refl rfl) (hh.1.toSharedRec hD hw),
        .shrBorrow rfl rfl (.refl rfl) (hh.2.toSharedRec hD hw')⟩
  | mutLoan he₀ he₁ hv ih =>
      subst he₀; subst he₁
      intro hN Δ Γ Α hlc hlc' hw hw' hcs hcs'
      simp only [Value.nodes] at hN
      simp only [Value.ClosedIn] at hlc
      obtain ⟨a, rfl⟩ := LftVar.closed_iff_exists_ofOpt.mp hlc.1
      rw [← LftVar.monadLift_eq_ofOpt]
      unfold_wfr hw hw'
      simp only [Value.WellFormedCS.mutLoan_iff] at hcs hcs'
      exact ⟨.mutLoan rfl rfl (.refl rfl) (ih (by omega) Δ Γ Α (by lcv_close) (by lcv_close) hw hw' hcs hcs').1,
        .mutLoan rfl rfl (.refl rfl) (ih (by omega) Δ Γ Α (by lcv_close) (by lcv_close) hw hw' hcs hcs').2⟩
  | shrLoan he₀ he₁ hv ih =>
      subst he₀; subst he₁
      intro hN Δ Γ Α hlc hlc' hw hw' hcs hcs'
      simp only [Value.nodes] at hN
      simp only [Value.ClosedIn] at hlc
      obtain ⟨a, rfl⟩ := LftVar.closed_iff_exists_ofOpt.mp hlc.1
      rw [← LftVar.monadLift_eq_ofOpt]
      unfold_wfr hw hw'
      simp only [Value.WellFormedCS.shrLoan_iff] at hcs hcs'
      exact ⟨.shrLoan rfl rfl (.refl rfl) (ih (by omega) Δ Γ _ (by lcv_close) (by lcv_close) hw hw' hcs hcs').1,
        .shrLoan rfl rfl (.refl rfl) (ih (by omega) Δ Γ _ (by lcv_close) (by lcv_close) hw hw' hcs hcs').2⟩
  | resBorrow he₀ he₁ hp hf ihp ihf =>
      subst he₀; subst he₁
      intro hN Δ Γ Α hlc hlc' hw hw' hcs hcs'
      have hwfV := Value.WellFormed.iff_closed_L.mpr ⟨hlc, hw, hcs⟩
      have hwfW := Value.WellFormed.iff_closed_L.mpr ⟨hlc', hw', hcs'⟩
      simp only [Value.nodes] at hN
      simp only [Value.ClosedIn] at hlc
      obtain ⟨a, rfl⟩ := LftVar.closed_iff_exists_ofOpt.mp hlc.1
      obtain ⟨b, rfl⟩ := LftVar.closed_iff_exists_ofOpt.mp hlc.2.2.1
      rw [← LftVar.monadLift_eq_ofOpt a, ← LftVar.monadLift_eq_ofOpt b]
      unfold_wfr hw hw'
      simp only [Value.WellFormedCS.resBorrow_iff] at hcs hcs'
      have hf' := ihf (by omega) Δ Γ ∅ (by lcv_close) (by lcv_close) hw.2.2 hw'.2.2 hcs.2 hcs'.2
      exact ⟨.resBorrow rfl rfl (.refl rfl) (.refl rfl)
          (ihp (by omega) Δ Γ _ (by lcv_close) (by lcv_close) hw.2.1 hw'.2.1 hcs.1 hcs'.1).1 hf'.2 (Value.WellFormed.resBorrow_iff.mp hwfW).2.2.1,
        .resBorrow rfl rfl (.refl rfl) (.refl rfl)
          (ihp (by omega) Δ Γ _ (by lcv_close) (by lcv_close) hw.2.1 hw'.2.1 hcs.1 hcs'.1).2 hf'.1 (Value.WellFormed.resBorrow_iff.mp hwfV).2.2.1⟩
  | resLoan he₀ he₁ hp hc hf ihp ihc ihf =>
      subst he₀; subst he₁
      intro hN Δ Γ Α hlc hlc' hw hw' hcs hcs'
      have hwfV := Value.WellFormed.iff_closed_L.mpr ⟨hlc, hw, hcs⟩
      have hwfW := Value.WellFormed.iff_closed_L.mpr ⟨hlc', hw', hcs'⟩
      simp only [Value.nodes] at hN
      simp only [Value.ClosedIn] at hlc
      obtain ⟨a, rfl⟩ := LftVar.closed_iff_exists_ofOpt.mp hlc.1
      obtain ⟨b, rfl⟩ := LftVar.closed_iff_exists_ofOpt.mp hlc.2.2.2.1
      rw [← LftVar.monadLift_eq_ofOpt a, ← LftVar.monadLift_eq_ofOpt b]
      unfold_wfr hw hw'
      simp only [Value.WellFormedCS.resLoan_iff] at hcs hcs'
      have hp' := ihp (by omega) Δ Γ ∅ (by lcv_close) (by lcv_close) hw.2.2.1 hw'.2.2.1 hcs.1 hcs'.1
      have hf' := ihf (by omega) Δ Γ Α (by lcv_close) (by lcv_close) hw.2.2.2.2 hw'.2.2.2.2 hcs.2.2 hcs'.2.2
      exact ⟨.resLoan rfl rfl (.refl rfl) (.refl rfl)
          hp'.2 (Value.WellFormed.resLoan_iff.mp hwfW).2.2.1 (ihc (by omega) Δ Γ _ (by lcv_close) (by lcv_close) hw.2.2.2.1 hw'.2.2.2.1 hcs.2.1 hcs'.2.1).1 hf'.1,
        .resLoan rfl rfl (.refl rfl) (.refl rfl)
          hp'.1 (Value.WellFormed.resLoan_iff.mp hwfV).2.2.1 (ihc (by omega) Δ Γ _ (by lcv_close) (by lcv_close) hw.2.2.2.1 hw'.2.2.2.1 hcs.2.1 hcs'.2.1).2 hf'.2⟩
  | box he₀ he₁ hv ih =>
      subst he₀; subst he₁
      intro hN Δ Γ Α hlc hlc' hw hw' hcs hcs'
      simp only [Value.nodes] at hN
      simp only [Value.ClosedIn] at hlc
      unfold_wfr hw hw'
      simp only [Value.WellFormedCS.box_iff] at hcs hcs'
      exact ⟨.box rfl rfl (ih (by omega) Δ Γ Α (by lcv_close) (by lcv_close) hw hw' hcs hcs').1,
        .box rfl rfl (ih (by omega) Δ Γ Α (by lcv_close) (by lcv_close) hw hw' hcs hcs').2⟩
  | @adt v w T T_d αs vs ws he₀ he₁ hd hlen hs ih =>
      subst he₀; subst he₁
      intro hN Δ Γ Α hlc hlc' hw hw' hcs hcs'
      have hwfV := Value.WellFormed.iff_closed_L.mpr ⟨hlc, hw, hcs⟩
      have hwfW := Value.WellFormed.iff_closed_L.mpr ⟨hlc', hw', hcs'⟩
      simp only [Value.nodes] at hN
      have hb : ∀ i (hi : i < vs.length), vs[i].nodes ≤ N := fun i hi => by
        have := Values.nodes_getElem_le vs i hi
        omega
      simp only [Value.ClosedIn] at hlc
      rw [← LftVar.map_ofOpt_toFree?_of_closed hlc.1]
      unfold_wfr hw hw'
      simp only [Value.WellFormedCS.adt_iff] at hcs hcs'
      have hv : ∀ i (hi : i < vs.length), ∀ p,
          SubtypeV D Δ Γ p vs[i] ws[i] := by
        intro i hi p
        have hh := ih i hi (hb i hi) Δ Γ ∅ (by lcv_close) (by lcv_close)
          (hw.2 _ (List.getElem_mem hi)) (hw'.2 _ (List.getElem_mem (by omega)))
          (hcs.2 _ (List.getElem_mem hi)) (hcs'.2 _ (List.getElem_mem (by omega)))
        cases p with
        | covariant => exact .covariant hh.1
        | contravariant => exact .contravariant hh.2
        | invariant => exact .invariant hh.1 hh.2
      have hl : ∀ p α, LftComp Γ p α α := by
        intro p α
        cases p with
        | covariant => exact .refl rfl
        | contravariant => exact .refl rfl
        | invariant => exact ⟨.refl rfl, .refl rfl⟩
      have hcall : ∀ j (hj : j < vs.length), T_d.callable[j]? = some true →
          vs[j].Callable D Δ ∧ ws[j].Callable D Δ := by
        intro j hj hcj
        have hcs₀ := (hcs.1 T_d hd j hj hcj)
        exact ⟨hcs₀, ((hs j hj).callableShape).1 hcs₀⟩
      constructor
      · exact .adt rfl rfl hd rfl (fun i hi => hl _ _)
          hlen (fun i hi => hv i hi _)
          (fun j hj => (Value.WellFormed.adt_iff.mp hwfW).2.1 _ (List.getElem_mem hj)) hcall
      · refine Subtype.adt rfl rfl hd rfl (fun i hi => hl _ _) hlen.symm ?_
          (fun j hj => (Value.WellFormed.adt_iff.mp hwfV).2.1 _ (List.getElem_mem hj))
          (Value.Callable.adtArgs_symm hlen hcall)
        intro i hi
        have hh := ih i (by omega) (hb i (by omega)) Δ Γ ∅
          (by lcv_close) (by lcv_close)
          (hw.2 _ (List.getElem_mem (by omega))) (hw'.2 _ (List.getElem_mem hi))
          (hcs.2 _ (List.getElem_mem (by omega))) (hcs'.2 _ (List.getElem_mem (by omega)))
        cases T_d.tyVarVariance i with
        | covariant => exact .covariant hh.2
        | contravariant => exact .contravariant hh.1
        | invariant => exact .invariant hh.2 hh.1
  | @cons v w T n ts us vs ws he₀ he₁ hlent ht hlenv hv ih =>
      subst he₀; subst he₁
      intro hN Δ Γ Α hlc hlc' hw hw' hcs hcs'
      have hwfV := Value.WellFormed.iff_closed_L.mpr ⟨hlc, hw, hcs⟩
      have hwfW := Value.WellFormed.iff_closed_L.mpr ⟨hlc', hw', hcs'⟩
      simp only [Value.nodes] at hN
      have hb : ∀ i (hi : i < vs.length), vs[i].nodes ≤ N := fun i hi => by
        have := Values.nodes_getElem_le vs i hi
        omega
      simp only [Value.ClosedIn] at hlc
      unfold_wfr hw hw'
      simp only [Value.WellFormedCS.cons_iff] at hcs hcs'
      constructor
      · refine .cons rfl rfl hlent ht
          (fun j hj => (Value.WellFormed.cons_iff.mp hwfW).1 _ (List.getElem_mem hj)) hlenv ?_
        intro i hi
        exact (ih i hi (hb i hi) Δ Γ Α (by lcv_close) (by lcv_close)
          (hw.2.2 _ (List.getElem_mem hi)) (hw'.2.2 _ (List.getElem_mem (by omega)))
          (hcs.2 _ (List.getElem_mem hi)) (hcs'.2 _ (List.getElem_mem (by omega)))).1
      · refine .cons rfl rfl hlent.symm
          (fun i hi => (ht i (by omega)).symm)
          (fun j hj => (Value.WellFormed.cons_iff.mp hwfV).1 _ (List.getElem_mem hj)) hlenv.symm ?_
        intro i hi
        exact (ih i (by omega) (hb i (by omega)) Δ Γ Α
          (by lcv_close) (by lcv_close)
          (hw.2.2 _ (List.getElem_mem (by omega))) (hw'.2.2 _ (List.getElem_mem hi))
          (hcs.2 _ (List.getElem_mem (by omega))) (hcs'.2 _ (List.getElem_mem (by omega)))).2
  | bot he₀ he₁ hc =>
      subst he₀; subst he₁
      intro _ Δ Γ Α hlc hlc' hw hw' hcs hcs'
      have hwfV := Value.WellFormed.iff_closed_L.mpr ⟨hlc, hw, hcs⟩
      have hwfW := Value.WellFormed.iff_closed_L.mpr ⟨hlc', hw', hcs'⟩
      exact ⟨.bot rfl rfl (.bot rfl) (.symm (.bot rfl hc)) (Value.WellFormed.bot_iff.mp hwfW),
        .bot rfl rfl (.bot rfl) (.symm (.bot rfl hc.symm)) (Value.WellFormed.bot_iff.mp hwfV)⟩
  | @fnPtr v w n C τs τs' τ τ' he₀ he₁ hlen hs hτ =>
      subst he₀; subst he₁
      intro hN Δ Γ Α hlc hlc' hw hw' hcs hcs'
      have hwfV : (Value.fnPtr n C τs τ).WellFormed D Δ :=
        Value.WellFormed.iff_closed_L.mpr ⟨hlc, hw, hcs⟩
      have hwfW : (Value.fnPtr n C τs' τ').WellFormed D Δ :=
        Value.WellFormed.iff_closed_L.mpr ⟨hlc', hw', hcs'⟩
      simp only [Value.nodes] at hN
      obtain ⟨γ, hγ⟩ := Infinite.exists_notMem_finset (Γ.lifetimes ∪
        (Value.fnPtr n C τs τ).allLifetimes ∪ (Value.fnPtr n C τs' τ').allLifetimes)
      have hγ' : γ ∉ Γ.lifetimes ∪ (Value.fnPtr n C τs' τ').allLifetimes ∪
          (Value.fnPtr n C τs τ).allLifetimes := by
        simp only [Finset.mem_union, not_or] at hγ ⊢
        exact ⟨⟨hγ.1.1, hγ.2⟩, hγ.1.2⟩
      set g := Γ.substDead γ with hg
      have hLE := (Value.LayoutEquivalent.fnPtr rfl rfl hlen hs hτ).mapOptLifetimes hD g
        hlc hlc' hw hw'
      simp only [Value.mapOptLifetimes] at hLE
      obtain ⟨hlenm, hsm, hτm⟩ := Value.LayoutEquivalent.fnPtr_inv hLE
      have hwm := (Value.WellFormedL.mapOptLifetimes_iff hD _ g hlc).mpr hw
      have hwm' := (Value.WellFormedL.mapOptLifetimes_iff hD _ g hlc').mpr hw'
      have hlcm := (Value.closedIn_mapOptLifetimes_iff g _).mpr hlc
      have hlcm' := (Value.closedIn_mapOptLifetimes_iff g _).mpr hlc'
      simp only [Value.mapOptLifetimes] at hwm hwm' hlcm hlcm'
      obtain ⟨βs, hlenβ, hnd, hfr⟩ := Lifetime.exists_fresh_list
        ((Γ.freshBelow γ).lifetimes ∪ (Value.fnPtr n C τs τ).allLifetimes ∪
          (Value.fnPtr n C τs' τ').allLifetimes) n
      have hmk : ∀ Y : Finset Lifetime, (∀ x ∈ Y, x ∈ (Γ.freshBelow γ).lifetimes ∪
          (Value.fnPtr n C τs τ).allLifetimes ∪ (Value.fnPtr n C τs' τ').allLifetimes) →
          Fresh n βs Y := by
        intro Y hY
        refine ⟨hlenβ, hnd, ?_⟩
        ext x
        simp only [Finset.mem_inter, List.mem_toFinset, Finset.notMem_empty, iff_false, not_and]
        exact fun hx hxY => hfr x hx (hY x hxY)
      have hβ' : (βs.map some).length = n := by rw [List.length_map]; exact hlenβ
      have hwβ := (Value.WellFormedL.fnPtr_iff_at hD βs hlenβ hlcm).mp hwm
      have hwβ' := (Value.WellFormedL.fnPtr_iff_at hD βs hlenβ hlcm').mp hwm'
      have hcsm := Value.WellFormedCS.mapOpt _ g hcs
      simp only [Value.mapOptLifetimes, Value.WellFormedCS.fnPtr_iff] at hcsm
      have hcsβ := hcsm.2 βs hlenβ
      have hcsm' := Value.WellFormedCS.mapOpt _ g hcs'
      simp only [Value.mapOptLifetimes, Value.WellFormedCS.fnPtr_iff] at hcsm'
      have hcsβ' := hcsm'.2 βs hlenβ
      have hrec : ∀ a b : Value,
          LayoutEquivalent D (a.openBody (βs.map some)) (b.openBody (βs.map some)) →
          a.nodes < N → a.ClosedIn [n] → b.ClosedIn [n] →
          (a.openBody (βs.map some)).WellFormedL D Δ →
          (b.openBody (βs.map some)).WellFormedL D Δ →
          (a.openBody (βs.map some)).WellFormedCS D Δ →
          (b.openBody (βs.map some)).WellFormedCS D Δ → ∀ (Γ' : LftCtx) (Α' : LftSet),
          Subtype D Δ Γ' Α' (a.openBody (βs.map some)) (b.openBody (βs.map some)) ∧
            Subtype D Δ Γ' Α' (b.openBody (βs.map some)) (a.openBody (βs.map some)) := by
        intro a b hab ha hlca hlcb hwa hwb hcsa hcsb Γ' Α'
        exact IH (a.openBody (βs.map some)) (b.openBody (βs.map some))
          (by rw [Value.openBody, Value.nodes_openLft]; exact ha) hab Δ Γ' Α'
          (Value.LC_openLft hβ' _ [] hlca) (Value.LC_openLft hβ' _ [] hlcb) hwa hwb hcsa hcsb
      simp only [Value.ClosedIn] at hlcm hlcm'
      have hlcs := Values.LC_iff.mp hlcm.2.1
      have hlcs' := Values.LC_iff.mp hlcm'.2.1
      have hb : ∀ i (hi : i < (τs.map (Value.mapOptLifetimes g)).length),
          (τs.map (Value.mapOptLifetimes g))[i].nodes < N := fun i hi => by
        have hi' : i < τs.length := by simpa only [List.length_map] using hi
        have := Values.nodes_getElem_le τs i hi'
        rw [List.getElem_map, Value.nodes_mapOptLifetimes]
        omega
      have hbτ : (τ.mapOptLifetimes g).nodes < N := by
        rw [Value.nodes_mapOptLifetimes]; omega
      have hsat := LftCtx.extend_satisfiesList_self (Γ.freshBelow γ) βs
        (LftVarConstraint.openFree (βs.map some) (LftVarConstraint.mapFree g C))
      have hcomp : ∀ k (hk : k < (τs.map (Value.mapOptLifetimes g)).length),
          ∀ (Γ' : LftCtx) (Α' : LftSet),
          Subtype D Δ Γ' Α' ((τs.map (Value.mapOptLifetimes g))[k].openBody (βs.map some))
              ((τs'.map (Value.mapOptLifetimes g))[k].openBody (βs.map some)) ∧
            Subtype D Δ Γ' Α' ((τs'.map (Value.mapOptLifetimes g))[k].openBody (βs.map some))
              ((τs.map (Value.mapOptLifetimes g))[k].openBody (βs.map some)) :=
        fun k hk Γ' Α' =>
        hrec _ _ (hsm βs hlenβ k hk) (hb k hk) (hlcs _ (List.getElem_mem hk))
          (hlcs' _ (List.getElem_mem (hlenm ▸ hk)))
          (hwβ.2.1 _ (List.getElem_mem hk)) (hwβ'.2.1 _ (List.getElem_mem (hlenm ▸ hk)))
          (hcsβ.1 _ (List.getElem_mem hk)) (hcsβ'.1 _ (List.getElem_mem (hlenm ▸ hk))) Γ' Α'
      have hret := hrec _ _ (hτm βs hlenβ) hbτ hlcm.2.2 hlcm'.2.2 hwβ.2.2 hwβ'.2.2 hcsβ.2 hcsβ'.2
      have hcs : (Value.fnPtr n C τs τ).Callable D Δ ∧
          (Value.fnPtr n C τs' τ').Callable D Δ := by
        have hcs₀ := ((Value.WellFormedCS.fnPtr_iff.mp hcs).1)
        exact ⟨hcs₀, ((Value.LayoutEquivalent.fnPtr rfl rfl hlen hs hτ).callableShape).1 hcs₀⟩
      constructor
      · exact .fnPtr (βs := βs) hcs.1 hcs.2 hwfW hγ rfl (by simp only [Value.mapOptLifetimes, hg])
          (by simp only [Value.mapOptLifetimes, hg]) hlenm (hmk _ (fun x hx => hx)) hwβ.1 rfl
          hwβ.1 hsat (fun k hk => (hcomp k hk _ ∅).2) (hret _ ∅).1
      · refine .fnPtr (βs := βs) hcs.2 hcs.1 hwfV hγ' rfl (by simp only [Value.mapOptLifetimes, hg])
          (by simp only [Value.mapOptLifetimes, hg]) hlenm.symm (hmk _ (fun x hx => ?_)) hwβ.1 rfl
          hwβ.1 hsat (fun k hk => (hcomp k (hlenm ▸ hk) _ ∅).1) (hret _ ∅).2
        simp only [Finset.mem_union] at hx ⊢
        rcases hx with (hx | hx) | hx
        · exact Or.inl (Or.inl hx)
        · exact Or.inr hx
        · exact Or.inl (Or.inr hx)
  | ifThenElse he₀ he₁ h₀ h₁ ih₀ ih₁ =>
      subst he₀; subst he₁
      intro hN Δ Γ Α hlc hlc' hw hw' hcs hcs'
      simp only [Value.nodes] at hN
      simp only [Value.ClosedIn] at hlc
      unfold_wfr hw hw'
      simp only [Value.WellFormedCS.ifThenElse_iff] at hcs hcs'
      have hh₀ := ih₀ (by omega) Δ Γ Α (by lcv_close) (by lcv_close) hw.2.1 hw'.2.1 hcs.1 hcs'.1
      have hh₁ := ih₁ (by omega) Δ Γ Α (by lcv_close) (by lcv_close) hw.2.2 hw'.2.2 hcs.2 hcs'.2
      exact ⟨.ifThenElse rfl rfl hh₀.1 hh₁.1,
        .ifThenElse rfl rfl hh₀.2 hh₁.2⟩

/-- Layout-equivalent values are subtypes of each other in both directions, in any
    context, when both satisfy the `callable` part of well-formedness
    (`Value.WellFormedCS`; the rules require their annotations and the targets of their
    contravariant premises to be well formed).
    Only closedness outside the layout annotations is needed otherwise. -/
theorem Value.LayoutEquivalent.subtypeRecCS {D : DeclCtx} {v w : Value}
    (hD : D.WellFormed) (h : LayoutEquivalent D v w) :
    ∀ (Δ : TyVarCtx) (Γ : LftCtx) (Α : LftSet),
      v.ClosedIn [] → w.ClosedIn [] → v.WellFormedL D Δ → w.WellFormedL D Δ →
      v.WellFormedCS D Δ → w.WellFormedCS D Δ → Subtype D Δ Γ Α v w ∧ Subtype D Δ Γ Α w v := by
  have key : ∀ N (v w : Value), v.nodes < N → LayoutEquivalent D v w →
      ∀ (Δ : TyVarCtx) (Γ : LftCtx) (Α : LftSet),
        v.ClosedIn [] → w.ClosedIn [] → v.WellFormedL D Δ → w.WellFormedL D Δ →
        v.WellFormedCS D Δ → w.WellFormedCS D Δ → Subtype D Δ Γ Α v w ∧ Subtype D Δ Γ Α w v := by
    intro N
    induction N with
    | zero => exact fun v _ hv => absurd hv (Nat.not_lt_zero _)
    | succ N ihN =>
        intro v w hv h
        exact subtypeRec_aux hD N ihN h (by omega)
  exact key _ v w (Nat.lt_succ_self _) h

/-- `Value.LayoutEquivalent.subtypeRecCS` without the `callable` part of
    well-formedness, for the callers in the lifetime-insensitive (`WellFormedL`) world.

    GAMMA-TODO(LayoutEq-callable): FALSE in general without `v.WellFormedCS D Δ` and
    `w.WellFormedCS D Δ` (since round 3 the annotations of both sides must be well formed,
    e.g. `⊥ fn(u32)` and `⊥ fn(⊥ u32)` are layout equivalent but not subtypes): two
    layout variants of a function pointer that is not `callable`, or of a
    `Callable`-marked ADT argument that is not, are not subtypes (Subtype-FnPtr and
    Subtype-Adt need `callable`, Refl needs equality), e.g. `fn(⊥ u32)` against the same pointer with
    another `⊥` annotation (machine-checked for the ADT form: `Tests/GammaCallableGaps.lean`,
    `layoutEq_inconsistent`). Callers with full `well_formed` use `subtypeRecCS`/`subtype`
    and compatibility no longer goes through subtyping (`shape_eq`). The
    remaining callers only carry `WellFormedL` (Session 15 list in `reports/gamma-wp3.md`):
    lifetime-context transport (`HR/LayoutRename` `Subtype/SharedSubtype/Forgettable.keep`,
    used by `FreshBelowExtend`), namespace renaming (`ExpandSubtyping`, `SymbolsSubtyping`
    field bridges, LLBCα `ExpandTyping`), `subtypeV`,
    `forgettableV`, `Env.LayoutEquivalent.subtype_leftV` and the call simulation. Each needs
    `WellFormedCS` of its source, which the `WellFormedL` recursions do not carry (and whose
    preservation along subtyping holds forwards only). -/
theorem Value.LayoutEquivalent.subtypeRecV {D : DeclCtx} {v w : Value}
    (hD : D.WellFormed) (h : LayoutEquivalent D v w) :
    ∀ (Δ : TyVarCtx) (Γ : LftCtx) (Α : LftSet),
      v.ClosedIn [] → w.ClosedIn [] → v.WellFormedL D Δ → w.WellFormedL D Δ →
      Subtype D Δ Γ Α v w ∧ Subtype D Δ Γ Α w v :=
  fun Δ Γ Α hlc hlc' hv hw => h.subtypeRecCS hD Δ Γ Α hlc hlc' hv hw sorry sorry

theorem Value.LayoutEquivalent.subtypeRec {D : DeclCtx} {v w : Value}
    (hD : D.WellFormed) (h : LayoutEquivalent D v w) (Δ : TyVarCtx) (Γ : LftCtx)
    (Α : LftSet) (hlc : v.ClosedIn []) (hlc' : w.ClosedIn []) (hv : v.WellFormedL D Δ)
    (hw : w.WellFormedL D Δ) :
    Subtype D Δ Γ Α v w ∧ Subtype D Δ Γ Α w v :=
  h.subtypeRecV hD Δ Γ Α hlc hlc' hv hw

theorem Value.LayoutEquivalent.subtype {D : DeclCtx} {v w : Value}
    (hD : D.WellFormed) (h : LayoutEquivalent D v w) (Δ : TyVarCtx) (Γ : LftCtx)
    (Α : LftSet) (hv : v.WellFormed D Δ) (hw : w.WellFormed D Δ) :
    Subtype D Δ Γ Α v w ∧ Subtype D Δ Γ Α w v :=
  h.subtypeRecCS hD Δ Γ Α hv.closed hw.closed hv.toL hw.toL hv.toCS hw.toCS

/-- **Layout equivalence relates closed values to closed values**: it only
    changes layout annotations, up to compatibility (`Compat.closed_iff`). -/
theorem Value.LayoutEquivalent.closed_iff {D : DeclCtx} (hD : D.WellFormed) {v w : Value}
    (h : LayoutEquivalent D v w) : v.Closed ↔ w.Closed := by
  have hlist : ∀ {A : List Nat} {vs ws : List Value} (hlen : vs.length = ws.length),
      (∀ i (hi : i < vs.length), (vs[i].ClosedIn A ↔ (ws[i]'(hlen ▸ hi)).ClosedIn A)) →
      (Values.ClosedIn A vs ↔ Values.ClosedIn A ws) := by
    intro A vs ws hlen hi
    simp only [Values.LC_iff, List.forall_mem_iff_forall_getElem]
    constructor
    · intro hc i hi'
      exact (hi i (by omega)).mp (hc i (by omega))
    · intro hc i hi'
      exact (hi i hi').mpr (hc i (by omega))
  have key : ∀ N (v w : Value), v.nodes < N → LayoutEquivalent D v w →
      (v.Closed ↔ w.Closed) := by
    intro N
    induction N with
    | zero => exact fun v _ hv => absurd hv (Nat.not_lt_zero _)
    | succ N ihN =>
        intro v w hN h
        have hsub : ∀ {a b : Value}, a.nodes < N → LayoutEquivalent D a b →
            (a.Closed ↔ b.Closed) := fun ha hab => ihN _ _ ha hab
        cases h with
        | refl he => subst he; exact Iff.rfl
        | tuple he₀ he₁ hlen hs =>
            subst he₀ he₁
            simp only [Value.nodes] at hN
            exact hlist hlen fun i hi =>
              hsub (by have := Values.nodes_getElem_le _ i hi; omega) (hs i hi)
        | mutBorrow he₀ he₁ hp hc =>
            subst he₀ he₁
            simp only [Value.nodes] at hN
            exact and_congr Iff.rfl (and_congr (hsub (by omega) hp) (hsub (by omega) hc))
        | shrBorrow he₀ he₁ ha =>
            subst he₀ he₁
            simp only [Value.nodes] at hN
            exact and_congr Iff.rfl (hsub (by omega) ha)
        | mutLoan he₀ he₁ ha =>
            subst he₀ he₁
            simp only [Value.nodes] at hN
            exact and_congr Iff.rfl (hsub (by omega) ha)
        | shrLoan he₀ he₁ ha =>
            subst he₀ he₁
            simp only [Value.nodes] at hN
            exact and_congr Iff.rfl (hsub (by omega) ha)
        | resBorrow he₀ he₁ hp hf =>
            subst he₀ he₁
            simp only [Value.nodes] at hN
            exact and_congr Iff.rfl (and_congr (hsub (by omega) hp)
              (and_congr Iff.rfl (hsub (by omega) hf)))
        | resLoan he₀ he₁ hp hc hf =>
            subst he₀ he₁
            simp only [Value.nodes] at hN
            exact and_congr Iff.rfl (and_congr (hsub (by omega) hp) (and_congr (hsub (by omega) hc)
              (and_congr Iff.rfl (hsub (by omega) hf))))
        | box he₀ he₁ ha =>
            subst he₀ he₁
            simp only [Value.nodes] at hN
            exact (hsub (by omega) ha :)
        | adt he₀ he₁ _ hlen hs =>
            subst he₀ he₁
            simp only [Value.nodes] at hN
            exact and_congr Iff.rfl (hlist hlen fun i hi =>
              hsub (by have := Values.nodes_getElem_le _ i hi; omega) (hs i hi))
        | cons he₀ he₁ hlenτ hτ hlen hs =>
            subst he₀ he₁
            simp only [Value.nodes] at hN
            exact and_congr (hlist hlenτ fun i hi => Compat.closed_iff hD (hτ i hi))
              (hlist hlen fun i hi =>
                hsub (by have := Values.nodes_getElem_le _ i hi; omega) (hs i hi))
        | bot he₀ he₁ hc =>
            subst he₀ he₁
            exact (Compat.closed_iff hD hc :)
        | @fnPtr _ _ n C τs τs' τ τ' he₀ he₁ hlen hs hτ =>
            subst he₀ he₁
            simp only [Value.nodes] at hN
            have hγ : (List.replicate n Lifetime.static).length = n := List.length_replicate
            have hopen : ∀ {a b : Value}, a.nodes < N →
                LayoutEquivalent D (a.openBody ((List.replicate n Lifetime.static).map some))
                  (b.openBody ((List.replicate n Lifetime.static).map some)) →
                (a.ClosedIn [n] ↔ b.ClosedIn [n]) := by
              intro a b ha hab
              have hn : (a.openBody ((List.replicate n Lifetime.static).map some)).nodes < N := by
                rw [Value.openBody, Value.nodes_openLft]; exact ha
              exact (Value.closedIn_iff_openBody hγ _).trans
                ((ihN _ _ hn hab).trans (Value.closedIn_iff_openBody hγ _).symm)
            exact and_congr Iff.rfl (and_congr (hlist hlen fun i hi =>
              hopen (by have := Values.nodes_getElem_le _ i hi; omega) (hs _ hγ i hi))
              (hopen (by omega) (hτ _ hγ)))
        | ifThenElse he₀ he₁ h₀ h₁ =>
            subst he₀ he₁
            simp only [Value.nodes] at hN
            exact and_congr (hsub (by omega) h₀) (hsub (by omega) h₁)
  exact key _ v w (Nat.lt_succ_self _) h

theorem Values.foldl_union_congr {τs : List Value} {g g' : Value → Finset SymbolId}
    (h : ∀ τ ∈ τs, g τ = g' τ) (init : Finset SymbolId) :
    τs.foldl (fun acc τ => acc ∪ g τ) init = τs.foldl (fun acc τ => acc ∪ g' τ) init := by
  induction τs generalizing init with
  | nil => rfl
  | cons x xs ih =>
      simp only [List.foldl_cons]
      rw [h x (List.mem_cons_self ..)]
      exact ih (fun τ hτ => h τ (List.mem_cons_of_mem _ hτ)) _

/-- Opening a binder does not change the symbols of a value. -/
theorem Value.symbols_openLft (βs : List (Option Lifetime)) (τ : Value) :
    ∀ k, (τ.openLft k βs).symbols = τ.symbols := by
  induction τ using Value.induct with
  | lit | var | symbolic => intro k; simp only [Value.openLft, Value.symbols]
  | bot τ _ => intro k; simp only [Value.openLft, Value.symbols]
  | tuple τs ih =>
      intro k
      simp only [Value.openLft, Value.symbols, List.foldl_map]
      exact Values.foldl_union_congr (fun τ hτ => ih τ hτ k) ∅
  | adt T αs τs ih =>
      intro k
      simp only [Value.openLft, Value.symbols, List.foldl_map]
      exact Values.foldl_union_congr (fun τ hτ => ih τ hτ k) ∅
  | cons T n τs υs _ ihυ =>
      intro k
      simp only [Value.openLft, Value.symbols, List.foldl_map]
      exact Values.foldl_union_congr (fun τ hτ => ihυ τ hτ k) ∅
  | mutBorrow α p c ihp ihc => intro k; simp only [Value.openLft, Value.symbols, ihp, ihc]
  | shrBorrow α τ ih => intro k; simp only [Value.openLft, Value.symbols, ih]
  | mutLoan α τ ih => intro k; simp only [Value.openLft, Value.symbols, ih]
  | shrLoan α τ ih => intro k; simp only [Value.openLft, Value.symbols, ih]
  | box τ ih => intro k; simp only [Value.openLft, Value.symbols, ih]
  | resBorrow α p β f ihp ihf => intro k; simp only [Value.openLft, Value.symbols, ihp, ihf]
  | resLoan α p c β f ihp ihc ihf =>
      intro k; simp only [Value.openLft, Value.symbols, ihp, ihc, ihf]
  | fnPtr n C τs τ ihs ih =>
      intro k
      simp only [Value.openLft, Value.symbols, List.foldl_map, ih]
      rw [Values.foldl_union_congr (fun τ hτ => ihs τ hτ (k + 1)) ∅]
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ => intro k; simp only [Value.openLft, Value.symbols, ih₀, ih₁]

end BorrowCheck.BC
