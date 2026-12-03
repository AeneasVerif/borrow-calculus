/-
  BorrowCheck.BC.Proofs.LayoutEquivalentSubtyping — values differing only in
  their layout annotations (`Ty.LayoutEquivalent`), and their subtyping in
  both directions when the source is closed outside its layout annotations.
-/
module

public import BorrowCheck.BC.Proofs.Symbols
public import BorrowCheck.BC.Proofs.SymbolsCompat
public import BorrowCheck.BC.Proofs.SubstDecl
public import BorrowCheck.BC.Proofs.FnPtrSame
public import BorrowCheck.BC.Proofs.HR.LCv
public import BorrowCheck.BC.Proofs.HR.Open
public import BorrowCheck.BC.Proofs.OpenMap
public import BorrowCheck.BC.Proofs.SubstDeclOpen
public import BorrowCheck.BC.Proofs.Basic

@[expose] public section

namespace BorrowCheck.BC

/-- Unfold the recursive well-formedness of a value at its head constructor. -/
local macro "unfold_wfr" hs:(ppSpace colGt ident)+ : tactic =>
  `(tactic| simp only [Ty.WellFormedL.tuple_iff, Ty.WellFormedL.mutBorrow_iff,
    Ty.WellFormedL.shrBorrow_iff, Ty.WellFormedL.mutLoan_iff,
    Ty.WellFormedL.shrLoan_iff, Ty.WellFormedL.box_iff,
    Ty.WellFormedL.resLoan_iff, Ty.WellFormedL.resBorrow_iff,
    Ty.WellFormedL.bot_iff, Ty.WellFormedL.ifThenElse_iff,
    Ty.WellFormedL.adt_iff, Ty.WellFormedL.cons_iff] at $hs*)

/- This proof-only relation changes layout annotations without changing semantic
   symbolic ids, guards, lifetimes, or constructor selections. -/
inductive Ty.LayoutEquivalent (D : DeclCtx) : Ty → Ty → Prop where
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
        LayoutEquivalent D (τs[i].open (βs.map some)) (τs'[i].open (βs.map some))) →
      (∀ βs : List Lifetime, βs.length = n →
        LayoutEquivalent D (τ.open (βs.map some)) (τ'.open (βs.map some))) →
      LayoutEquivalent D v w
  | ifThenElse {v w s v₀ v₁ w₀ w₁} :
      v = .ifThenElse s v₀ v₁ → w = .ifThenElse s w₀ w₁ →
      LayoutEquivalent D v₀ w₀ → LayoutEquivalent D v₁ w₁ →
      LayoutEquivalent D v w
  | variants {v w T τs τs' V V'} :
      v = .variants T τs V → w = .variants T τs' V' →
      (hlenτ : τs.length = τs'.length) →
      (∀ i (hi : i < τs.length), Compat D τs[i] τs'[i]) →
      V.length = V'.length →
      (∀ n, Variants.lookup V n = none ↔ Variants.lookup V' n = none) →
      (∀ n υs υs', Variants.lookup V n = some υs → Variants.lookup V' n = some υs' →
        υs.length = υs'.length) →
      (∀ n υs υs', Variants.lookup V n = some υs → Variants.lookup V' n = some υs' →
        ∀ k (hk : k < υs.length) (hk' : k < υs'.length), LayoutEquivalent D υs[k] υs'[k]) →
      LayoutEquivalent D v w

/-- `Ty.LayoutEquivalent.variants` between two sets of variants mapped by the same
    function. -/
theorem Ty.LayoutEquivalent.variants_map {D : DeclCtx} {T : String} {τs τs' : List Ty}
    {V V' : List (Option (List Ty))} (f : Ty → Ty)
    (hlenτ : τs.length = τs'.length)
    (hτ : ∀ i (hi : i < τs.length), Compat D (f τs[i]) (f τs'[i]))
    (hV : V.length = V'.length)
    (hnone : ∀ n, Variants.lookup V n = none ↔ Variants.lookup V' n = none)
    (hlenυ : ∀ n υs υs', Variants.lookup V n = some υs → Variants.lookup V' n = some υs' →
      υs.length = υs'.length)
    (h : ∀ n υs υs', Variants.lookup V n = some υs → Variants.lookup V' n = some υs' →
      ∀ k (hk : k < υs.length) (hk' : k < υs'.length),
        Ty.LayoutEquivalent D (f υs[k]) (f υs'[k])) :
    Ty.LayoutEquivalent D (.variants T (τs.map f) (V.map (Option.map (List.map f))))
      (.variants T (τs'.map f) (V'.map (Option.map (List.map f)))) := by
  refine .variants rfl rfl (by simpa using hlenτ) (fun i hi => ?_) (by simpa using hV)
    (fun n => by
      rw [Variants.lookup_map_optMap_eq_none, Variants.lookup_map_optMap_eq_none]
      exact hnone n) ?_ ?_
  · simp only [List.getElem_map]
    exact hτ i (by simpa using hi)
  · intro n ws ws' hw hw'
    obtain ⟨υs, h₀, rfl⟩ := Variants.lookup_map_optMap_eq_some.mp hw
    obtain ⟨υs', h₀', rfl⟩ := Variants.lookup_map_optMap_eq_some.mp hw'
    simpa using hlenυ n υs υs' h₀ h₀'
  · intro n ws ws' hw hw' k hk hk'
    obtain ⟨υs, h₀, rfl⟩ := Variants.lookup_map_optMap_eq_some.mp hw
    obtain ⟨υs', h₀', rfl⟩ := Variants.lookup_map_optMap_eq_some.mp hw'
    simp only [List.getElem_map]
    exact h n υs υs' h₀ h₀' k (by simpa using hk) (by simpa using hk')

/-- The field types of a variant have at most as many nodes as the set of variants. -/
theorem Variants.nodes_le_of_mem :
    ∀ {V : List (Option (List Ty))} {υs : List Ty}, some υs ∈ V →
      Tys.nodes υs ≤ Variants.nodes V
  | [], _, h => by simp at h
  | _ :: _, _, h => by
      simp only [Variants.nodes]
      rcases List.mem_cons.mp h with h | h
      · subst h
        simp only [OptTys.nodes]
        omega
      · have := Variants.nodes_le_of_mem h
        omega

/-- Opening a binder fixes a closed lifetime. -/
private theorem LftVar.bind_openLft_of_closed {y : Option LftVar} (h : LftVar.ClosedIn [] y)
    (j : Nat) (a : List (Option Lifetime)) : y.bind (LftVar.open a j) = y := by
  rcases y with _ | ⟨γ⟩ | ⟨d, i⟩
  · rfl
  · rfl
  · simp [LftVar.ClosedIn] at h

/-- Opening a binder keeps closed constraints closed after opening an inner one. -/
private theorem LftVarConstraint.closed_openBody_openLft {γs : List (Option Lifetime)}
    {C : List LftVarConstraint} (h : LftVarConstraint.Closed (LftVarConstraint.open γs 0 C))
    (k : Nat) (βs : List (Option Lifetime)) :
    LftVarConstraint.Closed
      (LftVarConstraint.open γs 0 (LftVarConstraint.open βs (k + 1) C)) := by
  intro c hc
  simp only [LftVarConstraint.open, List.map_map,
    List.mem_map, Function.comp_apply] at hc
  obtain ⟨c₀, hc₀, rfl⟩ := hc
  have h₀ := h ⟨c₀.shorter.bind (LftVar.open γs 0), c₀.longer.bind (LftVar.open γs 0)⟩
    (by
      simp only [LftVarConstraint.open, List.mem_map]
      exact ⟨c₀, hc₀, rfl⟩)
  simp only at h₀ ⊢
  rw [LftVar.openLft_comm (by omega : k + 1 ≠ 0), LftVar.openLft_comm (by omega : k + 1 ≠ 0),
    LftVar.bind_openLft_of_closed h₀.1, LftVar.bind_openLft_of_closed h₀.2]
  exact h₀

private theorem TypeDecl.ctor_fields_closed {D : DeclCtx} (hD : D.WellFormed)
    {T : String} {T_d : TypeDecl} (hd : D.HasTypeDecl T T_d) (n : Nat)
    {f : Ty} (hf : f ∈ (T_d.ctor n).types) : f.Closed := by
  have hctor : T_d.ctor n ∈ T_d.constructors := by
    simp only [TypeDecl.ctor] at hf ⊢
    cases hn : T_d.constructors[n]? with
    | none => rw [hn] at hf; simp at hf
    | some Ctor => simpa using List.mem_of_getElem? hn
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hf
  exact ((hD.typeDecl hd).2.1.types hctor i hi).closed

/-- The field types of a declared constructor commute with opening a binder. -/
theorem TypeDecl.openLft_fieldTypes {D : DeclCtx} (hD : D.WellFormed) {T : String}
    {T_d : TypeDecl} (hd : D.HasTypeDecl T T_d) (n : Nat) (αs : List (Option Lifetime))
    (τs : List Ty) (βs : List (Option Lifetime)) (k : Nat) :
    (T_d.fieldTypes n αs τs).map (Ty.open βs k) =
      T_d.fieldTypes n αs (τs.map (Ty.open βs k)) := by
  simp only [TypeDecl.fieldTypes_eq_substDecl, List.map_map]
  refine List.map_congr_left (fun f hf => ?_)
  simp only [Function.comp_apply]
  rw [Ty.openLft_substDecl T_d βs f [] k _ τs (TypeDecl.ctor_fields_closed hD hd n hf)
    (Nat.zero_le k), LftVar.map_bind_openLft_map_ofOpt]

/-- Compatibility is preserved by opening a binder. -/
theorem Compat.openLft' {D : DeclCtx} (hD : D.WellFormed) {a b : Ty} (h : Compat D a b) :
    ∀ (k : Nat) (βs : List (Option Lifetime)), Compat D (a.open βs k) (b.open βs k) := by
  induction h with
  | refl he => subst he; intro k βs; exact .refl
  | symm _ ih => intro k βs; exact (ih k βs).symm
  | trans _ _ ih₁ ih₂ => intro k βs; exact (ih₁ k βs).trans (ih₂ k βs)
  | tuple he₀ he₁ hlen _ ih =>
      subst he₀; subst he₁
      intro k βs
      simp only [Ty.open]
      refine .tuple rfl rfl (by simpa only [List.length_map] using hlen) (fun i hi => ?_)
      simp only [List.getElem_map]
      exact ih i (by simpa only [List.length_map] using hi) k βs
  | @literalValue _ _ lit he₀ he₁ =>
      subst he₀; subst he₁
      intro k βs
      cases lit with
      | bool b =>
          simp only [Ty.open, Literal.Val.toType]
          exact .literalValue (lit := .bool b) rfl rfl
      | int τ_int m =>
          simp only [Ty.open, Literal.Val.toType]
          exact .literalValue (lit := .int τ_int m) rfl rfl
  | mutBorrow he₀ he₁ _ _ ihp ihc =>
      subst he₀; subst he₁
      intro k βs
      simp only [Ty.open, LftVar.bind_openLft_monadLift, LftVar.bind_openLft_monadLift]
      exact .mutBorrow rfl rfl (ihp k βs) (ihc k βs)
  | shrBorrow he₀ he₁ _ ih =>
      subst he₀; subst he₁
      intro k βs
      simp only [Ty.open, LftVar.bind_openLft_monadLift, LftVar.bind_openLft_monadLift]
      exact .shrBorrow rfl rfl (ih k βs)
  | box he₀ he₁ _ ih =>
      subst he₀; subst he₁
      intro k βs
      simp only [Ty.open]
      exact .box rfl rfl (ih k βs)
  | mutLoan he₀ _ ih =>
      subst he₀
      intro k βs
      simp only [Ty.open, LftVar.bind_openLft_monadLift, LftVar.bind_openLft_monadLift]
      exact .mutLoan rfl (ih k βs)
  | shrLoan he₀ _ ih =>
      subst he₀
      intro k βs
      simp only [Ty.open, LftVar.bind_openLft_monadLift, LftVar.bind_openLft_monadLift]
      exact .shrLoan rfl (ih k βs)
  | resBorrow he₀ _ ih =>
      subst he₀
      intro k βs
      simp only [Ty.open, LftVar.bind_openLft_monadLift, LftVar.bind_openLft_monadLift]
      exact .resBorrow rfl (by simpa only [Ty.open, LftVar.bind_openLft_monadLift, LftVar.map_bind_openLft_map_ofOpt, LftVar.bind_openLft_monadLift, LftVar.map_bind_openLft_map_ofOpt] using ih k βs)
  | resLoan he₀ _ _ _ ih₁ ih₂ ih₃ =>
      subst he₀
      intro k βs
      simp only [Ty.open, LftVar.bind_openLft_monadLift, LftVar.bind_openLft_monadLift]
      exact .resLoan rfl (ih₁ k βs) (ih₂ k βs) (ih₃ k βs)
  | bot he₀ _ ih =>
      subst he₀
      intro k βs
      simp only [Ty.open]
      exact .bot rfl (ih k βs)
  | adt he₀ he₁ hlenα hlen _ ih =>
      subst he₀; subst he₁
      intro k βs
      simp only [Ty.open, LftVar.map_bind_openLft_map_ofOpt, LftVar.map_bind_openLft_map_ofOpt]
      refine .adt rfl rfl (by simpa only [List.length_map] using hlenα)
        (by simpa only [List.length_map] using hlen) (fun j hj => ?_)
      simp only [List.getElem_map]
      exact ih j (by simpa only [List.length_map] using hj) k βs
  | @consAdt _ _ T T_d n αs' τs τs' υs τf he₀ he₁ hd hlα hlenτ _ hn hf hlenυ _ iht ihυ
      harity =>
      subst he₀; subst he₁; subst hf
      intro k βs
      have hfo := TypeDecl.openLft_fieldTypes hD hd n αs' τs' βs k
      simp only [Ty.open, LftVar.map_bind_openLft_map_ofOpt, LftVar.map_bind_openLft_map_ofOpt]
      refine .consAdtOld rfl rfl hd (by simpa only [List.length_map] using hlα)
        (by simpa only [List.length_map] using hlenτ) (fun j hj => ?_) hn rfl ?_ (fun j hj => ?_)
        (by simpa using harity)
      · simp only [List.getElem_map]
        exact iht j (by simpa only [List.length_map] using hj) k βs
      · rw [← hfo, List.length_map, List.length_map]
        exact hlenυ
      · have hj' : j < υs.length := by simpa only [List.length_map] using hj
        have hj'' : j < (T_d.fieldTypes n αs' τs').length := hlenυ ▸ hj'
        have hget : (T_d.fieldTypes n αs'
            (τs'.map (Ty.open βs k)))[j]'(by rw [← hfo, List.length_map]; exact hj'') =
            (T_d.fieldTypes n αs' τs')[j].open βs k := by
          simp only [← hfo, List.getElem_map]
        rw [List.getElem_map, hget]
        exact ihυ j hj' k βs
  | @fnPtr _ _ _ _ _ _ τs _ _ _ _ _ he₀ he₁ hγ hγ' hlen hC hC' _ _ ihs ih =>
      subst he₀; subst he₁
      intro k βs
      simp only [Ty.open]
      refine .fnPtr rfl rfl hγ hγ' (by simpa only [List.length_map] using hlen)
        (LftVarConstraint.closed_openBody_openLft hC k βs)
        (LftVarConstraint.closed_openBody_openLft hC' k βs) (fun i hi => ?_) ?_
      · have hi' : i < τs.length := by simpa only [List.length_map] using hi
        simp only [List.getElem_map]
        rw [Ty.openLft_comm _ _ _ (by omega : k + 1 ≠ 0),
          Ty.openLft_comm _ _ _ (by omega : k + 1 ≠ 0)]
        exact ihs i hi' (k + 1) βs
      · rw [Ty.openLft_comm _ _ _ (by omega : k + 1 ≠ 0),
          Ty.openLft_comm _ _ _ (by omega : k + 1 ≠ 0)]
        exact ih (k + 1) βs
  | symbolic he₀ _ ih =>
      subst he₀
      intro k βs
      simp only [Ty.open]
      exact .symbolic rfl (by simpa only [Ty.open, LftVar.bind_openLft_monadLift, LftVar.map_bind_openLft_map_ofOpt, LftVar.bind_openLft_monadLift, LftVar.map_bind_openLft_map_ofOpt] using ih k βs)
  | ifThenElse he₀ _ _ ih₀ ih₁ =>
      subst he₀
      intro k βs
      simp only [Ty.open]
      exact .ifThenElse rfl (ih₀ k βs) (ih₁ k βs)
  | @variantsAdt _ _ T T_d αs' τs τs' V σ he₀ he₁ hd hlα hlenτ harity _ hV hne hσ hlenυ _ iht ihυ =>
      subst he₀; subst he₁; subst hσ
      intro k βs
      rw [Ty.open_variants]
      simp only [Ty.open, LftVar.map_bind_openLft_map_ofOpt]
      refine .variantsAdt rfl rfl hd (by simpa using hlα) (by simpa using hlenτ)
        (by simpa using harity) (fun j hj => ?_) (by simpa using hV)
        (Variants.exists_ne_none_map_optMap hne) rfl ?_ ?_
      · simp only [List.getElem_map]
        exact iht j (by simpa using hj) k βs
      · intro n υs hn
        obtain ⟨υs₀, h₀, rfl⟩ := Variants.lookup_map_optMap_eq_some.mp hn
        simpa using hlenυ n υs₀ h₀
      · intro n υs hn j hj hj'
        obtain ⟨υs₀, h₀, rfl⟩ := Variants.lookup_map_optMap_eq_some.mp hn
        have hfo := TypeDecl.openLft_fieldTypes hD hd n αs' τs' βs k
        have hkf : j < (T_d.fieldTypes n αs' τs').length := by
          simpa [TypeDecl.fieldTypes, Constructor.types] using hj'
        have hkf' : j < (T_d.fieldTypes n αs' (τs'.map (Ty.open βs k))).length := by
          simpa [TypeDecl.fieldTypes, Constructor.types] using hj'
        have hget : (T_d.fieldTypes n αs' (τs'.map (Ty.open βs k)))[j] =
            (T_d.fieldTypes n αs' τs')[j].open βs k := by
          simp only [← hfo, List.getElem_map]
        rw [← TypeDecl.getElem_fieldTypes hkf' hj', hget, TypeDecl.getElem_fieldTypes hkf hj']
        simp only [List.getElem_map]
        exact ihυ n υs₀ h₀ j (by simpa using hj) hj' k βs

/-- Layout equivalence is preserved by opening a binder. -/
theorem Ty.LayoutEquivalent.openLft' {D : DeclCtx} (hD : D.WellFormed) {v w : Ty}
    (h : LayoutEquivalent D v w) :
    ∀ (k : Nat) (βs : List (Option Lifetime)),
      LayoutEquivalent D (v.open βs k) (w.open βs k) := by
  induction h with
  | refl he => subst he; intro k βs; exact .refl rfl
  | tuple he₀ he₁ hlen _ ih =>
      subst he₀; subst he₁
      intro k βs
      simp only [Ty.open]
      refine .tuple rfl rfl (by simpa only [List.length_map] using hlen) (fun i hi => ?_)
      simp only [List.getElem_map]
      exact ih i (by simpa only [List.length_map] using hi) k βs
  | mutBorrow he₀ he₁ _ _ ihp ihc =>
      subst he₀; subst he₁
      intro k βs
      simp only [Ty.open]
      exact .mutBorrow rfl rfl (ihp k βs) (ihc k βs)
  | shrBorrow he₀ he₁ _ ih =>
      subst he₀; subst he₁
      intro k βs
      simp only [Ty.open]
      exact .shrBorrow rfl rfl (ih k βs)
  | mutLoan he₀ he₁ _ ih =>
      subst he₀; subst he₁
      intro k βs
      simp only [Ty.open]
      exact .mutLoan rfl rfl (ih k βs)
  | shrLoan he₀ he₁ _ ih =>
      subst he₀; subst he₁
      intro k βs
      simp only [Ty.open]
      exact .shrLoan rfl rfl (ih k βs)
  | resBorrow he₀ he₁ _ _ ihp ihf =>
      subst he₀; subst he₁
      intro k βs
      simp only [Ty.open]
      exact .resBorrow rfl rfl (ihp k βs) (ihf k βs)
  | resLoan he₀ he₁ _ _ _ ihp ihc ihf =>
      subst he₀; subst he₁
      intro k βs
      simp only [Ty.open]
      exact .resLoan rfl rfl (ihp k βs) (ihc k βs) (ihf k βs)
  | box he₀ he₁ _ ih =>
      subst he₀; subst he₁
      intro k βs
      simp only [Ty.open]
      exact .box rfl rfl (ih k βs)
  | adt he₀ he₁ hd hlen _ ih =>
      subst he₀; subst he₁
      intro k βs
      simp only [Ty.open]
      refine .adt rfl rfl hd (by simpa only [List.length_map] using hlen) (fun i hi => ?_)
      simp only [List.getElem_map]
      exact ih i (by simpa only [List.length_map] using hi) k βs
  | cons he₀ he₁ hlenτ ht hlen _ ih =>
      subst he₀; subst he₁
      intro k βs
      simp only [Ty.open]
      refine .cons rfl rfl (by simpa only [List.length_map] using hlenτ) (fun i hi => ?_)
        (by simpa only [List.length_map] using hlen) (fun i hi => ?_)
      · simp only [List.getElem_map]
        exact Compat.openLft' hD (ht i (by simpa only [List.length_map] using hi)) k βs
      · simp only [List.getElem_map]
        exact ih i (by simpa only [List.length_map] using hi) k βs
  | bot he₀ he₁ hc =>
      subst he₀; subst he₁
      intro k βs
      simp only [Ty.open]
      exact .bot rfl rfl (Compat.openLft' hD hc k βs)
  | fnPtr he₀ he₁ hlen _ _ ihs ih =>
      subst he₀; subst he₁
      intro k βs
      simp only [Ty.open]
      refine .fnPtr rfl rfl (by simpa only [List.length_map] using hlen)
        (fun γs hγ i hi => ?_) (fun γs hγ => ?_)
      · simp only [List.getElem_map]
        rw [Ty.openLft_comm _ _ _ (by omega : k + 1 ≠ 0),
          Ty.openLft_comm _ _ _ (by omega : k + 1 ≠ 0)]
        exact ihs γs hγ i (by simpa only [List.length_map] using hi) (k + 1) βs
      · rw [Ty.openLft_comm _ _ _ (by omega : k + 1 ≠ 0),
          Ty.openLft_comm _ _ _ (by omega : k + 1 ≠ 0)]
        exact ih γs hγ (k + 1) βs
  | ifThenElse he₀ he₁ _ _ ih₀ ih₁ =>
      subst he₀; subst he₁
      intro k βs
      simp only [Ty.open]
      exact .ifThenElse rfl rfl (ih₀ k βs) (ih₁ k βs)
  | variants he₀ he₁ hlenτ hτ hV hnone hlenυ _ ih =>
      subst he₀; subst he₁
      intro k βs
      rw [Ty.open_variants, Ty.open_variants]
      exact .variants_map _ hlenτ (fun i hi => Compat.openLft' hD (hτ i hi) k βs) hV hnone hlenυ
        (fun n υs υs' h h' j hj hj' => ih n υs υs' h h' j hj hj' k βs)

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
private theorem Ty.substLifetimes_openBody_fresh {ρ ρ' : Lifetime → Lifetime}
    {ηs γs : List Lifetime} (hρ' : ∀ x, x ∉ ηs → ρ' x = ρ x) (hmap : ηs.map ρ' = γs)
    {x : Ty} (hx : ∀ a ∈ x.fullLifetimes, a ∉ ηs) :
    (x.substLifetimes ρ).open (γs.map some) =
      (x.open (ηs.map some)).substLifetimes ρ' := by
  rw [Ty.substLifetimes_openBody, hmap,
    Ty.substLifetimes_congr x (fun a ha => hρ' a (hx a ha))]

/-- **Layout equivalence is preserved by renaming the free lifetimes.** -/
theorem Ty.LayoutEquivalent.substLifetimes {D : DeclCtx} {v w : Ty}
    (h : LayoutEquivalent D v w) :
    ∀ ρ : Lifetime → Lifetime, LayoutEquivalent D (v.substLifetimes ρ) (w.substLifetimes ρ) := by
  induction h with
  | refl he => subst he; intro ρ; exact .refl rfl
  | tuple he₀ he₁ hlen _ ih =>
      subst he₀; subst he₁
      intro ρ
      simp only [Ty.substLifetimes]
      refine .tuple rfl rfl (by simpa only [List.length_map] using hlen) (fun i hi => ?_)
      simp only [List.getElem_map]
      exact ih i (by simpa only [List.length_map] using hi) ρ
  | mutBorrow he₀ he₁ _ _ ihp ihc =>
      subst he₀; subst he₁
      intro ρ
      simp only [Ty.substLifetimes]
      exact .mutBorrow rfl rfl (ihp ρ) (ihc ρ)
  | shrBorrow he₀ he₁ _ ih =>
      subst he₀; subst he₁
      intro ρ
      simp only [Ty.substLifetimes]
      exact .shrBorrow rfl rfl (ih ρ)
  | mutLoan he₀ he₁ _ ih =>
      subst he₀; subst he₁
      intro ρ
      simp only [Ty.substLifetimes]
      exact .mutLoan rfl rfl (ih ρ)
  | shrLoan he₀ he₁ _ ih =>
      subst he₀; subst he₁
      intro ρ
      simp only [Ty.substLifetimes]
      exact .shrLoan rfl rfl (ih ρ)
  | resBorrow he₀ he₁ _ _ ihp ihf =>
      subst he₀; subst he₁
      intro ρ
      simp only [Ty.substLifetimes]
      exact .resBorrow rfl rfl (ihp ρ) (ihf ρ)
  | resLoan he₀ he₁ _ _ _ ihp ihc ihf =>
      subst he₀; subst he₁
      intro ρ
      simp only [Ty.substLifetimes]
      exact .resLoan rfl rfl (ihp ρ) (ihc ρ) (ihf ρ)
  | box he₀ he₁ _ ih =>
      subst he₀; subst he₁
      intro ρ
      simp only [Ty.substLifetimes]
      exact .box rfl rfl (ih ρ)
  | adt he₀ he₁ hd hlen _ ih =>
      subst he₀; subst he₁
      intro ρ
      simp only [Ty.substLifetimes]
      refine .adt rfl rfl hd (by simpa only [List.length_map] using hlen) (fun i hi => ?_)
      simp only [List.getElem_map]
      exact ih i (by simpa only [List.length_map] using hi) ρ
  | cons he₀ he₁ hlenτ ht hlen _ ih =>
      subst he₀; subst he₁
      intro ρ
      simp only [Ty.substLifetimes]
      refine .cons rfl rfl (by simpa only [List.length_map] using hlenτ) (fun i hi => ?_)
        (by simpa only [List.length_map] using hlen) (fun i hi => ?_)
      · simp only [List.getElem_map]
        exact Compat.substLifetimes ρ (ht i (by simpa only [List.length_map] using hi))
      · simp only [List.getElem_map]
        exact ih i (by simpa only [List.length_map] using hi) ρ
  | bot he₀ he₁ hc =>
      subst he₀; subst he₁
      intro ρ
      simp only [Ty.substLifetimes]
      exact .bot rfl rfl (Compat.substLifetimes ρ hc)
  | @fnPtr _ _ n C τs τs' τ τ' he₀ he₁ hlen _ _ ihs ih =>
      subst he₀; subst he₁
      intro ρ
      obtain ⟨ηs, hlenη, hnd, hfr⟩ := Lifetime.exists_fresh_list
        ((Ty.fnPtr n C τs τ).fullLifetimes ∪ (Ty.fnPtr n C τs' τ').fullLifetimes) n
      have hcomp : ∀ (X : List Ty) (y : Ty), ∀ x ∈ X,
          ∀ a ∈ x.fullLifetimes, a ∈ (Ty.fnPtr n C X y).fullLifetimes := by
        intro X y x hx a ha
        simp only [Ty.fullLifetimes, Finset.mem_union]
        exact Or.inl (Or.inr (Tys.mem_foldl_fullLifetimes hx ha))
      have hret : ∀ (X : List Ty) (y : Ty), ∀ a ∈ y.fullLifetimes,
          a ∈ (Ty.fnPtr n C X y).fullLifetimes := by
        intro X y a ha
        simp only [Ty.fullLifetimes, Finset.mem_union]
        exact Or.inr ha
      have hfr₀ : ∀ a, a ∈ (Ty.fnPtr n C τs τ).fullLifetimes → a ∉ ηs :=
        fun a ha haη => hfr a haη (Finset.mem_union_left _ ha)
      have hfr₁ : ∀ a, a ∈ (Ty.fnPtr n C τs' τ').fullLifetimes → a ∉ ηs :=
        fun a ha haη => hfr a haη (Finset.mem_union_right _ ha)
      simp only [Ty.substLifetimes]
      refine .fnPtr rfl rfl (by simpa only [List.length_map] using hlen)
        (fun γs hγ i hi => ?_) (fun γs hγ => ?_)
      · obtain ⟨ρ', hρ', hmap⟩ := Lifetime.exists_renaming_list hnd (hlenη.trans hγ.symm) ρ
        have hi' : i < τs.length := by simpa only [List.length_map] using hi
        simp only [List.getElem_map]
        rw [Ty.substLifetimes_openBody_fresh hρ' hmap
            (fun a ha => hfr₀ a (hcomp _ _ _ (List.getElem_mem hi') a ha)),
          Ty.substLifetimes_openBody_fresh hρ' hmap
            (fun a ha => hfr₁ a (hcomp _ _ _ (List.getElem_mem (hlen ▸ hi')) a ha))]
        exact ihs ηs hlenη i hi' ρ'
      · obtain ⟨ρ', hρ', hmap⟩ := Lifetime.exists_renaming_list hnd (hlenη.trans hγ.symm) ρ
        rw [Ty.substLifetimes_openBody_fresh hρ' hmap (fun a ha => hfr₀ a (hret _ _ a ha)),
          Ty.substLifetimes_openBody_fresh hρ' hmap (fun a ha => hfr₁ a (hret _ _ a ha))]
        exact ih ηs hlenη ρ'
  | ifThenElse he₀ he₁ _ _ ih₀ ih₁ =>
      subst he₀; subst he₁
      intro ρ
      simp only [Ty.substLifetimes]
      exact .ifThenElse rfl rfl (ih₀ ρ) (ih₁ ρ)
  | variants he₀ he₁ hlenτ hτ hV hnone hlenυ _ ih =>
      subst he₀; subst he₁
      intro ρ
      rw [Ty.substLifetimes_variants, Ty.substLifetimes_variants]
      exact .variants_map _ hlenτ (fun i hi => Compat.substLifetimes ρ (hτ i hi)) hV hnone hlenυ
        (fun n υs υs' h h' j hj hj' => ih n υs υs' h h' j hj hj' ρ)

/-- The function-pointer rule of layout equivalence from its components opened at
    some lifetimes fresh for both pointers. -/
theorem Ty.LayoutEquivalent.fnPtr_fresh {D : DeclCtx} {n : Nat}
    {C : List LftVarConstraint} {τs τs' : List Ty} {τ τ' : Ty}
    (hlen : τs.length = τs'.length) (ηs : List Lifetime) (hlenη : ηs.length = n)
    (hnd : ηs.Nodup)
    (hfr : ∀ a ∈ ηs, a ∉ (Ty.fnPtr n C τs τ).fullLifetimes ∪
      (Ty.fnPtr n C τs' τ').fullLifetimes)
    (hs : ∀ i (hi : i < τs.length), LayoutEquivalent D (τs[i].open (ηs.map some))
      ((τs'[i]'(hlen ▸ hi)).open (ηs.map some)))
    (hτ : LayoutEquivalent D (τ.open (ηs.map some)) (τ'.open (ηs.map some))) :
    LayoutEquivalent D (.fnPtr n C τs τ) (.fnPtr n C τs' τ') := by
  have hcomp : ∀ (X : List Ty) (y : Ty), ∀ x ∈ X,
      ∀ a ∈ x.fullLifetimes, a ∈ (Ty.fnPtr n C X y).fullLifetimes := by
    intro X y x hx a ha
    simp only [Ty.fullLifetimes, Finset.mem_union]
    exact Or.inl (Or.inr (Tys.mem_foldl_fullLifetimes hx ha))
  have hret : ∀ (X : List Ty) (y : Ty), ∀ a ∈ y.fullLifetimes,
      a ∈ (Ty.fnPtr n C X y).fullLifetimes := by
    intro X y a ha
    simp only [Ty.fullLifetimes, Finset.mem_union]
    exact Or.inr ha
  have hfr₀ : ∀ a, a ∈ (Ty.fnPtr n C τs τ).fullLifetimes → a ∉ ηs :=
    fun a ha haη => hfr a haη (Finset.mem_union_left _ ha)
  have hfr₁ : ∀ a, a ∈ (Ty.fnPtr n C τs' τ').fullLifetimes → a ∉ ηs :=
    fun a ha haη => hfr a haη (Finset.mem_union_right _ ha)
  have hid : ∀ x : Ty, x.substLifetimes id = x := fun x =>
    Ty.substLifetimes_eq_self (fun _ _ => rfl)
  refine .fnPtr rfl rfl hlen (fun γs hγ i hi => ?_) (fun γs hγ => ?_)
  · obtain ⟨ρ', hρ', hmap⟩ := Lifetime.exists_renaming_list hnd (hlenη.trans hγ.symm) id
    have h₀ := Ty.substLifetimes_openBody_fresh hρ' hmap
      (fun a ha => hfr₀ a (hcomp _ _ _ (List.getElem_mem hi) a ha))
    have h₁ := Ty.substLifetimes_openBody_fresh hρ' hmap
      (fun a ha => hfr₁ a (hcomp _ _ _ (List.getElem_mem (hlen ▸ hi)) a ha))
    rw [hid] at h₀ h₁
    rw [h₀, h₁]
    exact (hs i hi).substLifetimes ρ'
  · obtain ⟨ρ', hρ', hmap⟩ := Lifetime.exists_renaming_list hnd (hlenη.trans hγ.symm) id
    have h₀ := Ty.substLifetimes_openBody_fresh hρ' hmap (fun a ha => hfr₀ a (hret _ _ a ha))
    have h₁ := Ty.substLifetimes_openBody_fresh hρ' hmap (fun a ha => hfr₁ a (hret _ _ a ha))
    rw [hid] at h₀ h₁
    rw [h₀, h₁]
    exact hτ.substLifetimes ρ'

/-- Layout equivalence of well-formed values is preserved by opening a binder. -/
theorem Ty.LayoutEquivalent.openLft {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    (βs : List (Option Lifetime)) {v w : Ty} (h : LayoutEquivalent D v w) :
    v.WellFormedL D Δ → w.WellFormedL D Δ →
      ∀ k, LayoutEquivalent D (v.open βs k) (w.open βs k) :=
  fun _ _ k => h.openLft' hD k βs

/-- Mapping the optional free lifetimes does not change the number of nodes. -/
theorem Ty.nodes_mapOptLifetimes (g : Option Lifetime → Option Lifetime) (τ : Ty) :
    (τ.mapOptLifetimes g).nodes = τ.nodes := by
  apply Ty.rec
    (motive_1 := fun τ => (τ.mapOptLifetimes g).nodes = τ.nodes)
    (motive_2 := fun τs => Tys.nodes (τs.map (Ty.mapOptLifetimes g)) = Tys.nodes τs)
    (motive_3 := fun V =>
      Variants.nodes (V.map (Option.map (List.map (Ty.mapOptLifetimes g)))) = Variants.nodes V)
    (motive_4 := fun υs? =>
      OptTys.nodes (υs?.map (List.map (Ty.mapOptLifetimes g))) = OptTys.nodes υs?)
    (t := τ)
  case lit | var | symbolic => intros; simp only [Ty.mapOptLifetimes, Ty.nodes]
  case tuple =>
    intro τs ih
    simp only [Ty.mapOptLifetimes, Ty.nodes, ih]
  case mutBorrow =>
    intro α p q ihp ihq
    simp only [Ty.mapOptLifetimes, Ty.nodes, ihp, ihq]
  case shrBorrow | mutLoan | shrLoan | box | bot =>
    intros
    rename_i ih
    simp only [Ty.mapOptLifetimes, Ty.nodes, ih]
  case resBorrow =>
    intro α p β f ihp ihf
    simp only [Ty.mapOptLifetimes, Ty.nodes, ihp, ihf]
  case resLoan =>
    intro α p q β f ihp ihq ihf
    simp only [Ty.mapOptLifetimes, Ty.nodes, ihp, ihq, ihf]
  case adt =>
    intro T αs τs ih
    simp only [Ty.mapOptLifetimes, Ty.nodes, ih]
  case cons =>
    intro T n τs υs ih ihυ
    simp only [Ty.mapOptLifetimes, Ty.nodes, ih, ihυ]
  case fnPtr =>
    intro n C τs τ ihs ih
    simp only [Ty.mapOptLifetimes, Ty.nodes, ihs, ih]
  case ifThenElse =>
    intro s τ₀ τ₁ ih₀ ih₁
    simp only [Ty.mapOptLifetimes, Ty.nodes, ih₀, ih₁]
  case variants =>
    intro T τs V ih ihV
    rw [Ty.mapOptLifetimes_variants]
    simp only [Ty.nodes, ih, ihV]
  case nil => rfl
  case cons =>
    intro τ τs ih ihs
    simp only [List.map_cons, Tys.nodes, ih, ihs]
  case nil => rfl
  case cons =>
    intro υs? V h₀ h
    simp only [List.map_cons, Variants.nodes, h₀, h]
  case none => rfl
  case some =>
    intro υs h
    simp only [Option.map_some, OptTys.nodes, h]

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
private theorem Ty.mapOpt_openBody_fresh {g g' : Option Lifetime → Option Lifetime}
    {ηs βs : List Lifetime} (h0 : g' none = g none)
    (hg' : ∀ x, x ∉ ηs → g' (some x) = g (some x))
    (hmap : (ηs.map some).map g' = βs.map some)
    {x : Ty} (hx : ∀ a ∈ x.fullLifetimes, a ∉ ηs) :
    (x.mapOptLifetimes g).open (βs.map some) =
      (x.open (ηs.map some)).mapOptLifetimes g' := by
  rw [Ty.mapOptLifetimes_openLft, hmap,
    Ty.mapOptLifetimes_congr h0 x (fun a ha => hg' a (hx a ha))]

/-- Compatibility of closed well-formed values is preserved by mapping the optional
    free lifetimes. -/
private theorem Compat.mapOptLifetimes_of_wf {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    (g : Option Lifetime → Option Lifetime) {a b : Ty} (h : Compat D a b)
    (hca : a.ClosedIn []) (hcb : b.ClosedIn []) (hwa : a.WellFormedL D Δ)
    (hwb : b.WellFormedL D Δ) :
    Compat D (a.mapOptLifetimes g) (b.mapOptLifetimes g) :=
  Compat.ofShapeRec ((Ty.WellFormedL.mapOptLifetimes_iff hD a g hca).mpr hwa)
    ((Ty.WellFormedL.mapOptLifetimes_iff hD b g hcb).mpr hwb)
    ((Ty.closedIn_mapOptLifetimes_iff g a).mpr hca)
    ((Ty.closedIn_mapOptLifetimes_iff g b).mpr hcb)
    (by rw [Ty.shape_mapOptLifetimes, Ty.shape_mapOptLifetimes]; exact h.toShape)

/-- **Layout equivalence of closed well-formed values is preserved by mapping the
    optional free lifetimes.** -/
theorem Ty.LayoutEquivalent.mapOptLifetimes {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {v w : Ty} (h : LayoutEquivalent D v w) :
    ∀ g : Option Lifetime → Option Lifetime, v.ClosedIn [] → w.ClosedIn [] →
      v.WellFormedL D Δ → w.WellFormedL D Δ →
      LayoutEquivalent D (v.mapOptLifetimes g) (w.mapOptLifetimes g) := by
  induction h with
  | refl he => subst he; intro g _ _ _ _; exact .refl rfl
  | @tuple _ _ vs ws he₀ he₁ hlen _ ih =>
      subst he₀; subst he₁
      intro g hlc hlc' hw hw'
      simp only [Ty.ClosedIn] at hlc
      unfold_wfr hw hw'
      simp only [Ty.mapOptLifetimes]
      refine .tuple rfl rfl (by simpa only [List.length_map] using hlen) (fun i hi => ?_)
      have hi' : i < vs.length := by simpa only [List.length_map] using hi
      simp only [List.getElem_map]
      exact ih i hi' g (by lcv_close) (by lcv_close) (hw _ (List.getElem_mem hi'))
        (hw' _ (List.getElem_mem (by omega)))
  | mutBorrow he₀ he₁ _ _ ihp ihc =>
      subst he₀; subst he₁
      intro g hlc hlc' hw hw'
      simp only [Ty.ClosedIn] at hlc
      unfold_wfr hw hw'
      simp only [Ty.mapOptLifetimes]
      exact .mutBorrow rfl rfl (ihp g (by lcv_close) (by lcv_close) hw.2.1 hw'.2.1)
        (ihc g (by lcv_close) (by lcv_close) hw.2.2 hw'.2.2)
  | shrBorrow he₀ he₁ _ ih =>
      subst he₀; subst he₁
      intro g hlc hlc' hw hw'
      simp only [Ty.ClosedIn] at hlc
      unfold_wfr hw hw'
      simp only [Ty.mapOptLifetimes]
      exact .shrBorrow rfl rfl (ih g (by lcv_close) (by lcv_close) hw hw')
  | mutLoan he₀ he₁ _ ih =>
      subst he₀; subst he₁
      intro g hlc hlc' hw hw'
      simp only [Ty.ClosedIn] at hlc
      unfold_wfr hw hw'
      simp only [Ty.mapOptLifetimes]
      exact .mutLoan rfl rfl (ih g (by lcv_close) (by lcv_close) hw hw')
  | shrLoan he₀ he₁ _ ih =>
      subst he₀; subst he₁
      intro g hlc hlc' hw hw'
      simp only [Ty.ClosedIn] at hlc
      unfold_wfr hw hw'
      simp only [Ty.mapOptLifetimes]
      exact .shrLoan rfl rfl (ih g (by lcv_close) (by lcv_close) hw hw')
  | resBorrow he₀ he₁ _ _ ihp ihf =>
      subst he₀; subst he₁
      intro g hlc hlc' hw hw'
      simp only [Ty.ClosedIn] at hlc
      unfold_wfr hw hw'
      simp only [Ty.mapOptLifetimes]
      exact .resBorrow rfl rfl (ihp g (by lcv_close) (by lcv_close) hw.2.1 hw'.2.1)
        (ihf g (by lcv_close) (by lcv_close) hw.2.2 hw'.2.2)
  | resLoan he₀ he₁ _ _ _ ihp ihc ihf =>
      subst he₀; subst he₁
      intro g hlc hlc' hw hw'
      simp only [Ty.ClosedIn] at hlc
      unfold_wfr hw hw'
      simp only [Ty.mapOptLifetimes]
      exact .resLoan rfl rfl (ihp g (by lcv_close) (by lcv_close) hw.2.2.1 hw'.2.2.1)
        (ihc g (by lcv_close) (by lcv_close) hw.2.2.2.1 hw'.2.2.2.1)
        (ihf g (by lcv_close) (by lcv_close) hw.2.2.2.2 hw'.2.2.2.2)
  | box he₀ he₁ _ ih =>
      subst he₀; subst he₁
      intro g hlc hlc' hw hw'
      simp only [Ty.ClosedIn] at hlc
      unfold_wfr hw hw'
      simp only [Ty.mapOptLifetimes]
      exact .box rfl rfl (ih g (by lcv_close) (by lcv_close) hw hw')
  | @adt _ _ _ _ _ vs ws he₀ he₁ hd hlen _ ih =>
      subst he₀; subst he₁
      intro g hlc hlc' hw hw'
      simp only [Ty.ClosedIn] at hlc
      unfold_wfr hw hw'
      simp only [Ty.mapOptLifetimes]
      refine .adt rfl rfl hd (by simpa only [List.length_map] using hlen) (fun i hi => ?_)
      have hi' : i < vs.length := by simpa only [List.length_map] using hi
      simp only [List.getElem_map]
      exact ih i hi' g (by lcv_close) (by lcv_close) (hw.2 _ (List.getElem_mem hi'))
        (hw'.2 _ (List.getElem_mem (by omega)))
  | @cons _ _ _ _ ts us vs ws he₀ he₁ hlenτ ht hlen _ ih =>
      subst he₀; subst he₁
      intro g hlc hlc' hw hw'
      simp only [Ty.ClosedIn] at hlc
      unfold_wfr hw hw'
      simp only [Ty.mapOptLifetimes]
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
      simp only [Ty.ClosedIn] at hlc
      unfold_wfr hw hw'
      simp only [Ty.mapOptLifetimes]
      exact .bot rfl rfl (Compat.mapOptLifetimes_of_wf hD g hc (by lcv_close) (by lcv_close) hw hw')
  | @fnPtr _ _ n C τs τs' τ τ' he₀ he₁ hlen _ _ ihs ih =>
      subst he₀; subst he₁
      intro g hlc hlc' hw hw'
      obtain ⟨ηs, hlenη, hnd, hfr⟩ := Lifetime.exists_fresh_list
        ((Ty.fnPtr n C τs τ).fullLifetimes ∪ (Ty.fnPtr n C τs' τ').fullLifetimes) n
      have hcomp : ∀ (X : List Ty) (y : Ty), ∀ x ∈ X,
          ∀ a ∈ x.fullLifetimes, a ∈ (Ty.fnPtr n C X y).fullLifetimes := by
        intro X y x hx a ha
        simp only [Ty.fullLifetimes, Finset.mem_union]
        exact Or.inl (Or.inr (Tys.mem_foldl_fullLifetimes hx ha))
      have hret : ∀ (X : List Ty) (y : Ty), ∀ a ∈ y.fullLifetimes,
          a ∈ (Ty.fnPtr n C X y).fullLifetimes := by
        intro X y a ha
        simp only [Ty.fullLifetimes, Finset.mem_union]
        exact Or.inr ha
      have hfr₀ : ∀ a, a ∈ (Ty.fnPtr n C τs τ).fullLifetimes → a ∉ ηs :=
        fun a ha haη => hfr a haη (Finset.mem_union_left _ ha)
      have hfr₁ : ∀ a, a ∈ (Ty.fnPtr n C τs' τ').fullLifetimes → a ∉ ηs :=
        fun a ha haη => hfr a haη (Finset.mem_union_right _ ha)
      have hw₀ := (Ty.WellFormedL.fnPtr_iff_at hD ηs hlenη hlc).mp hw
      have hw₁ := (Ty.WellFormedL.fnPtr_iff_at hD ηs hlenη hlc').mp hw'
      have hβ' : (ηs.map some).length = n := by rw [List.length_map]; exact hlenη
      simp only [Ty.ClosedIn] at hlc hlc'
      have hlcs := Tys.LC_iff.mp hlc.2.1
      have hlcs' := Tys.LC_iff.mp hlc'.2.1
      simp only [Ty.mapOptLifetimes]
      refine .fnPtr rfl rfl (by simpa only [List.length_map] using hlen)
        (fun βs hβ i hi => ?_) (fun βs hβ => ?_)
      · obtain ⟨g', h0, hg', hmap⟩ := Lifetime.exists_mapOpt_list hnd (hlenη.trans hβ.symm) g
        have hi' : i < τs.length := by simpa only [List.length_map] using hi
        simp only [List.getElem_map]
        rw [Ty.mapOpt_openBody_fresh h0 hg' hmap
            (fun a ha => hfr₀ a (hcomp _ _ _ (List.getElem_mem hi') a ha)),
          Ty.mapOpt_openBody_fresh h0 hg' hmap
            (fun a ha => hfr₁ a (hcomp _ _ _ (List.getElem_mem (hlen ▸ hi')) a ha))]
        exact ihs ηs hlenη i hi' g'
          (Ty.LC_openLft hβ' _ [] (hlcs _ (List.getElem_mem hi')))
          (Ty.LC_openLft hβ' _ [] (hlcs' _ (List.getElem_mem (hlen ▸ hi'))))
          (hw₀.2.1 _ (List.getElem_mem hi')) (hw₁.2.1 _ (List.getElem_mem (hlen ▸ hi')))
      · obtain ⟨g', h0, hg', hmap⟩ := Lifetime.exists_mapOpt_list hnd (hlenη.trans hβ.symm) g
        rw [Ty.mapOpt_openBody_fresh h0 hg' hmap (fun a ha => hfr₀ a (hret _ _ a ha)),
          Ty.mapOpt_openBody_fresh h0 hg' hmap (fun a ha => hfr₁ a (hret _ _ a ha))]
        exact ih ηs hlenη g' (Ty.LC_openLft hβ' _ [] hlc.2.2)
          (Ty.LC_openLft hβ' _ [] hlc'.2.2) hw₀.2.2 hw₁.2.2
  | ifThenElse he₀ he₁ _ _ ih₀ ih₁ =>
      subst he₀; subst he₁
      intro g hlc hlc' hw hw'
      simp only [Ty.ClosedIn] at hlc
      unfold_wfr hw hw'
      simp only [Ty.mapOptLifetimes]
      exact .ifThenElse rfl rfl (ih₀ g (by lcv_close) (by lcv_close) hw.2.1 hw'.2.1)
        (ih₁ g (by lcv_close) (by lcv_close) hw.2.2 hw'.2.2)
  | @variants _ _ _ τs τs' V V' he₀ he₁ hlenτ hτ hV hnone hlenυ _ ih =>
      subst he₀; subst he₁
      intro g hlc hlc' hw hw'
      have hc := hlc
      have hc' := hlc'
      simp only [Ty.ClosedIn, Variants.closedIn_iff_tys, Tys.LC_iff] at hc hc'
      rw [Ty.WellFormedL.variants_iff] at hw hw'
      rw [Ty.mapOptLifetimes_variants, Ty.mapOptLifetimes_variants]
      exact .variants_map _ hlenτ (fun i hi => Compat.mapOptLifetimes_of_wf hD g (hτ i hi)
          (hc.1 _ (List.getElem_mem hi)) (hc'.1 _ (List.getElem_mem (by omega)))
          (hw.1 _ (List.getElem_mem hi)) (hw'.1 _ (List.getElem_mem (by omega))))
        hV hnone hlenυ (fun n υs υs' h h' j hj hj' => ih n υs υs' h h' j hj hj' g
          (hc.2 υs (Variants.lookup_mem h) _ (List.getElem_mem hj))
          (hc'.2 υs' (Variants.lookup_mem h') _ (List.getElem_mem hj'))
          (hw.2.2 υs (Variants.lookup_mem h) _ (List.getElem_mem hj))
          (hw'.2.2 υs' (Variants.lookup_mem h') _ (List.getElem_mem hj')))

/-- Inversion of layout equivalence between function pointers. -/
theorem Ty.LayoutEquivalent.fnPtr_inv {D : DeclCtx} {n n' : Nat}
    {C C' : List LftVarConstraint} {τs τs' : List Ty} {τ τ' : Ty}
    (h : LayoutEquivalent D (.fnPtr n C τs τ) (.fnPtr n' C' τs' τ')) :
    ∃ hlen : τs.length = τs'.length,
      (∀ βs : List Lifetime, βs.length = n → ∀ i (hi : i < τs.length),
        LayoutEquivalent D (τs[i].open (βs.map some))
          ((τs'[i]'(hlen ▸ hi)).open (βs.map some))) ∧
      (∀ βs : List Lifetime, βs.length = n →
        LayoutEquivalent D (τ.open (βs.map some)) (τ'.open (βs.map some))) := by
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
  | variants he₀ => cases he₀
  | bot he₀ => cases he₀
  | ifThenElse he₀ => cases he₀

private theorem Tys.map_shape_eq {vs ws : List Ty} (hlen : vs.length = ws.length)
    (h : ∀ i (hi : i < vs.length) (hi' : i < ws.length), vs[i].shape = ws[i].shape) :
    vs.map Ty.shape = ws.map Ty.shape :=
  List.ext_getElem (by simp [hlen]) (fun i h₁ h₂ => by
    simp only [List.getElem_map]
    exact h i (by simpa using h₁) (by simpa using h₂))

/-- **Layout equivalence preserves shapes**: it only changes layout annotations,
    up to compatibility, and the shape forgets them. -/
theorem Ty.LayoutEquivalent.shape_eq {D : DeclCtx} {v w : Ty}
    (h : LayoutEquivalent D v w) : v.shape = w.shape := by
  induction h with
  | refl he => subst he; rfl
  | tuple hv hw hlen _ ih =>
      subst hv hw
      simp only [Ty.shape]
      rw [Tys.map_shape_eq hlen (fun i hi _ => ih i hi)]
  | mutBorrow hv hw _ _ ihp ihc =>
      subst hv hw
      simp only [Ty.shape, ihp, ihc]
  | shrBorrow hv hw _ ih =>
      subst hv hw
      simp only [Ty.shape, ih]
  | mutLoan hv hw _ ih =>
      subst hv hw
      simp only [Ty.shape, ih]
  | shrLoan hv hw _ ih =>
      subst hv hw
      simp only [Ty.shape, ih]
  | resBorrow hv hw _ _ ihp ihf =>
      subst hv hw
      simp only [Ty.shape, ihp, ihf]
  | resLoan hv hw _ _ _ _ ihc _ =>
      subst hv hw
      simp only [Ty.shape, ihc]
  | box hv hw _ ih =>
      subst hv hw
      simp only [Ty.shape, ih]
  | adt hv hw _ hlen _ ih =>
      subst hv hw
      simp only [Ty.shape]
      rw [Tys.map_shape_eq hlen (fun i hi _ => ih i hi)]
  | cons hv hw hlenτ hc _ _ _ =>
      subst hv hw
      simp only [Ty.shape]
      rw [Tys.map_shape_eq hlenτ (fun i hi _ => (hc i hi).toShape)]
  | bot hv hw hc =>
      subst hv hw
      simpa only [Ty.shape] using hc.toShape
  | @fnPtr _ _ n C τs τs' τ τ' hv hw hlen _ _ ihs ih =>
      subst hv hw
      obtain ⟨βs, hβ, -, -⟩ := Lifetime.exists_fresh_list ∅ n
      have hopen (x : Ty) : (x.open (βs.map some)).shape = x.shape :=
        Ty.shape_openLft _ x 0
      simp only [Ty.shape]
      rw [Tys.map_shape_eq hlen (fun i hi _ => by
          rw [← hopen τs[i], ← hopen τs'[i]]
          exact ihs _ hβ i hi),
        ← hopen τ, ← hopen τ', ih _ hβ]
  | ifThenElse hv hw _ _ ih₀ _ =>
      subst hv hw
      simp only [Ty.shape, ih₀]

/- One step of the strong induction on `Ty.nodes` behind
   `LayoutEquivalent.subtypeRecCS`: the structural induction handles every case
   but the opened function-pointer bodies, which use `IH`. -/
  | variants hv hw hlenτ hc _ _ _ _ _ =>
      subst hv hw
      simp only [Ty.shape]
      rw [Tys.map_shape_eq hlenτ (fun i hi _ => (hc i hi).toShape)]
private theorem Ty.LayoutEquivalent.subtypeRec_aux {D : DeclCtx} {v w : Ty}
    (hD : D.WellFormed) (N : Nat)
    (IH : ∀ v w : Ty, v.nodes < N → LayoutEquivalent D v w →
      ∀ (m : SubtypeMode) (Δ : TyVarCtx) (Γ : LftCtx) (Α : LftSet),
        v.ClosedIn [] → w.ClosedIn [] → v.WellFormedL D Δ → w.WellFormedL D Δ →
        SubtypeM D Δ Γ Α m v w ∧ SubtypeM D Δ Γ Α m w v)
    (h : LayoutEquivalent D v w) :
    v.nodes ≤ N → ∀ (m : SubtypeMode) (Δ : TyVarCtx) (Γ : LftCtx) (Α : LftSet),
      v.ClosedIn [] → w.ClosedIn [] → v.WellFormedL D Δ → w.WellFormedL D Δ →
      SubtypeM D Δ Γ Α m v w ∧ SubtypeM D Δ Γ Α m w v := by
  induction h with
  | refl he =>
      subst he
      intro _ _ Δ Γ Α _ _ _ _
      exact ⟨.refl, .refl⟩
  | @tuple v w vs ws he₀ he₁ hlen hs ih =>
      subst he₀; subst he₁
      intro hN m Δ Γ Α hlc hlc' hw hw'
      simp only [Ty.nodes] at hN
      have hb : ∀ i (hi : i < vs.length), vs[i].nodes ≤ N := fun i hi => by
        have := Tys.nodes_getElem_le vs i hi
        omega
      simp only [Ty.ClosedIn] at hlc
      unfold_wfr hw hw'
      constructor
      · refine .tuple rfl rfl hlen ?_
        intro i hi
        exact (ih i hi (hb i hi) m Δ Γ Α (by lcv_close) (by lcv_close)
          (hw _ (List.getElem_mem hi)) (hw' _ (List.getElem_mem (by omega)))).1
      · refine .tuple rfl rfl hlen.symm ?_
        intro i hi
        exact (ih i (by omega) (hb i (by omega)) m Δ Γ Α
          (by lcv_close) (by lcv_close)
          (hw _ (List.getElem_mem (by omega))) (hw' _ (List.getElem_mem hi))).2
  | mutBorrow he₀ he₁ hp hc ihp ihc =>
      subst he₀; subst he₁
      intro hN m Δ Γ Α hlc hlc' hw hw'
      have hwfV := Ty.WellFormed.iff_closed_L.mpr ⟨hlc, hw⟩
      have hwfW := Ty.WellFormed.iff_closed_L.mpr ⟨hlc', hw'⟩
      simp only [Ty.nodes] at hN
      simp only [Ty.ClosedIn] at hlc
      obtain ⟨a, rfl⟩ := LftVar.closed_iff_exists_ofOpt.mp hlc.1
      rw [← LftVar.monadLift_eq_ofOpt]
      unfold_wfr hw hw'
      have hp' := ihp (by omega) m Δ Γ ∅ (by lcv_close) (by lcv_close) hw.2.1 hw'.2.1
      exact ⟨.mutBorrow rfl rfl (.refl) hp'.2
          (ihc (by omega) m Δ Γ _ (by lcv_close) (by lcv_close) hw.2.2 hw'.2.2).1,
        .mutBorrow rfl rfl (.refl) hp'.1
          (ihc (by omega) m Δ Γ _ (by lcv_close) (by lcv_close) hw.2.2 hw'.2.2).2⟩
  | shrBorrow he₀ he₁ hv ih =>
      subst he₀; subst he₁
      intro hN m Δ Γ Α hlc hlc' hw hw'
      simp only [Ty.nodes] at hN
      simp only [Ty.ClosedIn] at hlc
      obtain ⟨a, rfl⟩ := LftVar.closed_iff_exists_ofOpt.mp hlc.1
      rw [← LftVar.monadLift_eq_ofOpt]
      unfold_wfr hw hw'
      have hh := ih (by omega) m.share Δ Γ ∅ (by lcv_close) (by lcv_close) hw hw'
      exact ⟨.shrBorrow rfl rfl (.refl) hh.1, .shrBorrow rfl rfl (.refl) hh.2⟩
  | mutLoan he₀ he₁ hv ih =>
      subst he₀; subst he₁
      intro hN m Δ Γ Α hlc hlc' hw hw'
      simp only [Ty.nodes] at hN
      simp only [Ty.ClosedIn] at hlc
      obtain ⟨a, rfl⟩ := LftVar.closed_iff_exists_ofOpt.mp hlc.1
      rw [← LftVar.monadLift_eq_ofOpt]
      unfold_wfr hw hw'
      have hh := ih (by omega) m Δ Γ Α (by lcv_close) (by lcv_close) hw hw'
      exact ⟨.mutLoan rfl rfl (.refl) hh.1, .mutLoan rfl rfl (.refl) hh.2⟩
  | shrLoan he₀ he₁ hv ih =>
      subst he₀; subst he₁
      intro hN m Δ Γ Α hlc hlc' hw hw'
      simp only [Ty.nodes] at hN
      simp only [Ty.ClosedIn] at hlc
      obtain ⟨a, rfl⟩ := LftVar.closed_iff_exists_ofOpt.mp hlc.1
      rw [← LftVar.monadLift_eq_ofOpt]
      unfold_wfr hw hw'
      have hh := ih (by omega) m Δ Γ (insert a Α) (by lcv_close) (by lcv_close) hw hw'
      exact ⟨.shrLoanOld rfl rfl (.refl) hh.1, .shrLoanOld rfl rfl (.refl) hh.2⟩
  | resBorrow he₀ he₁ hp hf ihp ihf =>
      subst he₀; subst he₁
      intro hN m Δ Γ Α hlc hlc' hw hw'
      have hwfV := Ty.WellFormed.iff_closed_L.mpr ⟨hlc, hw⟩
      have hwfW := Ty.WellFormed.iff_closed_L.mpr ⟨hlc', hw'⟩
      simp only [Ty.nodes] at hN
      simp only [Ty.ClosedIn] at hlc
      obtain ⟨a, rfl⟩ := LftVar.closed_iff_exists_ofOpt.mp hlc.1
      obtain ⟨b, rfl⟩ := LftVar.closed_iff_exists_ofOpt.mp hlc.2.2.1
      rw [← LftVar.monadLift_eq_ofOpt a, ← LftVar.monadLift_eq_ofOpt b]
      unfold_wfr hw hw'
      have hf' := ihf (by omega) m Δ Γ ∅ (by lcv_close) (by lcv_close) hw.2.2 hw'.2.2
      exact ⟨.resBorrow rfl rfl (.refl) (.refl)
          (ihp (by omega) m Δ Γ _ (by lcv_close) (by lcv_close) hw.2.1 hw'.2.1).1 hf'.2,
        .resBorrow rfl rfl (.refl) (.refl)
          (ihp (by omega) m Δ Γ _ (by lcv_close) (by lcv_close) hw.2.1 hw'.2.1).2 hf'.1⟩
  | resLoan he₀ he₁ hp hc hf ihp ihc ihf =>
      subst he₀; subst he₁
      intro hN m Δ Γ Α hlc hlc' hw hw'
      have hwfV := Ty.WellFormed.iff_closed_L.mpr ⟨hlc, hw⟩
      have hwfW := Ty.WellFormed.iff_closed_L.mpr ⟨hlc', hw'⟩
      simp only [Ty.nodes] at hN
      simp only [Ty.ClosedIn] at hlc
      obtain ⟨a, rfl⟩ := LftVar.closed_iff_exists_ofOpt.mp hlc.1
      obtain ⟨b, rfl⟩ := LftVar.closed_iff_exists_ofOpt.mp hlc.2.2.2.1
      rw [← LftVar.monadLift_eq_ofOpt a, ← LftVar.monadLift_eq_ofOpt b]
      unfold_wfr hw hw'
      have hp' := ihp (by omega) m Δ Γ ∅ (by lcv_close) (by lcv_close) hw.2.2.1 hw'.2.2.1
      have hf' := ihf (by omega) m Δ Γ Α (by lcv_close) (by lcv_close) hw.2.2.2.2 hw'.2.2.2.2
      exact ⟨.resLoan rfl rfl (.refl) (.refl)
          hp'.2 (ihc (by omega) m Δ Γ _ (by lcv_close) (by lcv_close) hw.2.2.2.1
            hw'.2.2.2.1).1 hf'.1,
        .resLoan rfl rfl (.refl) (.refl)
          hp'.1 (ihc (by omega) m Δ Γ _ (by lcv_close) (by lcv_close) hw.2.2.2.1
            hw'.2.2.2.1).2 hf'.2⟩
  | box he₀ he₁ hv ih =>
      subst he₀; subst he₁
      intro hN m Δ Γ Α hlc hlc' hw hw'
      simp only [Ty.nodes] at hN
      simp only [Ty.ClosedIn] at hlc
      unfold_wfr hw hw'
      exact ⟨.box rfl rfl (ih (by omega) m Δ Γ Α (by lcv_close) (by lcv_close) hw hw').1,
        .box rfl rfl (ih (by omega) m Δ Γ Α (by lcv_close) (by lcv_close) hw hw').2⟩
  | @adt v w T T_d αs vs ws he₀ he₁ hd hlen hs ih =>
      subst he₀; subst he₁
      intro hN m Δ Γ Α hlc hlc' hw hw'
      have hwfV := Ty.WellFormed.iff_closed_L.mpr ⟨hlc, hw⟩
      have hwfW := Ty.WellFormed.iff_closed_L.mpr ⟨hlc', hw'⟩
      simp only [Ty.nodes] at hN
      have hb : ∀ i (hi : i < vs.length), vs[i].nodes ≤ N := fun i hi => by
        have := Tys.nodes_getElem_le vs i hi
        omega
      simp only [Ty.ClosedIn] at hlc
      rw [← LftVar.map_ofOpt_toFree?_of_closed hlc.1]
      unfold_wfr hw hw'
      have hv : ∀ i (hi : i < vs.length), ∀ m' p,
          SubtypeMV D Δ Γ m' p vs[i] ws[i] := by
        intro i hi m' p
        have hh := ih i hi (hb i hi) m' Δ Γ ∅ (by lcv_close) (by lcv_close)
          (hw.2 _ (List.getElem_mem hi)) (hw'.2 _ (List.getElem_mem (by omega)))
        cases p with
        | covariant => exact .covariant hh.1
        | contravariant => exact .contravariant hh.2
        | invariant => exact .invariant hh.1 hh.2
      have hl : ∀ p α, LftComp Γ p α α := by
        intro p α
        cases p with
        | covariant => exact .refl
        | contravariant => exact .refl
        | invariant => exact ⟨.refl, .refl⟩
      constructor
      · exact .adtOld rfl rfl hd rfl (fun i hi => hl _ _)
          hlen (fun i hi => hv i hi _ _)
      · refine SubtypeM.adtOld rfl rfl hd rfl (fun i hi => hl _ _) hlen.symm ?_
        intro i hi
        have hh := ih i (by omega) (hb i (by omega)) (T_d.adtMode i m) Δ Γ ∅
          (by lcv_close) (by lcv_close)
          (hw.2 _ (List.getElem_mem (by omega))) (hw'.2 _ (List.getElem_mem hi))
        cases T_d.tyVarVariance i with
        | covariant => exact .covariant hh.2
        | contravariant => exact .contravariant hh.1
        | invariant => exact .invariant hh.2 hh.1
  | @cons v w T n ts us vs ws he₀ he₁ hlent ht hlenv hv ih =>
      subst he₀; subst he₁
      intro hN m Δ Γ Α hlc hlc' hw hw'
      have hwfV := Ty.WellFormed.iff_closed_L.mpr ⟨hlc, hw⟩
      have hwfW := Ty.WellFormed.iff_closed_L.mpr ⟨hlc', hw'⟩
      simp only [Ty.nodes] at hN
      have hb : ∀ i (hi : i < vs.length), vs[i].nodes ≤ N := fun i hi => by
        have := Tys.nodes_getElem_le vs i hi
        omega
      simp only [Ty.ClosedIn] at hlc
      unfold_wfr hw hw'
      constructor
      · refine .cons rfl rfl hlent ht hlenv ?_
        intro i hi
        exact (ih i hi (hb i hi) m Δ Γ Α (by lcv_close) (by lcv_close)
          (hw.2.2 _ (List.getElem_mem hi)) (hw'.2.2 _ (List.getElem_mem (by omega)))).1
      · refine .cons rfl rfl hlent.symm
          (fun i hi => (ht i (by omega)).symm) hlenv.symm ?_
        intro i hi
        exact (ih i (by omega) (hb i (by omega)) m Δ Γ Α
          (by lcv_close) (by lcv_close)
          (hw.2.2 _ (List.getElem_mem (by omega))) (hw'.2.2 _ (List.getElem_mem hi))).2
  | bot he₀ he₁ hc =>
      subst he₀; subst he₁
      intro _ m Δ Γ Α _ _ _ _
      exact ⟨.botOld rfl rfl (.bot rfl) (.symm (.bot rfl hc)) (fun _ => ⟨_, rfl⟩),
        .botOld rfl rfl (.bot rfl) (.symm (.bot rfl hc.symm)) (fun _ => ⟨_, rfl⟩)⟩
  | @fnPtr v w n C τs τs' τ τ' he₀ he₁ hlen hs hτ =>
      subst he₀; subst he₁
      intro hN m Δ Γ Α hlc hlc' hw hw'
      have hwfV : (Ty.fnPtr n C τs τ).WellFormed D Δ :=
        Ty.WellFormed.iff_closed_L.mpr ⟨hlc, hw⟩
      have hwfW : (Ty.fnPtr n C τs' τ').WellFormed D Δ :=
        Ty.WellFormed.iff_closed_L.mpr ⟨hlc', hw'⟩
      simp only [Ty.nodes] at hN
      obtain ⟨γ, hγ⟩ := Infinite.exists_notMem_finset (Γ.lifetimes ∪
        (Ty.fnPtr n C τs τ).fullLifetimes ∪ (Ty.fnPtr n C τs' τ').fullLifetimes)
      have hγ' : γ ∉ Γ.lifetimes ∪ (Ty.fnPtr n C τs' τ').fullLifetimes ∪
          (Ty.fnPtr n C τs τ).fullLifetimes := by
        simp only [Finset.mem_union, not_or] at hγ ⊢
        exact ⟨⟨hγ.1.1, hγ.2⟩, hγ.1.2⟩
      set g := Γ.replaceDead γ with hg
      have hLE := (Ty.LayoutEquivalent.fnPtr rfl rfl hlen hs hτ).mapOptLifetimes hD g
        hlc hlc' hw hw'
      simp only [Ty.mapOptLifetimes] at hLE
      obtain ⟨hlenm, hsm, hτm⟩ := Ty.LayoutEquivalent.fnPtr_inv hLE
      have hwm := (Ty.WellFormedL.mapOptLifetimes_iff hD _ g hlc).mpr hw
      have hwm' := (Ty.WellFormedL.mapOptLifetimes_iff hD _ g hlc').mpr hw'
      have hlcm := (Ty.closedIn_mapOptLifetimes_iff g _).mpr hlc
      have hlcm' := (Ty.closedIn_mapOptLifetimes_iff g _).mpr hlc'
      simp only [Ty.mapOptLifetimes] at hwm hwm' hlcm hlcm'
      obtain ⟨βs, hlenβ, hnd, hfr⟩ := Lifetime.exists_fresh_list
        ((Γ.freshBelow γ).lifetimes ∪ (Ty.fnPtr n C τs τ).fullLifetimes ∪
          (Ty.fnPtr n C τs' τ').fullLifetimes) n
      have hmk : ∀ Y : Finset Lifetime, (∀ x ∈ Y, x ∈ (Γ.freshBelow γ).lifetimes ∪
          (Ty.fnPtr n C τs τ).fullLifetimes ∪ (Ty.fnPtr n C τs' τ').fullLifetimes) →
          Fresh n βs Y := by
        intro Y hY
        refine ⟨hlenβ, hnd, ?_⟩
        ext x
        simp only [Finset.mem_inter, List.mem_toFinset, Finset.notMem_empty, iff_false, not_and]
        exact fun hx hxY => hfr x hx (hY x hxY)
      have hβ' : (βs.map some).length = n := by rw [List.length_map]; exact hlenβ
      have hwβ := (Ty.WellFormedL.fnPtr_iff_at hD βs hlenβ hlcm).mp hwm
      have hwβ' := (Ty.WellFormedL.fnPtr_iff_at hD βs hlenβ hlcm').mp hwm'
      have hrec : ∀ a b : Ty,
          LayoutEquivalent D (a.open (βs.map some)) (b.open (βs.map some)) →
          a.nodes < N → a.ClosedIn [n] → b.ClosedIn [n] →
          (a.open (βs.map some)).WellFormedL D Δ →
          (b.open (βs.map some)).WellFormedL D Δ → ∀ (Γ' : LftCtx) (Α' : LftSet),
          SubtypeM D Δ Γ' Α' .fnptr (a.open (βs.map some)) (b.open (βs.map some)) ∧
            SubtypeM D Δ Γ' Α' .fnptr (b.open (βs.map some))
              (a.open (βs.map some)) := by
        intro a b hab ha hlca hlcb hwa hwb Γ' Α'
        exact IH (a.open (βs.map some)) (b.open (βs.map some))
          (by rw [Ty.nodes_openLft]; exact ha) hab .fnptr Δ Γ' Α'
          (Ty.LC_openLft hβ' _ [] hlca) (Ty.LC_openLft hβ' _ [] hlcb) hwa hwb
      simp only [Ty.ClosedIn] at hlcm hlcm'
      have hlcs := Tys.LC_iff.mp hlcm.2.1
      have hlcs' := Tys.LC_iff.mp hlcm'.2.1
      have hb : ∀ i (hi : i < (τs.map (Ty.mapOptLifetimes g)).length),
          (τs.map (Ty.mapOptLifetimes g))[i].nodes < N := fun i hi => by
        have hi' : i < τs.length := by simpa only [List.length_map] using hi
        have := Tys.nodes_getElem_le τs i hi'
        rw [List.getElem_map, Ty.nodes_mapOptLifetimes]
        omega
      have hbτ : (τ.mapOptLifetimes g).nodes < N := by
        rw [Ty.nodes_mapOptLifetimes]; omega
      have hsat := LftCtx.extend_satisfiesList_self (Γ.freshBelow γ) βs
        (LftVarConstraint.openFree (βs.map some) (LftVarConstraint.mapFree g C))
      have hcomp : ∀ k (hk : k < (τs.map (Ty.mapOptLifetimes g)).length),
          ∀ (Γ' : LftCtx) (Α' : LftSet),
          SubtypeM D Δ Γ' Α' .fnptr
              ((τs.map (Ty.mapOptLifetimes g))[k].open (βs.map some))
              ((τs'.map (Ty.mapOptLifetimes g))[k].open (βs.map some)) ∧
            SubtypeM D Δ Γ' Α' .fnptr
              ((τs'.map (Ty.mapOptLifetimes g))[k].open (βs.map some))
              ((τs.map (Ty.mapOptLifetimes g))[k].open (βs.map some)) :=
        fun k hk Γ' Α' =>
        hrec _ _ (hsm βs hlenβ k hk) (hb k hk) (hlcs _ (List.getElem_mem hk))
          (hlcs' _ (List.getElem_mem (hlenm ▸ hk)))
          (hwβ.2.1 _ (List.getElem_mem hk)) (hwβ'.2.1 _ (List.getElem_mem (hlenm ▸ hk))) Γ' Α'
      have hret := hrec _ _ (hτm βs hlenβ) hbτ hlcm.2.2 hlcm'.2.2 hwβ.2.2 hwβ'.2.2
      constructor
      · exact .fnPtr_same (βs := βs) hγ rfl (by simp only [Ty.mapOptLifetimes, hg])
          (by simp only [Ty.mapOptLifetimes, hg]) hlenm (hmk _ (fun x hx => hx)) hwβ.1 rfl
          hwβ.1 hsat (fun k hk => (hcomp k hk _ ∅).2) (hret _ ∅).1
      · refine .fnPtr_same (βs := βs) hγ' rfl (by simp only [Ty.mapOptLifetimes, hg])
          (by simp only [Ty.mapOptLifetimes, hg]) hlenm.symm (hmk _ (fun x hx => ?_)) hwβ.1 rfl
          hwβ.1 hsat (fun k hk => (hcomp k (hlenm ▸ hk) _ ∅).1) (hret _ ∅).2
        simp only [Finset.mem_union] at hx ⊢
        rcases hx with (hx | hx) | hx
        · exact Or.inl (Or.inl hx)
        · exact Or.inr hx
        · exact Or.inl (Or.inr hx)
  | ifThenElse he₀ he₁ h₀ h₁ ih₀ ih₁ =>
      subst he₀; subst he₁
      intro hN m Δ Γ Α hlc hlc' hw hw'
      simp only [Ty.nodes] at hN
      simp only [Ty.ClosedIn] at hlc
      unfold_wfr hw hw'
      have hh₀ := ih₀ (by omega) m Δ Γ Α (by lcv_close) (by lcv_close) hw.2.1 hw'.2.1
      have hh₁ := ih₁ (by omega) m Δ Γ Α (by lcv_close) (by lcv_close) hw.2.2 hw'.2.2
      exact ⟨.ifThenElse rfl rfl hh₀.1 hh₁.1, .ifThenElse rfl rfl hh₀.2 hh₁.2⟩
  | @variants v w T τs τs' V V' he₀ he₁ hlenτ hτ hV hnone hlenυ _ ih =>
      subst he₀; subst he₁
      intro hN m Δ Γ Α hlc hlc' hw hw'
      simp only [Ty.nodes] at hN
      have hc := hlc
      have hc' := hlc'
      simp only [Ty.ClosedIn, Variants.closedIn_iff_tys, Tys.LC_iff] at hc hc'
      obtain ⟨-, ⟨T_d, hd, harity, hVc, hne, -, -⟩, hυw⟩ := Ty.WellFormedL.variants_iff.mp hw
      obtain ⟨-, ⟨T_d', hd', harity', hVc', hne', -, -⟩, hυw'⟩ :=
        Ty.WellFormedL.variants_iff.mp hw'
      have hb : ∀ n υs, Variants.lookup V n = some υs → ∀ k (hk : k < υs.length),
          υs[k].nodes ≤ N := fun n υs hn k hk => by
        have := Tys.nodes_getElem_le υs k hk
        have := Variants.nodes_le_of_mem (Variants.lookup_mem hn)
        omega
      have hih : ∀ n υs υs', Variants.lookup V n = some υs → Variants.lookup V' n = some υs' →
          ∀ k (hk : k < υs.length) (hk' : k < υs'.length),
            SubtypeM D Δ Γ Α m υs[k] υs'[k] ∧ SubtypeM D Δ Γ Α m υs'[k] υs[k] :=
        fun n υs υs' h h' k hk hk' => ih n υs υs' h h' k hk hk' (hb n υs h k hk) m Δ Γ Α
          (hc.2 υs (Variants.lookup_mem h) _ (List.getElem_mem hk))
          (hc'.2 υs' (Variants.lookup_mem h') _ (List.getElem_mem hk'))
          (hυw υs (Variants.lookup_mem h) _ (List.getElem_mem hk))
          (hυw' υs' (Variants.lookup_mem h') _ (List.getElem_mem hk'))
      constructor
      · exact .variants rfl rfl hd' hlenτ harity'.symm hτ hV hVc'.symm hne
          (fun n h h' => h ((hnone n).mpr h'))
          (fun n υs υs' hh => hlenυ n υs υs' hh.1 hh.2)
          (fun n υs υs' hh k hk hk' => (hih n υs υs' hh.1 hh.2 k hk hk').1) rfl
          (fun n υs' hh => absurd hh.2 (by rw [(hnone n).mp hh.1]; simp))
          (fun n υs' hh => absurd hh.2 (by rw [(hnone n).mp hh.1]; simp))
      · exact .variants rfl rfl hd hlenτ.symm harity.symm (fun i hi => (hτ i (by omega)).symm)
          hV.symm hVc.symm hne' (fun n h h' => h ((hnone n).mp h'))
          (fun n υs' υs hh => (hlenυ n υs υs' hh.2 hh.1).symm)
          (fun n υs' υs hh k hk hk' => (hih n υs υs' hh.2 hh.1 k hk' hk).2) rfl
          (fun n υs hh => absurd hh.2 (by rw [(hnone n).mpr hh.1]; simp))
          (fun n υs hh => absurd hh.2 (by rw [(hnone n).mpr hh.1]; simp))

/-- Layout-equivalent values are subtypes of each other in both directions, in any
    context and mode. Only closedness outside the layout annotations is needed. -/
theorem Ty.LayoutEquivalent.subtypeRecCS {D : DeclCtx} {v w : Ty}
    (hD : D.WellFormed) (h : LayoutEquivalent D v w) :
    ∀ (m : SubtypeMode) (Δ : TyVarCtx) (Γ : LftCtx) (Α : LftSet),
      v.ClosedIn [] → w.ClosedIn [] → v.WellFormedL D Δ → w.WellFormedL D Δ →
      SubtypeM D Δ Γ Α m v w ∧ SubtypeM D Δ Γ Α m w v := by
  have key : ∀ N (v w : Ty), v.nodes < N → LayoutEquivalent D v w →
      ∀ (m : SubtypeMode) (Δ : TyVarCtx) (Γ : LftCtx) (Α : LftSet),
        v.ClosedIn [] → w.ClosedIn [] → v.WellFormedL D Δ → w.WellFormedL D Δ →
        SubtypeM D Δ Γ Α m v w ∧ SubtypeM D Δ Γ Α m w v := by
    intro N
    induction N with
    | zero => exact fun v _ hv => absurd hv (Nat.not_lt_zero _)
    | succ N ihN =>
        intro v w hv h
        exact subtypeRec_aux hD N ihN h (by omega)
  exact key _ v w (Nat.lt_succ_self _) h

theorem Ty.LayoutEquivalent.subtype {D : DeclCtx} {v w : Ty}
    (hD : D.WellFormed) (h : LayoutEquivalent D v w) (Δ : TyVarCtx) (Γ : LftCtx)
    (Α : LftSet) (hv : v.WellFormed D Δ) (hw : w.WellFormed D Δ) :
    Subtype D Δ Γ Α v w ∧ Subtype D Δ Γ Α w v :=
  h.subtypeRecCS hD .regular Δ Γ Α hv.closed hw.closed hv.toL hw.toL

/-- **Layout equivalence relates closed values to closed values**: it only
    changes layout annotations, up to compatibility (`Compat.closed_iff`). -/
theorem Ty.LayoutEquivalent.closed_iff {D : DeclCtx} (hD : D.WellFormed) {v w : Ty}
    (h : LayoutEquivalent D v w) : v.Closed ↔ w.Closed := by
  have hlist : ∀ {A : List Nat} {vs ws : List Ty} (hlen : vs.length = ws.length),
      (∀ i (hi : i < vs.length), (vs[i].ClosedIn A ↔ (ws[i]'(hlen ▸ hi)).ClosedIn A)) →
      (Tys.ClosedIn A vs ↔ Tys.ClosedIn A ws) := by
    intro A vs ws hlen hi
    simp only [Tys.LC_iff, List.forall_mem_iff_forall_getElem]
    constructor
    · intro hc i hi'
      exact (hi i (by omega)).mp (hc i (by omega))
    · intro hc i hi'
      exact (hi i hi').mpr (hc i (by omega))
  have key : ∀ N (v w : Ty), v.nodes < N → LayoutEquivalent D v w →
      (v.Closed ↔ w.Closed) := by
    intro N
    induction N with
    | zero => exact fun v _ hv => absurd hv (Nat.not_lt_zero _)
    | succ N ihN =>
        intro v w hN h
        have hsub : ∀ {a b : Ty}, a.nodes < N → LayoutEquivalent D a b →
            (a.Closed ↔ b.Closed) := fun ha hab => ihN _ _ ha hab
        cases h with
        | refl he => subst he; exact Iff.rfl
        | tuple he₀ he₁ hlen hs =>
            subst he₀ he₁
            simp only [Ty.nodes] at hN
            exact hlist hlen fun i hi =>
              hsub (by have := Tys.nodes_getElem_le _ i hi; omega) (hs i hi)
        | mutBorrow he₀ he₁ hp hc =>
            subst he₀ he₁
            simp only [Ty.nodes] at hN
            exact and_congr Iff.rfl (and_congr (hsub (by omega) hp) (hsub (by omega) hc))
        | shrBorrow he₀ he₁ ha =>
            subst he₀ he₁
            simp only [Ty.nodes] at hN
            exact and_congr Iff.rfl (hsub (by omega) ha)
        | mutLoan he₀ he₁ ha =>
            subst he₀ he₁
            simp only [Ty.nodes] at hN
            exact and_congr Iff.rfl (hsub (by omega) ha)
        | shrLoan he₀ he₁ ha =>
            subst he₀ he₁
            simp only [Ty.nodes] at hN
            exact and_congr Iff.rfl (hsub (by omega) ha)
        | resBorrow he₀ he₁ hp hf =>
            subst he₀ he₁
            simp only [Ty.nodes] at hN
            exact and_congr Iff.rfl (and_congr (hsub (by omega) hp)
              (and_congr Iff.rfl (hsub (by omega) hf)))
        | resLoan he₀ he₁ hp hc hf =>
            subst he₀ he₁
            simp only [Ty.nodes] at hN
            exact and_congr Iff.rfl (and_congr (hsub (by omega) hp) (and_congr (hsub (by omega) hc)
              (and_congr Iff.rfl (hsub (by omega) hf))))
        | box he₀ he₁ ha =>
            subst he₀ he₁
            simp only [Ty.nodes] at hN
            exact (hsub (by omega) ha :)
        | adt he₀ he₁ _ hlen hs =>
            subst he₀ he₁
            simp only [Ty.nodes] at hN
            exact and_congr Iff.rfl (hlist hlen fun i hi =>
              hsub (by have := Tys.nodes_getElem_le _ i hi; omega) (hs i hi))
        | cons he₀ he₁ hlenτ hτ hlen hs =>
            subst he₀ he₁
            simp only [Ty.nodes] at hN
            exact and_congr (hlist hlenτ fun i hi => Compat.closed_iff hD (hτ i hi))
              (hlist hlen fun i hi =>
                hsub (by have := Tys.nodes_getElem_le _ i hi; omega) (hs i hi))
        | @variants _ _ T τs τs' V V' he₀ he₁ hlenτ hτ hV hnone hlenυ hs =>
            subst he₀ he₁
            simp only [Ty.nodes] at hN
            have hfield : ∀ n υs υs', Variants.lookup V n = some υs →
                Variants.lookup V' n = some υs' →
                (Tys.ClosedIn [] υs ↔ Tys.ClosedIn [] υs') := fun n υs υs' h h' =>
              hlist (hlenυ n υs υs' h h') fun i hi => hsub (by
                  have := Tys.nodes_getElem_le _ i hi
                  have := Variants.nodes_le_of_mem (Variants.lookup_mem h)
                  omega)
                (hs n υs υs' h h' i hi (by have := hlenυ n υs υs' h h'; omega))
            simp only [Ty.Closed, Ty.ClosedIn, Variants.closedIn_iff_tys]
            refine and_congr (hlist hlenτ fun i hi => Compat.closed_iff hD (hτ i hi)) ⟨?_, ?_⟩
            · intro h υs' hυs'
              obtain ⟨n, hn'⟩ := Variants.exists_lookup_of_mem hυs'
              cases hn : Variants.lookup V n with
              | none =>
                  rw [(hnone n).mp hn] at hn'
                  cases hn'
              | some υs => exact (hfield n υs υs' hn hn').mp (h υs (Variants.lookup_mem hn))
            · intro h υs hυs
              obtain ⟨n, hn⟩ := Variants.exists_lookup_of_mem hυs
              cases hn' : Variants.lookup V' n with
              | none =>
                  rw [(hnone n).mpr hn'] at hn
                  cases hn
              | some υs' => exact (hfield n υs υs' hn hn').mpr (h υs' (Variants.lookup_mem hn'))
        | bot he₀ he₁ hc =>
            subst he₀ he₁
            exact (Compat.closed_iff hD hc :)
        | @fnPtr _ _ n C τs τs' τ τ' he₀ he₁ hlen hs hτ =>
            subst he₀ he₁
            simp only [Ty.nodes] at hN
            have hγ : (List.replicate n Lifetime.static).length = n := List.length_replicate
            have hopen : ∀ {a b : Ty}, a.nodes < N →
                LayoutEquivalent D (a.open ((List.replicate n Lifetime.static).map some))
                  (b.open ((List.replicate n Lifetime.static).map some)) →
                (a.ClosedIn [n] ↔ b.ClosedIn [n]) := by
              intro a b ha hab
              have hn : (a.open ((List.replicate n Lifetime.static).map some)).nodes < N := by
                rw [Ty.nodes_openLft]; exact ha
              exact (Ty.closedIn_iff_openBody hγ _).trans
                ((ihN _ _ hn hab).trans (Ty.closedIn_iff_openBody hγ _).symm)
            exact and_congr Iff.rfl (and_congr (hlist hlen fun i hi =>
              hopen (by have := Tys.nodes_getElem_le _ i hi; omega) (hs _ hγ i hi))
              (hopen (by omega) (hτ _ hγ)))
        | ifThenElse he₀ he₁ h₀ h₁ =>
            subst he₀ he₁
            simp only [Ty.nodes] at hN
            exact and_congr (hsub (by omega) h₀) (hsub (by omega) h₁)
  exact key _ v w (Nat.lt_succ_self _) h

theorem Tys.foldl_union_congr {τs : List Ty} {g g' : Ty → Finset SymbolicId}
    (h : ∀ τ ∈ τs, g τ = g' τ) (init : Finset SymbolicId) :
    τs.foldl (fun acc τ => acc ∪ g τ) init = τs.foldl (fun acc τ => acc ∪ g' τ) init := by
  induction τs generalizing init with
  | nil => rfl
  | cons x xs ih =>
      simp only [List.foldl_cons]
      rw [h x (List.mem_cons_self ..)]
      exact ih (fun τ hτ => h τ (List.mem_cons_of_mem _ hτ)) _

/-- Opening a binder does not change the symbolic ids of a value. -/
theorem Ty.symbolicIds_openLft (βs : List (Option Lifetime)) (τ : Ty) :
    ∀ k, (τ.open βs k).symbolicIds = τ.symbolicIds := by
  induction τ using Ty.induct with
  | lit | var | symbolic => intro k; simp only [Ty.open, Ty.symbolicIds]
  | bot τ _ => intro k; simp only [Ty.open, Ty.symbolicIds]
  | tuple τs ih =>
      intro k
      simp only [Ty.open, Ty.symbolicIds, List.foldl_map]
      exact Tys.foldl_union_congr (fun τ hτ => ih τ hτ k) ∅
  | adt T αs τs ih =>
      intro k
      simp only [Ty.open, Ty.symbolicIds, List.foldl_map]
      exact Tys.foldl_union_congr (fun τ hτ => ih τ hτ k) ∅
  | cons T n τs υs _ ihυ =>
      intro k
      simp only [Ty.open, Ty.symbolicIds, List.foldl_map]
      exact Tys.foldl_union_congr (fun τ hτ => ihυ τ hτ k) ∅
  | mutBorrow α p c ihp ihc => intro k; simp only [Ty.open, Ty.symbolicIds, ihp, ihc]
  | shrBorrow α τ ih => intro k; simp only [Ty.open, Ty.symbolicIds, ih]
  | mutLoan α τ ih => intro k; simp only [Ty.open, Ty.symbolicIds, ih]
  | shrLoan α τ ih => intro k; simp only [Ty.open, Ty.symbolicIds, ih]
  | box τ ih => intro k; simp only [Ty.open, Ty.symbolicIds, ih]
  | resBorrow α p β f ihp ihf => intro k; simp only [Ty.open, Ty.symbolicIds, ihp, ihf]
  | resLoan α p c β f ihp ihc ihf =>
      intro k; simp only [Ty.open, Ty.symbolicIds, ihp, ihc, ihf]
  | fnPtr n C τs τ ihs ih =>
      intro k
      simp only [Ty.open, Ty.symbolicIds, List.foldl_map, ih]
      rw [Tys.foldl_union_congr (fun τ hτ => ihs τ hτ (k + 1)) ∅]
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ => intro k; simp only [Ty.open, Ty.symbolicIds, ih₀, ih₁]
  | variants T τs V _ ihV =>
      intro k
      rw [Ty.open_variants, Ty.symbolicIds_variants, Ty.symbolicIds_variants,
        Variants.unionMap_map_optMap]
      exact Variants.unionMap_congr fun υs hυs => by
        simp only [List.foldl_map]
        exact Tys.foldl_union_congr (fun τ hτ => ihV υs hυs τ hτ k) ∅

end BorrowCheck.BC
