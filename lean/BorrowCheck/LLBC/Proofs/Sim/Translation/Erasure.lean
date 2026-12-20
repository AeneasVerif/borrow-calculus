module

public import BorrowCheck.LLBCA.ToLLBC
public import Mathlib.Data.List.Forall2

@[expose] public section

namespace BorrowCheck.LLBCA

/-- One structural unfolding of the conversion relation; no target layout is selected. -/
theorem ToLLBC.cases_iff {D : BC.DeclCtx} {Δ : TyVarCtx} {v : Value} {w : LLBC.Value} :
    ToLLBC D Δ v w ↔
      match v with
      | .lit _ lv => w = .lit lv.lit
      | .ifThenElse _ _ v₀ _ _ => ToLLBC D Δ v₀ w
      | .var _ v₀ => ToLLBC D Δ v₀ w
      | .tuple vs => ∃ ws, w = .tuple ws ∧ List.Forall₂ (ToLLBC D Δ) vs ws
      | .mutLoan _ ℓ _ _ τ_f _ =>
          ∃ τ, w = .mutLoan ℓ τ ∧ BC.Compat D (τ_f.subst Δ.layoutSubst) τ
      | .mutBorrow ℓ _ _ _ _ v_c =>
          ∃ w_c, w = .mutBorrow ℓ w_c ∧ ToLLBC D Δ v_c w_c
      | .pinnedMutBorrow ℓ _ _ _ _ _ v_c =>
          ∃ w_c, w = .mutBorrow ℓ w_c ∧ ToLLBC D Δ v_c w_c
      | .deadMutBorrow α _ τ_p _ τ_c none =>
          ∃ τ, w = .bot τ ∧ BC.Compat D ((BC.Ty.mutBorrow α τ_p τ_c).subst Δ.layoutSubst) τ
      | .deadMutBorrow _ _ _ _ _ (some v₀) => ToLLBC D Δ v₀ w
      | .cyclicMutLoan _ ℓ _ _ τ_f _ =>
          ∃ τ, w = .cyclicMutLoan ℓ τ ∧ BC.Compat D (τ_f.subst Δ.layoutSubst) τ
      | .cyclicMutBorrow ℓ _ α _ τ_p _ τ_c v_c =>
          ∃ τ w_c, w = .cyclicMutBorrow ℓ τ w_c ∧
            BC.Compat D ((BC.Ty.mutBorrow α τ_p τ_c).subst Δ.layoutSubst) τ ∧
            ToLLBC D Δ v_c w_c
      | .virtualMutLoan _ _ v₀ _ _ | .fakeMutLoan _ v₀ => ToLLBC D Δ v₀ w
      | .shrLoan _ ℓ _ v₀ => ∃ w₀, w = .shrLoan ℓ w₀ ∧ ToLLBC D Δ v₀ w₀
      | .shrBorrow ℓ _ _ _ τ =>
          ∃ τ', w = .shrBorrow ℓ τ' ∧ BC.Compat D (τ.subst Δ.layoutSubst) τ'
      | .deadShrBorrow α _ τ none =>
          ∃ τ', w = .bot τ' ∧ BC.Compat D ((BC.Ty.shrBorrow α τ).subst Δ.layoutSubst) τ'
      | .deadShrBorrow _ _ _ (some v₀) => ToLLBC D Δ v₀ w
      | .bot (some v₀) _ => ToLLBC D Δ v₀ w
      | .resBorrow _ ℓ _ _ τ_p _ _ _ _ _ =>
          ∃ τ, w = .resBorrow ℓ τ ∧ BC.Compat D (τ_p.subst Δ.layoutSubst) τ
      | .activatedResBorrow _ _ _ _ v₀ | .activatedResLoan _ _ _ _ _ v₀ =>
          ToLLBC D Δ v₀ w
      | .cyclicResBorrow ℓ _ _ _ _ _ τ_p _ =>
          ∃ τ, w = .cyclicResBorrow ℓ τ ∧ BC.Compat D (τ_p.subst Δ.layoutSubst) τ
      | .resLoan _ ℓ _ _ _ v_c _ _ _ τ_f _ =>
          ∃ τ w_c, w = .resLoan ℓ w_c τ ∧ ToLLBC D Δ v_c w_c ∧
            BC.Compat D (τ_f.subst Δ.layoutSubst) τ
      | .cyclicResLoan _ ℓ _ _ _ τ_f _ v_c =>
          ∃ τ w_c, w = .cyclicResLoan ℓ τ w_c ∧ ToLLBC D Δ v_c w_c ∧
            BC.Compat D (τ_f.subst Δ.layoutSubst) τ
      | .box v₀ => ∃ id_box w₀, w = .box id_box w₀ ∧ ToLLBC D Δ v₀ w₀
      | .adt T n _ _ τs vs _ _ _ =>
          ∃ τs' ws, w = .adt T n τs' ws ∧
            List.Forall₂ (fun τ τ' => BC.Compat D (τ.subst Δ.layoutSubst) τ') τs τs' ∧
            List.Forall₂ (ToLLBC D Δ) vs ws
      | .variants T n τs vs _ =>
          ∃ τs' ws, w = .adt T n τs' ws ∧
            List.Forall₂ (fun τ τ' => BC.Compat D (τ.subst Δ.layoutSubst) τ') τs τs' ∧
            List.Forall₂ (ToLLBC D Δ) vs ws
      | .bot none τ => ∃ τ', w = .bot τ' ∧ BC.Compat D (τ.subst Δ.layoutSubst) τ'
      | .fnPtr f τs _ _ =>
          ∃ τs', τs'.map BC.Ty.eraseLifetimes =
              τs.map (fun τ => (τ.subst Δ.layoutSubst).eraseLifetimes) ∧
            w = .fnPtr f τs' := by
  constructor
  · intro h
    cases h with
    | lit hv hw => subst hv; exact hw
    | ifThenElse hv h => subst hv; exact h
    | var hv h => subst hv; exact h
    | tuple hv hw hlen hs =>
        subst hv
        exact ⟨_, hw, List.forall₂_of_length_eq_of_get hlen (fun i hi hj => hs i hi)⟩
    | mutLoan hv hc hw => subst hv; exact ⟨_, hw, hc⟩
    | mutBorrow hv h hw => subst hv; exact ⟨_, hw, h⟩
    | deadMutBorrowNone hv hc hw => subst hv; exact ⟨_, hw, hc⟩
    | deadMutBorrowSome hv h => subst hv; exact h
    | cyclicMutLoan hv hc hw => subst hv; exact ⟨_, hw, hc⟩
    | cyclicMutBorrow hv hc h hw => subst hv; exact ⟨_, _, hw, hc, h⟩
    | pinnedMutBorrow hv h hw => subst hv; exact ⟨_, hw, h⟩
    | virtualMutLoan hv h => subst hv; exact h
    | fakeMutLoan hv h => subst hv; exact h
    | shrLoan hv h hw => subst hv; exact ⟨_, hw, h⟩
    | shrBorrow hv hc hw => subst hv; exact ⟨_, hw, hc⟩
    | deadShrBorrowNone hv hc hw => subst hv; exact ⟨_, hw, hc⟩
    | deadShrBorrowSome hv h => subst hv; exact h
    | resBorrow hv hc hw | cyclicResBorrow hv hc hw => subst hv; exact ⟨_, hw, hc⟩
    | activatedResBorrow hv h | activatedResLoan hv h => subst hv; exact h
    | resLoan hv h hc hw | cyclicResLoan hv h hc hw =>
        subst hv; exact ⟨_, _, hw, h, hc⟩
    | box hv h hw => subst hv; exact ⟨_, _, hw, h⟩
    | adt hv ht hvlen htypes hs hw =>
        subst hv
        exact ⟨_, _, hw,
          List.forall₂_of_length_eq_of_get ht (fun i hi hj => htypes i hi),
          List.forall₂_of_length_eq_of_get hvlen (fun i hi hj => hs i hi)⟩
    | variants hv ht hvlen htypes hs hw =>
        subst hv
        exact ⟨_, _, hw,
          List.forall₂_of_length_eq_of_get ht (fun i hi hj => htypes i hi),
          List.forall₂_of_length_eq_of_get hvlen (fun i hi hj => hs i hi)⟩
    | botNone hv hc hw => subst hv; exact ⟨_, hw, hc⟩
    | botSome hv h => subst hv; exact h
    | fnPtr hv he hw => subst hv; exact ⟨_, he, hw⟩
  · cases v with
    | lit q lv => intro h; exact .lit rfl h
    | ifThenElse s b v τ_i_0 τ => intro h; exact .ifThenElse rfl h
    | var a v => intro h; exact .var rfl h
    | tuple vs =>
        rintro ⟨ws, hw, hs⟩
        exact .tuple rfl hw hs.length_eq (fun i hi => hs.get hi (by simpa [← hs.length_eq] using hi))
    | mutLoan vis ℓ α₀ α τ_f τs =>
        rintro ⟨τ, hw, hc⟩
        exact .mutLoan rfl hc hw
    | mutBorrow ℓ α₀ α τ₀ τ v =>
        rintro ⟨w_c, hw, h⟩
        exact .mutBorrow rfl h hw
    | deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c v? =>
        cases v? with
        | none => rintro ⟨τ, hw, hc⟩; exact .deadMutBorrowNone rfl hc hw
        | some v => intro h; exact .deadMutBorrowSome rfl h
    | cyclicMutLoan vis ℓ Α_c α τ_f τs =>
        rintro ⟨τ, hw, hc⟩
        exact .cyclicMutLoan rfl hc hw
    | cyclicMutBorrow ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c v =>
        rintro ⟨τ, w_c, hw, hc, h⟩
        exact .cyclicMutBorrow rfl hc h hw
    | pinnedMutBorrow ℓ α₀ β_c τ_p_0 τ_p τ_c v =>
        rintro ⟨w_c, hw, h⟩
        exact .pinnedMutBorrow rfl h hw
    | virtualMutLoan α₀ α v τ τs => intro h; exact .virtualMutLoan rfl h
    | fakeMutLoan α v => intro h; exact .fakeMutLoan rfl h
    | shrLoan vis ℓ α v => rintro ⟨w₀, hw, h⟩; exact .shrLoan rfl h hw
    | shrBorrow ℓ α₀ τ₀ α τ => rintro ⟨τ', hw, hc⟩; exact .shrBorrow rfl hc hw
    | deadShrBorrow α τ₀ τ v? =>
        cases v? with
        | none => rintro ⟨τ', hw, hc⟩; exact .deadShrBorrowNone rfl hc hw
        | some v => intro h; exact .deadShrBorrowSome rfl h
    | box v => rintro ⟨id_box, w₀, hw, h⟩; exact .box rfl h hw
    | resBorrow res_b ℓ α₀ α τ_p τs β₀ β τ_f_0 τ_f =>
        rintro ⟨τ, hw, hc⟩; exact .resBorrow rfl hc hw
    | activatedResBorrow α τ_p β τ_f v => intro h; exact .activatedResBorrow rfl h
    | cyclicResBorrow ℓ Α_c β₀ β τ_f_0 τ_f τ_p τs =>
        rintro ⟨τ, hw, hc⟩; exact .cyclicResBorrow rfl hc hw
    | resLoan res ℓ α₀ α τ_p v_c vis β₀ β τ_f τs =>
        rintro ⟨τ, w_c, hw, h, hc⟩; exact .resLoan rfl h hc hw
    | activatedResLoan α τ_p τ_c β τ_f v => intro h; exact .activatedResLoan rfl h
    | cyclicResLoan vis ℓ Α_c β₀ β τ_f τs v_c =>
        rintro ⟨τ, w_c, hw, h, hc⟩; exact .cyclicResLoan rfl h hc hw
    | adt T n cons αs τs vs =>
        rintro ⟨τs', ws, hw, ht, hs⟩
        exact .adt rfl ht.length_eq hs.length_eq
          (fun i hi => ht.get hi (by simpa [← ht.length_eq] using hi))
          (fun i hi => hs.get hi (by simpa [← hs.length_eq] using hi)) hw
    | variants T n τs vs V =>
        rintro ⟨τs', ws, hw, ht, hs⟩
        exact .variants rfl ht.length_eq hs.length_eq
          (fun i hi => ht.get hi (by simpa [← ht.length_eq] using hi))
          (fun i hi => hs.get hi (by simpa [← hs.length_eq] using hi)) hw
    | bot ov τ =>
        cases ov with
        | none => rintro ⟨τ', hw, hc⟩; exact .botNone rfl hc hw
        | some v => intro h; exact .botSome rfl h
    | fnPtr f τs τ_fn => rintro ⟨τs', he, hw⟩; exact .fnPtr rfl he hw

theorem ToLLBC.list_lookup {D : BC.DeclCtx} {Δ : TyVarCtx}
    {vs : List Value} {ws : List LLBC.Value} (h : List.Forall₂ (ToLLBC D Δ) vs ws)
    {i : Nat} {v : Value} (hv : vs[i]? = some v) :
    ∃ w, ws[i]? = some w ∧ ToLLBC D Δ v w := by
  obtain ⟨hi, he⟩ := List.getElem_of_getElem? hv
  have hj : i < ws.length := by simpa only [← h.length_eq] using hi
  refine ⟨ws[i], List.getElem?_eq_getElem hj, ?_⟩
  simpa only [List.get_eq_getElem, he] using h.get hi hj

theorem ToLLBC.list_set {D : BC.DeclCtx} {Δ : TyVarCtx}
    {vs : List Value} {ws : List LLBC.Value} (h : List.Forall₂ (ToLLBC D Δ) vs ws)
    {v : Value} {w : LLBC.Value} (hv : ToLLBC D Δ v w) (i : Nat) :
    List.Forall₂ (ToLLBC D Δ) (vs.set i v) (ws.set i w) := by
  induction h generalizing i with
  | nil => simp
  | cons h hs ih =>
      cases i with
      | zero => exact .cons hv hs
      | succ i => exact .cons h (ih i)

private theorem loans_of_pointwise {vs : List Value} {ws : List LLBC.Value}
    (hlen : vs.length = ws.length)
    (h : ∀ i (hi : i < vs.length), ws[i].loans = vs[i].loans) :
    LLBC.Values.loans ws = Values.loans vs := by
  induction vs generalizing ws with
  | nil =>
      have hw : ws = [] := by simpa using hlen.symm
      subst ws
      rfl
  | cons v vs ih =>
      cases ws with
      | nil => simp at hlen
      | cons w ws =>
          simp only [Values.loans, LLBC.Values.loans]
          have h0 : w.loans = v.loans := by
            exact h 0 (by simp)
          rw [h0]
          congr 1
          exact ih (by simpa using hlen) (fun i hi => h (i + 1) (by simpa using hi))

theorem ToLLBC.loans_eq {D : BC.DeclCtx} {Δ : TyVarCtx} {v : Value} {w : LLBC.Value}
    (h : ToLLBC D Δ v w) : w.loans = v.loans := by
  induction h with
  | lit hv hw => subst hv; subst hw; rfl
  | ifThenElse hv h ih => subst hv; exact ih
  | var hv h ih => subst hv; exact ih
  | tuple hv hw hlen hs ih => subst hv; subst hw; exact loans_of_pointwise hlen ih
  | mutLoan hv hc hw => subst hv; subst hw; rfl
  | mutBorrow hv h hw ih => subst hv; subst hw; exact congrArg _ ih
  | deadMutBorrowNone hv hc hw => subst hv; subst hw; rfl
  | deadMutBorrowSome hv h ih => subst hv; exact ih
  | cyclicMutLoan hv hc hw => subst hv; subst hw; rfl
  | cyclicMutBorrow hv hc h hw ih => subst hv; subst hw; exact congrArg _ ih
  | pinnedMutBorrow hv h hw ih => subst hv; subst hw; exact congrArg _ ih
  | virtualMutLoan hv h ih => subst hv; exact ih
  | fakeMutLoan hv h ih => subst hv; exact ih
  | shrLoan hv h hw ih => subst hv; subst hw; exact congrArg _ ih
  | shrBorrow hv hc hw => subst hv; subst hw; rfl
  | deadShrBorrowNone hv hc hw => subst hv; subst hw; rfl
  | deadShrBorrowSome hv h ih => subst hv; exact ih
  | resBorrow hv hc hw | cyclicResBorrow hv hc hw => subst hv; subst hw; rfl
  | activatedResBorrow hv h ih | activatedResLoan hv h ih => subst hv; exact ih
  | resLoan hv h hc hw ih | cyclicResLoan hv h hc hw ih =>
      subst hv; subst hw; exact congrArg _ ih
  | box hv h hw ih => subst hv; subst hw; exact ih
  | adt hv ht hvlen htypes hs hw ih => subst hv; subst hw; exact loans_of_pointwise hvlen ih
  | variants hv ht hvlen htypes hs hw ih =>
      subst hv; subst hw; exact loans_of_pointwise hvlen ih
  | botNone hv hc hw => subst hv; subst hw; rfl
  | botSome hv h ih => subst hv; exact ih
  | fnPtr hv he hw => subst hv; subst hw; rfl

theorem ToLLBC.list_loans_eq {D : BC.DeclCtx} {Δ : TyVarCtx}
    {vs : List Value} {ws : List LLBC.Value} (h : List.Forall₂ (ToLLBC D Δ) vs ws) :
    LLBC.Values.loans ws = Values.loans vs := by
  induction h with
  | nil => rfl
  | cons hv hs ih =>
      simp only [Values.loans, LLBC.Values.loans]
      rw [hv.loans_eq, ih]

theorem EnvToLLBC.withUp {D : BC.DeclCtx} {Δ : TyVarCtx} {Ω_r : Env} {Ω_l : LLBC.Env}
    (h : EnvToLLBC D Δ Ω_r Ω_l) (U : Finset BC.LftConstraint) :
    EnvToLLBC D Δ (Ω_r.withUp U) Ω_l := by
  induction h with
  | empty hr hl =>
      subst hr hl
      exact .empty rfl rfl
  | frame hr hl _ ih =>
      subst hr hl
      exact .frame rfl rfl ih
  | binding hr hl hv _ ih =>
      subst hr hl
      exact .binding rfl rfl hv ih

theorem EnvToLLBC.cons {D : BC.DeclCtx} {Δ : TyVarCtx} {Ω_r : Env} {Ω_l : LLBC.Env}
    (h : EnvToLLBC D Δ Ω_r Ω_l) (b : Binder) {v : Value} {w : LLBC.Value}
    (hv : ToLLBC D Δ v w) :
    EnvToLLBC D Δ ⟨.binding b v :: Ω_r.elems, Ω_r.upConstraints⟩ (Ω_l.cons b w) :=
  .binding rfl rfl hv h

theorem EnvToLLBC.pushFrame {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Ω_r : Env} {Ω_l : LLBC.Env} (h : EnvToLLBC D Δ Ω_r Ω_l) :
    EnvToLLBC D Δ Ω_r.pushFrame Ω_l.pushFrame := .frame rfl rfl h

theorem EnvToLLBC.pushAnon {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Ω_r : Env} {Ω_l : LLBC.Env} (h : EnvToLLBC D Δ Ω_r Ω_l)
    {v : Value} {w : LLBC.Value} (hv : ToLLBC D Δ v w) :
    EnvToLLBC D Δ (Ω_r.pushAnon v) (Ω_l.pushAnon w) := .binding rfl rfl hv h

theorem EnvToLLBC.consAnon {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Ω_r : Env} {Ω_l : LLBC.Env} (h : EnvToLLBC D Δ Ω_r Ω_l)
    {v : Value} {w : LLBC.Value} (hv : ToLLBC D Δ v w) :
    EnvToLLBC D Δ (Env.consAnon v Ω_r) (LLBC.Env.consAnon w Ω_l) := .binding rfl rfl hv h

theorem EnvToLLBC.consAnonList {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Ω_r : Env} {Ω_l : LLBC.Env} (h : EnvToLLBC D Δ Ω_r Ω_l)
    {vs : List Value} {ws : List LLBC.Value} (hs : List.Forall₂ (ToLLBC D Δ) vs ws) :
    EnvToLLBC D Δ (Env.consAnonList vs Ω_r) (LLBC.Env.consAnonList ws Ω_l) := by
  induction hs with
  | nil => exact h
  | cons hv hs ih => exact ih.consAnon hv

theorem EnvToLLBC.cons_inv {D : BC.DeclCtx} {Δ : TyVarCtx} {Ω_r : Env} {Ω_l : LLBC.Env}
    {b : Binder} {v : Value} (h : EnvToLLBC D Δ ⟨.binding b v :: Ω_r.elems, Ω_r.upConstraints⟩ Ω_l) :
    ∃ w Ω'_l, Ω_l = Ω'_l.cons b w ∧ ToLLBC D Δ v w ∧ EnvToLLBC D Δ Ω_r Ω'_l := by
  cases h with
  | empty hr hl =>
      simp [Env.mk.injEq] at hr
  | frame hr hl h =>
      simp [Env.pushFrame, Env.mk.injEq] at hr
  | @binding Ω_r' Ω_tail Ω_l Ω'_l b' v' w hr hl hv htail =>
      simp only [Env.mk.injEq, List.cons.injEq, EnvElem.binding.injEq] at hr
      obtain ⟨⟨⟨hb, hv'⟩, ht⟩, hu⟩ := hr
      subst b'; subst v'
      have hΩ : Ω_r = Ω_tail := by
        cases Ω_r
        cases Ω_tail
        simp only [Env.mk.injEq]
        exact ⟨ht, hu⟩
      subst Ω_tail
      exact ⟨w, Ω'_l, hl, hv, htail⟩

/-- Decompose the actual related target held prefix, rather than choose one. -/
theorem EnvToLLBC.consAnonList_inv {D : BC.DeclCtx} {Δ : TyVarCtx}
    {vs : List Value} {Ω_r : Env} {Ω_l : LLBC.Env}
    (h : EnvToLLBC D Δ (Env.consAnonList vs Ω_r) Ω_l) :
    ∃ ws Ω'_l, Ω_l = LLBC.Env.consAnonList ws Ω'_l ∧
      List.Forall₂ (ToLLBC D Δ) vs ws ∧ EnvToLLBC D Δ Ω_r Ω'_l := by
  induction vs generalizing Ω_l with
  | nil => exact ⟨[], Ω_l, rfl, .nil, h⟩
  | cons v vs ih =>
      obtain ⟨w, Ω_tail, hΩ, hv, htail⟩ := EnvToLLBC.cons_inv h
      obtain ⟨ws, Ω'_l, ht, hvs, hbase⟩ := ih htail
      refine ⟨w :: ws, Ω'_l, ?_, .cons hv hvs, hbase⟩
      simpa only [ht, LLBC.Env.consAnonList, LLBC.Env.consAnon] using hΩ

theorem EnvToLLBC.length_eq {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Ω_r : Env} {Ω_l : LLBC.Env} (h : EnvToLLBC D Δ Ω_r Ω_l) :
    Ω_r.elems.length = Ω_l.elems.length := by
  induction h with
  | empty hr hl => subst hr; subst hl; rfl
  | frame hr hl h ih => subst hr; subst hl; exact congrArg Nat.succ ih
  | binding hr hl hv h ih => subst hr; subst hl; exact congrArg Nat.succ ih

theorem EnvToLLBC.bindings {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Ω_r : Env} {Ω_l : LLBC.Env} (h : EnvToLLBC D Δ Ω_r Ω_l) :
    List.Forall₂ (fun p q => p.1 = q.1 ∧ ToLLBC D Δ p.2 q.2) Ω_r.bindings Ω_l.bindings := by
  induction h with
  | empty hr hl => subst hr; subst hl; exact .nil
  | frame hr hl h ih =>
      subst hr; subst hl
      simpa [Env.bindings, LLBC.Env.bindings, Env.pushFrame, LLBC.Env.pushFrame] using ih
  | binding hr hl hv h ih =>
      subst hr; subst hl
      simp only [Env.bindings, LLBC.Env.bindings, LLBC.Env.cons, List.filterMap_cons]
      exact .cons ⟨rfl, hv⟩ ih

theorem EnvToLLBC.loans_eq {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Ω_r : Env} {Ω_l : LLBC.Env} (h : EnvToLLBC D Δ Ω_r Ω_l) :
    Ω_l.loans = Ω_r.loans := by
  induction h with
  | empty hr hl => subst hr; subst hl; rfl
  | frame hr hl h ih =>
      subst hr; subst hl
      simpa [Env.loans, LLBC.Env.loans, Env.bindings, LLBC.Env.bindings,
        Env.pushFrame, LLBC.Env.pushFrame] using ih
  | binding hr hl hv h ih =>
      subst hr; subst hl
      simpa [Env.loans, LLBC.Env.loans, Env.bindings, LLBC.Env.bindings,
        LLBC.Env.cons, hv.loans_eq] using ih

theorem EnvToLLBC.curFrame {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Ω_r : Env} {Ω_l : LLBC.Env} (h : EnvToLLBC D Δ Ω_r Ω_l) :
    EnvToLLBC D Δ Ω_r.curFrame Ω_l.curFrame := by
  induction h with
  | empty hr hl => subst hr; subst hl; exact .empty rfl rfl
  | frame hr hl h ih => subst hr; subst hl; exact .empty rfl rfl
  | binding hr hl hv h ih =>
      subst hr; subst hl
      simpa [Env.curFrame, LLBC.Env.curFrame, LLBC.Env.cons] using ih.cons _ hv

theorem EnvToLLBC.outFrames {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Ω_r : Env} {Ω_l : LLBC.Env} (h : EnvToLLBC D Δ Ω_r Ω_l) :
    EnvToLLBC D Δ Ω_r.outFrames Ω_l.outFrames := by
  induction h with
  | empty hr hl => subst hr; subst hl; exact .empty rfl rfl
  | frame hr hl h ih => subst hr; subst hl; exact h.withUp ∅
  | binding hr hl hv h ih =>
      subst hr; subst hl
      simpa [Env.outFrames, LLBC.Env.outFrames, LLBC.Env.cons] using ih

theorem EnvToLLBC.popFrame {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Ω_r : Env} {Ω_l : LLBC.Env} (h : EnvToLLBC D Δ Ω_r Ω_l) :
    EnvToLLBC D Δ Ω_r.popFrame Ω_l.popFrame := by
  induction h with
  | empty hr hl => subst hr; subst hl; exact .empty rfl rfl
  | frame hr hl h ih => subst hr; subst hl; exact h
  | binding hr hl hv h ih =>
      subst hr; subst hl
      simpa [Env.popFrame, LLBC.Env.popFrame, Env.popFrameElems, LLBC.Env.popFrameElems,
        LLBC.Env.cons] using ih.cons .anon hv

theorem EnvToLLBC.pushCallFrame {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Ω_r Ω_c : Env} {Ω_l Ω_cl : LLBC.Env}
    (hc : EnvToLLBC D Δ Ω_c Ω_cl) (h : EnvToLLBC D Δ Ω_r Ω_l) :
    EnvToLLBC D Δ (Ω_c.pushCallFrame Ω_r) (Ω_cl.pushCallFrame Ω_l) := by
  induction hc with
  | empty hr hl =>
      subst hr; subst hl
      exact (h.pushFrame).withUp _
  | frame hr hl hc ih => subst hr; subst hl; exact ih.pushFrame
  | binding hr hl hv hc ih =>
      subst hr; subst hl
      simpa [Env.pushCallFrame, LLBC.Env.pushCallFrame, LLBC.Env.cons] using ih.cons _ hv

/-- Source binding positions skip frames; target element positions do not. -/
def Env.bindingPos : List EnvElem → Nat → Nat
  | [], i => i
  | .frame :: es, i => Env.bindingPos es i + 1
  | .binding _ _ :: _, 0 => 0
  | .binding _ _ :: es, i + 1 => Env.bindingPos es i + 1

def Env.toLLBCPos (Ω : Env) (i : Nat) : Nat := Env.bindingPos Ω.elems i

theorem EnvToLLBC.lookup {D : BC.DeclCtx} {Δ : TyVarCtx} {Ω_r : Env} {Ω_l : LLBC.Env}
    (h : EnvToLLBC D Δ Ω_r Ω_l) {i : Nat} {v : Value} (hl : Ω_r.lookup i = some v) :
    ∃ w, Ω_l.lookup (Ω_r.toLLBCPos i) = some w ∧ ToLLBC D Δ v w := by
  induction h generalizing i with
  | empty hr ht => subst hr; simp [Env.lookup, Env.bindings] at hl
  | frame hr ht h ih =>
      subst hr; subst ht
      obtain ⟨w, hw, hv⟩ := ih (by simpa [Env.lookup, Env.bindings, Env.pushFrame] using hl)
      refine ⟨w, ?_, hv⟩
      simpa [Env.toLLBCPos, Env.bindingPos, Env.pushFrame, LLBC.Env.pushFrame,
        LLBC.Env.lookup] using hw
  | binding hr ht hv h ih =>
      subst hr; subst ht
      cases i with
      | zero =>
          simp [Env.lookup, Env.bindings] at hl
          subst v
          exact ⟨_, rfl, hv⟩
      | succ i =>
          obtain ⟨w, hw, hv'⟩ := ih (by simpa [Env.lookup, Env.bindings] using hl)
          refine ⟨w, ?_, hv'⟩
          simpa [Env.toLLBCPos, Env.bindingPos, LLBC.Env.cons, LLBC.Env.lookup] using hw

private theorem update_cons_succ (e : LLBC.EnvElem) (es : List LLBC.EnvElem)
    (i : Nat) (v : LLBC.Value) :
    (LLBC.Env.mk (e :: es)).update (i + 1) v =
      ⟨e :: ((LLBC.Env.mk es).update i v).elems⟩ := by
  cases h : es[i]? with
  | none => simp [LLBC.Env.update, h]
  | some elem =>
      cases elem with
      | frame => simp [LLBC.Env.update, h]
      | binding b w => simp [LLBC.Env.update, h]

theorem _root_.BorrowCheck.LLBC.Env.update_cons_succ (e : LLBC.EnvElem)
    (es : List LLBC.EnvElem) (i : Nat) (v : LLBC.Value) :
    (LLBC.Env.mk (e :: es)).update (i + 1) v =
      ⟨e :: ((LLBC.Env.mk es).update i v).elems⟩ :=
  BorrowCheck.LLBCA.update_cons_succ e es i v

theorem EnvToLLBC.update {D : BC.DeclCtx} {Δ : TyVarCtx} {Ω_r : Env} {Ω_l : LLBC.Env}
    (h : EnvToLLBC D Δ Ω_r Ω_l) {v : Value} {w : LLBC.Value}
    (hv : ToLLBC D Δ v w) (i : Nat) :
    EnvToLLBC D Δ (Ω_r.update i v) (Ω_l.update (Ω_r.toLLBCPos i) w) := by
  induction h generalizing i with
  | empty hr hl =>
      subst hr; subst hl
      simp only [Env.update, Env.updateElems, Env.toLLBCPos, Env.bindingPos, LLBC.Env.empty,
        LLBC.Env.update, List.getElem?_nil]
      exact .empty rfl rfl
  | frame hr hl h ih =>
      subst hr; subst hl
      simpa [Env.update, Env.updateElems, Env.toLLBCPos, Env.bindingPos, Env.pushFrame,
        LLBC.Env.pushFrame, update_cons_succ] using (ih i).pushFrame
  | binding hr hl hval h ih =>
      subst hr; subst hl
      cases i with
      | zero => exact h.cons _ hv
      | succ i =>
          simpa [Env.update, Env.updateElems, Env.toLLBCPos, Env.bindingPos, LLBC.Env.cons,
            update_cons_succ] using (ih i).cons _ hval

theorem EnvToLLBC.findVarPos {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Ω_r : Env} {Ω_l : LLBC.Env} (h : EnvToLLBC D Δ Ω_r Ω_l) (x : String) :
    Ω_l.findVarPos x = Ω_r.findVarPos x := by
  induction h with
  | empty hr hl => subst hr; subst hl; rfl
  | frame hr hl h ih => subst hr; subst hl; rfl
  | @binding Ω_r Ω'_r Ω_l Ω'_l b v w hr hl hv h ih =>
      subst hr; subst hl
      simpa [Env.findVarPos, LLBC.Env.findVarPos, Env.curFrame, LLBC.Env.curFrame,
        Env.bindings, LLBC.Env.cons, List.findIdx?_cons] using
        congrArg (fun p : Option Nat => if b == .named x then some 0 else p.map (fun j => j + 1)) ih

theorem Env.toLLBCPos_of_findVarPos {Ω : Env} {x : String} {i : Nat}
    (hf : Ω.findVarPos x = some i) : Ω.toLLBCPos i = i := by
  cases Ω with
  | mk es _ =>
      induction es generalizing i with
      | nil => simp [Env.findVarPos, Env.curFrame, Env.bindings] at hf
      | cons e es ih =>
          cases e with
          | frame => simp [Env.findVarPos, Env.curFrame, Env.bindings] at hf
          | binding b v =>
              have hf' : (if b == .named x then some 0 else
                  (Env.mk es ∅).findVarPos x |>.map (fun j => j + 1)) = some i := by
                simpa [Env.findVarPos, Env.curFrame, Env.bindings, List.findIdx?_cons] using hf
              by_cases hb : b == .named x
              · simp [hb] at hf'
                subst i
                rfl
              · cases ht : (Env.mk es ∅).findVarPos x with
                | none => simp [hb, ht] at hf'
                | some j =>
                    simp [hb, ht] at hf'
                    subst i
                    simpa only [Env.toLLBCPos, Env.bindingPos] using
                      congrArg (fun j => j + 1) (ih ht)

theorem EnvToLLBC.lookupVar {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Ω_r : Env} {Ω_l : LLBC.Env} (h : EnvToLLBC D Δ Ω_r Ω_l)
    {x : String} {v : Value} (hl : Ω_r.lookupVar x = some v) :
    ∃ w, Ω_l.lookupVar x = some w ∧ ToLLBC D Δ v w := by
  obtain ⟨i, hf, hi⟩ := Option.bind_eq_some_iff.mp hl
  obtain ⟨w, hw, hv⟩ := h.lookup hi
  refine ⟨w, ?_, hv⟩
  simpa only [LLBC.Env.lookupVar, h.findVarPos, hf, Option.bind_some,
    Env.toLLBCPos_of_findVarPos hf] using hw

/-- A successful target lookup corresponds to an actual source binding. -/
theorem EnvToLLBC.lookup_right {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Ω_r : Env} {Ω_l : LLBC.Env} (h : EnvToLLBC D Δ Ω_r Ω_l)
    {j : Nat} {w : LLBC.Value} (hl : Ω_l.lookup j = some w) :
    ∃ i v, Ω_r.lookup i = some v ∧ Ω_r.toLLBCPos i = j ∧ ToLLBC D Δ v w := by
  induction h generalizing j with
  | empty hr ht =>
      subst ht
      simp [LLBC.Env.lookup, LLBC.Env.empty] at hl
  | frame hr ht h ih =>
      subst hr; subst ht
      cases j with
      | zero => simp [LLBC.Env.lookup, LLBC.Env.pushFrame] at hl
      | succ j =>
          obtain ⟨i, v, hv, hi, he⟩ := ih
            (by simpa [LLBC.Env.lookup, LLBC.Env.pushFrame] using hl)
          refine ⟨i, v, ?_, ?_, he⟩
          · simpa [Env.lookup, Env.bindings, Env.pushFrame] using hv
          · simpa [Env.toLLBCPos, Env.bindingPos, Env.pushFrame] using congrArg Nat.succ hi
  | binding hr ht hv h ih =>
      subst hr; subst ht
      cases j with
      | zero =>
          simp [LLBC.Env.lookup, LLBC.Env.cons] at hl
          subst w
          exact ⟨0, _, rfl, rfl, hv⟩
      | succ j =>
          obtain ⟨i, v, hv', hi, he⟩ := ih
            (by simpa [LLBC.Env.lookup, LLBC.Env.cons] using hl)
          refine ⟨i + 1, v, ?_, ?_, he⟩
          · simpa [Env.lookup, Env.bindings] using hv'
          · simpa [Env.toLLBCPos, Env.bindingPos] using congrArg Nat.succ hi

theorem EnvToLLBC.skeleton {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Ω_r : Env} {Ω_l : LLBC.Env} (h : EnvToLLBC D Δ Ω_r Ω_l) :
    Ω_r.elems.map (fun e => match e with | .frame => none | .binding b _ => some b) =
      Ω_l.elems.map (fun e => match e with | .frame => none | .binding b _ => some b) := by
  induction h with
  | empty hr hl => subst hr; subst hl; rfl
  | frame hr hl h ih =>
      subst hr; subst hl
      exact congrArg (List.cons none) ih
  | binding hr hl hv h ih =>
      subst hr; subst hl
      exact congrArg (List.cons _) ih

theorem EnvToLLBC.frames {D : BC.DeclCtx} {Δ : TyVarCtx} {Ω_r : Env} {Ω_l : LLBC.Env}
    (h : EnvToLLBC D Δ Ω_r Ω_l) :
    Ω_r.frames = Ω_l.elems.map (fun e => match e with | .frame => true | .binding _ _ => false) := by
  induction h with
  | empty hr hl => subst hr; subst hl; rfl
  | frame hr hl h ih =>
      subst hr; subst hl
      exact congrArg (List.cons true) ih
  | binding hr hl hv h ih =>
      subst hr; subst hl
      exact congrArg (List.cons false) ih

theorem EnvToLLBC.of_frames_bindings {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Ω_r : Env} {Ω_l : LLBC.Env}
    (hf : Ω_r.frames =
      Ω_l.elems.map (fun e => match e with | .frame => true | .binding _ _ => false))
    (hb : List.Forall₂ (fun p q => p.1 = q.1 ∧ ToLLBC D Δ p.2 q.2) Ω_r.bindings Ω_l.bindings) :
    EnvToLLBC D Δ Ω_r Ω_l := by
  obtain ⟨rs, U⟩ := Ω_r
  obtain ⟨ls⟩ := Ω_l
  induction rs generalizing ls with
  | nil =>
      cases ls with
      | nil => exact .empty rfl rfl
      | cons l ls => simp [Env.frames] at hf
  | cons r rs ih =>
      cases ls with
      | nil => simp [Env.frames] at hf
      | cons l ls =>
          cases r with
          | frame =>
              cases l with
              | frame =>
                  simp only [Env.frames, List.map_cons, List.cons.injEq, true_and] at hf
                  simp only [Env.bindings, LLBC.Env.bindings, List.filterMap_cons] at hb
                  exact .frame rfl rfl (ih ls hf hb)
              | binding b v => simp [Env.frames] at hf
          | binding b v =>
              cases l with
              | frame => simp [Env.frames] at hf
              | binding b' w =>
                  simp only [Env.frames, List.map_cons, List.cons.injEq, true_and] at hf
                  simp only [Env.bindings, LLBC.Env.bindings, List.filterMap_cons] at hb
                  cases hb with
                  | cons hv ht =>
                      obtain ⟨he, hv⟩ := hv
                      dsimp only at he
                      subst b'
                      exact .binding rfl rfl hv (ih ls hf ht)

mutual

theorem ToLLBC.exists (D : BC.DeclCtx) (Δ : TyVarCtx) (v : Value) :
    ∃ w, ToLLBC D Δ v w := by
  cases v with
  | lit q lv => exact ⟨.lit lv.lit, .lit rfl rfl⟩
  | ifThenElse s b v τ_i_0 τ =>
      obtain ⟨w, h⟩ := ToLLBC.exists D Δ v
      exact ⟨w, .ifThenElse rfl h⟩
  | var a v =>
      obtain ⟨w, h⟩ := ToLLBC.exists D Δ v
      exact ⟨w, .var rfl h⟩
  | tuple vs =>
      obtain ⟨ws, h⟩ := ToLLBC.list_exists D Δ vs
      exact ⟨.tuple ws, .tuple rfl rfl h.length_eq
        (fun i hi => h.get hi (by simpa only [← h.length_eq] using hi))⟩
  | mutLoan vis ℓ α₀ α τ_f τs =>
      exact ⟨.mutLoan ℓ (τ_f.subst Δ.layoutSubst), .mutLoan rfl (.refl) rfl⟩
  | mutBorrow ℓ α₀ α τ₀ τ v =>
      obtain ⟨w, h⟩ := ToLLBC.exists D Δ v
      exact ⟨.mutBorrow ℓ w, .mutBorrow rfl h rfl⟩
  | deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c v? =>
      cases v? with
      | none =>
          exact ⟨.bot ((BC.Ty.mutBorrow α τ_p τ_c).subst Δ.layoutSubst),
            .deadMutBorrowNone rfl (.refl) rfl⟩
      | some v =>
          obtain ⟨w, h⟩ := ToLLBC.exists D Δ v
          exact ⟨w, .deadMutBorrowSome rfl h⟩
  | cyclicMutLoan vis ℓ Α_c α τ_f τs =>
      exact ⟨.cyclicMutLoan ℓ (τ_f.subst Δ.layoutSubst), .cyclicMutLoan rfl (.refl) rfl⟩
  | cyclicMutBorrow ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c v =>
      obtain ⟨w, h⟩ := ToLLBC.exists D Δ v
      exact ⟨.cyclicMutBorrow ℓ ((BC.Ty.mutBorrow α τ_p τ_c).subst Δ.layoutSubst) w,
        .cyclicMutBorrow rfl (.refl) h rfl⟩
  | pinnedMutBorrow ℓ α₀ β_c τ_p_0 τ_p τ_c v =>
      obtain ⟨w, h⟩ := ToLLBC.exists D Δ v
      exact ⟨.mutBorrow ℓ w, .pinnedMutBorrow rfl h rfl⟩
  | virtualMutLoan α₀ α v τ τs =>
      obtain ⟨w, h⟩ := ToLLBC.exists D Δ v
      exact ⟨w, .virtualMutLoan rfl h⟩
  | fakeMutLoan α v =>
      obtain ⟨w, h⟩ := ToLLBC.exists D Δ v
      exact ⟨w, .fakeMutLoan rfl h⟩
  | shrLoan vis ℓ α v =>
      obtain ⟨w, h⟩ := ToLLBC.exists D Δ v
      exact ⟨.shrLoan ℓ w, .shrLoan rfl h rfl⟩
  | shrBorrow ℓ α₀ τ₀ α τ =>
      exact ⟨.shrBorrow ℓ (τ.subst Δ.layoutSubst), .shrBorrow rfl (.refl) rfl⟩
  | deadShrBorrow α τ₀ τ v? =>
      cases v? with
      | none =>
          exact ⟨.bot ((BC.Ty.shrBorrow α τ).subst Δ.layoutSubst),
            .deadShrBorrowNone rfl (.refl) rfl⟩
      | some v =>
          obtain ⟨w, h⟩ := ToLLBC.exists D Δ v
          exact ⟨w, .deadShrBorrowSome rfl h⟩
  | box v =>
      obtain ⟨w, h⟩ := ToLLBC.exists D Δ v
      exact ⟨.box ⟨0⟩ w, .box rfl h rfl⟩
  | resBorrow res_b ℓ α₀ α τ_p τs β₀ β τ_f_0 τ_f =>
      exact ⟨.resBorrow ℓ (τ_p.subst Δ.layoutSubst), .resBorrow rfl (.refl) rfl⟩
  | activatedResBorrow α τ_p β τ_f v =>
      obtain ⟨w, h⟩ := ToLLBC.exists D Δ v
      exact ⟨w, .activatedResBorrow rfl h⟩
  | cyclicResBorrow ℓ Α_c β₀ β τ_f_0 τ_f τ_p τs =>
      exact ⟨.cyclicResBorrow ℓ (τ_p.subst Δ.layoutSubst),
        .cyclicResBorrow rfl (.refl) rfl⟩
  | resLoan res ℓ α₀ α τ_p v_c vis β₀ β τ_f τs =>
      obtain ⟨w, h⟩ := ToLLBC.exists D Δ v_c
      exact ⟨.resLoan ℓ w (τ_f.subst Δ.layoutSubst), .resLoan rfl h (.refl) rfl⟩
  | activatedResLoan α τ_p τ_c β τ_f v =>
      obtain ⟨w, h⟩ := ToLLBC.exists D Δ v
      exact ⟨w, .activatedResLoan rfl h⟩
  | cyclicResLoan vis ℓ Α_c β₀ β τ_f τs v_c =>
      obtain ⟨w, h⟩ := ToLLBC.exists D Δ v_c
      exact ⟨.cyclicResLoan ℓ (τ_f.subst Δ.layoutSubst) w,
        .cyclicResLoan rfl h (.refl) rfl⟩
  | adt T n cons αs τs vs =>
      obtain ⟨ws, h⟩ := ToLLBC.list_exists D Δ vs
      refine ⟨.adt T n (τs.map (BC.Ty.subst Δ.layoutSubst)) ws,
        .adt rfl (by simp) h.length_eq ?_ ?_ rfl⟩
      · intro i hi
        simp only [List.getElem_map]
        exact .refl
      · intro i hi
        exact h.get hi (by simpa only [← h.length_eq] using hi)
  | variants T n τs vs V =>
      obtain ⟨ws, h⟩ := ToLLBC.list_exists D Δ vs
      refine ⟨.adt T n (τs.map (BC.Ty.subst Δ.layoutSubst)) ws,
        .variants rfl (by simp) h.length_eq ?_ ?_ rfl⟩
      · intro i hi
        simp only [List.getElem_map]
        exact .refl
      · intro i hi
        exact h.get hi (by simpa only [← h.length_eq] using hi)
  | bot ov τ =>
      cases ov with
      | none => exact ⟨.bot (τ.subst Δ.layoutSubst), .botNone rfl (.refl) rfl⟩
      | some v =>
          obtain ⟨w, h⟩ := ToLLBC.exists D Δ v
          exact ⟨w, .botSome rfl h⟩
  | fnPtr f τs τ_fn =>
      exact ⟨.fnPtr f (τs.map (BC.Ty.subst Δ.layoutSubst)), .fnPtr rfl (by simp) rfl⟩
termination_by sizeOf v

theorem ToLLBC.list_exists (D : BC.DeclCtx) (Δ : TyVarCtx) (vs : List Value) :
    ∃ ws, List.Forall₂ (ToLLBC D Δ) vs ws := by
  cases vs with
  | nil => exact ⟨[], .nil⟩
  | cons v vs =>
      obtain ⟨w, hv⟩ := ToLLBC.exists D Δ v
      obtain ⟨ws, hs⟩ := ToLLBC.list_exists D Δ vs
      exact ⟨w :: ws, .cons hv hs⟩
termination_by sizeOf vs

end

theorem EnvToLLBC.exists (D : BC.DeclCtx) (Δ : TyVarCtx) (Ω : Env) :
    ∃ Ω_l, EnvToLLBC D Δ Ω Ω_l := by
  cases Ω with
  | mk es U =>
      induction es with
      | nil => exact ⟨LLBC.Env.empty, .empty rfl rfl⟩
      | cons e es ih =>
          obtain ⟨Ω_l, h⟩ := ih
          cases e with
          | frame => exact ⟨Ω_l.pushFrame, h.pushFrame⟩
          | binding b v =>
              obtain ⟨w, hv⟩ := ToLLBC.exists D Δ v
              exact ⟨Ω_l.cons b w, h.cons b hv⟩

theorem OutcomeToLLBC.exists (D : BC.DeclCtx) (Δ : TyVarCtx) (o : Outcome) :
    ∃ o_l, OutcomeToLLBC D Δ o o_l := by
  cases o with
  | abort => exact ⟨.abort, .abort rfl rfl⟩
  | outOfFuel => exact ⟨.outOfFuel, .outOfFuel rfl rfl⟩
  | state r Γ Ω =>
      obtain ⟨Ω_l, h⟩ := EnvToLLBC.exists D Δ Ω
      exact ⟨.state r Ω_l, .state rfl rfl h⟩

theorem OutcomeToLLBC.isUnit_iff {D : BC.DeclCtx} {Δ : TyVarCtx}
    {o_r : Outcome} {o_l : LLBC.Outcome} (h : OutcomeToLLBC D Δ o_r o_l) :
    o_l.isUnit ↔ o_r.isUnit := by
  cases h with
  | abort hr hl => subst hr; subst hl; simp [Outcome.isUnit, LLBC.Outcome.isUnit]
  | outOfFuel hr hl => subst hr; subst hl; simp [Outcome.isUnit, LLBC.Outcome.isUnit]
  | state hr hl h => subst hr; subst hl; simp [Outcome.isUnit, LLBC.Outcome.isUnit]

end BorrowCheck.LLBCA

end
