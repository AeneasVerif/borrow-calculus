module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.KitSteps
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.RefinementViews

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

/-! # The invariant kit at a hidden-loan wrap (proof layer)

`reports/bc3-hcs-design-v17.md` R27.16 (KI-c). Rv-SharedBorrow-Borrow and Rv-SharedBorrow-Loan wrap
the value `v_a` read at a position `π` in a hidden shared loan `shrLoan false ℓ α v_a`, at an
arbitrary position (`HiddenWrapPath`: possibly under pinned borrows, in another frame, inside a
fold). The wrap is BC-transparent (`ToBc-SharedLoan-Hidden`). The positions of the new binding
correspond to the old ones: a position not extending `π` is kept, and `π ++ loan :: T` is `π ++ T`.

* The BC headers correspond (`Value.HeaderAt.hiddenWrap_back`, `…_fwd`, `…_ext_back`,
  `…_ext_fwd`): a mutable borrow above the wrap keeps its BC view (`Write.toBC_congr`); the only
  header the wrap could lose is a folded one whose fold is strictly above `π` and whose field path
  reaches below the wrap (a field path read by `BC.Value.StructAt` never crosses a loan,
  `BC.Value.StructAt.loan_not_mem`); it does not exist when every fold above `π` is separated from
  `π` by a loan (`…_ext_fwd`, `hsep`). Such folds exist on reachable states (an existential-free
  fold seen through a shared borrow typed by Subtype-Adt-Struct).
* `Env.SimKitB.hiddenWrapPush` (`Rvalue/HiddenWrapLost.lean`) assembles the conjuncts
  `Env.SimKitB` of the step. -/

/-- A BC field path read by `StructAt` crosses no loan. -/
theorem _root_.BorrowCheck.BC.Value.StructAt.loan_not_mem {τ u : BC.Value} {R : BC.PathElems}
    (h : BC.Value.StructAt τ R u) : PathElem.loan ∉ R.toLLBCA := by
  induction h with
  | nil => simp [BC.PathElems.toLLBCA]
  | box _ ih | tuple _ _ ih | cons _ _ ih | mutBorrow _ ih =>
      simpa [BC.PathElems.toLLBCA, BC.PathElem.toLLBCA] using ih

section HiddenWrap

variable {root root' v_a nt : Value} {Q : PathElems}

/-- The correspondence of the nodes at a position not extending the wrap position: the same node,
    or an ancestor-or-self of the wrap, rewritten below with the same BC view. -/
def Value.WrapRel (nt v_a r r' : Value) : Prop :=
  r' = r ∨ ∃ T, Write r T nt r' ∧ Read r T v_a

theorem Value.WrapRel.toBC_eq {r r' : Value} (h : Value.WrapRel nt v_a r r')
    (hbc : nt.toBC = v_a.toBC) : r'.toBC = r.toBC := by
  rcases h with rfl | ⟨T, hw, hr⟩
  · rfl
  · exact Write.toBC_congr hw hr hbc

theorem Value.WrapRel.mutBorrow_back {r r' : Value} (h : Value.WrapRel nt v_a r r')
    (hnt : ∀ ℓ α₀ α τ_p_0 τ_p w, nt ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w)
    {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Value} {w' : Value}
    (he : r' = .mutBorrow ℓ α₀ α τ_p_0 τ_p w') :
    ∃ w, r = .mutBorrow ℓ α₀ α τ_p_0 τ_p w ∧ Value.WrapRel nt v_a w w' := by
  subst he
  rcases h with rfl | ⟨T, hw, hr⟩
  · exact ⟨w', rfl, .inl rfl⟩
  · cases T with
    | nil =>
        cases hw with
        | base _ ho => exact absurd ho.symm (hnt _ _ _ _ _ _)
        | _ => simp_all
    | cons e T =>
        obtain ⟨w, rfl, hw', rfl⟩ := Write.cons_inv_mutBorrow hw
        obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hr
        simp only [Value.childAt, Option.some.injEq] at hc
        subst hc
        exact ⟨w, rfl, .inr ⟨T, hw', hcr⟩⟩

/-- Reads at a position not extending the write position, back to the source. -/
theorem Write.read_back_nonext (hW : Write root Q nt root') (hr : Read root Q v_a)
    {S : PathElems} (hS : ∀ T, S ≠ Q ++ T) {r' : Value} (h' : Read root' S r') :
    ∃ r, Read root S r ∧ (r' = r ∨ ∃ T, Q = S ++ T ∧ Write r T nt r' ∧ Read r T v_a) := by
  rcases hW.read_cases h' with ⟨-, hr'⟩ | ⟨T, rfl, -⟩ | ⟨T, hQ, -, old, hold, hwo⟩
  · exact ⟨r', hr', .inl rfl⟩
  · exact absurd rfl (hS T)
  · subst hQ
    obtain ⟨m, hm, hmT⟩ := Read.split hr
    obtain rfl := Read.det hm hold
    exact ⟨m, hm, .inr ⟨T, rfl, hwo, hmT⟩⟩

/-- Reads at a position not extending the write position, forward to the target. -/
theorem Write.read_fwd_nonext (hW : Write root Q nt root') (hr : Read root Q v_a)
    {S : PathElems} (hS : ∀ T, S ≠ Q ++ T) {r : Value} (h : Read root S r) :
    ∃ r', Read root' S r' ∧ (r' = r ∨ ∃ T, Q = S ++ T ∧ Write r T nt r' ∧ Read r T v_a) := by
  by_cases hp : S <+: Q
  · obtain ⟨T, rfl⟩ := hp
    obtain ⟨v₁, v₁', h₁, hw₁, hw₀⟩ := Write.split hW
    obtain rfl := Read.det h₁ h
    obtain ⟨m, hm, hmT⟩ := Read.split hr
    obtain rfl := Read.det hm h₁
    exact ⟨v₁', hw₀.readback, .inr ⟨T, rfl, hw₁, hmT⟩⟩
  · have hd : PathElems.Disjoint Q S := ⟨fun ⟨T, hT⟩ => hS T hT.symm, hp⟩
    exact ⟨r, (Write.read_disjoint_value hW hd).mpr h, .inl rfl⟩

theorem Write.visibleAlong_nonext (hW : Write root Q nt root') {S : PathElems}
    (hS : ∀ T, S ≠ Q ++ T) : root'.VisibleAlong S ↔ root.VisibleAlong S :=
  hW.visibleAlong_iff S fun e U he => hS (e :: U) he

theorem Write.visibleAlongUpToFolded_nonext (hW : Write root Q nt root') {S : PathElems}
    (hS : ∀ T, S ≠ Q ++ T) : root'.VisibleAlongUpToFolded S ↔ root.VisibleAlongUpToFolded S :=
  hW.visibleAlongUpToFolded_iff S fun e U he => hS (e :: U) he

/-- A fold read at a position not extending the write position, with its field `k` visible along
    a path `R` such that `Q_f ++ field k :: R` does not extend the write position either, is a fold
    of the other side with the same metadata and field visibility. -/
theorem Write.foldField_nonext (hW : Write root Q nt root') (hr : Read root Q v_a)
    {Q_f : PathElems} {k : Nat} {R : PathElems}
    (hS : ∀ T, Q_f ++ .field k :: R ≠ Q ++ T) {T : String} {n : Nat}
    {hdr : Option AdtHeader} {τs : List BC.Value} {ηs : List Lifetime} {ζ : Option Lifetime}
    {φ : Bool} :
    (∃ υs υ, Read root' Q_f (.adt T n false hdr τs υs ηs ζ φ) ∧ υs[k]? = some υ ∧ υ.VisibleAlong R) ↔
      (∃ υs υ, Read root Q_f (.adt T n false hdr τs υs ηs ζ φ) ∧ υs[k]? = some υ ∧
        υ.VisibleAlong R) := by
  have hQf : ∀ U, Q_f ≠ Q ++ U := fun U hU => hS (U ++ .field k :: R) (by rw [hU]; simp)
  have hext : ∀ (e₀ : PathElem) (S₀ : PathElems), Q = Q_f ++ e₀ :: S₀ →
      e₀ = .field k → ∀ (e : PathElem) (U : PathElems), R ≠ S₀ ++ e :: U := by
    intro e₀ S₀ hQ he e U hR
    subst he hR
    exact hS (e :: U) (by rw [hQ]; simp)
  constructor
  · rintro ⟨υs, υ, hrd', hk, hv⟩
    obtain ⟨r, hrd, hrel⟩ := hW.read_back_nonext hr hQf hrd'
    rcases hrel with rfl | ⟨T', hQ, hw, -⟩
    · exact ⟨υs, υ, hrd, hk, hv⟩
    · cases T' with
      | nil => exact absurd (by simpa using hQ.symm) (hQf [])
      | cons e₀ S₀ =>
          obtain ⟨υs₀, υ₀, he, hk₀, hv₀⟩ :=
            (Write.foldedField_iff hw (hext e₀ S₀ hQ)).mp ⟨υs, υ, rfl, hk, hv⟩
          subst he
          exact ⟨υs₀, υ₀, hrd, hk₀, hv₀⟩
  · rintro ⟨υs, υ, hrd, hk, hv⟩
    obtain ⟨r', hrd', hrel⟩ := hW.read_fwd_nonext hr hQf hrd
    rcases hrel with rfl | ⟨T', hQ, hw, -⟩
    · exact ⟨υs, υ, hrd', hk, hv⟩
    · cases T' with
      | nil => exact absurd (by simpa using hQ.symm) (hQf [])
      | cons e₀ S₀ =>
          obtain ⟨υs₁, υ₁, he, hk₁, hv₁⟩ :=
            (Write.foldedField_iff hw (hext e₀ S₀ hQ)).mpr ⟨υs, υ, rfl, hk, hv⟩
          subst he
          exact ⟨υs₁, υ₁, hrd', hk₁, hv₁⟩

/-- A write strictly below an ADT keeps it an ADT with the same metadata. -/
theorem Write.adt_fwd {nt r' : Value} {S : PathElems} {T : String} {n : Nat} {cons : Bool}
    {hdr : Option AdtHeader} {τs : List BC.Value} {vs : List Value} {ηs : List Lifetime}
    {ζ : Option Lifetime} {φ : Bool}
    (hw : Write (.adt T n cons hdr τs vs ηs ζ φ) S nt r') (hS : S ≠ []) :
    ∃ vs', r' = .adt T n cons hdr τs vs' ηs ζ φ := by
  cases hw with
  | base hp _ => exact absurd hp hS
  | fieldAdt hv hf hP hout hw' =>
      injection hv with h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉
      subst h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ hout
      exact ⟨_, rfl⟩
  | _ => simp_all

variable (ℓ : LoanId) (α : Option Lifetime)

/-- The hidden wrap of `v_a`. -/
abbrev hwrap (ℓ : LoanId) (α : Option Lifetime) (v_a : Value) : Value := .shrLoan false ℓ α v_a

theorem hwrap_wrapOf : Value.WrapOf (hwrap ℓ α v_a) v_a .loan :=
  ⟨fun e c => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => simp [Value.childAt, eq_comm], rfl⟩

theorem hwrap_read_cons {T : PathElems} {r : Value} :
    Read (hwrap ℓ α v_a) T r → (T = [] ∧ r = hwrap ℓ α v_a) ∨ ∃ T', T = .loan :: T' ∧ Read v_a T' r := by
  intro h
  rcases (hwrap_wrapOf ℓ α (v_a := v_a)).read_cases h with ⟨rfl, rfl⟩ | ⟨S, rfl, hS⟩
  · exact .inl ⟨rfl, rfl⟩
  · exact .inr ⟨S, rfl, hS⟩

theorem hwrap_visibleAlong {T : PathElems} :
    (hwrap ℓ α v_a).VisibleAlong (.loan :: T) ↔ v_a.VisibleAlong T := by
  simp [Value.VisibleAlong]

theorem hwrap_visibleAlongUpToFolded {T : PathElems} :
    (hwrap ℓ α v_a).VisibleAlongUpToFolded (.loan :: T) ↔ v_a.VisibleAlongUpToFolded T := by
  simp [Value.VisibleAlongUpToFolded]

private theorem noext_self (Q : PathElems) : ∀ T, Q ≠ Q ++ (.loan :: T) := fun T h => by
  have := congrArg List.length h
  simp at this

/-- Headers at a position not extending the wrap position. -/
theorem Value.HeaderAt.hiddenWrap_nonext {D : BC.DeclCtx}
    (hW : Write root Q (hwrap ℓ α v_a) root') (hr : Read root Q v_a)
    {S : PathElems} (hS : ∀ T, S ≠ Q ++ T) {β : Option Lifetime} {P C : BC.Value} :
    root'.HeaderAt D S β P C ↔ root.HeaderAt D S β P C := by
  have hbc : (hwrap ℓ α v_a).toBC = v_a.toBC := by simp [Value.toBC]
  constructor
  · intro h
    cases h with
    | visible hv hrd he =>
        obtain ⟨r, hrd₀, hrel⟩ := hW.read_back_nonext hr hS hrd
        have hrel' : Value.WrapRel (hwrap ℓ α v_a) v_a r _ :=
          hrel.imp id fun ⟨T, _, hw, hrT⟩ => ⟨T, hw, hrT⟩
        exact .visible ((hW.visibleAlong_nonext hS).mp hv) hrd₀ (by rw [← hrel'.toBC_eq hbc]; exact he)
    | @folded Q_f k R T n αs θ₀ τs vs ηs φ v T_d τf hprojs hvf hrf hk hvR hd hτf hst =>
        subst hprojs
        have hQf : ∀ U, Q_f ≠ Q ++ U := fun U hU => hS (U ++ .field k :: R.toLLBCA) (by rw [hU]; simp)
        obtain ⟨υs, υ, hrf₀, hk₀, hv₀⟩ :=
          (hW.foldField_nonext hr hS).mp ⟨vs, v, hrf, hk, hvR⟩
        exact .folded rfl ((hW.visibleAlongUpToFolded_nonext hQf).mp hvf) hrf₀ hk₀ hv₀ hd hτf hst
  · intro h
    cases h with
    | visible hv hrd he =>
        obtain ⟨r', hrd', hrel⟩ := hW.read_fwd_nonext hr hS hrd
        have hrel' : Value.WrapRel (hwrap ℓ α v_a) v_a _ r' :=
          hrel.imp id fun ⟨T, _, hw, hrT⟩ => ⟨T, hw, hrT⟩
        exact .visible ((hW.visibleAlong_nonext hS).mpr hv) hrd' (by rw [hrel'.toBC_eq hbc]; exact he)
    | @folded Q_f k R T n αs θ₀ τs vs ηs φ v T_d τf hprojs hvf hrf hk hvR hd hτf hst =>
        subst hprojs
        have hQf : ∀ U, Q_f ≠ Q ++ U := fun U hU => hS (U ++ .field k :: R.toLLBCA) (by rw [hU]; simp)
        obtain ⟨υs, υ, hrf₁, hk₁, hv₁⟩ :=
          (hW.foldField_nonext hr hS).mpr ⟨vs, v, hrf, hk, hvR⟩
        exact .folded rfl ((hW.visibleAlongUpToFolded_nonext hQf).mpr hvf) hrf₁ hk₁ hv₁ hd hτf hst

/-- Headers below the new loan are headers of the source below the wrap position. -/
theorem Value.HeaderAt.hiddenWrap_ext_back {D : BC.DeclCtx}
    (hW : Write root Q (hwrap ℓ α v_a) root') (hr : Read root Q v_a)
    {T : PathElems} {β : Option Lifetime} {P C : BC.Value}
    (h : root'.HeaderAt D (Q ++ .loan :: T) β P C) : root.HeaderAt D (Q ++ T) β P C := by
  have hrn : Read root' Q (hwrap ℓ α v_a) := hW.readback
  have hQne : ∀ e U, Q ≠ Q ++ e :: U := fun e U h => by
    have := congrArg List.length h
    simp at this
  cases h with
  | visible hv hrd he =>
      obtain ⟨hvQ, hvn⟩ := (Read.visibleAlong_append hrn (.loan :: T)).mp hv
      obtain ⟨m, hm, hmT⟩ := Read.split hrd
      obtain rfl := Read.det hm hrn
      rcases hwrap_read_cons ℓ α hmT with ⟨h0, -⟩ | ⟨T', hT', hrT⟩
      · cases h0
      · injection hT' with _ hT'
        subst hT'
        exact .visible ((Read.visibleAlong_append hr _).mpr
          ⟨(hW.visibleAlong_iff Q hQne).mp hvQ, (hwrap_visibleAlong ℓ α).mp hvn⟩) (hr.append hrT) he
  | @folded Q_f k R T₀ n αs θ₀ τs vs ηs φ v T_d τf hprojs hvf hrf hk hvR hd hτf hst =>
      rcases List.append_eq_append_iff.mp hprojs with ⟨a', hQf, hrest⟩ | ⟨c', hQ, hrest⟩
      · cases a' with
        | nil => simp at hrest
        | cons e a'' =>
            simp only [List.cons_append, List.cons.injEq] at hrest
            obtain ⟨rfl, rfl⟩ := hrest
            subst hQf
            obtain ⟨m, hm, hma⟩ := Read.split hrf
            obtain rfl := Read.det hm hrn
            rcases hwrap_read_cons ℓ α hma with ⟨h0, -⟩ | ⟨T', hT', hra⟩
            · cases h0
            · injection hT' with _ hT'
              subst hT'
              obtain ⟨hvQ, hvn⟩ := (Read.visibleAlongUpToFolded_append hrn (.loan :: _)).mp hvf
              refine .folded (Q_f := Q ++ a'') (by simp) ((Read.visibleAlongUpToFolded_append hr a'').mpr
                ⟨(hW.visibleAlongUpToFolded_iff Q hQne).mp hvQ,
                  (hwrap_visibleAlongUpToFolded ℓ α).mp hvn⟩) (hr.append hra) hk hvR hd hτf hst
      · cases c' with
        | nil => simp at hrest
        | cons e c'' =>
            simp only [List.cons_append, List.cons.injEq] at hrest
            obtain ⟨-, hR⟩ := hrest
            exact absurd (show PathElem.loan ∈ R.toLLBCA by rw [hR]; simp) hst.loan_not_mem

/-- Headers of the source below the wrap position are headers below the new loan, when every
    unanchored fold above the wrap position is separated from it by a loan (`hsep`). -/
theorem Value.HeaderAt.hiddenWrap_ext_fwd {D : BC.DeclCtx}
    (hW : Write root Q (hwrap ℓ α v_a) root') (hr : Read root Q v_a)
    (hsep : ∀ (Q_f : PathElems) (k : Nat) (X : PathElems) (T : String) (n : Nat)
      (hdr : Option AdtHeader) (τs : List BC.Value) (vs : List Value) (ηs : List Lifetime)
      (φ : Bool), Q = Q_f ++ .field k :: X →
      Read root Q_f (.adt T n false hdr τs vs ηs none φ) → PathElem.loan ∈ X ∨ PathElem.cycle ∈ X)
    {T : PathElems} {β : Option Lifetime} {P C : BC.Value}
    (h : root.HeaderAt D (Q ++ T) β P C) : root'.HeaderAt D (Q ++ .loan :: T) β P C := by
  have hrn : Read root' Q (hwrap ℓ α v_a) := hW.readback
  have hQne : ∀ e U, Q ≠ Q ++ e :: U := fun e U h => by
    have := congrArg List.length h
    simp at this
  have hchild : (hwrap ℓ α v_a).childAt .loan = some v_a := rfl
  cases h with
  | visible hv hrd he =>
      obtain ⟨hvQ, hvT⟩ := (Read.visibleAlong_append hr T).mp hv
      obtain ⟨m, hm, hmT⟩ := Read.split hrd
      rw [Read.det hm hr] at hmT
      exact .visible ((Read.visibleAlong_append hrn (.loan :: T)).mpr
        ⟨(hW.visibleAlong_iff Q hQne).mpr hvQ, (hwrap_visibleAlong ℓ α).mpr hvT⟩)
        (hrn.append (Read.cons_iff.mpr ⟨v_a, hchild, hmT⟩)) he
  | @folded Q_f k R T₀ n αs θ₀ τs vs ηs φ v T_d τf hprojs hvf hrf hk hvR hd hτf hst =>
      have key : ∀ a', Q_f = Q ++ a' → T = a' ++ .field k :: R.toLLBCA →
          root'.HeaderAt D (Q ++ .loan :: T) β P C := by
        intro a' hQf hT
        subst hQf hT
        obtain ⟨m, hm, hma⟩ := Read.split hrf
        rw [Read.det hm hr] at hma
        obtain ⟨hvQ, hva⟩ := (Read.visibleAlongUpToFolded_append hr a').mp hvf
        exact .folded (Q_f := Q ++ .loan :: a') (by simp)
          ((Read.visibleAlongUpToFolded_append hrn (.loan :: a')).mpr
            ⟨(hW.visibleAlongUpToFolded_iff Q hQne).mpr hvQ,
              (hwrap_visibleAlongUpToFolded ℓ α).mpr hva⟩)
          (hrn.append (Read.cons_iff.mpr ⟨v_a, hchild, hma⟩)) hk hvR hd hτf hst
      rcases List.append_eq_append_iff.mp hprojs with ⟨a', hQf, hrest⟩ | ⟨c', hQ, hrest⟩
      · exact key a' hQf hrest
      · cases c' with
        | nil => exact key [] (by simpa using hQ.symm) (by simpa using hrest.symm)
        | cons e c'' =>
            simp only [List.cons_append, List.cons.injEq] at hrest
            obtain ⟨rfl, hR⟩ := hrest
            rcases hsep Q_f k c'' _ _ _ _ _ _ _ hQ hrf with hl | hl
            · exact absurd (show PathElem.loan ∈ R.toLLBCA by rw [hR]; exact List.mem_append_left _ hl)
                hst.loan_not_mem
            · exact absurd (show PathElem.cycle ∈ R.toLLBCA by rw [hR]; exact List.mem_append_left _ hl)
                (BC.PathElems.cycle_not_mem_toLLBCA R)

/-- A fold above a position not extending the wrap position is kept. -/
theorem Value.InsideFoldedHidingIn.hiddenWrap_nonext {α₀ : Lifetime} {ch : Finset Lifetime}
    (hW : Write root Q (hwrap ℓ α v_a) root') (hr : Read root Q v_a)
    {S : PathElems} (hS : ∀ T, S ≠ Q ++ T) (h : root.InsideFoldedHidingIn α₀ ch S) :
    root'.InsideFoldedHidingIn α₀ ch S := by
  obtain ⟨Q_f, e, S', T, n, αs, τs, υs, ηs, ζ, φ, rfl, hrf, hη⟩ := h
  have hQf : ∀ U, Q_f ≠ Q ++ U := fun U hU => hS (U ++ e :: S') (by rw [hU]; simp)
  obtain ⟨r', hr', hrel⟩ := hW.read_fwd_nonext hr hQf hrf
  rcases hrel with rfl | ⟨T', hQ, hw, -⟩
  · exact ⟨Q_f, e, S', T, n, αs, τs, υs, ηs, ζ, φ, rfl, hr', hη⟩
  · cases T' with
    | nil => exact absurd (by simpa using hQ.symm) (hQf [])
    | cons e₀ S₀ =>
        obtain ⟨vs', rfl⟩ := Write.adt_fwd hw (by simp)
        exact ⟨Q_f, e, S', T, n, αs, τs, vs', ηs, ζ, φ, rfl, hr', hη⟩

/-- A fold above a position below the wrap position is kept, at the shifted position. -/
theorem Value.InsideFoldedHidingIn.hiddenWrap_ext {α₀ : Lifetime} {ch : Finset Lifetime}
    (hW : Write root Q (hwrap ℓ α v_a) root') (hr : Read root Q v_a)
    {T : PathElems} (h : root.InsideFoldedHidingIn α₀ ch (Q ++ T)) :
    root'.InsideFoldedHidingIn α₀ ch (Q ++ .loan :: T) := by
  obtain ⟨Q_f, e, S', T₀, n, αs, τs, υs, ηs, ζ, φ, hP, hrf, hη⟩ := h
  have hrn : Read root' Q (hwrap ℓ α v_a) := hW.readback
  have hchild : (hwrap ℓ α v_a).childAt .loan = some v_a := rfl
  have key : ∀ a', Q_f = Q ++ a' → T = a' ++ e :: S' →
      root'.InsideFoldedHidingIn α₀ ch (Q ++ .loan :: T) := by
    intro a' hQf hT
    subst hQf hT
    obtain ⟨m, hm, hma⟩ := Read.split hrf
    rw [Read.det hm hr] at hma
    exact ⟨Q ++ .loan :: a', e, S', T₀, n, αs, τs, υs, ηs, ζ, φ, by simp,
      hrn.append (Read.cons_iff.mpr ⟨v_a, hchild, hma⟩), hη⟩
  rcases List.append_eq_append_iff.mp hP with ⟨a', hQf, hrest⟩ | ⟨c', hQ, hrest⟩
  · exact key a' hQf hrest
  · cases c' with
    | nil => exact key [] (by simpa using hQ.symm) (by simpa using hrest.symm)
    | cons e' c'' =>
        simp only [List.cons_append, List.cons.injEq] at hrest
        obtain ⟨rfl, rfl⟩ := hrest
        have hQf : ∀ U, Q_f ≠ Q ++ U := fun U hU => by
          have := congrArg List.length (hQ.trans (congrArg (· ++ e :: c'') hU))
          simp at this
        obtain ⟨r', hr', hrel⟩ := hW.read_fwd_nonext hr hQf hrf
        rcases hrel with rfl | ⟨T', hQ', hw, -⟩
        · exact ⟨Q_f, e, c'' ++ .loan :: T, T₀, n, αs, τs, υs, ηs, ζ, φ, by rw [hQ]; simp, hr', hη⟩
        · cases T' with
          | nil => exact absurd (by simpa using hQ'.symm) (hQf [])
          | cons e₀ S₀ =>
              obtain ⟨vs', rfl⟩ := Write.adt_fwd hw (by simp)
              exact ⟨Q_f, e, c'' ++ .loan :: T, T₀, n, αs, τs, vs', ηs, ζ, φ, by rw [hQ]; simp,
                hr', hη⟩

/-- The mutable borrows of the target are mutable borrows of the source. -/
theorem Write.hiddenWrap_mb_back (hW : Write root Q (hwrap ℓ α v_a) root') (hr : Read root Q v_a)
    {S' : PathElems} {ℓ' : LoanId} {α₀ : Lifetime} {α' : Option Lifetime} {τ_p_0 τ_p : BC.Value}
    {w' : Value} (h : Read root' S' (.mutBorrow ℓ' α₀ α' τ_p_0 τ_p w')) :
    (∃ w, (∀ T, S' ≠ Q ++ T) ∧ Read root S' (.mutBorrow ℓ' α₀ α' τ_p_0 τ_p w) ∧
        w'.toBC = w.toBC) ∨
      ∃ T, S' = Q ++ .loan :: T ∧ Read root (Q ++ T) (.mutBorrow ℓ' α₀ α' τ_p_0 τ_p w') := by
  have hbc : (hwrap ℓ α v_a).toBC = v_a.toBC := by simp [Value.toBC]
  by_cases hS : ∀ T, S' ≠ Q ++ T
  · obtain ⟨r, hrd, hrel⟩ := hW.read_back_nonext hr hS h
    have hrel' : Value.WrapRel (hwrap ℓ α v_a) v_a r _ :=
      hrel.imp id fun ⟨T, _, hw, hrT⟩ => ⟨T, hw, hrT⟩
    obtain ⟨w, rfl, hw⟩ := hrel'.mutBorrow_back (fun _ _ _ _ _ _ h => by cases h) rfl
    exact .inl ⟨w, hS, hrd, hw.toBC_eq hbc⟩
  · push Not at hS
    obtain ⟨T, rfl⟩ := hS
    obtain ⟨m, hm, hmT⟩ := Read.split h
    rw [Read.det hm hW.readback] at hmT
    rcases hwrap_read_cons ℓ α hmT with ⟨-, h0⟩ | ⟨T', rfl, hrT⟩
    · cases h0
    · exact .inr ⟨T', rfl, hr.append hrT⟩

end HiddenWrap

end BorrowCheck.LLBCA

end
