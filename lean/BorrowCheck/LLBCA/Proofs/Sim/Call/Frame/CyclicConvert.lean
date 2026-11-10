module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.GiveBackCarry
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.CallerKillStepsV
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.ContainerCover
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Core.FksLower
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Core.FksExit

/-!
# The mutable borrows below a cyclic conversion

ReorgEnd-MutableBorrow-Cyclic and ReorgEnd-PinnedMutableBorrow-Cyclic rewrite a (pinned) mutable
borrow `o` into a cyclic mutable borrow whose content `v'_c` is `o`'s content `v_c` with one loan
made cyclic. A mutable borrow below the cyclic borrow (at `.cycle :: S₁`) is one of the source
(at `.deref :: S₁`), with a value at most lowered, at a position whose folded ancestors hiding a
lifetime are kept, and which is never inside a folded value not hiding a lifetime (the cyclic
borrow is entered by no visible path). Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx}

/-- A write below a folded ADT value keeps its header and hidden lifetimes. -/
private theorem Write.adt_shape' {T : String} {n : Nat} {cons : Bool} {h : Option AdtHeader}
    {τs : List BC.Value} {υs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool}
    {e : PathElem} {P : PathElems} {nv out : Value}
    (hw : Write (.adt T n cons h τs υs ηs ζ φ) (e :: P) nv out) :
    ∃ υs', out = .adt T n cons h τs υs' ηs ζ φ := by
  cases hw with
  | fieldAdt hv _ _ hout _ =>
      cases hv
      exact ⟨_, hout⟩
  | base hp _ => cases hp
  | _ => simp_all

/-- A folded ADT value read at a strict prefix of a write path is read, with the same header and
    hidden lifetimes, in the written value. -/
theorem Write.adt_at_prefix {root root' nv : Value} {A B : PathElems} {e : PathElem}
    {T : String} {n : Nat} {cons : Bool} {h : Option AdtHeader} {τs : List BC.Value}
    {υs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool}
    (hw : Write root (A ++ e :: B) nv root') (hA : Read root A (.adt T n cons h τs υs ηs ζ φ)) :
    ∃ υs', Read root' A (.adt T n cons h τs υs' ηs ζ φ) := by
  obtain ⟨v₁, v₁', hr₁, hw₁, hw₀⟩ := Write.split hw
  obtain rfl := Read.det hr₁ hA
  obtain ⟨υs', rfl⟩ := Write.adt_shape' hw₁
  exact ⟨υs', hw₀.readback⟩

/-- A folded ADT value of the content of a cyclic conversion is one of the converted content. -/
theorem Write.adt_leafWrite {v v' lo ln : Value} {L R : PathElems} (hrl : Read v L lo)
    (hwl : Write v L ln v') (hlo : ∀ e, lo.childAt e = none)
    (hloadt : ∀ T n cons h τs υs ηs ζ φ, lo ≠ .adt T n cons h τs υs ηs ζ φ)
    {T : String} {n : Nat} {cons : Bool} {h : Option AdtHeader} {τs : List BC.Value}
    {υs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool}
    (hR : Read v R (.adt T n cons h τs υs ηs ζ φ)) :
    ∃ υs', Read v' R (.adt T n cons h τs υs' ηs ζ φ) := by
  by_cases hLR : L <+: R
  · obtain ⟨U, rfl⟩ := hLR
    obtain ⟨m, hm, hmU⟩ := Read.split hR
    obtain rfl := Read.det hm hrl
    cases U with
    | nil => exact absurd (Read.det hmU (.base rfl rfl)).symm (hloadt _ _ _ _ _ _ _ _ _)
    | cons u U =>
        obtain ⟨c, hc, -⟩ := Read.cons_iff.mp hmU
        rw [hlo u] at hc
        cases hc
  by_cases hRL : R <+: L
  · obtain ⟨U, rfl⟩ := hRL
    cases U with
    | nil =>
        simp at hLR
    | cons u U => exact Write.adt_at_prefix hwl hR
  · exact ⟨υs, (Write.read_disjoint_value hwl ⟨hLR, hRL⟩).mpr hR⟩

/-- **A mutable borrow below a cyclic conversion is one of the source** (value level): `root`
    reads the borrow `o` (content `v_c`, at `.deref`) at `Q`, and `root'` is `root` with the
    cyclic borrow of content `v'_c` written there, `v'_c` being `v_c` with the childless loan `lo`
    at `L` replaced by the childless `ln`, below it in BC. -/
theorem Value.cyclicConvert_back {Δ : TyVarCtx} {G : BC.LftCtx} {root root' o v_c v'_c lo ln : Value}
    {Q L : PathElems} {ℓc : LoanId} {Αc : BC.LftSet} {β : Option Lifetime}
    {τ₀ τ₁ τ₂ τ₃ : BC.Value}
    (hrd : Read root Q o) (hwr : Write root Q (.cyclicMutBorrow ℓc Αc β τ₀ τ₁ τ₂ τ₃ v'_c) root')
    (ho : o.childAt .deref = some v_c)
    (hoadt : ∀ T n cons h τs υs ηs ζ φ, o ≠ .adt T n cons h τs υs ηs ζ φ)
    (hrl : Read v_c L lo) (hwl : Write v_c L ln v'_c) (hlo : ∀ e, lo.childAt e = none)
    (hln : ∀ e, ln.childAt e = none)
    (hloadt : ∀ T n cons h τs υs ηs ζ φ, lo ≠ .adt T n cons h τs υs ηs ζ φ)
    (hsub : ∀ Α, BC.Subtype D Δ.toBC G Α ln.toBC lo.toBC)
    {S : PathElems} {ℓ : LoanId} {a₀ : Lifetime} {a : Option Lifetime} {p₀ p : BC.Value}
    {w : Value} (hx : Read root' (Q ++ S) (.mutBorrow ℓ a₀ a p₀ p w)) :
    ∃ S₁ w₀, S = .cycle :: S₁ ∧ Read root (Q ++ .deref :: S₁) (.mutBorrow ℓ a₀ a p₀ p w₀) ∧
      (∀ Α, BC.Subtype D Δ.toBC G Α w.toBC w₀.toBC) ∧
      (∀ x, root.InsideFoldedHidingAlong (Q ++ .deref :: S₁) x →
        root'.InsideFoldedHidingAlong (Q ++ .cycle :: S₁) x) ∧
      (∀ x, ¬ root'.InsideFoldedNotHidingAlong (Q ++ .cycle :: S₁) x) := by
  have hQ' : Read root' Q (.cyclicMutBorrow ℓc Αc β τ₀ τ₁ τ₂ τ₃ v'_c) := hwr.readback
  obtain ⟨m, hm, hmS⟩ := Read.split hx
  obtain rfl := Read.det hm hQ'
  obtain ⟨e, S₁, rfl⟩ : ∃ e S₁, S = e :: S₁ := by
    cases S with
    | nil => cases Read.det hmS (.base rfl rfl)
    | cons e S₁ => exact ⟨e, S₁, rfl⟩
  obtain ⟨c, hc, hcS⟩ := Read.cons_iff.mp hmS
  obtain rfl : e = .cycle := by
    cases e with
    | cycle => rfl
    | _ => simp [Value.childAt] at hc
  simp only [Value.childAt, Option.some.injEq] at hc
  subst hc
  have hvc : Read root (Q ++ [.deref]) v_c := hrd.append (Read.cons_iff.mpr ⟨v_c, ho, .base rfl rfl⟩)
  /- the borrow in the source content, at most lowered -/
  obtain ⟨w₀, hw₀, hle⟩ : ∃ w₀, Read v_c S₁ (.mutBorrow ℓ a₀ a p₀ p w₀) ∧
      ∀ Α, BC.Subtype D Δ.toBC G Α w.toBC w₀.toBC := by
    rcases Write.read_cases hwl hcS with ⟨-, hs⟩ | ⟨T, rfl, hT⟩ | ⟨T, hLT, hTne, old, hold, hwo⟩
    · exact ⟨w, hs, fun _ => BC.Subtype.refl' _⟩
    · cases T with
      | nil =>
          have h' := hln .deref
          rw [← Read.det hT (.base rfl rfl)] at h'
          simp [Value.childAt] at h'
      | cons t T =>
          obtain ⟨d, hd, -⟩ := Read.cons_iff.mp hT
          rw [hln t] at hd
          cases hd
    · cases T with
      | nil => exact absurd rfl hTne
      | cons t T =>
          obtain ⟨w₀, rfl, hwT, rfl⟩ := Write.cons_inv_mutBorrow hwo
          subst hLT
          obtain ⟨m', hm', hm'T⟩ := Read.split hrl
          obtain rfl := Read.det hm' hold
          obtain ⟨d, hd, hdT⟩ := Read.cons_iff.mp hm'T
          simp only [Value.childAt, Option.some.injEq] at hd
          subst hd
          exact ⟨w₀, hold, hwT.subtype_back_le hdT hsub⟩
  refine ⟨S₁, w₀, rfl, ?_, hle, ?_, ?_⟩
  · simpa using hvc.append hw₀
  · rintro x ⟨A, e', R, T, n, αs, τs, υs, ηs, ζ, φ, hP, hA, hη⟩
    rcases List.append_eq_append_iff.mp hP with ⟨a', hA', hrest⟩ | ⟨c', hQc, hrest⟩
    · subst hA'
      cases a' with
      | nil =>
          simp only [List.append_nil] at hA
          exact absurd (Read.det hrd hA) (hoadt _ _ _ _ _ _ _ _ _)
      | cons t a'' =>
          simp only [List.cons_append, List.cons.injEq] at hrest
          obtain ⟨rfl, rfl⟩ := hrest
          obtain ⟨m', hm', hm'a⟩ := Read.split (π₀ := Q ++ [.deref]) (by simpa using hA)
          obtain rfl := Read.det hm' hvc
          obtain ⟨υs', h'⟩ := Write.adt_leafWrite hrl hwl hlo hloadt hm'a
          exact ⟨Q ++ .cycle :: a'', e', R, T, n, αs, τs, υs', ηs, ζ, φ, by simp,
            by simpa using hQ'.append (Read.cons_iff.mpr ⟨v'_c, rfl, h'⟩), hη⟩
    · cases c' with
      | nil =>
          simp only [List.append_nil] at hQc
          subst hQc
          exact absurd (Read.det hrd hA) (hoadt _ _ _ _ _ _ _ _ _)
      | cons t c'' =>
          simp only [List.cons_append, List.cons.injEq] at hrest
          obtain ⟨rfl, rfl⟩ := hrest
          subst hQc
          obtain ⟨υs', h'⟩ := Write.adt_at_prefix hwr hA
          exact ⟨A, e', c'' ++ .cycle :: S₁, T, n, αs, τs, υs', ηs, ζ, φ, by simp, h', hη⟩
  · rintro x ⟨A, k, R, T, n, αs, τs, υs, ηs, ζ, φ, υ, hP, hvis, hA, -, hυ, hυR⟩
    rcases List.append_eq_append_iff.mp hP with ⟨a', hA', hrest⟩ | ⟨c', hQc, hrest⟩
    · subst hA'
      cases a' with
      | nil =>
          simp only [List.append_nil] at hA
          cases Read.det hQ' hA
      | cons t a'' =>
          simp only [List.cons_append, List.cons.injEq] at hrest
          obtain ⟨rfl, -⟩ := hrest
          have h' := ((Read.visibleAlongUpToFolded_append hQ' _).mp hvis).2
          simp [Value.visibleAlongUpToFolded_cons, Value.upToFoldedChildAt] at h'
    · cases c' with
      | nil =>
          simp only [List.append_nil] at hQc
          subst hQc
          cases Read.det hQ' hA
      | cons t c'' =>
          simp only [List.cons_append, List.cons.injEq] at hrest
          obtain ⟨rfl, rfl⟩ := hrest
          subst hQc
          have hυc : Read υ c'' (.cyclicMutBorrow ℓc Αc β τ₀ τ₁ τ₂ τ₃ v'_c) := by
            obtain ⟨m', hm', hm'c⟩ := Read.split (π₀ := A) hQ'
            obtain rfl := Read.det hm' hA
            obtain ⟨d, hd, hdc⟩ := Read.cons_iff.mp hm'c
            simp only [Value.childAt] at hd
            rw [hυ] at hd
            cases hd
            exact hdc
          have h' := ((Read.visibleAlong_append hυc _).mp hυR).2
          simp [Value.visibleAlong_cons, Value.visibleChildAt] at h'

/-- Below an invisible path, every path is invisible. -/
theorem Env.not_visiblePath_append {E : Env} {π : Path} (h : ¬ E.VisiblePath π) (S : PathElems) :
    ¬ E.VisiblePath (π ++ S) := fun ⟨x, v, hv, hvis⟩ =>
  h ⟨x, v, hv, Value.VisibleAlong.of_append hvis⟩

/-- Below a node with no visible child at `.deref`, every path through `.deref` is invisible. -/
theorem Env.not_visiblePath_deref {E : Env} {π : Path} {o : Value} (hr : EnvRead E π o)
    (ho : o.visibleChildAt .deref = none) (S : PathElems) :
    ¬ E.VisiblePath (π ++ (PathElem.deref :: S)) := by
  rintro ⟨x, v, hv, hvis⟩
  obtain ⟨hl, hrd⟩ := hr
  change E.bindings[π.pos]? = _ at hv
  have hl' : E.lookup π.pos = some v := by simp [Env.lookup, hv]
  obtain rfl := Option.some.inj (hl'.symm.trans hl)
  have h' := ((Read.visibleAlong_append hrd _).mp hvis).2
  rw [Value.visibleAlong_cons, ho] at h'
  simp at h'

namespace Call

variable {Δ : TyVarCtx}

/-- **A mutable borrow below a cyclic conversion is one of the source** (environment level), at
    an invisible site: the source borrow is at a position BC does not see, as far out of the
    current frame, with a value at most lowered, its folded ancestors hiding a lifetime kept, and
    the target borrow is inside no folded value not hiding a lifetime. -/
theorem EnvWrite.cyclicConvert_back {G : BC.LftCtx} {E E' : Env} {π : Path}
    {o v_c v'_c lo ln : Value} {L : PathElems} {ℓc : LoanId} {Αc : BC.LftSet}
    {β : Option Lifetime} {τ₀ τ₁ τ₂ τ₃ : BC.Value}
    (hr : EnvRead E π o) (hw : EnvWrite E π (.cyclicMutBorrow ℓc Αc β τ₀ τ₁ τ₂ τ₃ v'_c) E')
    (hnv : E.OutsideCurFrame π → ∀ S, ¬ E.VisiblePath (π ++ (PathElem.deref :: S))) (ho : o.childAt .deref = some v_c)
    (hoadt : ∀ T n cons h τs υs ηs ζ φ, o ≠ .adt T n cons h τs υs ηs ζ φ)
    (hrl : Read v_c L lo) (hwl : Write v_c L ln v'_c) (hlo : ∀ e, lo.childAt e = none)
    (hln : ∀ e, ln.childAt e = none)
    (hloadt : ∀ T n cons h τs υs ηs ζ φ, lo ≠ .adt T n cons h τs υs ηs ζ φ)
    (hsub : ∀ Α, BC.Subtype D Δ.toBC G Α ln.toBC lo.toBC)
    {S : PathElems} {ℓ : LoanId} {a₀ : Lifetime} {a : Option Lifetime} {p₀ p : BC.Value}
    {w : Value} (hx : EnvRead E' (π ++ S) (.mutBorrow ℓ a₀ a p₀ p w)) :
    ∃ S₁ w₀, EnvRead E (π ++ (PathElem.deref :: S₁)) (.mutBorrow ℓ a₀ a p₀ p w₀) ∧
      (E'.OutsideCurFrame (π ++ S) → ¬ E.VisiblePath (π ++ (PathElem.deref :: S₁)) ∧
        E.OutsideCurFrame (π ++ (PathElem.deref :: S₁))) ∧
      (∀ Α, BC.Subtype D Δ.toBC G Α w.toBC w₀.toBC) ∧
      (∀ x, E.InsideFoldedHiding (π ++ (PathElem.deref :: S₁)) x → E'.InsideFoldedHiding (π ++ S) x) ∧
      (∀ x, ¬ E'.InsideFoldedNotHiding (π ++ S) x) := by
  obtain ⟨p, Q⟩ := π
  cases hw with
  | @base root root' hl hwr hE =>
      obtain ⟨hl₀, hrd⟩ := hr
      obtain rfl := Option.some.inj (hl.symm.trans hl₀)
      obtain ⟨⟨b, r⟩, hg, hrb⟩ := Option.map_eq_some_iff.mp hl
      have hrb' : root = r := hrb.symm
      subst hrb' hE
      have hg' : (E.update p root').bindings[p]? = some (b, root') := by
        rw [Env.bindings_update _ _ _ hg, List.getElem?_set_self (List.getElem?_eq_some_iff.mp hg).1]
      have hl' : (E.update p root').lookup p = some root' := by simp [Env.lookup, hg']
      obtain ⟨hlx, hrx⟩ := hx
      change (E.update p root').lookup p = _ at hlx
      obtain rfl := Option.some.inj (hl'.symm.trans hlx)
      obtain ⟨S₁, w₀, rfl, hrS, hle, hIFH, hIFNH⟩ := Value.cyclicConvert_back hrd hwr ho hoadt hrl hwl
        hlo hln hloadt hsub hrx
      refine ⟨S₁, w₀, .base hl hrS, fun ho' => ?_, hle, ?_, ?_⟩
      · have ho₀ : E.OutsideCurFrame ⟨p, Q ++ PathElem.deref :: S₁⟩ := by
          unfold Env.OutsideCurFrame at ho' ⊢
          rw [Env.curFrame_bindings_length_update] at ho'
          exact ho'
        refine ⟨?_, ho₀⟩
        rintro ⟨x, u, hu, hvu⟩
        change E.bindings[p]? = _ at hu
        rw [hg] at hu
        cases hu
        exact hnv ho₀ S₁ ⟨x, root, hg, hvu⟩
      · intro x hi
        obtain ⟨v, hv, hvi⟩ := Env.insideFoldedHiding_iff_along_lookup.mp hi
        change E.lookup p = _ at hv
        obtain rfl := Option.some.inj (hl.symm.trans hv)
        exact Env.insideFoldedHiding_iff_along_lookup.mpr ⟨_, hl', hIFH x hvi⟩
      · intro x hi
        obtain ⟨y, v, hv, hvi⟩ := Env.insideFoldedNotHiding_iff_along.mp hi
        change (E.update p root').bindings[p]? = _ at hv
        rw [hg'] at hv
        cases hv
        exact hIFNH x hvi

/-- **The clauses below a cyclic conversion at an invisible site**, from the source's. -/
theorem Env.CallerKillStepsBelow.of_cyclicConvert {Γ : BC.LftCtx} {F : Finset Lifetime}
    {X : List Lifetime} {E E' : Env} {π : Path}
    {o v_c v'_c lo ln : Value} {L : PathElems} {ℓc : LoanId} {Αc : BC.LftSet}
    {β : Option Lifetime} {τ₀ τ₁ τ₂ τ₃ : BC.Value}
    (hpre : Env.KillStepsOutside D Δ Γ F X E)
    (hr : EnvRead E π o) (hw : EnvWrite E π (.cyclicMutBorrow ℓc Αc β τ₀ τ₁ τ₂ τ₃ v'_c) E')
    (hnv : E.OutsideCurFrame π → ∀ S, ¬ E.VisiblePath (π ++ (PathElem.deref :: S))) (ho : o.childAt .deref = some v_c)
    (hoadt : ∀ T n cons h τs υs ηs ζ φ, o ≠ .adt T n cons h τs υs ηs ζ φ)
    (hrl : Read v_c L lo) (hwl : Write v_c L ln v'_c) (hlo : ∀ e, lo.childAt e = none)
    (hln : ∀ e, ln.childAt e = none)
    (hloadt : ∀ T n cons h τs υs ηs ζ φ, lo ≠ .adt T n cons h τs υs ηs ζ φ)
    (hsub : ∀ Α, BC.Subtype D Δ.toBC (Γ.extend X []) Α ln.toBC lo.toBC) :
    Env.CallerKillStepsBelow D Δ Γ F X E' π := by
  intro S ℓ α₀ α τ_p_0 τ_p w hx _ hout hF hfr hfold
  obtain ⟨S₁, w₀, hx₀, hout₀, hle, hIFH, hIFNH⟩ :=
    EnvWrite.cyclicConvert_back hr hw hnv ho hoadt hrl hwl hlo hln hloadt hsub hx
  obtain ⟨hlive, hkill⟩ := hpre _ ℓ α₀ α τ_p_0 τ_p w₀ hx₀ (hout₀ hout).1 (hout₀ hout).2 hF hfr
    (hfold.imp_right fun hn hi => hn (hIFH α₀ hi))
  refine ⟨fun ha => ?_, fun ha => ?_⟩
  · have h₀ := hlive (ha.imp_right fun hi => absurd hi (hIFNH α₀))
    unfold HasType at h₀ ⊢
    exact (hle ∅).trans h₀
  · have h₀ := hkill ha
    unfold HasType at h₀ ⊢
    exact ((hle ∅).mono (BC.Ctx.Le.kill_self _ _)).trans h₀

/-- **The outer-view clauses below a cyclic conversion at an invisible site**, from the
    source's. -/
theorem Env.CallerKillStepsVBelow.of_cyclicConvert {P : Lifetime → Lifetime → Prop}
    {Θ : BC.LftCtx} {E E' : Env} {π : Path}
    {o v_c v'_c lo ln : Value} {L : PathElems} {ℓc : LoanId} {Αc : BC.LftSet}
    {β : Option Lifetime} {τ₀ τ₁ τ₂ τ₃ : BC.Value}
    (hpre : Env.CallerKillStepsV D Δ P Θ E)
    (hr : EnvRead E π o) (hw : EnvWrite E π (.cyclicMutBorrow ℓc Αc β τ₀ τ₁ τ₂ τ₃ v'_c) E')
    (hnv : E.OutsideCurFrame π → ∀ S, ¬ E.VisiblePath (π ++ (PathElem.deref :: S))) (ho : o.childAt .deref = some v_c)
    (hoadt : ∀ T n cons h τs υs ηs ζ φ, o ≠ .adt T n cons h τs υs ηs ζ φ)
    (hrl : Read v_c L lo) (hwl : Write v_c L ln v'_c) (hlo : ∀ e, lo.childAt e = none)
    (hln : ∀ e, ln.childAt e = none)
    (hloadt : ∀ T n cons h τs υs ηs ζ φ, lo ≠ .adt T n cons h τs υs ηs ζ φ)
    (hsub : ∀ Α, BC.Subtype D Δ.toBC Θ Α ln.toBC lo.toBC) :
    Env.CallerKillStepsVBelow D Δ P Θ E' π := by
  intro S ℓ α₀ a τ_p_0 τ_p w hx _ hout hP
  obtain ⟨S₁, w₀, hx₀, hout₀, hle, -, -⟩ :=
    EnvWrite.cyclicConvert_back hr hw hnv ho hoadt hrl hwl hlo hln hloadt hsub hx
  have h₀ := hpre _ ℓ α₀ a τ_p_0 τ_p w₀ hx₀ (hout₀ hout).1 (hout₀ hout).2 hP
  unfold HasType at h₀ ⊢
  exact ((hle ∅).mono (BC.Ctx.Le.kill_self _ _)).trans h₀

/-- **The carry across a cyclic conversion** at a site invisible in every frame below the current
    one (lemma 21: a dying initial lifetime): the clauses below the converted borrow are the
    source's (`Env.CallerKillStepsBelow.of_cyclicConvert`). -/
theorem Env.KillStepsCarry.cyclicConvert {L Φ : Nat → Finset Lifetime} {Ξ : BC.LftCtx}
    {Ω Ω' : Env} {π : Path} {o v_c v'_c lo ln : Value} {L₀ : PathElems} {ℓc : LoanId}
    {Αc : BC.LftSet} {β : Option Lifetime} {τ₀ τ₁ τ₂ τ₃ : BC.Value}
    (hr : EnvRead Ω π o) (hw : EnvWrite Ω π (.cyclicMutBorrow ℓc Αc β τ₀ τ₁ τ₂ τ₃ v'_c) Ω')
    (hsubW : ∀ Α, BC.Subtype D Δ.toBC (Env.hctx Ξ.thaw Ω) Α
      (Value.cyclicMutBorrow ℓc Αc β τ₀ τ₁ τ₂ τ₃ v'_c).toBC o.toBC)
    (hK : Env.hctx Ξ Ω = Env.hctx Ξ Ω')
    (hnv : ∀ k (π' : Path), π'.pos + Env.outOffset k Ω = π.pos → π'.projs = π.projs →
      (Env.outFrames^[k] Ω).OutsideCurFrame π' →
        ∀ S, ¬ (Env.outFrames^[k] Ω).VisiblePath (π' ++ (PathElem.deref :: S)))
    (ho : o.childAt .deref = some v_c)
    (hoadt : ∀ T n cons h τs υs ηs ζ φ, o ≠ .adt T n cons h τs υs ηs ζ φ)
    (hrl : Read v_c L₀ lo) (hwl : Write v_c L₀ ln v'_c) (hlo : ∀ e, lo.childAt e = none)
    (hln : ∀ e, ln.childAt e = none)
    (hloadt : ∀ T n cons h τs υs ηs ζ φ, lo ≠ .adt T n cons h τs υs ηs ζ φ)
    (hsub : ∀ Α, BC.Subtype D Δ.toBC (Env.hctx Ξ.thaw Ω) Α ln.toBC lo.toBC) :
    Env.KillStepsCarry D Δ L Φ Ξ Ω Ξ Ω' := fun k _ _ hk => by
  refine Env.KillStepsOutside.ofRun hK (Env.CallerKillSteps.iterate_write k hr hw
    (fun Α => (hsubW Α).mono (Env.hctx_thaw_le_run Ξ Ω)) (fun π' hp hq _ => ?_) hk.toRun)
  obtain ⟨hr', hw'⟩ := EnvWrite.iterate_outFrames_at hr hw k hp hq
  exact Env.CallerKillStepsBelow.of_cyclicConvert hk.toRun hr' hw' (hnv k π' hp hq) ho hoadt
    hrl hwl hlo hln hloadt fun Α => (hsub Α).mono (Env.hctx_thaw_le_run Ξ Ω)

/-- **The outer-view carry across a cyclic conversion** at a site invisible in every frame below
    the current one (`Env.CallerKillStepsVBelow.of_cyclicConvert`). -/
theorem Env.KillStepsCarryV.cyclicConvert {L Φ : Nat → Finset Lifetime} {Ξ : BC.LftCtx}
    {Ω Ω' : Env} {π : Path} {o v_c v'_c lo ln : Value} {L₀ : PathElems} {ℓc : LoanId}
    {Αc : BC.LftSet} {β : Option Lifetime} {τ₀ τ₁ τ₂ τ₃ : BC.Value}
    (hr : EnvRead Ω π o) (hw : EnvWrite Ω π (.cyclicMutBorrow ℓc Αc β τ₀ τ₁ τ₂ τ₃ v'_c) Ω')
    (hsubW : ∀ Α, BC.Subtype D Δ.toBC (Env.hctx Ξ.thaw Ω) Α
      (Value.cyclicMutBorrow ℓc Αc β τ₀ τ₁ τ₂ τ₃ v'_c).toBC o.toBC)
    (hK : Env.hctx Ξ Ω = Env.hctx Ξ Ω')
    (hnv : ∀ k (π' : Path), π'.pos + Env.outOffset k Ω = π.pos → π'.projs = π.projs →
      (Env.outFrames^[k] Ω).OutsideCurFrame π' →
        ∀ S, ¬ (Env.outFrames^[k] Ω).VisiblePath (π' ++ (PathElem.deref :: S)))
    (ho : o.childAt .deref = some v_c)
    (hoadt : ∀ T n cons h τs υs ηs ζ φ, o ≠ .adt T n cons h τs υs ηs ζ φ)
    (hrl : Read v_c L₀ lo) (hwl : Write v_c L₀ ln v'_c) (hlo : ∀ e, lo.childAt e = none)
    (hln : ∀ e, ln.childAt e = none)
    (hloadt : ∀ T n cons h τs υs ηs ζ φ, lo ≠ .adt T n cons h τs υs ηs ζ φ)
    (hsub : ∀ Α, BC.Subtype D Δ.toBC (Env.hctx Ξ.thaw Ω) Α ln.toBC lo.toBC) :
    Env.KillStepsCarryV D Δ L Φ Ξ Ω Ξ Ω' := fun k _ _ _ _ hk => by
  have hk' := hk.mono (fun _ _ => id) (Env.hctx_thaw_le_run Ξ Ω)
  refine (Env.CallerKillStepsV.iterate_write k hr hw
    (fun Α => (hsubW Α).mono (Env.hctx_thaw_le_run Ξ Ω)) (fun π' hp hq _ => ?_) hk').mono
    (fun _ _ => id) (Env.hctx_run_le_thaw hK)
  obtain ⟨hr', hw'⟩ := EnvWrite.iterate_outFrames_at hr hw k hp hq
  exact Env.CallerKillStepsVBelow.of_cyclicConvert hk' hr' hw' (hnv k π' hp hq) ho hoadt hrl hwl
    hlo hln hloadt fun Α => (hsub Α).mono (Env.hctx_thaw_le_run Ξ Ω)

end Call

end BorrowCheck.LLBCA

end
