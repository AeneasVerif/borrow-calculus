module

public import BorrowCheck.BL.Sem.ResCoreUpLoc

@[expose] public noncomputable section

/-! L4, located: the reader's pure part — `Sub⁺` (`SubP`, the tolerant REFSTEP), its laws (P1)⁺, (P1′)⁺, (P2)⁺,
    composition, `Reads⁺` (`ReadsP`), (READS)⁺ and the pure `cert_res`. -/

set_option linter.unusedSectionVars false

namespace BorrowCheck.BL

section ErInv

variable {A K B : Type}

theorem Share.er_inv_pin {X τ : Share A K B} {y : Nat} (hn : ∀ s Y, X ≠ .life .show s Y)
    (h : X.er = .pin y τ) : ∃ X', X = .pin y X' ∧ X'.er = τ := by
  cases X with
  | life k a Y => cases k <;> simp_all
  | ptr b Y => cases Y <;> simp_all [Share.er]
  | ex ats Y => cases Y <;> simp_all [Share.er]
  | pin x Y => simp at h; exact ⟨Y, by rw [h.1], h.2⟩
  | _ => simp_all

theorem Share.er_inv_tuple {X : Share A K B} {τs : List (Share A K B)} (hn : ∀ s Y, X ≠ .life .show s Y)
    (h : X.er = .tuple τs) : ∃ Xs, X = .tuple Xs ∧ Xs.map Share.er = τs := by
  cases X with
  | life k a Y => cases k <;> simp_all
  | ptr b Y => cases Y <;> simp_all [Share.er]
  | ex ats Y => cases Y <;> simp_all [Share.er]
  | tuple Xs => simp at h; exact ⟨Xs, rfl, h⟩
  | _ => simp_all

theorem Share.er_inv_variant {X : Share A K B} {b : B} {alts : List (Nat × List (Share A K B))}
    (hn : ∀ s Y, X ≠ .life .show s Y) (h : X.er = .variant b alts) :
    ∃ alts', X = .variant b alts' ∧ alts'.map (fun p => (p.1, p.2.map Share.er)) = alts := by
  cases X with
  | life k a Y => cases k <;> simp_all
  | ptr b Y => cases Y <;> simp_all [Share.er]
  | ex ats Y => cases Y <;> simp_all [Share.er]
  | variant b' alts' => simp at h; exact ⟨alts', by rw [h.1], h.2⟩
  | _ => simp_all

theorem Share.er_inv_ptrPin {X τ : Share A K B} {b : B} {y : Nat} (hn : ∀ s Y, X ≠ .life .show s Y)
    (h : X.er = .ptr b (.pin y τ)) : ∃ X', X = .ptr b (.pin y X') ∧ X'.er = τ := by
  cases X with
  | life k a Y => cases k <;> simp_all
  | ptr b' Y =>
    cases Y with
    | pin x Z => simp at h; obtain ⟨rfl, rfl, rfl⟩ := h; exact ⟨Z, rfl, rfl⟩
    | _ => simp [Share.er] at h
  | ex ats Y => cases Y <;> simp_all [Share.er]
  | _ => simp_all

theorem Share.er_inv_edit {X C P κ : Share A K B} {e : A} (hn : ∀ s Y, X ≠ .life .show s Y)
    (h : X.er = .life (.edit C P) e κ) :
    ∃ C' κ', X = .life (.edit C' P) e κ' ∧ C'.er = C ∧ κ'.er = κ := by
  cases X with
  | life k a Y =>
    cases k with
    | edit C' P' => simp at h; obtain ⟨⟨rfl, rfl⟩, rfl, rfl⟩ := h; exact ⟨C', Y, rfl, rfl, rfl⟩
    | «show» => exact absurd rfl (hn a Y)
    | _ => simp at h
  | ptr b Y => cases Y <;> simp_all [Share.er]
  | ex ats Y => cases Y <;> simp_all [Share.er]
  | _ => simp_all

end ErInv

namespace ResCore

open Iris

variable {Loc K B : Type} [LocGeom Loc] [Leaf K B]

/-- `Sub⁺ D p c π d c₀`, the tolerant REFSTEP: the flag `p` says that a reference's `deref` awaits its `content`;
    `pin` and `shw` pass it, `content` clears it, the other steps ask it clear. -/
inductive SubP (D : Atom → Prop) :
    Bool → (Share CAtom K B × Loc) → List SubStep → Finset Atom → (Share CAtom K B × Loc) → Prop
  | here {c : (Share CAtom K B × Loc)} : SubP D false c [] ∅ c
  | fld {σs : List (Share CAtom K B)} {ℓ : Loc} {i : Nat} {π d c₀} (h : i < σs.length) :
      SubP D false (σs[i], LocGeom.field ℓ i) π d c₀ → SubP D false (.tuple σs, ℓ) (.fld i :: π) d c₀
  | pin {p : Bool} {σ : Share CAtom K B} {y : Nat} {ℓ : Loc} {π d c₀} :
      SubP D p (σ, ℓ) π d c₀ → SubP D p (.pin y σ, ℓ) (.pin :: π) d c₀
  | cfld {σs : List (Share CAtom K B)} {b : B} {n : Nat} {ℓ : Loc} {i : Nat} {π d c₀} (h : i < σs.length) :
      SubP D false (σs[i], LocGeom.cfield ℓ n i) π d c₀ → SubP D false (.variant b [(n, σs)], ℓ) (.cfld i :: π) d c₀
  | deref {σ : Share CAtom K B} {b : B} {y : Nat} {ℓ ℓ' : Loc} {π d c₀} : LocGeom.addr ℓ' = y →
      SubP D (Leaf.isRef (K := K) b) (σ, ℓ') π d c₀ → SubP D false (.ptr b (.pin y σ), ℓ) (.deref :: π) d c₀
  | shw {p : Bool} {s : Slot} {X : Share CAtom K B} {ℓ : Loc} {π d c₀} :
      SubP D p (X, ℓ) π d c₀ → SubP D p (.life .show s X, ℓ) (.shw :: π) d c₀
  | content {p : Bool} {C P κ : Share CAtom K B} {e : Slot} {ℓ : Loc} {π d c₀} : ¬ D e.atom →
      SubP D false (C, ℓ) π d c₀ → SubP D p (.life (.edit C P) e κ, ℓ) (.content :: π) (insert e.atom d) c₀
  | cont {C P κ : Share CAtom K B} {e : Slot} {ℓ : Loc} {π d c₀} : D e.atom →
      SubP D false (κ, ℓ) π d c₀ → SubP D false (.life (.edit C P) e κ, ℓ) (.cont :: π) d c₀

/-- `Reads⁺`. -/
def ReadsP (L : Slot → (Share CAtom K B × Loc) → Prop) (D : Atom → Prop) (q : (Share CAtom K B × Loc))
    (d₀ : Finset Atom) (r : (Share CAtom K B × Loc)) : Prop :=
  ∃ W π, Res L D q W ∧ SubP D false (W, q.2) π d₀ r

section Laws

variable {f : Bool} {L L' : Slot → (Share CAtom K B × Loc) → Prop} {D D' : Atom → Prop}

/-- Forgetting the flag. -/
theorem SubP.sub {p : Bool} {c c₀ : (Share CAtom K B × Loc)} {π : List SubStep} {d : Finset Atom}
    (h : SubP D p c π d c₀) : Sub D c π d c₀ := by
  induction h with
  | here => exact .here
  | fld hi _ ih => exact .fld hi ih
  | pin _ ih => exact .pin ih
  | cfld hi _ ih => exact .cfld hi ih
  | deref hy _ ih => exact .deref hy ih
  | shw _ ih => exact .shw ih
  | content he _ ih => exact .content he ih
  | cont he _ ih => exact .cont he ih

theorem ReadsP.reads {q r : (Share CAtom K B × Loc)} {d₀ : Finset Atom} (h : ReadsP L D q d₀ r) :
    Reads L D q d₀ r :=
  let ⟨W, π, hW, hs⟩ := h
  ⟨W, π, hW, hs.sub⟩

theorem SubP.mono (hD : ∀ a, D a → D' a) {p : Bool} {c c₀ : (Share CAtom K B × Loc)} {π : List SubStep}
    {d : Finset Atom} (h : SubP D p c π d c₀) (hd : ∀ a ∈ d, ¬ D' a) : SubP D' p c π d c₀ := by
  induction h with
  | here => exact .here
  | fld hi _ ih => exact .fld hi (ih hd)
  | pin _ ih => exact .pin (ih hd)
  | cfld hi _ ih => exact .cfld hi (ih hd)
  | deref hy _ ih => exact .deref hy (ih hd)
  | shw _ ih => exact .shw (ih hd)
  | content _ _ ih =>
    exact .content (hd _ (Finset.mem_insert_self _ _)) (ih fun a ha => hd a (Finset.mem_insert_of_mem ha))
  | cont he _ ih => exact .cont (hD _ he) (ih hd)

/-- (S2) for `Reads⁺`. -/
theorem ReadsP.mono (hL : ∀ t c, L t c → L' t c) (hD : ∀ a, D a → D' a) {q r : (Share CAtom K B × Loc)}
    {d₀ : Finset Atom} (hd : ∀ a ∈ d₀, ¬ D' a) (h : ReadsP L D q d₀ r) : ReadsP L' D' q d₀ r :=
  let ⟨W, π, hW, hs⟩ := h
  ⟨W, π, hW.mono hL hD, hs.mono hD hd⟩

/-- SUB⁺-COMP. -/
theorem SubP.comp {p : Bool} {c c₁ c₂ : (Share CAtom K B × Loc)} {π₀ π : List SubStep} {d₀ d : Finset Atom}
    (h₁ : SubP D p c π₀ d₀ c₁) (h₂ : SubP D false c₁ π d c₂) : SubP D p c (π₀ ++ π) (d₀ ∪ d) c₂ := by
  induction h₁ with
  | here => simpa using h₂
  | fld hi _ ih => exact .fld hi (ih h₂)
  | pin _ ih => exact .pin (ih h₂)
  | cfld hi _ ih => exact .cfld hi (ih h₂)
  | deref hy _ ih => exact .deref hy (ih h₂)
  | shw _ ih => exact .shw (ih h₂)
  | content he _ ih => rw [Finset.insert_union]; exact .content he (ih h₂)
  | cont he _ ih => exact .cont he (ih h₂)

/-- *part*'s pure core: a `Reads⁺` followed by a `Sub⁺ D false` path. -/
theorem ReadsP.sub {q r r' : (Share CAtom K B × Loc)} {d₀ d : Finset Atom} {π : List SubStep}
    (h : ReadsP L D q d₀ r) (hs : SubP D false r π d r') : ReadsP L D q (d₀ ∪ d) r' :=
  let ⟨W, π₀, hW, h₀⟩ := h
  ⟨W, π₀ ++ π, hW, h₀.comp hs⟩

/-- (P1′)⁺. -/
theorem SubP.res' {p : Bool} {c c₀ : (Share CAtom K B × Loc)} {π : List SubStep} {d : Finset Atom}
    (h : SubP D p c π d c₀) {W₀ : Share CAtom K B} (hW : ResF f L D c₀ W₀) :
    ∃ W, ResF f L D c W ∧ SubP D p (W, c.2) π d (W₀, c₀.2) := by
  induction h with
  | here => exact ⟨W₀, hW, .here⟩
  | @fld σs ℓ i π d c₀ hi _ ih =>
    obtain ⟨W, h₁, h₂⟩ := ih hW
    refine ⟨.tuple (σs.set i W), .tuple (by simp) fun j hj hj' => ?_, .fld (by simpa using hi) ?_⟩
    · by_cases e : i = j
      · subst e; simpa using h₁
      · rw [List.getElem_set_ne e]; exact .keep
    · simpa using h₂
  | pin _ ih =>
    obtain ⟨W, h₁, h₂⟩ := ih hW
    exact ⟨_, .pin h₁, .pin h₂⟩
  | @cfld σs b n ℓ i π d c₀ hi _ ih =>
    obtain ⟨W, h₁, h₂⟩ := ih hW
    refine ⟨.variant b [(n, σs.set i W)], .con (by simp) fun j hj hj' => ?_, .cfld (by simpa using hi) ?_⟩
    · by_cases e : i = j
      · subst e; simpa using h₁
      · rw [List.getElem_set_ne e]; exact .keep
    · simpa using h₂
  | deref hy _ ih =>
    obtain ⟨W, h₁, h₂⟩ := ih hW
    exact ⟨_, .ptr hy h₁, .deref hy h₂⟩
  | shw _ ih =>
    obtain ⟨W, h₁, h₂⟩ := ih hW
    exact ⟨_, .lend h₁, .shw h₂⟩
  | content he _ ih =>
    obtain ⟨W, h₁, h₂⟩ := ih hW
    exact ⟨_, .edit h₁, .content he h₂⟩
  | cont he _ ih =>
    obtain ⟨W, h₁, h₂⟩ := ih hW
    exact ⟨_, .editD he .keep h₁, .cont he h₂⟩

theorem SubP.shws {p : Bool} {ℓ : Loc} {d : Finset Atom}
    {c₀ : (Share CAtom K B × Loc)} (E : Share CAtom K B)
    (hX : ∀ X' : Share CAtom K B, X'.er = E → (∀ s Y, X' ≠ .life .show s Y) →
      ∃ π' M₀', SubP D p (X', ℓ) π' d (M₀', c₀.2) ∧ M₀'.er = c₀.1.er) :
    ∀ M' : Share CAtom K B, M'.er = E → ∃ π' M₀', SubP D p (M', ℓ) π' d (M₀', c₀.2) ∧ M₀'.er = c₀.1.er
  | M', hM => by
    by_cases hs : ∃ s Y, M' = .life .show s Y
    · obtain ⟨s, Y, hY⟩ := hs
      obtain ⟨π', M₀', h₁, h₂⟩ := SubP.shws E hX Y (by subst hY; simpa using hM)
      subst hY
      exact ⟨.shw :: π', M₀', .shw h₁, h₂⟩
    · exact hX M' hM fun s Y e => hs ⟨s, Y, e⟩
termination_by M' => sizeOf M'
decreasing_by subst hY; simp_wf

/-- (P2)⁺, unrestricted: it adds or drops `shw` steps only. -/
theorem SubP.er {p : Bool} {c c₀ : (Share CAtom K B × Loc)} {π : List SubStep} {d : Finset Atom}
    (h : SubP D p c π d c₀) :
    ∀ M' : Share CAtom K B, M'.er = c.1.er → ∃ π' M₀', SubP D p (M', c.2) π' d (M₀', c₀.2) ∧ M₀'.er = c₀.1.er := by
  induction h with
  | here => exact fun M' hM => ⟨[], M', .here, hM⟩
  | @fld σs ℓ i π d c₀ hi _ ih =>
    refine SubP.shws _ fun X' hX hn => ?_
    obtain ⟨Xs, rfl, e⟩ := Share.er_inv_tuple hn (by simpa using hX)
    have hl : Xs.length = σs.length := by simpa using congrArg List.length e
    have hi' : i < Xs.length := by omega
    obtain ⟨π', M₀', h₁, h₂⟩ := ih Xs[i] (by
      have := congrArg (fun l => l[i]?) e
      simp [List.getElem?_eq_getElem hi', List.getElem?_eq_getElem hi] at this
      exact this)
    exact ⟨.fld i :: π', M₀', .fld hi' h₁, h₂⟩
  | pin _ ih =>
    refine SubP.shws _ fun X' hX hn => ?_
    obtain ⟨X'', rfl, e⟩ := Share.er_inv_pin hn (by simpa using hX)
    obtain ⟨π', M₀', h₁, h₂⟩ := ih X'' e
    exact ⟨.pin :: π', M₀', .pin h₁, h₂⟩
  | @cfld σs b n ℓ i π d c₀ hi _ ih =>
    refine SubP.shws _ fun X' hX hn => ?_
    obtain ⟨alts, rfl, e⟩ := Share.er_inv_variant hn (by simpa using hX)
    obtain ⟨⟨n', Xs⟩, rfl⟩ : ∃ a, alts = [a] := by
      rcases alts with _ | ⟨a, _ | ⟨_, _⟩⟩ <;> simp at e
      exact ⟨a, rfl⟩
    simp only [List.map_cons, List.map_nil, List.cons.injEq, Prod.mk.injEq, and_true] at e
    obtain ⟨rfl, e⟩ := e
    have hl : Xs.length = σs.length := by simpa using congrArg List.length e
    have hi' : i < Xs.length := by omega
    obtain ⟨π', M₀', h₁, h₂⟩ := ih Xs[i] (by
      have := congrArg (fun l => l[i]?) e
      simp [List.getElem?_eq_getElem hi', List.getElem?_eq_getElem hi] at this
      exact this)
    exact ⟨.cfld i :: π', M₀', .cfld hi' h₁, h₂⟩
  | deref hy _ ih =>
    refine SubP.shws _ fun X' hX hn => ?_
    obtain ⟨X'', rfl, e⟩ := Share.er_inv_ptrPin hn (by simpa using hX)
    obtain ⟨π', M₀', h₁, h₂⟩ := ih X'' e
    exact ⟨.deref :: π', M₀', .deref hy h₁, h₂⟩
  | shw _ ih => exact fun M' hM => ih M' (by simpa using hM)
  | content he _ ih =>
    refine SubP.shws _ fun X' hX hn => ?_
    obtain ⟨C', κ', rfl, e, -⟩ := Share.er_inv_edit hn (by simpa using hX)
    obtain ⟨π', M₀', h₁, h₂⟩ := ih C' e
    exact ⟨.content :: π', M₀', .content he h₁, h₂⟩
  | cont he _ ih =>
    refine SubP.shws _ fun X' hX hn => ?_
    obtain ⟨C', κ', rfl, -, e⟩ := Share.er_inv_edit hn (by simpa using hX)
    obtain ⟨π', M₀', h₁, h₂⟩ := ih κ' e
    exact ⟨.cont :: π', M₀', .cont he h₁, h₂⟩

/-- The pure `cert_res`: a `Reads⁺` to `r` is one to every unfolding of `r`, over the merged log and dead set,
    when no atom of the deadline is dead. -/
theorem ReadsP.res {L₀ L : Slot → (Share CAtom K B × Loc) → Prop} {D₀ D : Atom → Prop}
    {q : (Share CAtom K B × Loc)} {d₀ : Finset Atom} {r r' : Share CAtom K B} {ℓ : Loc}
    (hR : Res L D (r, ℓ) r') (hd : ∀ a ∈ d₀, ¬ (D₀ a ∨ D a)) (h : ReadsP L₀ D₀ q d₀ (r, ℓ)) :
    ReadsP (fun t c => L₀ t c ∨ L t c) (fun a => D₀ a ∨ D a) q d₀ (r', ℓ) := by
  obtain ⟨W, π, hW, hs⟩ := h.mono (fun _ _ h => Or.inl h) (fun _ h => Or.inl h) hd
  obtain ⟨W', h₁, h₂⟩ := hs.res' (hR.mono (fun _ _ h => Or.inr h) (fun _ h => Or.inr h))
  exact ⟨W', π, hW.trans h₁, h₂⟩

end Laws

section ResCP

variable [LeafLe World K] {w : World} {L : Slot → (Share CAtom K B × Loc) → Prop} {D : Atom → Prop}

/-- (P1)⁺ for `ResC`. -/
theorem SubP.resC {p : Bool} {c c₀ : (Share CAtom K B × Loc)} {π : List SubStep} {d : Finset Atom}
    (h : SubP D p c π d c₀) {M : Share CAtom K B} (hM : ResC w L D c M) :
    ∃ M₀, SubP D p (M, c.2) π d (M₀, c₀.2) ∧ ResC w L D c₀ M₀ := by
  induction h generalizing M with
  | here => exact ⟨M, .here, hM⟩
  | fld hi _ ih =>
    obtain ⟨ρs, rfl, hl, hs⟩ := ResC.inv_tuple hM
    obtain ⟨M₀, h₁, h₂⟩ := ih (hs _ hi (by omega))
    exact ⟨M₀, .fld (by omega) h₁, h₂⟩
  | pin _ ih =>
    obtain ⟨ρ, rfl, h'⟩ := ResC.inv_pin hM
    obtain ⟨M₀, h₁, h₂⟩ := ih h'
    exact ⟨M₀, .pin h₁, h₂⟩
  | cfld hi _ ih =>
    obtain ⟨ρs, rfl, hl, hs⟩ := ResC.inv_con hM
    obtain ⟨M₀, h₁, h₂⟩ := ih (hs _ hi (by omega))
    exact ⟨M₀, .cfld (by omega) h₁, h₂⟩
  | deref hy _ ih =>
    obtain ⟨ρ, rfl, h'⟩ := ResC.inv_ptrAt hy hM
    obtain ⟨M₀, h₁, h₂⟩ := ih h'
    exact ⟨M₀, .deref hy h₁, h₂⟩
  | shw _ ih =>
    obtain ⟨ρ, rfl, h'⟩ := ResC.inv_show hM
    obtain ⟨M₀, h₁, h₂⟩ := ih h'
    exact ⟨M₀, .shw h₁, h₂⟩
  | content he _ ih =>
    rcases ResC.inv_edit hM with rfl | ⟨R_C, rfl, h'⟩ | ⟨_, _, _, hd, _⟩
    · obtain ⟨M₀, h₁, h₂⟩ := ih (M := _) .keep
      exact ⟨M₀, .content he h₁, h₂⟩
    · obtain ⟨M₀, h₁, h₂⟩ := ih h'
      exact ⟨M₀, .content he h₁, h₂⟩
    · exact absurd hd he
  | cont he hs ih =>
    rcases ResC.inv_edit hM with rfl | ⟨R_C, rfl, _⟩ | ⟨R_C, R_σ, rfl, _, _, h'⟩
    · exact ⟨_, .cont he hs, .keep⟩
    · exact ⟨_, .cont he hs, .keep⟩
    · obtain ⟨M₀, h₁, h₂⟩ := ih h'
      exact ⟨M₀, .cont he h₁, h₂⟩

/-- (READS)⁺: the share's `Reads⁺` from an old code `q` of the root gives one from its current code `c`, through
    I-9's facts (`ResC w q Q`, `Res c C'`, `Q.er = C'.er`); `L` single-valued. -/
theorem ReadsP.refresh (hfun : ∀ t c₁ c₂, L t c₁ → L t c₂ → c₁ = c₂) {q c r : (Share CAtom K B × Loc)}
    {Q C' : Share CAtom K B} {d₀ : Finset Atom} (hq : q.2 = c.2) (hQ : ResC w L D q Q) (hC : Res L D c C')
    (he : Q.er = C'.er) (h : ReadsP L D q d₀ r) :
    ∃ r' r₁, ReadsP L D c d₀ (r', r.2) ∧ ResC w L D r r₁ ∧ r₁.er = r'.er := by
  obtain ⟨W, π, hW, hs⟩ := h
  obtain ⟨J, hJ₁, hJ₂⟩ := ResC.dia hfun hQ hW
  obtain ⟨r₁, h₁, h₂⟩ := hs.resC hJ₁
  obtain ⟨S', hS', eS⟩ := ResF.comm he hJ₂
  obtain ⟨π', r', h₃, e₃⟩ := h₁.er S' eS.symm
  refine ⟨r', r₁, ⟨S', π', hC.trans ?_, ?_⟩, h₂, e₃.symm⟩
  · rw [← hq]; exact hS'
  · rw [← hq]; exact h₃

end ResCP

end ResCore

end BorrowCheck.BL
