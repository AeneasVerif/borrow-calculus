module

public import BorrowCheck.BL.Sem.SubPlusLoc
public import BorrowCheck.BL.Sem.CodeLoc
public import BorrowCheck.BL.Logic.IslandsIdx

@[expose] public noncomputable section

/-! L4, located: the new reader's certificate (`complete-proof-final.md` §1.8). `CertAtG tol n? u ℓ r`: the ROOT
    token of an island, the log `Zs`, `Ds` and a pure `Reads` (`Reads⁺` when `tol`) from the root's code to `(r, ℓ)`;
    `n?` fixes the index. `CertAtR` is `CertAt⁺`, `CertAtRN n` is `CertAt⁺ₙ`, `CertAtT` / `CertAtTN n` the plain
    (transient) forms. The real codes' `IdxCodes`; the pure laws *root*, *part*, *part₀*, *covers*, `cert_res`. -/

set_option linter.unusedSectionVars false

namespace BorrowCheck.BL.ResCore

open Iris Iris.BI Timed IslandsI
open RawI (LCode)
open Islands2 (Codes)

section Pure

variable {Loc K B : Type} [LocGeom Loc] [Leaf K B]
variable {L L' : Slot → (Share CAtom K B × Loc) → Prop} {D D' : Atom → Prop}

theorem Sub.comp {c c₁ c₂ : (Share CAtom K B × Loc)} {π₀ π : List SubStep} {d₀ d : Finset Atom}
    (h₁ : Sub D c π₀ d₀ c₁) (h₂ : Sub D c₁ π d c₂) : Sub D c (π₀ ++ π) (d₀ ∪ d) c₂ := by
  induction h₁ with
  | here => simpa using h₂
  | fld hi _ ih => exact .fld hi (ih h₂)
  | pin _ ih => exact .pin (ih h₂)
  | cfld hi _ ih => exact .cfld hi (ih h₂)
  | deref hy _ ih => exact .deref hy (ih h₂)
  | shw _ ih => exact .shw (ih h₂)
  | content he _ ih => rw [Finset.insert_union]; exact .content he (ih h₂)
  | cont he _ ih => exact .cont he (ih h₂)

/-- A path with no `content` and no `cont` step. -/
def NoOpen (π : List SubStep) : Prop := ∀ s ∈ π, s ≠ .content ∧ s ≠ .cont

theorem NoOpen.tail {s : SubStep} {π : List SubStep} (h : NoOpen (s :: π)) : NoOpen π :=
  fun x hx => h x (List.mem_cons_of_mem _ hx)

theorem Sub.free {c c₀ : (Share CAtom K B × Loc)} {π : List SubStep} {d : Finset Atom}
    (h : Sub D c π d c₀) (hπ : NoOpen π) : d = ∅ ∧ Sub D' c π d c₀ := by
  induction h with
  | here => exact ⟨rfl, .here⟩
  | fld hi _ ih => obtain ⟨e, h⟩ := ih hπ.tail; exact ⟨e, .fld hi h⟩
  | pin _ ih => obtain ⟨e, h⟩ := ih hπ.tail; exact ⟨e, .pin h⟩
  | cfld hi _ ih => obtain ⟨e, h⟩ := ih hπ.tail; exact ⟨e, .cfld hi h⟩
  | deref hy _ ih => obtain ⟨e, h⟩ := ih hπ.tail; exact ⟨e, .deref hy h⟩
  | shw _ ih => obtain ⟨e, h⟩ := ih hπ.tail; exact ⟨e, .shw h⟩
  | content => exact absurd rfl (hπ _ List.mem_cons_self).1
  | cont => exact absurd rfl (hπ _ List.mem_cons_self).2

theorem SubP.free {p : Bool} {c c₀ : (Share CAtom K B × Loc)} {π : List SubStep} {d : Finset Atom}
    (h : SubP D p c π d c₀) (hπ : NoOpen π) : d = ∅ ∧ SubP D' p c π d c₀ := by
  induction h with
  | here => exact ⟨rfl, .here⟩
  | fld hi _ ih => obtain ⟨e, h⟩ := ih hπ.tail; exact ⟨e, .fld hi h⟩
  | pin _ ih => obtain ⟨e, h⟩ := ih hπ.tail; exact ⟨e, .pin h⟩
  | cfld hi _ ih => obtain ⟨e, h⟩ := ih hπ.tail; exact ⟨e, .cfld hi h⟩
  | deref hy _ ih => obtain ⟨e, h⟩ := ih hπ.tail; exact ⟨e, .deref hy h⟩
  | shw _ ih => obtain ⟨e, h⟩ := ih hπ.tail; exact ⟨e, .shw h⟩
  | content => exact absurd rfl (hπ _ List.mem_cons_self).1
  | cont => exact absurd rfl (hπ _ List.mem_cons_self).2

/-- The path of a certificate: `Sub⁺ D false` when `tol`, else `Sub D`. -/
def SubF (tol : Bool) (D : Atom → Prop) (c : Share CAtom K B × Loc) (π : List SubStep) (d : Finset Atom)
    (c₀ : Share CAtom K B × Loc) : Prop :=
  match tol with
  | true => SubP D false c π d c₀
  | false => Sub D c π d c₀

/-- `Reads⁺` when `tol`, else `Reads`. -/
def RdsF (tol : Bool) (L : Slot → (Share CAtom K B × Loc) → Prop) (D : Atom → Prop) (q : Share CAtom K B × Loc)
    (d₀ : Finset Atom) (r : Share CAtom K B × Loc) : Prop :=
  match tol with
  | true => ReadsP L D q d₀ r
  | false => Reads L D q d₀ r

theorem RdsF.here (tol : Bool) {X : Share CAtom K B} {ℓ : Loc} : RdsF tol L D (X, ℓ) ∅ (X, ℓ) := by
  cases tol
  · exact ⟨X, [], .keep, .here⟩
  · exact ⟨X, [], .keep, .here⟩

theorem RdsF.mono {tol : Bool} (hL : ∀ t c, L t c → L' t c) (hD : ∀ a, D a → D' a)
    {q r : Share CAtom K B × Loc} {d₀ : Finset Atom} (hd : ∀ a ∈ d₀, ¬ D' a) (h : RdsF tol L D q d₀ r) :
    RdsF tol L' D' q d₀ r := by
  cases tol
  · exact Reads.mono hL hD hd h
  · exact ReadsP.mono hL hD hd h

theorem SubF.mono {tol : Bool} (hD : ∀ a, D a → D' a) {c c₀ : Share CAtom K B × Loc} {π : List SubStep}
    {d : Finset Atom} (h : SubF tol D c π d c₀) (hd : ∀ a ∈ d, ¬ D' a) : SubF tol D' c π d c₀ := by
  cases tol
  · exact Sub.mono hD h hd
  · exact SubP.mono hD h hd

theorem SubF.free {tol : Bool} {c c₀ : Share CAtom K B × Loc} {π : List SubStep} {d : Finset Atom}
    (h : SubF tol D c π d c₀) (hπ : NoOpen π) : d = ∅ ∧ SubF tol D' c π d c₀ := by
  cases tol
  · exact Sub.free h hπ
  · exact SubP.free h hπ

theorem RdsF.sub {tol : Bool} {q r r' : Share CAtom K B × Loc} {d₀ d : Finset Atom} {π : List SubStep}
    (h : RdsF tol L D q d₀ r) (hs : SubF tol D r π d r') : RdsF tol L D q (d₀ ∪ d) r' := by
  cases tol
  · obtain ⟨W, π₀, hW, h₀⟩ := h
    exact ⟨W, π₀ ++ π, hW, h₀.comp hs⟩
  · exact ReadsP.sub h hs

end Pure

section Codes

variable {Loc K B : Type} [LocGeom Loc] [Leaf K B] [LeafLe World K] [DecidableEq Loc] [DecidableEq K]
  [DecidableEq B]

/-- The real codes' indexed operations: `same`, the read-free consistent unfolding at the same location, and equal
    location with equal erasures. -/
instance idxCodesR : IdxCodes (LCode Loc K B) where
  same L D c c' := ResCore.same L D c c'
  unfSC w L D c C := C.2 = c.2 ∧ ResC w L D c C.1 ∧ ResS L D c C.1
  reqE := ResCore.req

end Codes

section Log

variable {GF : BundledGFunctors} {C : Type} [DecidableEq C] [Codes World C] [IslandsTok GF C] [IslandsIdxTok0 GF C]

theorem deaths_now : ∀ {Ds : List Atom}, ([∗list] m ∈ Ds, dead m) ⊢@{tProp GF C} now (fun w => ∀ m ∈ Ds, m ∈ w.dead)
  | [] => (BigSepL.bigSepL_nil (Φ := fun _ (m : Atom) => (dead m : tProp GF C))).1.trans
      (now_intro fun _ => by simp)
  | m :: Ds => (BigSepL.bigSepL_cons (Φ := fun _ (m : Atom) => (dead m : tProp GF C))).1.trans <|
      (sep_mono_right deaths_now).trans <| log_now_sep_now.trans <| now_mono fun _ h a ha => by
        rcases List.mem_cons.1 ha with rfl | ha
        · exact h.1
        · exact h.2 a ha

theorem evLog_now {Zs : List (Slot × C × Finset (Islands2.End C))} {Ds : List Atom} :
    evLog (GF := GF) Zs Ds ⊢@{tProp GF C} now (fun w => ∀ m ∈ Ds, m ∈ w.dead) :=
  (sep_mono evFin_drop deaths_now).trans emp_sep.1

theorem evLog_app {Zs Zs' : List (Slot × C × Finset (Islands2.End C))} {Ds Ds' : List Atom} :
    evLog (GF := GF) Zs Ds ∗ evLog Zs' Ds' ⊢@{tProp GF C} evLog (Zs ++ Zs') (Ds ++ Ds') := by
  unfold evLog evFin
  refine sep_sep_sep_comm.1.trans (sep_mono ?_ ?_)
  · exact BigSepL.bigSepL_append.2
  · exact BigSepL.bigSepL_append.2

theorem evLog_deaths {Zs : List (Slot × C × Finset (Islands2.End C))} {Ds Ds' : List Atom} :
    evLog (GF := GF) Zs Ds ∗ ([∗list] m ∈ Ds', dead m) ⊢@{tProp GF C} evLog Zs (Ds ++ Ds') := by
  unfold evLog
  exact sep_assoc.1.trans (sep_mono_right BigSepL.bigSepL_append.2)

theorem finOf_app {Zs Zs' : List (Slot × C × Finset (Islands2.End C))} :
    finOf (Zs ++ Zs') = fun t c => finOf Zs t c ∨ finOf Zs' t c := by
  funext t c; apply propext
  simp only [finOf, List.mem_append]
  exact ⟨fun ⟨f, h⟩ => h.imp (⟨f, ·⟩) (⟨f, ·⟩),
    fun h => h.elim (fun ⟨f, h⟩ => ⟨f, .inl h⟩) (fun ⟨f, h⟩ => ⟨f, .inr h⟩)⟩

theorem memD_app {Ds Ds' : List Atom} : (· ∈ Ds ++ Ds') = fun a => a ∈ Ds ∨ a ∈ Ds' := by
  funext a; exact propext List.mem_append

theorem fact_intro' {φ : World → Prop} (h : ∀ w, φ w) : (emp : tProp GF C) ⊢ fact φ :=
  (now_intro h).trans (fact_of_stable fun _ v _ _ => h v)

theorem fact_sep' {φ ψ : World → Prop} : fact φ ∗ fact ψ ⊢@{tProp GF C} fact (fun w => φ w ∧ ψ w) :=
  hence_sep.trans (hence_mono log_now_sep_now)

theorem fact_of_now {φ : World → Prop} : now (fun w => ∀ v, w ≤ v → φ v) ⊢@{tProp GF C} fact φ :=
  (fact_of_stable fun _ _ hwv h v hv => h v (_root_.le_trans hwv hv)).trans (fact_mono fun w h => h w le_rfl)

theorem coversF_trans {u u' d : Finset Atom} : coversF u' u ∗ coversF u d ⊢@{tProp GF C} coversF u' d :=
  fact_sep'.trans (fact_mono fun _ h hu => h.2 (h.1 hu))

theorem aliveD_covers {u d : Finset Atom} : aliveD u ∗ coversF u d ⊢@{tProp GF C} aliveD d :=
  (sep_mono_right fact_elim).trans (log_now_sep_now.trans (now_mono fun _ h => h.2 h.1))

theorem now_pure_l {φ : Prop} {ν : World → Prop} : now (fun w => φ ∧ ν w) ⊢@{tProp GF C} ⌜φ⌝ ∧ now ν :=
  and_intro (now_elim fun _ h => h.1) (now_mono fun _ h => h.2)

section Fin

variable {interp : C → tProp GF C} {X₀ : Type} [Islands2.Seat.SeatCodes C X₀] [IslandsG GF C interp]
  [IslandsFin GF C interp]

attribute [local instance] IslandsG.fin_persistent

instance evFin_persistent' {Zs : List (Slot × C × Finset (Islands2.End C))} :
    Persistent (evFin (GF := GF) Zs : tProp GF C) := by unfold evFin; infer_instance

theorem evFin_mem {Zs : List (Slot × C × Finset (Islands2.End C))} {t : Slot} {c : C} {f : Finset (Islands2.End C)}
    (h : (t, c, f) ∈ Zs) : evFin (GF := GF) Zs ⊢@{tProp GF C} liftI (IslandsTok.FinR t c f) :=
  BigSepL.bigSepL_mem (Φ := fun z : Slot × C × Finset (Islands2.End C) =>
    (liftI (IslandsTok.FinR (GF := GF) z.1 z.2.1 z.2.2) : tProp GF C)) h

theorem evFin_agreeL {Zs : List (Slot × C × Finset (Islands2.End C))} :
    ∀ (Ps : List ((Slot × C × Finset (Islands2.End C)) × (Slot × C × Finset (Islands2.End C)))),
      (∀ p ∈ Ps, p.1 ∈ Zs ∧ p.2 ∈ Zs) →
      evFin (GF := GF) Zs ⊢ upd (interp := interp) (now fun _ => ∀ p ∈ Ps, p.1.1 = p.2.1 → p.1.2.1 = p.2.2.1)
  | [], _ => evFin_drop.trans ((now_intro fun _ => by simp).trans IslandsG.upd_intro)
  | p :: Ps, hP => by
    obtain ⟨⟨t, c, f⟩, ⟨t', c', f'⟩⟩ := p
    have hm := hP _ List.mem_cons_self
    iintro #H
    imod (evFin_agreeL Ps fun p hp => hP p (List.mem_cons_of_mem _ hp)) $$ H with #Hh₂
    ihave %h₂ := (now_elim (ι := Islands2.End C) (PROP := IProp GF) (ν := fun _ => ∀ p ∈ Ps, p.1.1 = p.2.1 → p.1.2.1 = p.2.2.1)
      fun _ h => h) $$ Hh₂
    by_cases he : t = t'
    · subst he
      ihave HA := (evFin_mem (GF := GF) hm.1) $$ H
      ihave HB := (evFin_mem (GF := GF) hm.2) $$ H
      imod (IslandsFin.fin_agree (interp := interp) (t := t) (c := c) (c' := c') (f := f) (f' := f')) $$ [HA HB]
        with Hag
      · isplitl [HA]; iexact HA; iexact HB
      ihave %hag := (liftI_pure_out (GF := GF) (C := C)) $$ Hag
      imodintro
      iapply (now_mono (ι := Islands2.End C) (PROP := IProp GF) (ν := fun _ => ∀ p ∈ Ps, p.1.1 = p.2.1 → p.1.2.1 = p.2.2.1) fun _ _ p hp => by
        rcases List.mem_cons.1 hp with rfl | hp
        · exact fun _ => hag.1.symm
        · exact h₂ p hp)
      iexact Hh₂
    · imodintro
      iapply (now_mono (ι := Islands2.End C) (PROP := IProp GF) (ν := fun _ => ∀ p ∈ Ps, p.1.1 = p.2.1 → p.1.2.1 = p.2.2.1) fun _ _ p hp => by
        rcases List.mem_cons.1 hp with rfl | hp
        · exact fun h => absurd h he
        · exact h₂ p hp)
      iexact Hh₂

/-- The log of held final certificates is single-valued. -/
theorem evFin_fun {Zs : List (Slot × C × Finset (Islands2.End C))} :
    evFin (GF := GF) Zs ⊢ upd (interp := interp) (now fun _ => ∀ t c₁ c₂, finOf Zs t c₁ → finOf Zs t c₂ → c₁ = c₂) :=
  (evFin_agreeL (Zs ×ˢ Zs) fun p hp => List.mem_product.1 hp).trans <| IslandsG.upd_mono <| now_mono
    fun _ h t c₁ c₂ ⟨f₁, h₁⟩ ⟨f₂, h₂⟩ => h ((t, c₁, f₁), (t, c₂, f₂)) (List.mem_product.2 ⟨h₁, h₂⟩) rfl

theorem evLog_fun {Zs : List (Slot × C × Finset (Islands2.End C))} {Ds : List Atom} :
    evLog (GF := GF) Zs Ds ⊢ upd (interp := interp) (now fun _ => ∀ t c₁ c₂, finOf Zs t c₁ → finOf Zs t c₂ → c₁ = c₂) :=
  (sep_mono_right deaths_drop).trans (sep_emp.1.trans evFin_fun)

end Fin

end Log

section Helpers

variable {GF : BundledGFunctors} {C : Type} [DecidableEq C] [Codes World C] [IslandsTok GF C] [IslandsIdxTok0 GF C]

theorem aliveD_mono {u v : Finset Atom} (h : v ⊆ u) : aliveD u ⊢@{tProp GF C} aliveD v :=
  now_mono fun _ h' b hb => h' b (h hb)

theorem alive_not_dead {u : Finset Atom} {Ds : List Atom} :
    aliveD u ∗ now (fun w => ∀ m ∈ Ds, m ∈ w.dead) ⊢@{tProp GF C} ⌜∀ a ∈ u, a ∉ Ds⌝ :=
  log_now_sep_now.trans (now_elim fun _ h a ha hm => h.1 a ha (h.2 a hm))

instance evLog_affine' {Zs : List (Slot × C × Finset (Islands2.End C))} {Ds : List Atom} :
    Affine (evLog (GF := GF) Zs Ds : tProp GF C) := ⟨evLog_drop⟩

theorem coversF_intro {u d : Finset Atom} (h : d ⊆ u) : (emp : tProp GF C) ⊢ coversF u d :=
  fact_intro' fun _ hu b hb => hu b (h hb)

theorem coversF_part {u d d₀ : Finset Atom} {a : Atom} :
    coversF u (insert a d₀) ⊢@{tProp GF C} coversF (u ∪ d) (insert a (d₀ ∪ d)) :=
  fact_mono fun _ h hud b hb => by
    rw [← Finset.insert_union, Finset.mem_union] at hb
    rcases hb with hb | hb
    · exact h (fun b' hb' => hud b' (Finset.mem_union_left _ hb')) b hb
    · exact hud b (Finset.mem_union_right _ hb)

end Helpers

section Cert

variable {GF : BundledGFunctors} {Loc K B : Type} [LocGeom Loc] [Leaf K B] [LeafLe World K] [DecidableEq Loc]
  [DecidableEq K] [DecidableEq B] [IslandsTok GF (LCode Loc K B)] [IslandsIdxTok0 GF (LCode Loc K B)]

local notation "T" => tProp GF (LCode Loc K B)

/-- A log of final certificates at located codes. -/
abbrev SLog (Loc K B : Type) := List (Slot × LCode Loc K B × Finset (Islands2.End (LCode Loc K B)))

/-- The certificate with its two switches: `tol` (`Reads⁺` or `Reads`) and `n?` (the root's index fixed or not). -/
def CertAtG0 [IslandsIdxTok0 GF (LCode Loc K B)]
    (tol : Bool) (n? : Option Nat) (u : Finset Atom) (ℓ : Loc) (r : Share CAtom K B) : T :=
  iprop(∃ (r₀ : Slot) (n : Nat) (q : LCode Loc K B) (f : Finset (Islands2.End (LCode Loc K B))) (Zs : SLog Loc K B)
      (Ds : List Atom) (d₀ : Finset Atom),
    ⌜(∀ m, n? = some m → n = m) ∧ RdsF tol (finOf Zs) (· ∈ Ds) q d₀ (r, ℓ)⌝ ∧
      (liftI (IslandsIdxTok0.FzRoot n r₀ q f) ∗
        coversF (GF := GF) (C := LCode Loc K B) u (insert r₀.atom d₀) ∗ evLog (GF := GF) Zs Ds))

/-- `CertAt⁺`. -/
abbrev CertAtR0 [IslandsIdxTok0 GF (LCode Loc K B)]
    (u : Finset Atom) (ℓ : Loc) (r : Share CAtom K B) : T := CertAtG0 (GF := GF) true none u ℓ r

attribute [local instance] IslandsIdxTok0.root_persistent IslandsG.fin_persistent

instance evLog_persistentR {interp : LCode Loc K B → T} [IslandsG GF (LCode Loc K B) interp] {Zs : SLog Loc K B}
    {Ds : List Atom} : Persistent (evLog (GF := GF) Zs Ds) := by
  unfold evLog evFin; infer_instance

theorem certAtG0_persistent {interp : LCode Loc K B → T} [IslandsG GF (LCode Loc K B) interp] [IslandsIdxTok0 GF (LCode Loc K B)]
    {tol : Bool} {n? : Option Nat} {u : Finset Atom} {ℓ : Loc} {r : Share CAtom K B} :
    Persistent (CertAtG0 (GF := GF) tol n? u ℓ r) := by
  unfold CertAtG0 evLog evFin coversF; infer_instance

theorem certAtG0_affine [IslandsIdxTok0 GF (LCode Loc K B)]
    {tol : Bool} {n? : Option Nat} {u : Finset Atom} {ℓ : Loc} {r : Share CAtom K B} :
    Affine (CertAtG0 (GF := GF) tol n? u ℓ r) := by
  unfold CertAtG0 evLog evFin coversF; infer_instance

/-- Forgetting the index. -/
theorem certAtG0_forget [IslandsIdxTok0 GF (LCode Loc K B)]
    {tol : Bool} {n? : Option Nat} {u : Finset Atom} {ℓ : Loc} {r : Share CAtom K B} :
    CertAtG0 (GF := GF) tol n? u ℓ r ⊢ CertAtG0 (GF := GF) tol none u ℓ r := by
  unfold CertAtG0
  iintro ⟨%r₀, %n, %q, %f, %Zs, %Ds, %d₀, %⟨_, hR⟩, Hr, Hc, Hl⟩
  iexists r₀, n, q, f, Zs, Ds, d₀
  isplit
  · ipureintro; exact ⟨(fun _ h => nomatch h), hR⟩
  · isplitl [Hr]; iexact Hr; isplitl [Hc]; iexact Hc; iexact Hl

/-- *root* (I-15): the ROOT token is a certificate of its own code, of its index. -/
theorem cert0_root [IslandsIdxTok0 GF (LCode Loc K B)]
    {tol : Bool} {n : Nat} {s : Slot} {X : Share CAtom K B} {ℓ : Loc}
    {f : Finset (Islands2.End (LCode Loc K B))} :
    liftI (IslandsIdxTok0.FzRoot (GF := GF) (C := LCode Loc K B) n s (X, ℓ) f) ⊢
      CertAtG0 (GF := GF) tol (some n) {s.atom} ℓ X := by
  refine (sep_emp.2.trans (sep_mono_right (emp_sep.2.trans (sep_mono
    (coversF_intro (GF := GF) (C := LCode Loc K B) (u := {s.atom}) (d := insert s.atom ∅) (by simp))
    (evLog_nil (GF := GF) (C := LCode Loc K B)))))).trans ?_
  unfold CertAtG0
  iintro ⟨Hr, Hc, Hl⟩
  iexists s, n, (X, ℓ), f, [], [], ∅
  isplit
  · ipureintro; exact ⟨fun m h => Option.some.inj h, RdsF.here tol⟩
  · isplitl [Hr]; iexact Hr; isplitl [Hc]; iexact Hc; iexact Hl

/-- *part*: a certificate passes along a path `Sub⁺ D false` (plain: `Sub D`), its deadline extended by the keys
    crossed. -/
theorem cert0_part {interp : LCode Loc K B → T} [IslandsG GF (LCode Loc K B) interp] [IslandsIdxTok0 GF (LCode Loc K B)]
    {tol : Bool} {n? : Option Nat} {u d : Finset Atom} {Dl : List Atom} {ℓ ℓ' : Loc}
    {r r' : Share CAtom K B} {π : List SubStep} (hs : SubF tol (· ∈ Dl) (r, ℓ) π d (r', ℓ')) :
    aliveD (u ∪ d) ∗ ([∗list] m ∈ Dl, dead m) ∗ CertAtG0 (GF := GF) tol n? u ℓ r ⊢
      CertAtG0 (GF := GF) tol n? (u ∪ d) ℓ' r' := by
  unfold CertAtG0
  iintro ⟨#Ha, #HD, %r₀, %n, %q, %f, %Zs, %Ds, %d₀, %⟨hn, hR⟩, #Hr, #Hc, #Hl⟩
  ihave #Hl' := (evLog_deaths (GF := GF) (C := LCode Loc K B)) $$ [Hl HD]
  · isplitl [Hl]; iexact Hl; iexact HD
  ihave #Hn := (evLog_now (GF := GF) (C := LCode Loc K B)) $$ Hl'
  ihave #Hu := (aliveD_mono (GF := GF) (C := LCode Loc K B) Finset.subset_union_left) $$ Ha
  ihave #Hd := (aliveD_mono (GF := GF) (C := LCode Loc K B) Finset.subset_union_right) $$ Ha
  ihave #Hv := (aliveD_covers (GF := GF) (C := LCode Loc K B)) $$ [Hu Hc]
  · isplitl []; iexact Hu; iexact Hc
  ihave %h₁ := (alive_not_dead (GF := GF) (C := LCode Loc K B)) $$ [Hv Hn]
  · isplitl []; iexact Hv; iexact Hn
  ihave %h₂ := (alive_not_dead (GF := GF) (C := LCode Loc K B)) $$ [Hd Hn]
  · isplitl []; iexact Hd; iexact Hn
  ihave Hc' := (coversF_part (GF := GF) (C := LCode Loc K B) (d := d)) $$ Hc
  iexists r₀, n, q, f, Zs, Ds ++ Dl, d₀ ∪ d
  isplit
  · ipureintro
    refine ⟨hn, RdsF.sub (RdsF.mono (fun _ _ h => h) (fun _ h => List.mem_append_left _ h)
      (fun a ha => h₁ a (Finset.mem_insert_of_mem ha)) hR) (SubF.mono (fun _ h => List.mem_append_right _ h) hs h₂)⟩
  · isplitl [Hr]; iexact Hr; isplitl [Hc']; iexact Hc'; iexact Hl'

/-- *part₀*: along a path with no `content` and no `cont` step nothing more is asked. -/
theorem cert0_part0 [IslandsIdxTok0 GF (LCode Loc K B)]
    {tol : Bool} {n? : Option Nat} {u d : Finset Atom} {D : Atom → Prop} {ℓ ℓ' : Loc}
    {r r' : Share CAtom K B} {π : List SubStep} (hs : SubF tol D (r, ℓ) π d (r', ℓ')) (hπ : NoOpen π) :
    CertAtG0 (GF := GF) tol n? u ℓ r ⊢ CertAtG0 (GF := GF) tol n? u ℓ' r' := by
  unfold CertAtG0
  iintro ⟨%r₀, %n, %q, %f, %Zs, %Ds, %d₀, %⟨hn, hR⟩, Hr, Hc, Hl⟩
  obtain ⟨rfl, hs'⟩ := hs.free (D' := (· ∈ Ds)) hπ
  iexists r₀, n, q, f, Zs, Ds, d₀
  isplit
  · ipureintro
    refine ⟨hn, ?_⟩
    have := RdsF.sub hR hs'
    rwa [Finset.union_empty] at this
  · isplitl [Hr]; iexact Hr; isplitl [Hc]; iexact Hc; iexact Hl

/-- *covers*. -/
theorem cert0_covers [IslandsIdxTok0 GF (LCode Loc K B)]
    {tol : Bool} {n? : Option Nat} {u u' : Finset Atom} {ℓ : Loc} {r : Share CAtom K B} :
    coversF u' u ∗ CertAtG0 (GF := GF) tol n? u ℓ r ⊢ CertAtG0 (GF := GF) tol n? u' ℓ r := by
  unfold CertAtG0
  iintro ⟨Hu, %r₀, %n, %q, %f, %Zs, %Ds, %d₀, %h, Hr, Hc, Hl⟩
  ihave Hc' := (coversF_trans (GF := GF) (C := LCode Loc K B)) $$ [Hu Hc]
  · isplitl [Hu]; iexact Hu; iexact Hc
  iexists r₀, n, q, f, Zs, Ds, d₀
  isplit
  · ipureintro; exact h
  · isplitl [Hr]; iexact Hr; isplitl [Hc']; iexact Hc'; iexact Hl

/-- `cert_res`: a `CertAt⁺` passes to every unfolding of its share, through a held log. -/
theorem cert0_res {interp : LCode Loc K B → T} [IslandsG GF (LCode Loc K B) interp] [IslandsIdxTok0 GF (LCode Loc K B)]
    {n? : Option Nat} {u : Finset Atom} {ℓ : Loc} {r r' : Share CAtom K B} {Zs : SLog Loc K B}
    {Ds : List Atom} (hRes : Res (finOf Zs) (· ∈ Ds) (r, ℓ) r') :
    aliveD u ∗ evLog Zs Ds ∗ CertAtG0 (GF := GF) true n? u ℓ r ⊢ CertAtG0 (GF := GF) true n? u ℓ r' := by
  unfold CertAtG0
  iintro ⟨#Ha, #Hl, %r₀, %n, %q, %f, %Zs₀, %Ds₀, %d₀, %⟨hn, hR⟩, #Hr, #Hc, #Hl₀⟩
  ihave #Hl' := (evLog_app (GF := GF) (C := LCode Loc K B)) $$ [Hl₀ Hl]
  · isplitl [Hl₀]; iexact Hl₀; iexact Hl
  ihave #Hn := (evLog_now (GF := GF) (C := LCode Loc K B)) $$ Hl'
  ihave #Hv := (aliveD_covers (GF := GF) (C := LCode Loc K B)) $$ [Ha Hc]
  · isplitl []; iexact Ha; iexact Hc
  ihave %h₁ := (alive_not_dead (GF := GF) (C := LCode Loc K B)) $$ [Hv Hn]
  · isplitl []; iexact Hv; iexact Hn
  iexists r₀, n, q, f, Zs₀ ++ Zs, Ds₀ ++ Ds, d₀
  isplit
  · ipureintro
    refine ⟨hn, ?_⟩
    have := ReadsP.res hRes (fun a ha h => h₁ a (Finset.mem_insert_of_mem ha) (List.mem_append.2 h)) hR
    show ReadsP _ _ _ _ _
    rw [finOf_app, memD_app]
    exact this
  · isplitl [Hr]; iexact Hr; isplitl []; iexact Hc; iexact Hl'

section Compat

/-- The certificate with its two switches: `tol` (`Reads⁺` or `Reads`) and `n?` (the root's index fixed or not). -/
def CertAtG {interp : LCode Loc K B → T} [IslandsG GF (LCode Loc K B) interp] [IslandsIdxTok GF (LCode Loc K B) interp]
    (tol : Bool) (n? : Option Nat) (u : Finset Atom) (ℓ : Loc) (r : Share CAtom K B) : T :=
  iprop(∃ (r₀ : Slot) (n : Nat) (q : LCode Loc K B) (f : Finset (Islands2.End (LCode Loc K B))) (Zs : SLog Loc K B)
      (Ds : List Atom) (d₀ : Finset Atom),
    ⌜(∀ m, n? = some m → n = m) ∧ RdsF tol (finOf Zs) (· ∈ Ds) q d₀ (r, ℓ)⌝ ∧
      (liftI (IslandsIdxTok.FzRoot (interp := interp) n r₀ q f) ∗
        coversF (GF := GF) (C := LCode Loc K B) u (insert r₀.atom d₀) ∗ evLog (GF := GF) Zs Ds))

theorem certAtG_eq0 {interp : LCode Loc K B → T} [IslandsG GF (LCode Loc K B) interp] [IslandsIdxTok GF (LCode Loc K B) interp]
    {tol : Bool} {n? : Option Nat} {u : Finset Atom} {ℓ : Loc} {r : Share CAtom K B} :
    CertAtG (interp := interp) tol n? u ℓ r = CertAtG0 tol n? u ℓ r := rfl
/-- `CertAt⁺`. -/
abbrev CertAtR {interp : LCode Loc K B → T} [IslandsG GF (LCode Loc K B) interp] [IslandsIdxTok GF (LCode Loc K B) interp]
    (u : Finset Atom) (ℓ : Loc) (r : Share CAtom K B) : T := CertAtG (interp := interp) true none u ℓ r
/-- `CertAt⁺ₙ`. -/
abbrev CertAtRN {interp : LCode Loc K B → T} [IslandsG GF (LCode Loc K B) interp] [IslandsIdxTok GF (LCode Loc K B) interp]
    (n : Nat) (u : Finset Atom) (ℓ : Loc) (r : Share CAtom K B) : T :=
  CertAtG (interp := interp) true (some n) u ℓ r
/-- The plain `CertAtₙ`. -/
abbrev CertAtTN {interp : LCode Loc K B → T} [IslandsG GF (LCode Loc K B) interp] [IslandsIdxTok GF (LCode Loc K B) interp]
    (n : Nat) (u : Finset Atom) (ℓ : Loc) (r : Share CAtom K B) : T :=
  CertAtG (interp := interp) false (some n) u ℓ r

instance certAtG_persistent {interp : LCode Loc K B → T} [IslandsG GF (LCode Loc K B) interp] [IslandsIdxTok GF (LCode Loc K B) interp]
    {tol : Bool} {n? : Option Nat} {u : Finset Atom} {ℓ : Loc} {r : Share CAtom K B} :
    Persistent (CertAtG (interp := interp) tol n? u ℓ r) := certAtG0_persistent (interp := interp)

instance certAtG_affine {interp : LCode Loc K B → T} [IslandsG GF (LCode Loc K B) interp] [IslandsIdxTok GF (LCode Loc K B) interp]
    {tol : Bool} {n? : Option Nat} {u : Finset Atom} {ℓ : Loc} {r : Share CAtom K B} :
    Affine (CertAtG (interp := interp) tol n? u ℓ r) := certAtG0_affine

theorem certAtG_forget {interp : LCode Loc K B → T} [IslandsG GF (LCode Loc K B) interp] [IslandsIdxTok GF (LCode Loc K B) interp]
    {tol : Bool} {n? : Option Nat} {u : Finset Atom} {ℓ : Loc} {r : Share CAtom K B} :
    CertAtG (interp := interp) tol n? u ℓ r ⊢ CertAtG (interp := interp) tol none u ℓ r := certAtG0_forget

theorem cert_root {interp : LCode Loc K B → T} [IslandsG GF (LCode Loc K B) interp] [IslandsIdxTok GF (LCode Loc K B) interp]
    {tol : Bool} {n : Nat} {s : Slot} {X : Share CAtom K B} {ℓ : Loc}
    {f : Finset (Islands2.End (LCode Loc K B))} :
    liftI (IslandsIdxTok.FzRoot (interp := interp) n s (X, ℓ) f) ⊢
      CertAtG (interp := interp) tol (some n) {s.atom} ℓ X := cert0_root

theorem cert_part {interp : LCode Loc K B → T} [IslandsG GF (LCode Loc K B) interp] [IslandsIdxTok GF (LCode Loc K B) interp]
    {tol : Bool} {n? : Option Nat} {u d : Finset Atom} {Dl : List Atom} {ℓ ℓ' : Loc}
    {r r' : Share CAtom K B} {π : List SubStep} (hs : SubF tol (· ∈ Dl) (r, ℓ) π d (r', ℓ')) :
    aliveD (u ∪ d) ∗ ([∗list] m ∈ Dl, dead m) ∗ CertAtG (interp := interp) tol n? u ℓ r ⊢
      CertAtG (interp := interp) tol n? (u ∪ d) ℓ' r' := cert0_part (interp := interp) hs

theorem cert_part0 {interp : LCode Loc K B → T} [IslandsG GF (LCode Loc K B) interp] [IslandsIdxTok GF (LCode Loc K B) interp]
    {tol : Bool} {n? : Option Nat} {u d : Finset Atom} {D : Atom → Prop} {ℓ ℓ' : Loc}
    {r r' : Share CAtom K B} {π : List SubStep} (hs : SubF tol D (r, ℓ) π d (r', ℓ')) (hπ : NoOpen π) :
    CertAtG (interp := interp) tol n? u ℓ r ⊢ CertAtG (interp := interp) tol n? u ℓ' r' := cert0_part0 hs hπ

theorem cert_covers {interp : LCode Loc K B → T} [IslandsG GF (LCode Loc K B) interp] [IslandsIdxTok GF (LCode Loc K B) interp]
    {tol : Bool} {n? : Option Nat} {u u' : Finset Atom} {ℓ : Loc} {r : Share CAtom K B} :
    coversF u' u ∗ CertAtG (interp := interp) tol n? u ℓ r ⊢ CertAtG (interp := interp) tol n? u' ℓ r := cert0_covers

theorem cert_res {interp : LCode Loc K B → T} [IslandsG GF (LCode Loc K B) interp] [IslandsIdxTok GF (LCode Loc K B) interp]
    {n? : Option Nat} {u : Finset Atom} {ℓ : Loc} {r r' : Share CAtom K B} {Zs : SLog Loc K B}
    {Ds : List Atom} (hRes : Res (finOf Zs) (· ∈ Ds) (r, ℓ) r') :
    aliveD u ∗ evLog Zs Ds ∗ CertAtG (interp := interp) true n? u ℓ r ⊢ CertAtG (interp := interp) true n? u ℓ r' :=
  cert0_res (interp := interp) hRes

end Compat

end Cert

end BorrowCheck.BL.ResCore
