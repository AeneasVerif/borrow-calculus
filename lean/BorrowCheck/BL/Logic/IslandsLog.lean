module

public import BorrowCheck.BL.Logic.IslandsHop

@[expose] public noncomputable section

/-! L2: the registry's log at the interface. `evFin Zs`: final certificates held; `SatF c p`: `c` is below `p` once
    the claims of ended, logged islands are unfolded, with the certificates and the deaths the unfolding reads; the
    X-forms of the guards. -/

set_option linter.unusedSectionVars false

namespace BorrowCheck.BL.IslandsI

open Iris Iris.BI Timed
open Islands (Newly)
open Islands2 (Codes HeadCodes)

variable {GF : BundledGFunctors} {C : Type} [DecidableEq C] [Codes World C] [IslandsTok GF C]

omit [Codes World C] [IslandsTok GF C] in
/-- The log of a list of final certificates. -/
def finOf (Zs : List (Slot × C × Finset (Islands2.End C))) : Slot → C → Prop := fun t c => ∃ f, (t, c, f) ∈ Zs

/-- The final certificates `Zs`, held. -/
def evFin (Zs : List (Slot × C × Finset (Islands2.End C))) : tProp GF C :=
  iprop([∗list] z ∈ Zs, liftI (IslandsTok.FinR (GF := GF) z.1 z.2.1 z.2.2))

/-- The certificates and the deaths an unfolding reads. -/
def evLog (Zs : List (Slot × C × Finset (Islands2.End C))) (Ds : List Atom) : tProp GF C :=
  iprop(evFin Zs ∗ [∗list] m ∈ Ds, dead m)

/-- `c` is below `p` from now on, once the claims of ended, logged islands are unfolded. -/
def SatF (c p : C) : tProp GF C :=
  iprop(∃ (R : C) (Zs : List (Slot × C × Finset (Islands2.End C))) (Ds : List Atom),
    ⌜Codes.unf (W := World) (finOf Zs) (· ∈ Ds) c R⌝ ∧ (evLog Zs Ds ∗ leF R p))

/-- The edit key `s` is ready in every future, through an unfolding. -/
def inertX (s : Slot) (c p : C) : tProp GF C :=
  iprop(∃ (R : C) (Zs : List (Slot × C × Finset (Islands2.End C))) (Ds : List Atom),
    ⌜Codes.unf (W := World) (finOf Zs) (· ∈ Ds) c R⌝ ∧
      (evLog Zs Ds ∗ fact fun w => Codes.settles w R ∧ (Islands.IWorld.dead w s.atom → Codes.le w R p)))

/-- The real dues of `c` are met in every future, through an unfolding. -/
def fundedOnX (c : C) : tProp GF C :=
  iprop(∃ (R : C) (Zs : List (Slot × C × Finset (Islands2.End C))) (Ds : List Atom),
    ⌜Codes.unf (W := World) (finOf Zs) (· ∈ Ds) c R⌝ ∧
      (evLog Zs Ds ∗ fact fun w => Codes.settlesOn w (Islands.IWorld.dead w ·) R))

/-- `c` settles on the atoms that newly die at `kill A`, through the log `Zs` and the deaths before. -/
def settledOnX (A : Finset Atom) (Zs : List (Slot × C × Finset (Islands2.End C))) (c : C) : tProp GF C :=
  iprop(∃ R : C, now fun w => Codes.unf (W := World) (finOf Zs) (Islands.IWorld.dead w ·) c R ∧
    Codes.settlesOn (killT A w) (Newly w (killT A w)) R)

/-- An end that may be held across `kill A`, read through the log `Zs`. -/
def readyFX (A : Finset Atom) (Zs : List (Slot × C × Finset (Islands2.End C))) (w : World) (e : Islands2.End C) :
    Prop :=
  Islands2.ReadyNewX (finOf Zs) (Islands.IWorld.dead w ·) (killT A w) (Newly w (killT A w)) e

/-- Ready for `kill A` through the log `Zs`. -/
def readyX (A : Finset Atom) (Zs : List (Slot × C × Finset (Islands2.End C))) (P : tProp GF C) : tProp GF C :=
  only (readyFX A Zs) P

omit [Codes World C] [IslandsTok GF C] in
/-- A link of the reader's chase, the order through the log `L`. -/
def FzLinkL {W : Type} [Islands.IWorld W] [Codes W C] [HeadCodes W C] (L : Slot → C → Prop) (w : W)
    (z z' : Slot × C × Finset (Islands2.End C)) : Prop :=
  ∃ e ∈ z.2.2, HeadCodes.atHead w z.2.1 e ∧
    ((∃ p, e = .claim z'.1 p ∧ Islands.IWorld.dead w z'.1.atom ∧
      Islands2.Sat L (Islands.IWorld.dead w ·) w z'.2.1 p) ∨
      (∃ k, e = .show z'.1 k ∧ z'.2.1 = k))

/-- A link of the reader's chase, the order through the certificates `Zs`. -/
abbrev FzLinkS [HeadCodes World C] (Zs : List (Slot × C × Finset (Islands2.End C))) (w : World) :
    Slot × C × Finset (Islands2.End C) → Slot × C × Finset (Islands2.End C) → Prop :=
  FzLinkL (finOf Zs) w

omit [Codes World C] [IslandsTok GF C] in
theorem FzLinkL.mono {W : Type} [Islands.IWorld W] [Codes W C] [Islands2.Laws W C] [HeadCodes W C]
    {L L' : Slot → C → Prop} (hL : ∀ t c, L t c → L' t c) {w : W} {z z' : Slot × C × Finset (Islands2.End C)}
    (h : FzLinkL L w z z') : FzLinkL L' w z z' :=
  let ⟨e, he, ha, h⟩ := h
  ⟨e, he, ha, h.imp (fun ⟨p, h1, h2, h3⟩ => ⟨p, h1, h2, h3.mono hL (fun _ h => h) (Islands.IWorld.le_refl _)⟩) id⟩

theorem log_now_sep_now {ν μ : World → Prop} : now ν ∗ now μ ⊢@{tProp GF C} now (fun w => ν w ∧ μ w) :=
  now_sep.mp.trans fun _ _ => pure_elim_left fun h₁ => pure_elim_left fun ⟨hf, h₂⟩ =>
    and_intro (pure_intro ⟨hf, h₁, h₂⟩) .rfl

theorem log_now_at {w : World} {ν : World → Prop} : now (· = w) ∗ now ν ⊢@{tProp GF C} ⌜ν w⌝ :=
  log_now_sep_now.trans (now_elim fun _ ⟨e, h⟩ => e ▸ h)

theorem now_tag_log {ν : World → Prop} : now ν ⊢@{tProp GF C} ∃ w, ⌜ν w⌝ ∧ now (· = w) :=
  (now_mono (μ := fun v => ∃ w, ν w ∧ v = w) fun v h => ⟨v, h, rfl⟩).trans <| now_exists.1.trans <|
    exists_mono fun w => (now_mono (μ := fun v => ν w ∧ v = w) fun _ h => h).trans <|
      now_and.1.trans (and_mono (now_elim fun _ h => h) .rfl)

theorem log_deaths_at {w : World} :
    ∀ Ds : List Atom, now (· = w) ∗ ([∗list] m ∈ Ds, dead m) ⊢@{tProp GF C} ⌜∀ m ∈ Ds, m ∈ w.dead⌝
  | [] => pure_intro (by simp)
  | m :: Ds => by
    refine (sep_mono_right BigSepL.bigSepL_cons.1).trans ?_
    iintro ⟨#Hw, Hm, HDs⟩
    ihave %h1 := (log_now_at (GF := GF) (C := C) (w := w) (ν := fun w : World => m ∈ w.dead)) $$ [Hw Hm]
    · isplitl []; iexact Hw; unfold dead; iexact Hm
    ihave %h2 := (log_deaths_at Ds) $$ [Hw HDs]
    · isplitl []; iexact Hw; iexact HDs
    ipureintro
    intro a ha
    rcases List.mem_cons.1 ha with rfl | ha
    · exact h1
    · exact h2 a ha

/-- Deaths, introduced at the clock's world. -/
theorem deaths_of : ∀ {Ds : List Atom},
    now (fun w => ∀ m ∈ Ds, m ∈ w.dead) ⊢@{tProp GF C} [∗list] m ∈ Ds, dead m
  | [] => Affine.affine.trans (BigSepL.bigSepL_nil (Φ := fun _ (m : Atom) => (dead m : tProp GF C))).2
  | m :: Ds => now_dup.trans <| (sep_mono (now_mono fun _ h => h m List.mem_cons_self)
      ((now_mono fun _ h m' hm' => h m' (List.mem_cons_of_mem _ hm')).trans deaths_of)).trans
        (BigSepL.bigSepL_cons (Φ := fun _ (m : Atom) => (dead m : tProp GF C))).2

theorem evFin_drop : ∀ {Zs : List (Slot × C × Finset (Islands2.End C))}, evFin (GF := GF) Zs ⊢@{tProp GF C} emp
  | [] => (BigSepL.bigSepL_nil (Φ := fun _ (z : Slot × C × Finset (Islands2.End C)) =>
      (liftI (IslandsTok.FinR (GF := GF) z.1 z.2.1 z.2.2) : tProp GF C))).1
  | _ :: _ => (BigSepL.bigSepL_cons (Φ := fun _ (z : Slot × C × Finset (Islands2.End C)) =>
      (liftI (IslandsTok.FinR (GF := GF) z.1 z.2.1 z.2.2) : tProp GF C))).1.trans
        ((sep_mono Affine.affine evFin_drop).trans emp_sep.1)

theorem deaths_drop : ∀ {Ds : List Atom}, ([∗list] m ∈ Ds, dead m) ⊢@{tProp GF C} emp
  | [] => (BigSepL.bigSepL_nil (Φ := fun _ (m : Atom) => (dead m : tProp GF C))).1
  | _ :: _ => (BigSepL.bigSepL_cons (Φ := fun _ (m : Atom) => (dead m : tProp GF C))).1.trans
      ((sep_mono Affine.affine deaths_drop).trans emp_sep.1)

instance evFin_affine {Zs : List (Slot × C × Finset (Islands2.End C))} : Affine (evFin (GF := GF) Zs : tProp GF C) :=
  ⟨evFin_drop⟩

theorem evLog_drop {Zs : List (Slot × C × Finset (Islands2.End C))} {Ds : List Atom} :
    evLog (GF := GF) Zs Ds ⊢@{tProp GF C} emp :=
  (sep_mono evFin_drop deaths_drop).trans emp_sep.1

section Laws

variable [Islands2.Laws World C]

theorem evLog_nil : (emp : tProp GF C) ⊢ evLog [] [] :=
  emp_sep.2.trans (sep_mono
    (BigSepL.bigSepL_nil (Φ := fun _ (z : Slot × C × Finset (Islands2.End C)) =>
      (liftI (IslandsTok.FinR (GF := GF) z.1 z.2.1 z.2.2) : tProp GF C))).2
    (BigSepL.bigSepL_nil (Φ := fun _ (m : Atom) => (dead m : tProp GF C))).2)

theorem exists3_intro' {α β γ : Type} {P : tProp GF C} {Φ : α → β → γ → tProp GF C} (a : α) (b : β) (d : γ)
    (h : P ⊢ Φ a b d) : P ⊢ ∃ a b d, Φ a b d :=
  h.trans <| (exists_intro (Ψ := fun d => Φ a b d) d).trans <|
    (exists_intro (Ψ := fun b => iprop(∃ d, Φ a b d)) b).trans (exists_intro (Ψ := fun a => iprop(∃ b d, Φ a b d)) a)

/-- Today's order is an unfolding through the empty log. -/
theorem leF_satF {c p : C} : leF c p ⊢@{tProp GF C} SatF c p :=
  exists3_intro' c [] [] (and_intro (pure_intro (Islands2.Laws.unf_refl (W := World) _ _ c))
    (emp_sep.2.trans (sep_mono_left evLog_nil)))

theorem now_eq_deaths {w : World} {Ds : List Atom} (hDs : ∀ m ∈ Ds, m ∈ w.dead) :
    now (· = w) ⊢@{tProp GF C} [∗list] m ∈ Ds, dead m :=
  (now_mono (ν := (· = w)) fun _ e => e ▸ hDs).trans deaths_of

theorem now_eq_leF {w : World} {R p : C} (hle : Codes.le w R p) : now (· = w) ⊢@{tProp GF C} leF R p :=
  (now_mono (ν := (· = w)) (μ := fun v => Codes.le v R p) fun _ e => e ▸ hle).trans
    (fact_of_stable fun _ _ hv h => Islands2.Laws.le_mono hv h)

/-- The order at the clock's world through the certificates held, as a fact from now on. -/
theorem satF_of_at {w : World} {c p R : C} {Zs : List (Slot × C × Finset (Islands2.End C))} {Ds : List Atom}
    (hR : Codes.unf (W := World) (finOf Zs) (· ∈ Ds) c R) (hle : Codes.le w R p) (hDs : ∀ m ∈ Ds, m ∈ w.dead) :
    now (· = w) ∗ evFin Zs ⊢@{tProp GF C} SatF c p := by
  refine exists3_intro' R Zs Ds (and_intro (pure_intro hR) ?_)
  unfold evLog
  iintro ⟨#Hw, HZ⟩
  ihave HD := (now_eq_deaths (GF := GF) (C := C) hDs) $$ Hw
  ihave HL := (now_eq_leF (GF := GF) (C := C) hle) $$ Hw
  isplitl [HZ HD]
  · isplitl [HZ]
    · iexact HZ
    · iexact HD
  · iexact HL

theorem inert_inertX {s : Slot} {c p : C} : inert s c p ⊢@{tProp GF C} inertX s c p :=
  exists3_intro' c [] [] (and_intro (pure_intro (Islands2.Laws.unf_refl (W := World) _ _ c))
    (emp_sep.2.trans (sep_mono_left evLog_nil)))

theorem funded_fundedOnX {c : C} : fundedOnF c ⊢@{tProp GF C} fundedOnX c :=
  exists3_intro' c [] [] (and_intro (pure_intro (Islands2.Laws.unf_refl (W := World) _ _ c))
    (emp_sep.2.trans (sep_mono_left evLog_nil)))

theorem ready_readyX {A : Finset Atom} {Zs : List (Slot × C × Finset (Islands2.End C))} {P : tProp GF C} :
    ready A P ⊢ readyX A Zs P :=
  only_imp fun _ _ h => Islands2.ReadyNew.toX h

theorem evFin_nil : (emp : tProp GF C) ⊢ evFin [] :=
  (BigSepL.bigSepL_nil (Φ := fun _ (z : Slot × C × Finset (Islands2.End C)) =>
    (liftI (IslandsTok.FinR (GF := GF) z.1 z.2.1 z.2.2) : tProp GF C))).2

theorem evFin_app {Zs₁ Zs₂ : List (Slot × C × Finset (Islands2.End C))} :
    evFin (GF := GF) (Zs₁ ++ Zs₂) ⊣⊢@{tProp GF C} evFin Zs₁ ∗ evFin Zs₂ :=
  BigSepL.bigSepL_append (Φ := fun _ (z : Slot × C × Finset (Islands2.End C)) =>
    (liftI (IslandsTok.FinR (GF := GF) z.1 z.2.1 z.2.2) : tProp GF C))

theorem readyX_mono_log {A : Finset Atom} {Zs Zs' : List (Slot × C × Finset (Islands2.End C))}
    (h : ∀ z ∈ Zs, z ∈ Zs') {P : tProp GF C} : readyX A Zs P ⊢ readyX A Zs' P :=
  only_imp fun _ _ hr => Islands2.ReadyNewX.mono (fun _ _ ⟨f, hf⟩ => ⟨f, h _ hf⟩) (fun _ h => h) hr

/-- Two readiness facts on two logs, read on the concatenated log. -/
theorem readyX_sep {A : Finset Atom} {Zs₁ Zs₂ : List (Slot × C × Finset (Islands2.End C))}
    {P Q : tProp GF C} : readyX A Zs₁ P ∗ readyX A Zs₂ Q ⊢ readyX A (Zs₁ ++ Zs₂) iprop(P ∗ Q) :=
  (sep_mono (readyX_mono_log fun _ h => List.mem_append_left _ h)
    (readyX_mono_log fun _ h => List.mem_append_right _ h)).trans only_sep.2

/-- Readiness through a log held, for two parts: the logs are concatenated. -/
theorem evReady_sep {A : Finset Atom} {P Q : tProp GF C} :
    (∃ Zs, evFin Zs ∗ readyX A Zs P) ∗ (∃ Zs, evFin Zs ∗ readyX A Zs Q) ⊢
      ∃ Zs : List (Slot × C × Finset (Islands2.End C)), evFin Zs ∗ readyX A Zs iprop(P ∗ Q) :=
  sep_exists_right.1.trans <| exists_elim fun Z₁ => sep_exists_left.1.trans <| exists_elim fun Z₂ =>
    sep_sep_sep_comm.1.trans ((sep_mono evFin_app.2 readyX_sep).trans
      (exists_intro (Ψ := fun Zs => iprop(evFin Zs ∗ readyX A Zs iprop(P ∗ Q))) (Z₁ ++ Z₂)))

theorem ready_evReady {A : Finset Atom} {P : tProp GF C} :
    ready A P ⊢ ∃ Zs : List (Slot × C × Finset (Islands2.End C)), evFin Zs ∗ readyX A Zs P :=
  (emp_sep.2.trans (sep_mono evFin_nil ready_readyX)).trans
    (exists_intro (Ψ := fun Zs => iprop(evFin Zs ∗ readyX A Zs P)) [])

/-! ## `NLe`: below after every functional unfolding through the log -/

omit [IslandsTok GF C] [Islands2.Laws World C] in
/-- At most one code per slot. -/
def FunL (L : Slot → C → Prop) : Prop := ∀ t c c', L t c → L t c' → c = c'

omit [IslandsTok GF C] [Islands2.Laws World C] in
/-- Every functional unfolding through a log containing `L₀` and deaths containing `D₀` (dead at `w`) of `c`
    has one of `c'` below it in every future. -/
def UnfLe (L₀ : Slot → C → Prop) (D₀ : Atom → Prop) (w : World) (c' c : C) : Prop :=
  ∀ (L : Slot → C → Prop) (D : Atom → Prop), (∀ t c, L₀ t c → L t c) → FunL L → (∀ a, D₀ a → D a) →
    (∀ a, D a → Islands.IWorld.dead w a) →
    ∀ R, Codes.unf (W := World) L D c R → ∃ R', Codes.unf (W := World) L D c' R' ∧ ∀ v, w ≤ v → Codes.le v R' R

/-- `c'` is below `c` after unfolding, through certificates and deaths held. -/
def NLe (c' c : C) : tProp GF C :=
  iprop(∃ (Zs : List (Slot × C × Finset (Islands2.End C))) (Ds : List Atom),
    evLog Zs Ds ∗ fact fun w => UnfLe (finOf Zs) (· ∈ Ds) w c' c)

omit [IslandsTok GF C] in
theorem unfLe_refl {L₀ : Slot → C → Prop} {D₀ : Atom → Prop} {w : World} {c : C} : UnfLe L₀ D₀ w c c :=
  fun _ _ _ _ _ _ R hR => ⟨R, hR, fun v _ => Islands2.Laws.le_refl v R⟩

omit [IslandsTok GF C] in
theorem unfLe_trans {L₀ : Slot → C → Prop} {D₀ : Atom → Prop} {w : World} {c'' c' c : C}
    (h₁ : UnfLe L₀ D₀ w c'' c') (h₂ : UnfLe L₀ D₀ w c' c) : UnfLe L₀ D₀ w c'' c :=
  fun L D hL hF hD hd R hR =>
    let ⟨R', hR', h'⟩ := h₂ L D hL hF hD hd R hR
    let ⟨R'', hR'', h''⟩ := h₁ L D hL hF hD hd R' hR'
    ⟨R'', hR'', fun v hv => Islands2.Laws.le_trans (h'' v hv) (h' v hv)⟩

omit [IslandsTok GF C] [Islands2.Laws World C] in
theorem UnfLe.mono {L₀ L₁ : Slot → C → Prop} {D₀ D₁ : Atom → Prop} {w : World} {c' c : C}
    (hL : ∀ t c, L₀ t c → L₁ t c) (hD : ∀ a, D₀ a → D₁ a) (h : UnfLe L₀ D₀ w c' c) : UnfLe L₁ D₁ w c' c :=
  fun L D hL' hF hD' hd => h L D (fun t c h => hL' t c (hL t c h)) hF (fun a h => hD' a (hD a h)) hd

theorem fact_sep_factL {φ ψ : World → Prop} : fact φ ∗ fact ψ ⊢@{tProp GF C} fact fun w => φ w ∧ ψ w :=
  hence_sep.trans (hence_mono log_now_sep_now)

theorem evLog_app {Zs₁ Zs₂ : List (Slot × C × Finset (Islands2.End C))} {Ds₁ Ds₂ : List Atom} :
    evLog Zs₁ Ds₁ ∗ evLog Zs₂ Ds₂ ⊢@{tProp GF C} evLog (Zs₁ ++ Zs₂) (Ds₁ ++ Ds₂) :=
  sep_sep_sep_comm.1.trans (sep_mono evFin_app.2
    (BigSepL.bigSepL_append (Φ := fun _ (m : Atom) => (dead m : tProp GF C))).2)

theorem nle_intro {c' c : C} (Zs : List (Slot × C × Finset (Islands2.End C))) (Ds : List Atom) :
    evLog Zs Ds ∗ (fact fun w => UnfLe (finOf Zs) (· ∈ Ds) w c' c) ⊢@{tProp GF C} NLe c' c :=
  (exists_intro (Ψ := fun Ds => iprop(evLog Zs Ds ∗ fact fun w => UnfLe (finOf Zs) (· ∈ Ds) w c' c)) Ds).trans
    (exists_intro (Ψ := fun Zs => iprop(∃ Ds, evLog Zs Ds ∗ fact fun w => UnfLe (finOf Zs) (· ∈ Ds) w c' c)) Zs)

theorem nle_refl {c : C} : emp ⊢@{tProp GF C} NLe c c :=
  (emp_sep.2.trans (sep_mono evLog_nil ((now_intro (ν := fun w => UnfLe (finOf []) (· ∈ ([] : List Atom)) w c c)
    fun _ => unfLe_refl).trans (fact_of_stable fun _ _ _ _ => unfLe_refl)))).trans (nle_intro [] [])

theorem nle_trans {c'' c' c : C} : NLe c'' c' ∗ NLe c' c ⊢@{tProp GF C} NLe c'' c := by
  have hm : ∀ (Z₁ Z₂ : List (Slot × C × Finset (Islands2.End C))) (D₁ D₂ : List Atom) (w : World),
      UnfLe (finOf Z₁) (· ∈ D₁) w c'' c' ∧ UnfLe (finOf Z₂) (· ∈ D₂) w c' c →
        UnfLe (finOf (Z₁ ++ Z₂)) (· ∈ D₁ ++ D₂) w c'' c := fun Z₁ Z₂ D₁ D₂ _ ⟨h₁, h₂⟩ =>
    unfLe_trans (h₁.mono (fun _ _ ⟨f, hf⟩ => ⟨f, List.mem_append_left _ hf⟩) fun _ h => List.mem_append_left _ h)
      (h₂.mono (fun _ _ ⟨f, hf⟩ => ⟨f, List.mem_append_right _ hf⟩) fun _ h => List.mem_append_right _ h)
  exact sep_exists_right.1.trans <| exists_elim fun Z₁ => sep_exists_right.1.trans <| exists_elim fun D₁ =>
    sep_exists_left.1.trans <| exists_elim fun Z₂ => sep_exists_left.1.trans <| exists_elim fun D₂ =>
      sep_sep_sep_comm.1.trans <| (sep_mono evLog_app (fact_sep_factL.trans (fact_mono (hm Z₁ Z₂ D₁ D₂)))).trans
        (nle_intro (Z₁ ++ Z₂) (D₁ ++ D₂))

omit [Islands2.Laws World C] in
theorem nle_eq_nleU {c' c : C} : NLe (GF := GF) c' c = nleU c' c := rfl

section NormStepY

variable {interp : C → tProp GF C}

/-- `NormStep` with the answers below after unfolding. -/
def NormStepY (interp : C → tProp GF C) (G : World → C → Prop) (c : C) : tProp GF C :=
  iprop(∃ d, NLe d c ∗ ((now (G · d) ∗ interp d) ∨ ∃ t q, dead t.atom ∗ (((Claim t q ∨ ∃ p, Key t .show q p) ∗
    ((∀ c₀ f₀, liftI (IslandsTok.FinR t c₀ f₀) ∗ leU c₀ q ∗ interp c₀ -∗ ∃ c', NLe c' d ∗ interp c') ∨
     ∃ (c₁ : C) (f₁ : Finset (Islands2.End C)), liftI (IslandsTok.FinR t c₁ f₁) ∗
      (Dl0X interp t q c₁ f₁ -∗ ∃ n, Opens (Dl0X interp) iprop(∃ c', NLe c' d ∗ interp c') n))) ∨
    ((∃ p, Key t .show q p) ∗ ∀ f,
      (Dl0X interp t q q f -∗ ∃ n, Opens (Dl0X interp) iprop(∃ c', NLe c' d ∗ interp c') n)))))

/-- `NormQ` with the answers below after unfolding. -/
def NormQY (interp : C → tProp GF C) (c : C) : tProp GF C :=
  iprop(interp c ∨ ∃ n, Opens (Dl0X interp) iprop(∃ c', NLe c' c ∗ interp c') n)

theorem normStepY_of {G : World → C → Prop} (hG : NormSplitY interp G) (c : C) :
    interp c ⊢ NormStepY interp G c := by
  unfold NormStepY
  simp only [nle_eq_nleU]
  iintro H
  ihave ⟨%d, Hd, H⟩ := hG c $$ H
  iexists d
  iframe Hd
  icases H with (HN | ⟨%t, %q, #Ht, H⟩)
  · ileft; iexact HN
  iright; iexists t, q
  iframe Ht
  icases H with (⟨HC, HP⟩ | ⟨%p, HK, HW⟩)
  · ileft
    isplitl [HC]
    · ileft; iexact HC
    · ileft; iexact HP
  · iright
    isplitl [HK]
    · iexists p; iexact HK
    · iexact HW

theorem normStepY_nle {G : World → C → Prop} {c c' : C} :
    NLe c' c ∗ NormStepY interp G c' ⊢ NormStepY interp G c := by
  unfold NormStepY
  iintro ⟨H1, ⟨%d, Hd, H⟩⟩
  iexists d
  iframe H
  iapply (nle_trans (GF := GF) (c' := c'))
  isplitl [Hd]; iexact Hd; iexact H1

theorem normQY_step {G : World → C → Prop} (hG : NormSplitY interp G) (c : C) :
    NormQY interp c ⊢ NormStepY interp G c := by
  have hX : iprop(∃ c', NLe c' c ∗ interp c') ⊢ NormStepY interp G c := by
    iintro ⟨%c', H1, H⟩
    iapply (normStepY_nle (c' := c'))
    isplitl [H1]; iexact H1
    iapply (normStepY_of hG c'); iexact H
  have hO : ∀ n, Opens (Dl0X interp) iprop(∃ c', NLe c' c ∗ interp c') n ⊢ NormStepY interp G c := by
    intro n
    cases n with
    | zero => exact hX
    | succ n =>
      show iprop(_ ∨ _) ⊢ _
      iintro (HX | ⟨%t, %q, %c₁, %f₁, #Hd, HC, HF, HW⟩)
      · iapply hX; iexact HX
      unfold NormStepY
      iexists c
      isplitl []
      · iapply (nle_refl (GF := GF) (c := c)); iempintro
      iright; iexists t, q
      iframe Hd
      ileft
      isplitl [HC]
      · ileft; iexact HC
      iright; iexists c₁, f₁
      iframe HF
      iintro HD
      iexists n
      iapply HW; iexact HD
  unfold NormQY
  iintro (H | ⟨%n, H⟩)
  · iapply (normStepY_of hG c); iexact H
  · iapply (hO n); iexact H

end NormStepY

section NormStepSY

variable {interp : C → tProp GF C} {X₀ : Type} [Islands2.Seat.SeatCodes C X₀]

/-- `NormStepY` with seats. -/
def NormStepSY (interp : C → tProp GF C) (G : World → C → Prop) (l : ℚ) (c : C) : tProp GF C :=
  iprop(∃ d, NLe d c ∗ ((now (G · d) ∗ SeatedC l (Islands2.Seat.SeatCodes.seat d) d (interp d)) ∨
    ∃ t q, dead t.atom ∗ (((Claim t q ∨ ∃ p, Key t .show q p) ∗
    ((∀ (c₀ : C) (l₀ : ℚ) (p₀ : C) (f₀ : Finset (Islands2.End C)), liftI (IslandsTok.FinR t c₀ f₀) ∗ leU c₀ q ∗ liftI (IslandsTok.LvlR t l₀ p₀) ∗
        SeatedC l₀ (Islands2.Seat.SeatCodes.seat q) c₀ (interp c₀) -∗ AnsSY interp l d) ∨
     ∃ (c₁ : C) (f₁ : Finset (Islands2.End C)), liftI (IslandsTok.FinR t c₁ f₁) ∗
      (DlSX interp t q c₁ f₁ -∗ ∃ n, Opens (DlSX interp) (AnsSY interp l d) n))) ∨
    ((∃ p, Key t .show q p) ∗ ∀ f,
      (DlSX interp t q q f -∗ ∃ n, Opens (DlSX interp) (AnsSY interp l d) n)))))

/-- `NormQY` with seats. -/
def NormQSY (interp : C → tProp GF C) (l : ℚ) (c : C) : tProp GF C :=
  iprop(SeatedC l (Islands2.Seat.SeatCodes.seat c) c (interp c) ∨ ∃ n, Opens (DlSX interp) (AnsSY interp l c) n)

theorem normStepSY_of {G : World → C → Prop} {l : ℚ} (hG : NormSplitSY interp G l) (c : C) :
    SeatedC l (Islands2.Seat.SeatCodes.seat c) c (interp c) ⊢ NormStepSY interp G l c := by
  unfold NormStepSY
  simp only [nle_eq_nleU]
  iintro H
  ihave ⟨%d, Hd, H⟩ := hG c $$ H
  iexists d
  iframe Hd
  icases H with (HN | ⟨%t, %q, #Ht, H⟩)
  · ileft; iexact HN
  iright; iexists t, q
  iframe Ht
  icases H with (⟨HC, HP⟩ | ⟨%p, HK, HW⟩)
  · ileft
    isplitl [HC]
    · ileft; iexact HC
    · ileft; iexact HP
  · iright
    isplitl [HK]
    · iexists p; iexact HK
    · iexact HW

theorem normStepSY_nle {G : World → C → Prop} {l : ℚ} {c c' : C} :
    NLe c' c ∗ NormStepSY interp G l c' ⊢ NormStepSY interp G l c := by
  unfold NormStepSY
  iintro ⟨H1, ⟨%d, Hd, H⟩⟩
  iexists d
  iframe H
  iapply (nle_trans (GF := GF) (c' := c'))
  isplitl [Hd]; iexact Hd; iexact H1

theorem normQSY_step {G : World → C → Prop} {l : ℚ} (hG : NormSplitSY interp G l) (c : C) :
    NormQSY interp l c ⊢ NormStepSY interp G l c := by
  have hX : AnsSY interp l c ⊢ NormStepSY interp G l c := by
    unfold AnsSY
    simp only [← nle_eq_nleU]
    iintro ⟨%c', H1, H⟩
    iapply (normStepSY_nle (c' := c'))
    isplitl [H1]; iexact H1
    iapply (normStepSY_of hG c'); iexact H
  have hO : ∀ n, Opens (DlSX interp) (AnsSY interp l c) n ⊢ NormStepSY interp G l c := by
    intro n
    cases n with
    | zero => exact hX
    | succ n =>
      show iprop(_ ∨ _) ⊢ _
      iintro (HX | ⟨%t, %q, %c₁, %f₁, #Hd, HC, HF, HW⟩)
      · iapply hX; iexact HX
      unfold NormStepSY
      iexists c
      isplitl []
      · iapply (nle_refl (GF := GF) (c := c)); iempintro
      iright; iexists t, q
      iframe Hd
      ileft
      isplitl [HC]
      · ileft; iexact HC
      iright; iexists c₁, f₁
      iframe HF
      iintro HD
      iexists n
      iapply HW; iexact HD
  unfold NormQSY
  iintro (H | ⟨%n, H⟩)
  · iapply (normStepSY_of hG c); iexact H
  · iapply (hO n); iexact H

end NormStepSY

end Laws

section RegOwn

variable {interp : C → tProp GF C} {X : Type} [Islands2.Seat.SeatCodes C X] [IslandsG GF C interp]

theorem dropX {s : Slot} {c p : C} : inertX s c p ∗ Key s .edit c p ⊢ upd (interp := interp) emp :=
  IslandsG.dropX

theorem own_inertX [IslandsO GF C interp] {s : Slot} {c p : C} :
    dead s.atom ∗ KeyO s c p ⊢ upd (interp := interp) iprop(inertX s c p ∗ Key s .edit c p) :=
  IslandsO.own_inertX

theorem IslandsG.drop [Islands2.Laws World C] {s : Slot} {c p : C} :
    inert s c p ∗ Key s .edit c p ⊢ upd (interp := interp) emp :=
  (sep_mono_left inert_inertX).trans dropX

theorem drop_showX {s : Slot} {c p : C} : fundedOnX c ∗ Key s .show c p ⊢ upd (interp := interp) emp :=
  IslandsG.drop_showX

theorem drop_claim {s : Slot} {p : C} : Claim s p ⊢ upd (interp := interp) emp :=
  IslandsG.drop_claim

theorem drop_claimF {s : Slot} {p : C} : fundedF p ∗ Claim s p ⊢ upd (interp := interp) emp :=
  sep_elim_right.trans drop_claim

theorem interp_readyX {X₀ : Type} [Islands2.Seat.SeatCodes C X₀] [IslandsG GF C interp] (A : Finset Atom) (Zs : List (Slot × C × Finset (Islands2.End C))) (c : C) :
    settledOnX A Zs c ∗ interp c ⊢ readyX A Zs (interp c) :=
  IslandsG.interp_readyX (interp := interp) A Zs c

theorem tick_killX {w : World} {P : tProp GF C} (A : Finset Atom) (Zs : List (Slot × C × Finset (Islands2.End C)))
    {κ : IslandsG.KillCap (interp := interp)} (hκ : IslandsG.KillOk (interp := interp) κ w A) :
    Cl (interp := interp) w iprop(liftI (IslandsG.KillR (interp := interp) κ) ∗ evFin Zs ∗
      readyX A Zs (tick (killT A) P)) ⊢
      |==> Cl (interp := interp) (killT A w) iprop(liftI (IslandsG.KillR (interp := interp) κ) ∗ P) :=
  IslandsG.tick_killX (interp := interp) A Zs hκ

end RegOwn

end BorrowCheck.BL.IslandsI
