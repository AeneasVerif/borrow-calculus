module

public import BorrowCheck.BL.Logic.Islands
public import BorrowCheck.BL.Logic.RegI3
public import BorrowCheck.BL.Logic.RegI5
public import BorrowCheck.BL.Logic.RegIFz
public import BorrowCheck.BL.Logic.RegINormX
public import BorrowCheck.BL.Logic.RegI2
public import BorrowCheck.BL.Logic.RegIFin

@[expose] public noncomputable section

/-! L3: the model of the registry interface `IslandsG` by the Iris registry `RegI` over the pure model
    `ModelI2` (`RegI`–`RegI4`). Every law is proved; the only hypothesis is `IReq` on the interpretation. -/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace BorrowCheck.BL.IslandsI

open Iris Iris.BI Iris.Std Timed
open Islands (IWorld Newly)
open Islands2 (Codes Laws Ready ReadyNew Pin RegG IReq UpdG UpdG_mono UpdG_intro UpdG_trans UpdG_frame_r)

variable {GF : BundledGFunctors} {C : Type} [DecidableEq C] [Codes World C] [RegG GF World C]

section Gen

variable [Islands2.RegX GF World C]

/-- What a hole remembers, read off a pin. -/
def PinOK : HPort C → Pin World C → Prop
  | .key .edit c p, pin => pin.isl.kind = .key .edit ∧ pin.isl.code = c ∧ pin.isl.prom = p
  | .key .show c _, pin => pin.isl.kind = .show ∧ pin.isl.code = c

instance tokModel : IslandsTok GF C where
  KeyR _ _ _ _ := emp
  ClaimR _ _ := emp
  HoleR s π := iprop(∃ pin, ⌜PinOK π pin⌝ ∗ ghost_map_elem (RegG.γH GF) (DFrac.own 1) (s.hk false) pin)
  ViewR s q := iprop(∃ k : Nat, ghost_map_elem (RegG.γV GF) DFrac.discard (Nat.pair s.nat k) q)
  LvlR s l p := ghost_map_elem (RegG.γL GF) DFrac.discard s.nat (l, p)
  FzR t d c f := Islands2.FzM (GF := GF) (W := World) t d c f
  FinR t c f := Islands2.FinM (GF := GF) (W := World) t c f

/-- The world has a finite support: outside a finite set every atom is fresh. -/
def Supp (w : World) : Prop := ∃ S : Finset Atom, ∀ a ∉ S, w.Fresh a

theorem supp_kill {w : World} (A : Finset Atom) (h : Supp w) : Supp (killT A w) := by
  obtain ⟨S, hS⟩ := h
  refine ⟨S ∪ A, fun a ha => ?_⟩
  simp only [Finset.mem_union, not_or] at ha
  obtain ⟨hd, hu⟩ := hS a ha.1
  refine ⟨?_, fun b hb => hu b hb⟩
  rintro ⟨x, hx, hax⟩
  have := hu x (.inl hax)
  subst this
  rcases hx with hx | hx
  · exact hd hx
  · exact ha.2 (by simpa using hx)

theorem supp_constrain {w : World} (a b : Atom) (hb : b ∉ w.dead) (h : Supp w) :
    Supp (IWorld.constrain w a b) := by
  obtain ⟨S, hS⟩ := h
  refine ⟨S ∪ {a, b}, fun x hx => ?_⟩
  simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or] at hx
  obtain ⟨hd, hu⟩ := hS x hx.1
  refine ⟨fun h' => ?_, fun y hy => ?_⟩
  · rcases h' with h' | ⟨hxa, -⟩
    · exact hd h'
    · exact hx.2.1 (hu a (.inl hxa)).symm
  · rcases hy with (h' | ⟨hxa, -⟩) | (h' | ⟨-, hbx⟩)
    · exact hu y (.inl h')
    · exact absurd (hu a (.inl hxa)).symm hx.2.1
    · exact hu y (.inr h')
    · exact absurd (hu b (.inr hbx)).symm hx.2.2

theorem list_bound : ∀ l : List Nat, ∀ m ∈ l, m < l.foldr max 0 + 1
  | [], m, h => by simp at h
  | x :: l, m, h => by
    simp only [List.foldr_cons]
    rcases List.mem_cons.1 h with rfl | h
    · exact Nat.lt_succ_of_le (le_max_left _ _)
    · exact lt_of_lt_of_le (list_bound l m h) (Nat.succ_le_succ (le_max_right _ _))

theorem supp_fresh {w : World} (h : Supp w) (X : Finset Atom) : ∃ a, a ∉ X ∧ w.Fresh a := by
  obtain ⟨S, hS⟩ := h
  have ha : (S ∪ X).toList.foldr max 0 + 1 ∉ S ∪ X := fun h =>
    lt_irrefl _ (list_bound _ _ (Finset.mem_toList.2 h))
  simp only [Finset.mem_union, not_or] at ha
  exact ⟨_, ha.2, hS _ ha.1⟩

/-! Glue between the time-indexed propositions and the registry at a fixed world. -/

section Glue

variable {w : World}

abbrev LP (GF : BundledGFunctors) (C : Type) := Islands2.LPropI GF C

theorem now_pure {ν : World → Prop} : (now ν : tProp GF C) w ⊢ (iprop(⌜ν w⌝ ∧ emp) : LP GF C) := fun _ =>
  and_intro (and_elim_l.trans (pure_mono And.right)) (and_intro (and_elim_l.trans (pure_mono And.left)) and_elim_r)

theorem now_intro_at {ν : World → Prop} (h : ν w) : (emp : LP GF C) ⊢ (now ν : tProp GF C) w := fun _ =>
  and_intro (and_elim_l.trans (pure_mono fun hf => ⟨hf, h⟩)) and_elim_r

theorem fact_intro_at {φ : World → Prop} (h : ∀ v, w ≤ v → φ v) : (emp : LP GF C) ⊢ (fact φ : tProp GF C) w :=
  fun _ => Timed.hence_intro_at fun v hv => and_intro (and_elim_l.trans (pure_mono fun hf => ⟨hf, h v hv⟩)) and_elim_r

theorem fact_pure {φ : World → Prop} :
    (fact φ : tProp GF C) w ⊢ (iprop(⌜∀ v, w ≤ v → φ v⌝ ∧ emp) : LP GF C) := fun _ =>
  and_intro ((forall_mono fun v => (imp_mono .rfl (and_elim_l.trans (pure_mono And.right))).trans pure_imp.2).trans
      pure_forall.2)
    ((forall_elim w).trans ((pure_imp_elim le_rfl).trans (and_intro (and_elim_l.trans (pure_mono And.left)) and_elim_r)))

variable [Laws World C]

end Glue

theorem deaths_now : ∀ {Ds : List Atom},
    ([∗list] m ∈ Ds, dead m) ⊢@{tProp GF C} now (fun w => ∀ m ∈ Ds, m ∈ w.dead)
  | [] => deaths_drop.trans (now_intro fun _ m hm => by cases hm)
  | m :: _ => (BigSepL.bigSepL_cons (Φ := fun _ (m : Atom) => (dead m : tProp GF C))).1.trans <|
      (sep_mono_right deaths_now).trans <| (log_now_sep_now (ν := (m ∈ ·.dead))).trans <|
        now_mono fun _ ⟨h1, h2⟩ m' hm' => (List.mem_cons.1 hm').elim (· ▸ h1) (h2 m')

theorem embed_pure_sep {φ : Prop} {A : IProp GF} :
    (Graded.embed iprop(⌜φ⌝ ∗ A) : LP GF C) ⊢ iprop(⌜φ⌝ ∧ Graded.embed A) :=
  (Graded.embed_mono (and_intro sep_elim_left sep_elim_right)).trans (Graded.embed_and.1.trans (and_mono_left Graded.embed_pure))

theorem liftI_bigSepLF {Zs : List (Slot × C × Finset (Islands2.End C))} :
    liftI ([∗list] z ∈ Zs, Islands2.FinM (GF := GF) (W := World) z.1 z.2.1 z.2.2) ⊢@{tProp GF C}
      [∗list] z ∈ Zs, liftI (Islands2.FinM (GF := GF) (W := World) z.1 z.2.1 z.2.2) := by
  induction Zs with
  | nil => exact .rfl
  | cons z Zs ih => exact liftI_sep.1.trans (sep_mono_right ih)

theorem tok_lvl_out {w : World} {e : Islands2.End C} {R0 : IProp GF} {α : Type} {A : α → IProp GF} :
    (Graded.tok e iprop(R0 ∗ ∃ a, A a) : Islands2.LPropI GF C) ⊢
      (iprop(tokT e R0 ∗ ∃ a, liftI (A a)) : tProp GF C) w := fun f => by
  rw [Graded.tok_at]
  refine pure_elim_left fun hf => .trans ?_ (Graded.sep_intro_at (P := (tokT e R0 : tProp GF C) w)
    (Q := (iprop(∃ a, liftI (A a)) : tProp GF C) w) (f₁ := f) (f₂ := ∅) (Finset.union_empty f).symm
    (Finset.disjoint_empty_right f))
  refine sep_mono (and_intro (pure_intro hf) .rfl) (exists_elim fun a => ?_)
  exact ((and_intro (pure_intro rfl) .rfl : A a ⊢ (liftI (A a) : tProp GF C) w ∅).trans
    (exists_intro (Ψ := fun a => (liftI (A a) : tProp GF C) w ∅) a)).trans (exists_at₂ (Φ := fun a => liftI (A a))).2

variable [Laws World C] (interp : C → tProp GF C)

/-- The interpretation at a fixed world. -/
abbrev ii : C → World → LP GF C := fun c w => interp c w

variable {interp}

theorem now_sep_elim {w : World} {ν : World → Prop} {X Y : LP GF C} (h : ν w → X ⊢ Y) :
    (now ν : tProp GF C) w ∗ X ⊢ Y :=
  (sep_mono_left now_pure).trans <| wand_elim <| pure_elim_left fun hν => wand_intro (emp_sep.1.trans (h hν))

theorem fact_sep_elim {w : World} {φ : World → Prop} {X Y : LP GF C} (h : (∀ v, w ≤ v → φ v) → X ⊢ Y) :
    (fact φ : tProp GF C) w ∗ X ⊢ Y :=
  (sep_mono_left fact_pure).trans <| wand_elim <| pure_elim_left fun hφ => wand_intro (emp_sep.1.trans (h hφ))

theorem hole_close {w : World} {s : Slot} {π : HPort C} {pin : Pin World C} (h : PinOK π pin) :
    Islands2.Hole s pin ⊢ (Hole s π : tProp GF C) w := fun _ =>
  and_mono_right (emp_sep.2.trans ((sep_mono_left (pure_intro h)).trans
    (exists_intro (Ψ := fun pin => iprop(⌜PinOK π pin⌝ ∗ ghost_map_elem (RegG.γH GF) (DFrac.own 1) (s.hk false) pin)) pin)))

theorem hole_open {w : World} {s : Slot} {π : HPort C} :
    (Hole s π : tProp GF C) w ⊢ (iprop(∃ pin, ⌜PinOK π pin⌝ ∧ Islands2.Hole s pin) : LP GF C) := fun f => by
  refine .trans ?_ (Graded.exists_at (Φ := fun pin => iprop(⌜PinOK π pin⌝ ∧ Islands2.Hole (GF := GF) s pin))).2
  change iprop(⌜f = {Islands2.End.busy s}⌝ ∧ ∃ pin, ⌜PinOK π pin⌝ ∗ ghost_map_elem (RegG.γH GF) (DFrac.own 1) (s.hk false) pin) ⊢ _
  exact pure_elim_left fun hf => exists_elim fun pin =>
    (and_intro sep_elim_left (and_intro (pure_intro hf) sep_elim_right)).trans
      (exists_intro (Ψ := fun pin => iprop(⌜PinOK π pin⌝ ∧ (⌜f = {Islands2.End.busy s}⌝ ∧
        ghost_map_elem (RegG.γH GF) (DFrac.own 1) (s.hk false) pin))) pin)

theorem um_interp_readyX (R : IReq (ii interp)) (A : Finset Atom) (Zs : List (Slot × C × Finset (Islands2.End C)))
    (c : C) : (iprop(settledOnX A Zs c ∗ interp c) : tProp GF C) ⊢ readyX A Zs (interp c) := by
  unfold settledOnX
  refine sep_exists_right.1.trans (exists_elim fun R' => fun w => ?_)
  exact now_sep_elim (ν := fun w => Codes.unf (W := World) (finOf Zs) (IWorld.dead w ·) c R' ∧
      Codes.settlesOn (killT A w) (Newly w (killT A w)) R') fun ⟨hR, hs⟩ =>
    Graded.only_intro fun f => (R.fits c w f).trans (pure_mono fun hf =>
      Laws.fits_readyOnX (fun _ h => h.1) hf hR hs)

/-! The sealed state. -/

theorem embed_sep_at {R : IProp GF} {X : LP GF C} {O : Finset (Islands2.End C)} :
    (iprop(Graded.embed R ∗ X) : LP GF C) O ⊣⊢ iprop(R ∗ X O) :=
  ⟨Graded.sep_elim_at fun f₁ f₂ hO _ => Graded.pure_and_sep_elim fun h₁ => by
      subst h₁; rw [Finset.empty_union] at hO; subst hO; exact .rfl,
   (sep_mono_left (and_intro (pure_intro rfl) .rfl)).trans
      (Graded.sep_intro_at (P := Graded.embed R) (Q := X) Graded.split_empty.1 Graded.split_empty.2)⟩

/-- A finite set of atoms containing every atom a code mentions. -/
def suppS (c : C) : Finset Atom := Classical.choose (Laws.supp_finite (W := World) c)

theorem suppS_spec {c : C} {a : Atom} (h : Codes.supp (W := World) c a) : a ∈ suppS c :=
  Classical.choose_spec (Laws.supp_finite (W := World) c) a h

/-- A finite set of atoms containing every atom an end mentions. -/
def endS : Islands2.End C → Finset Atom
  | .key s _ c p => {s.atom} ∪ suppS c ∪ suppS p
  | .show s c => {s.atom} ∪ suppS c
  | .claim s p => {s.atom} ∪ suppS p
  | .busy s => {s.atom}

theorem endS_spec {e : Islands2.End C} {a : Atom} (h : e.supp (W := World) a) : a ∈ endS e := by
  rcases e with ⟨s, m, c, p⟩ | ⟨s, c⟩ | ⟨s, p⟩ | s <;> simp only [Islands2.End.supp] at h <;>
    simp only [endS, Finset.mem_union, Finset.mem_singleton]
  · rcases h with h | h | h
    · exact .inl (.inl h)
    · exact .inl (.inr (suppS_spec h))
    · exact .inr (suppS_spec h)
  · rcases h with h | h
    · exact .inl h
    · exact .inr (suppS_spec h)
  · rcases h with h | h
    · exact .inl h
    · exact .inr (suppS_spec h)
  · exact h

theorem lt_sum_succ : ∀ {l : List Nat} {a : Nat}, a ∈ l → a < l.foldr (· + ·) 0 + 1
  | x :: l, a, h => by
    rcases List.mem_cons.1 h with rfl | h
    · simp only [List.foldr]; omega
    · have := lt_sum_succ h; simp only [List.foldr]; omega

theorem embed_tok {R : IProp GF} {e : Islands2.End C} :
    (iprop(Graded.embed R ∗ Graded.tok e emp) : LP GF C) ⊢ Graded.tok e R := fun _ =>
  embed_sep_at.1.trans (and_intro (sep_elim_right.trans and_elim_l) ((sep_mono_right and_elim_r).trans sep_emp.1))

/-! Reads. -/

theorem ex2_at {α β : Type} {Φ : α → β → tProp GF C} {w : World} {X : LP GF C} (a : α) (b : β)
    (h : X ⊢ Φ a b w) : X ⊢ (iprop(∃ a b, Φ a b) : tProp GF C) w :=
  (h.trans ((exists_intro (Ψ := fun b => Φ a b w) b).trans (Pw.exists_at (Φ := fun b => Φ a b)).2)).trans
    ((exists_intro (Ψ := fun a => iprop(∃ b, Φ a b) w) a).trans (Pw.exists_at (Φ := fun a => iprop(∃ b, Φ a b))).2)

theorem sep_embed_fib {X : LP GF C} {S : IProp GF} :
    (show LP GF C from fun f => iprop(X f ∗ S)) ⊢ iprop(X ∗ Graded.embed S) := fun f =>
  (sep_mono_right (and_intro (pure_intro (rfl : (∅ : Finset (Islands2.End C)) = ∅)) .rfl)).trans
    (Graded.sep_intro_at (P := X) (Q := Graded.embed S) (f₁ := f) (f₂ := ∅) (Finset.union_empty f).symm
      (Finset.disjoint_empty_right f))

theorem satCert_leU {w : World} {q c₀ : C} :
    (liftI (Islands2.SatCert (GF := GF) w q c₀) : tProp GF C) w ⊢ (leU c₀ q : tProp GF C) w :=
  Graded.embed_exists.1.trans <| exists_elim fun a => embed_pure_sep.trans <| pure_elim_left fun ⟨hR, hle, hDs⟩ =>
    (Pw.entails_iff.mp liftI_bigSepLF w).trans <| emp_sep.2.trans <|
      (sep_mono_left (now_intro_at (ν := (· = w)) rfl)).trans
        (Pw.entails_iff.mp (satF_of_at (GF := GF) (C := C) hR hle hDs) w)

theorem cert_fib {w : World} {q c₀ : C} {Y : tProp GF C} :
    (show LP GF C from fun f => iprop(Y w f ∗ (emp : IProp GF) ∗ Islands2.SatCert (GF := GF) w q c₀)) ⊢
      (iprop(leU c₀ q ∗ Y) : tProp GF C) w :=
  (show (show LP GF C from fun f => iprop(Y w f ∗ (emp : IProp GF) ∗ Islands2.SatCert (GF := GF) w q c₀)) ⊢
      (show LP GF C from fun f => iprop(Y w f ∗ Islands2.SatCert (GF := GF) w q c₀))
    from fun _ => sep_mono_right emp_sep.1).trans <|
    sep_embed_fib.trans <| sep_comm.1.trans (sep_mono_left satCert_leU)

theorem cert_fin_fib {w : World} {t : Slot} {q c₀ : C} {f₀ : Finset (Islands2.End C)} {Y : tProp GF C} :
    (show LP GF C from fun f => iprop(⌜f = f₀⌝ ∧ (Y w f ∗ (emp : IProp GF) ∗ Islands2.SatCert (GF := GF) w q c₀ ∗
      Islands2.FinM (GF := GF) (W := World) t c₀ f₀))) ⊢
      (iprop(liftI (IslandsTok.FinR t c₀ f₀) ∗ leU c₀ q ∗ Y) : tProp GF C) w :=
  (show (show LP GF C from fun f => iprop(⌜f = f₀⌝ ∧ (Y w f ∗ (emp : IProp GF) ∗ Islands2.SatCert (GF := GF) w q c₀ ∗
      Islands2.FinM (GF := GF) (W := World) t c₀ f₀))) ⊢
      (show LP GF C from fun f => iprop((Y w f ∗ (emp : IProp GF) ∗ Islands2.SatCert (GF := GF) w q c₀) ∗
        Islands2.FinM (GF := GF) (W := World) t c₀ f₀))
    from fun _ => pure_elim_left fun _ => (sep_mono_right sep_assoc.2).trans sep_assoc.2).trans <|
    sep_embed_fib.trans <| (sep_mono_left cert_fib).trans sep_comm.1

/-- `P` holds no end. -/
def Fp0 (P : tProp GF C) : Prop := ∀ w f, P w f ⊢ (iprop(⌜f = ∅⌝) : IProp GF)

theorem fp0_of {P Q : tProp GF C} (h : P ⊢ Q) (hQ : Fp0 Q) : Fp0 P := fun w f => (at₂ h w f).trans (hQ w f)

theorem fp0_now {ν : World → Prop} : Fp0 (now ν : tProp GF C) := fun _ _ => and_elim_l.trans (pure_mono And.left)

theorem fp0_liftI {A : IProp GF} : Fp0 (liftI A : tProp GF C) := fun _ _ => and_elim_l

theorem fp0_fact {φ : World → Prop} : Fp0 (fact φ : tProp GF C) := fun _ _ =>
  fact_at.mp.trans (and_elim_l.trans (pure_mono And.left))

theorem fp0_sep {P Q : tProp GF C} (hP : Fp0 P) (hQ : Fp0 Q) : Fp0 iprop(P ∗ Q) := fun w _ =>
  Graded.sep_elim_at fun f₁ f₂ hf _ => (sep_mono (hP w f₁) (hQ w f₂)).trans <| sep_and.trans <| pure_and.1.trans <|
    pure_mono fun ⟨h₁, h₂⟩ => by rw [hf, h₁, h₂, Finset.empty_union]

theorem fp0_exists {α : Sort _} {Φ : α → tProp GF C} (h : ∀ a, Fp0 (Φ a)) : Fp0 iprop(∃ a, Φ a) := fun w f =>
  exists_at₂.mp.trans (exists_elim fun a => h a w f)

theorem fp0_bigSepL {α : Type} {Φ : α → tProp GF C} (h : ∀ a, Fp0 (Φ a)) :
    ∀ l : List α, Fp0 iprop([∗list] a ∈ l, Φ a)
  | [] => fp0_of ((BigSepL.bigSepL_nil (Φ := fun _ a => Φ a)).1.trans now_emp.2) fp0_now
  | a :: l => fp0_of (BigSepL.bigSepL_cons (Φ := fun _ a => Φ a)).1 (fp0_sep (h a) (fp0_bigSepL h l))

theorem fp0_embed {P : tProp GF C} (hP : Fp0 P) {w : World} : P w ⊢ Graded.embed (P w ∅) := fun f =>
  (and_intro (hP w f) .rfl).trans (pure_elim_left fun h => by subst h; exact and_intro (pure_intro rfl) .rfl)

theorem embed_at_empty {P : tProp GF C} {w : World} : Graded.embed (P w ∅) ⊢ P w := fun _ =>
  pure_elim_left fun h => by subst h; exact .rfl

end Gen

end BorrowCheck.BL.IslandsI
