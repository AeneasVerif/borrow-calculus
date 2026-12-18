module

public import BorrowCheck.BL.Logic.ModelLdBaseFin
public import Iris.Instances.Lib.GhostMap
public import Iris.Std.HeapInstances
public import Std.Data.ExtTreeMap
public import Mathlib.Data.Nat.Pairing
public import Mathlib.Data.Rat.Defs

@[expose] public section

/-! The Iris realisation of the islands registry at an explicit world: propositions graded by the model's
    ends, `Reg w O` over a model state satisfying `Inv`, the state-passing update `updI w`, one law per
    transition. No `▷`: the contents are interpretations of first-order codes, stored as they are. -/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace BorrowCheck.BL.Islands2

open Iris Iris.BI Iris.Std Graded
open Islands (IWorld)
open Islands.IWorld (dead)
open Codes (le ler settles settlesOn fits)

/-! The update, generic in the index. -/

section Upd

variable {ι : Type _} [DecidableEq ι] {GF : BundledGFunctors}

/-- A state-passing update over a registry `I`: it may change the registry inside its own footprint. -/
def UpdG (I : Finset ι → IProp GF) (P : Graded ι (IProp GF)) : Graded ι (IProp GF) := fun f =>
  iprop(∀ o, ⌜Disjoint o f⌝ → I (o ∪ f) -∗ |==> ∃ f', ⌜Disjoint o f'⌝ ∗ I (o ∪ f') ∗ P f')

variable {I : Finset ι → IProp GF} {P Q X Y : Graded ι (IProp GF)}

theorem UpdG_at {f} : UpdG I P f =
    iprop(∀ o, ⌜Disjoint o f⌝ → I (o ∪ f) -∗ |==> ∃ f', ⌜Disjoint o f'⌝ ∗ I (o ∪ f') ∗ P f') := rfl

/-- A law is proved at a grade: from the registry and the held resource, a new registry and grade. -/
theorem UpdG_of (h : ∀ o f, Disjoint o f → I (o ∪ f) ∗ X f ⊢
    |==> ∃ f', ⌜Disjoint o f'⌝ ∗ I (o ∪ f') ∗ Y f') : X ⊢ UpdG I Y := entails_iff.mpr fun f => by
  rw [UpdG_at]
  iintro HX %o %hd HI
  iapply (h o f hd)
  iframe

theorem UpdG_intro : P ⊢ UpdG I P := UpdG_of fun o f hd => by
  iintro ⟨HI, HP⟩
  imodintro
  iexists f
  iframe
  ipureintro; exact hd

theorem UpdG_mono (h : P ⊢ Q) : UpdG I P ⊢ UpdG I Q := entails_iff.mpr fun f => by
  rw [UpdG_at, UpdG_at]
  iintro HU %o %hd HI
  imod HU $$ %o %hd HI with ⟨%f', %hd', HI, HP⟩
  imodintro
  iexists f'
  iframe
  isplitr
  · ipureintro; exact hd'
  · iapply (entails_iff.mp h f'); iexact HP

theorem UpdG_trans : UpdG I (UpdG I P) ⊢ UpdG I P := entails_iff.mpr fun f => by
  rw [UpdG_at, UpdG_at]
  iintro HU %o %hd HI
  imod HU $$ %o %hd HI with ⟨%f', %hd', HI, HU⟩
  rw [UpdG_at]
  iapply HU $$ %o %hd' HI

theorem UpdG_frame_r : UpdG I P ∗ Q ⊢ UpdG I iprop(P ∗ Q) := entails_iff.mpr fun f =>
  sep_elim_at fun f₁ f₂ hf hd => by
    subst hf
    rw [UpdG_at, UpdG_at]
    iintro ⟨HU, HQ⟩ %o %ho HI
    rw [show o ∪ (f₁ ∪ f₂) = (o ∪ f₂) ∪ f₁ by ext; simp; tauto]
    have ho' : Disjoint (o ∪ f₂) f₁ := by
      rw [Finset.disjoint_union_right] at ho
      exact Finset.disjoint_union_left.mpr ⟨ho.1, hd.symm⟩
    imod HU $$ %(o ∪ f₂) %ho' HI with ⟨%f', %hd', HI, HP⟩
    rw [Finset.disjoint_union_left] at hd'
    imodintro
    iexists f' ∪ f₂
    rw [show o ∪ f₂ ∪ f' = o ∪ (f' ∪ f₂) by ext; simp; tauto]
    iframe HI
    isplitl []
    · ipureintro; exact Finset.disjoint_union_right.mpr ⟨hd'.1, Finset.disjoint_union_right.mp ho |>.2⟩
    · iapply sep_union hd'.2.symm; iframe

end Upd

/-! Slots as numbers, for the ghost maps. -/

abbrev NMap := fun V => _root_.Std.ExtTreeMap Nat V compare

def _root_.BorrowCheck.BL.Slot.nat (s : Slot) : Nat := Nat.pair s.atom s.id

theorem _root_.BorrowCheck.BL.Slot.nat_inj {s t : Slot} : Iff (s.nat = t.nat) (s = t) := by
  refine ⟨fun h => ?_, congrArg _⟩
  have := congrArg Nat.unpair h
  simp only [Slot.nat, Nat.unpair_pair, Prod.mk.injEq] at this
  cases s; cases t; simp_all

/-- The ghost key of a hole at `s`: `false` for a take at a key, `true` for a read. -/
def _root_.BorrowCheck.BL.Slot.hk (s : Slot) (r : Bool) : Nat := Nat.pair s.nat r.toNat

theorem _root_.BorrowCheck.BL.Slot.hk_inj {s t : Slot} {r r' : Bool} : Iff (s.hk r = t.hk r') (s = t ∧ r = r') := by
  refine ⟨fun h => ?_, fun ⟨h1, h2⟩ => h1 ▸ h2 ▸ rfl⟩
  have := congrArg Nat.unpair h
  simp only [Slot.hk, Nat.unpair_pair, Prod.mk.injEq] at this
  exact ⟨Slot.nat_inj.1 this.1, by cases r <;> cases r' <;> simp_all⟩

/-- What a hole remembers: the island when it was taken, the content and the world of the take. -/
structure Pin (W C : Type) where
  isl : Isl C
  c : C
  f : Finset (End C)
  w : W

/-- The ghost state: the holes (exclusive), the views (persistent). -/
class RegG (GF : BundledGFunctors) (W C : outParam Type) where
  [holeG : GhostMapG GF Nat (Pin W C) NMap]
  [viewG : GhostMapG GF Nat C NMap]
  [lvlG : GhostMapG GF Nat (ℚ × C) NMap]
  [certG : GhostMapG GF Nat (Seat.Cert C) NMap]
  [finG : GhostMapG GF Nat (Slot × C × Finset (End C)) NMap]
  γH : GName
  γV : GName
  /-- The levels of the islands with their promises (the seats). -/
  γL : GName
  /-- The certificates issued to readers (persistent). -/
  γZ : GName
  /-- The final certificates issued (persistent). -/
  γF : GName

attribute [reducible, instance] RegG.holeG RegG.viewG RegG.lvlG RegG.certG RegG.finG

/-- The steps that ask nothing of the extra invariant: every step but `lend` and a put at the key port; the guards of
    `unread`, `retag`, `dropShow`, `kill` read through the log `L`. -/
inductive StepUL {W C : Type} [IWorld W] [Codes W C] [DecidableEq C] (L : Slot → C → Prop) : St W C → St W C → Prop
  | take {st} s i P c₀ f : st.TakePre s i P c₀ f → StepUL L st (st.take s i P c₀ f)
  | unread {st} s i q c₀ f c' f' : st.PutPreX L s i (.view q) c₀ f c' c' f' → StepUL L st (st.put s i (.view q) c' c' f')
  | retag {st} s i m : st.RetagPreX L s i m → StepUL L st (st.retag s i m)
  | share {st} s i : st.SharePre s i → StepUL L st (st.share s i)
  | drop {st} s i : st.DropPre s i → StepUL L st (st.drop s i)
  | dropClaim {st} s p : st.DropClaimPre s p → StepUL L st (st.dropClaim s p)
  | dropShow {st} s i : st.DropShowPreX L s i → StepUL L st (st.dropShow s i)
  | addView {st} s c : st.AddViewPre s c → StepUL L st (st.addView s c)
  | kill {st} A : st.KillPreX L A → StepUL L st (st.kill A)
  | constrain {st} a b : st.ConstrainPre b → StepUL L st (st.constrain a b)

/-- An extra invariant of the realisation, a resource over the state (`X := emp` for `IslandsG`; the seats for
    `IslandsGS`), kept by every step that asks nothing; `lend` and the key-port `put` take their obligation at the law.
    `XP P_O st` extends `X st` with an optional parked-end invariant for `RegLR` (default: `P_O = ∅` and `X st`). -/
class RegX (GF : BundledGFunctors) (W C : Type) [IWorld W] [Codes W C] [DecidableEq C] where
  X : St W C → IProp GF
  XInit : W → IProp GF
  x_init : ∀ w, XInit w ⊢ |==> X ⟨w, ∅, [], [], 1, []⟩
  x_step : ∀ {L : Slot → C → Prop} {st st' : St W C}, InvXR st → StepUL L st st' → X st ⊢ |==> X st'
  XP : Finset (End C) → St W C → IProp GF
  XPInit : W → IProp GF
  xp_init : ∀ w, XPInit w ⊢ |==> XP ∅ ⟨w, ∅, [], [], 1, []⟩
  xp_nobusy : ∀ P_O st, XP P_O st ⊢ ⌜∀ e ∈ P_O, ∀ t, e ≠ .busy t⌝

/-- The realisation without an extra invariant. -/
instance (priority := low) regXEmp {GF : BundledGFunctors} {W C : Type} [IWorld W] [Codes W C] [DecidableEq C] :
    RegX GF W C where
  X _ := emp
  XInit _ := emp
  x_init _ := BIUpdate.intro
  x_step _ _ := BIUpdate.intro
  XP P_O _ := iprop(⌜P_O = ∅⌝)
  XPInit _ := emp
  xp_init _ := BIUpdate.intro.trans (BIUpdate.mono (pure_intro rfl))
  xp_nobusy _ _ := pure_mono fun h e he => by rw [h] at he; cases he

variable {W C : Type} [IWorld W] [Codes W C] [DecidableEq C] {GF : BundledGFunctors} [RegG GF W C] [RegX GF W C]

/-- Propositions graded by the model's ends. -/
abbrev LPropI (GF : BundledGFunctors) (C : Type) := Graded (End C) (IProp GF)

/-! Finite stars over slots. -/

section Star

variable {β : Type _} [DecidableEq β]

def star (Φ : β → IProp GF) : List β → IProp GF
  | [] => emp
  | s :: l => iprop(Φ s ∗ star Φ l)

theorem star_congr {Φ Ψ : β → IProp GF} : ∀ {l : List β}, (∀ s ∈ l, Φ s = Ψ s) → star Φ l = star Ψ l
  | [], _ => rfl
  | s :: l, h => by
    simp only [star]
    rw [h s (by simp), star_congr fun t ht => h t (by simp [ht])]

theorem star_split {Φ : β → IProp GF} : ∀ {l : List β} {s : β}, s ∈ l → l.Nodup →
    (star Φ l ⊣⊢ Φ s ∗ star Φ (l.erase s))
  | [], _, h, _ => by simp at h
  | t :: l, s, h, hn => by
    by_cases hts : t = s
    · subst hts; simp [star]
    · have hs : s ∈ l := by simpa [Ne.symm hts] using h
      have hl := (List.nodup_cons.1 hn).2
      rw [List.erase_cons_tail (by simpa using hts)]
      simp only [star]
      exact ⟨(sep_mono_right (star_split hs hl).1).trans
          (sep_assoc.2.trans ((sep_mono_left sep_comm.1).trans sep_assoc.1)),
        (sep_assoc.2.trans ((sep_mono_left sep_comm.1).trans sep_assoc.1)).trans
          (sep_mono_right (star_split hs hl).2)⟩

/-- Replace the factor at `s`. -/
theorem star_swap {Φ Ψ : β → IProp GF} {l : List β} {s : β} (hs : s ∈ l) (hn : l.Nodup)
    (h : ∀ t ∈ l, t ≠ s → Φ t = Ψ t) : star Φ l ∗ Ψ s ⊢ star Ψ l ∗ Φ s := by
  have hc : star Φ (l.erase s) = star Ψ (l.erase s) :=
    star_congr fun t ht => h t (List.mem_of_mem_erase ht) fun e => by
      subst e; exact (List.Nodup.not_mem_erase hn) ht
  refine (sep_mono_left (star_split hs hn).1).trans ?_
  rw [hc]
  refine .trans ?_ (sep_mono_left (star_split hs hn).2)
  iintro ⟨⟨H1, H2⟩, H3⟩
  iframe

end Star

variable (interp : C → W → LPropI GF C)

/-- The content an island holds in the registry: its interpretation while stored, nothing otherwise
    (opened or read: out with the holder of the hole; gone: delivered). -/
def cont (w : W) : Option (Isl C) → IProp GF
  | some i => match i.stage with
    | .stored c f => interp c w f
    | _ => emp
  | none => emp

def contents (w : W) (st : St W C) : IProp GF := star (fun s => cont interp w (st.get s)) (st.tab.map (·.1))

/-- The ghost maps agree with the table: a hole pins the island it was taken from; a take at a key (key
    `false`) checked it out, a read (key `true`) also pins the content and the world of the read; a view is
    recorded, at `Nat.pair s.nat j` for some `j`. -/
structure Agree (st : St W C) (H : NMap (Pin W C)) (V : NMap C) : Prop where
  hole : ∀ s r p, get? H (s.hk r) = some p → ∃ i, st.get s = some i ∧ i.code = p.isl.code ∧ i.prom = p.isl.prom ∧
    (r = false ∧ i.kind = p.isl.kind ∧ i.stage = .opened ∨
      r = true ∧ i.stage = .reading p.c p.f ∧ IWorld.le p.w st.w)
  view : ∀ k q, get? V k = some q → ∃ s j, k = Nat.pair s.nat j ∧ (s, q) ∈ st.views

/-- The final certificates issued. -/
def IssF (J : NMap (Slot × C × Finset (End C))) : Set (Slot × C × Finset (End C)) := {x | ∃ k, get? J k = some x}

/-- A hole: the mark `busy s` (its grade) and the pin of the island. -/
def Hole (s : Slot) (p : Pin W C) : LPropI GF C := tok (End.busy s) (ghost_map_elem (RegG.γH GF) (DFrac.own 1) (s.hk false) p)

/-- A view: persistent knowledge that the island of `s` is shown with `q` above its code. -/
def View (s : Slot) (q : C) : LPropI GF C :=
  embed iprop(∃ k : Nat, ghost_map_elem (RegG.γV GF) DFrac.discard (Nat.pair s.nat k) q)

/-- What the interpretation must satisfy: it holds a footprint that fits the code, and a content whose code
    settles at two comparable worlds is carried from the earlier to the later. -/
structure IReq : Prop where
  fits : ∀ c w f, interp c w f ⊢ ⌜fits (W := W) c f⌝
  mono : ∀ {c w v f}, IWorld.le w v → interp c w f ⊢ interp c v f

variable {interp}

theorem star_mono {β : Type _} {Φ Ψ : β → IProp GF} : ∀ {l : List β}, (∀ s ∈ l, Φ s ⊢ Ψ s) →
    star Φ l ⊢ star Ψ l
  | [], _ => .rfl
  | s :: l, h => sep_mono (h s (by simp)) (star_mono fun t ht => h t (by simp [ht]))

theorem contents_mono {w v : W} {st st' : St W C} (htab : st'.tab = st.tab)
    (h : ∀ s i c f, st.get s = some i → i.stage = .stored c f → interp c w f ⊢ interp c v f) :
    contents interp w st ⊢ contents interp v st' := by
  unfold contents
  have hg : st'.get = st.get := by funext t; simp [St.get, htab]
  rw [htab, hg]
  refine star_mono fun s _ => ?_
  rcases hs : st.get s with _ | i
  · exact .rfl
  · simp only [cont]
    split
    · next c f hst => exact h s i c f hs hst
    · exact .rfl

omit [IWorld W] [Codes W C] in
theorem mem_of_lookup {l : List (Slot × Isl C)} {s : Slot} {i : Isl C} (h : l.lookup s = some i) :
    s ∈ l.map (·.1) := by
  induction l with
  | nil => simp at h
  | cons x l ih =>
    obtain ⟨x, j⟩ := x
    by_cases hx : s = x
    · simp [hx]
    · simp only [List.lookup, beq_false_of_ne hx] at h; simp [ih h]

theorem contents_upd {w : W} {st st' : St W C} {s : Slot} {i i' : Isl C} (hP : Part st)
    (hi : st.get s = some i) (htab : st'.tab = (st.set s i').tab) :
    contents interp w st ∗ cont interp w (some i') ⊢ contents interp w st' ∗ cont interp w (some i) := by
  unfold contents
  have hk : st'.tab.map (·.1) = st.tab.map (·.1) := by rw [htab, St.set_fst]
  rw [hk]
  have hs : s ∈ st.tab.map (·.1) := mem_of_lookup hi
  have h := star_swap (Φ := fun t => cont interp w (st.get t)) (Ψ := fun t => cont interp w (st'.get t))
    hs hP.nodup (fun t _ ht => by rw [St.get_upd hi htab, ite_eq_right ht])
  rw [St.get_upd hi htab, ite_eq_left rfl, hi] at h
  exact h

theorem contents_lend {w : W} {st : St W C} {a : Atom} {c₁ c p : C} {f : Finset (End C)}
    (hnone : st.get ⟨a, st.next⟩ = none) :
    interp c₁ w f ∗ contents interp w st ⊢ contents interp w (st.lend a c₁ c p f) := by
  unfold contents
  have hk : (st.lend a c₁ c p f).tab.map (·.1) = ⟨a, st.next⟩ :: st.tab.map (·.1) := rfl
  rw [hk]
  simp only [star]
  rw [St.get_lend, ite_eq_left rfl]
  refine sep_mono .rfl (.of_eq (star_congr fun t ht => ?_))
  have hne : t ≠ ⟨a, st.next⟩ := fun e => lookup_none_not_mem hnone (e ▸ ht)
  rw [St.get_lend, ite_eq_right hne]

/-! The gate across a transition. -/

/-! `kill` and `constrain`. -/

variable [Laws W C]

/-! The reader's invariant across a step. -/

/-! Grades of tokens. -/

/-! `lend`. -/

theorem tok2_atG {G : IProp GF} {e₁ e₂ : End C} (h : e₁ ≠ e₂) :
    G ⊢ (iprop(tok e₁ G ∗ tok e₂ emp) : LPropI GF C) {e₁, e₂} :=
  sep_emp.2.trans <| (sep_mono (and_intro (pure_intro rfl) .rfl) (and_intro (pure_intro rfl) .rfl)).trans
    (sep_intro_at (P := tok e₁ G) (Q := tok e₂ emp) (by ext; simp) (by simpa using h))

/-! Facts read off a held end. -/

theorem key_facts {st : St W C} (hI : Inv st) {s : Slot} {m : Mode} {c p : C} (hk : End.key s m c p ∈ st.O)
    (hal : ¬ dead st.w s.atom) :
    ∃ i c₀ f, st.get s = some i ∧ i.keyEnd s = .key s m c p ∧ i.kind = .key m ∧ i.code = c ∧ i.prom = p ∧
      i.stage = .stored c₀ f ∧ i.keyed := by
  obtain ⟨i, hi, hkd, he, hop⟩ := hI.part.key_agree s m c p (.inl hk)
  have hk' : i.kind = .key m ∧ i.code = c ∧ i.prom = p := by
    unfold Isl.keyEnd at he
    rcases hk : i.kind with (_ | _ | _) | _ <;> rw [hk] at he <;> simp_all
  rcases hs : i.stage with ⟨c₀, f⟩ | _ | ⟨c₀, f⟩ | _
  · exact ⟨i, c₀, f, hi, he, hk'.1, hk'.2.1, hk'.2.2, hs, hkd⟩
  · exact absurd hs hop
  · rcases reading_entry hI hi hs with ⟨h, -⟩ | ⟨⟨x, hx⟩, -⟩ | ⟨-, hd⟩
    · rw [hk'.1] at h; cases h
    · rw [he] at hx; exact absurd hk (hI.part.disjO _ x hx)
    · exact absurd hd hal
  · exact absurd ((hI.live s i hi).1 hs (.inl hkd)) hal

/-! `put` at a key: a new content goes in, a key at its code comes out. -/

/-! The sealed state. -/

omit [Laws W C] in
theorem inv_empty (w : W) {L : Slot → C → Prop} : InvLog (⟨w, ∅, [], [], 1, []⟩ : St W C) L := by
  have hg : ∀ s, (⟨w, ∅, [], [], 1, []⟩ : St W C).get s = none := fun _ => rfl
  have hl : ∀ e, ¬ (⟨w, ∅, [], [], 1, []⟩ : St W C).Loc e := by
    rintro e (h | ⟨s, i, hi, -⟩)
    · simp at h
    · rw [hg] at hi; cases hi
  have hn : ∀ s (i : Isl C), (⟨w, ∅, [], [], 1, []⟩ : St W C).get s = some i → False :=
    fun s i h => by rw [hg] at h; cases h
  have hf : ∀ e s, ¬ (⟨w, ∅, [], [], 1, []⟩ : St W C).InFp e s := fun e s ⟨i, h, _⟩ => hn s i h
  refine ⟨⟨(by simp), ⟨Nat.one_pos, fun s h => absurd (hg s) h⟩, fun e s h => absurd h (hf e s),
    fun e s _ h => absurd h (hf e s), fun _ _ _ _ h => absurd h (hl _),
    fun _ _ h => absurd h (hl _), fun s i h => (hn s i h).elim,
    fun _ _ h => absurd h (hl _), fun s => ⟨(by simp [hg]), fun t h => hf _ t h⟩,
    fun s i h => (hn s i h).elim, fun s i h => (hn s i h).elim,
    fun _ _ h => (by simp at h), fun s i h => (hn s i h).elim, fun s i h => (hn s i h).elim⟩,
    fun s i _ _ h => (hn s i h).elim, ⟨fun s => ⟨_, fun t ⟨i, h, _⟩ => (hn t i h).elim⟩⟩,
    fun s i h => (hn s i h).elim, fun s i h => (hn s i h).elim, ⟨.nil, List.nodup_nil, fun y h => by simp at h, fun s i h => (hn s i h).elim⟩,
    fun s i h => (hn s i h).elim, fun s i _ _ h => (hn s i h).elim⟩

end BorrowCheck.BL.Islands2
