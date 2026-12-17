module

public import BorrowCheck.BL.Logic.RegIFz

@[expose] public section

/-! Opening a certified island for reading. The lock of the island, read in the table, is a route from a shown root
    (`RouteW`, `locked_route`); every node of it is certified at once, the root is pushed (`root_reg`, a read driven by
    the root of the lock, not by a view), then one hop per edge (`route_walk`, through `push_reg`'s targets); a node
    already on the ticket is reused. The certified content is read with exactly the certified ends. -/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace BorrowCheck.BL.Islands2

open Iris Iris.BI Iris.Std Graded
open Islands (IWorld)
open Islands.IWorld (dead)

variable {W C : Type} [IWorld W] [Codes W C] [DecidableEq C]

/-! The route of a lock, in the table. -/

/-- A route to a node, last node first, from the root `r`: each node is entered from the next through a key, a show
    key or the claim of an ended island found in its content. -/
inductive RouteW (w : W) (r : Seat.Cert C) : List (Seat.Cert C) → Prop
  | root : r.2.1 = {r.1.atom} → RouteW w r [r]
  | key {s : Slot} {u : Finset Atom} {cs : C} {fs : Finset (End C)} {L : List (Seat.Cert C)} {t : Slot} {c : C}
      {f : Finset (End C)} {m : Mode} {k p : C} :
      RouteW w r ((s, u, cs, fs) :: L) → End.key t m k p ∈ fs →
      RouteW w r ((t, insert t.atom u, c, f) :: (s, u, cs, fs) :: L)
  | shown {s : Slot} {u : Finset Atom} {cs : C} {fs : Finset (End C)} {L : List (Seat.Cert C)} {t : Slot} {c : C}
      {f : Finset (End C)} {k : C} :
      RouteW w r ((s, u, cs, fs) :: L) → End.show t k ∈ fs → RouteW w r ((t, u, c, f) :: (s, u, cs, fs) :: L)
  | claim {s : Slot} {u : Finset Atom} {cs : C} {fs : Finset (End C)} {L : List (Seat.Cert C)} {t : Slot} {c : C}
      {f : Finset (End C)} {p : C} :
      RouteW w r ((s, u, cs, fs) :: L) → End.claim t p ∈ fs → dead w t.atom →
      RouteW w r ((t, u, c, f) :: (s, u, cs, fs) :: L)

/-- Every node is in place with its content and locked until its deadline. -/
def CertsOK (st : St W C) (L : List (Seat.Cert C)) : Prop :=
  ∀ x ∈ L, ∃ i, st.get x.1 = some i ∧ Seat.HS i x.2.2.1 x.2.2.2 ∧ Seat.Locked st x.1 x.2.1

/-- The root is a shown island in place with its content. -/
def RootOK (st : St W C) (r : Seat.Cert C) : Prop :=
  ∃ i, st.get r.1 = some i ∧ i.kind = .show ∧ Seat.HS i r.2.2.1 r.2.2.2

theorem hs_eq {i : Isl C} {c c' : C} {f f' : Finset (End C)} (h : Seat.HS i c f) (h' : Seat.HS i c' f') :
    c' = c ∧ f' = f := by
  rcases h with h | h <;> rcases h' with h' | h' <;> rw [h] at h' <;> cases h' <;> exact ⟨rfl, rfl⟩

theorem locked_route {st : St W C} {t : Slot} {u : Finset Atom} (hl : Seat.Locked st t u) :
    ∀ {i : Isl C} {c : C} {f : Finset (End C)}, st.get t = some i → Seat.HS i c f →
      ∃ r L, RouteW st.w r ((t, u, c, f) :: L) ∧ CertsOK st ((t, u, c, f) :: L) ∧ RootOK st r := by
  induction hl with
  | @root t i c f hi hk hc =>
    intro i' c' f' hi' hc'
    rw [hi] at hi'; cases hi'
    refine ⟨(t, {t.atom}, c', f'), [], .root rfl, fun x hx => ?_, ⟨i, hi, hk, hc'⟩⟩
    rw [List.mem_singleton] at hx; subst hx
    exact ⟨i, hi, hc', .root hi hk hc⟩
  | @key s t i j c f u m hl hi hc hj hk hkf ih =>
    intro j' c' f' hj' hc'
    rw [hj] at hj'; cases hj'
    obtain ⟨r, L, hR, hC, hr⟩ := ih hi hc
    have he : End.key t m j.code j.prom ∈ f := by simpa [Isl.keyEnd, hk] using hkf
    refine ⟨r, (s, u, c, f) :: L, .key hR he, fun x hx => ?_, hr⟩
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨j, hj, hc', .key hl hi hc hj hk hkf⟩
    · exact hC x hx
  | @shown s t i j c f u hl hi hc hj hk hkf ih =>
    intro j' c' f' hj' hc'
    rw [hj] at hj'; cases hj'
    obtain ⟨r, L, hR, hC, hr⟩ := ih hi hc
    have he : End.show t j.code ∈ f := by simpa [Isl.keyEnd, hk] using hkf
    refine ⟨r, (s, u, c, f) :: L, .shown hR he, fun x hx => ?_, hr⟩
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨j, hj, hc', .shown hl hi hc hj hk hkf⟩
    · exact hC x hx
  | @claim s t i c f u p hl hi hc hp hd ih =>
    intro j' c' f' hj' hc'
    obtain ⟨r, L, hR, hC, hr⟩ := ih hi hc
    refine ⟨r, (s, u, c, f) :: L, .claim hR hp hd, fun x hx => ?_, hr⟩
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨j', hj', hc', .claim hl hi hc hp hd⟩
    · exact hC x hx

theorem route_sub {w : W} {r : Seat.Cert C} {L : List (Seat.Cert C)} (hR : RouteW w r L) :
    ∀ x ∈ L, ∀ y ∈ L.head?, x.2.1 ⊆ y.2.1 := by
  induction hR with
  | root => intro x hx y hy; simp at hx hy; subst hx; subst hy; exact subset_rfl
  | @key s u cs fs L t c f m k p _ _ ih =>
    intro x hx y hy
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy; subst hy
    rcases List.mem_cons.1 hx with rfl | hx
    · exact subset_rfl
    · exact (ih x hx (s, u, cs, fs) rfl).trans (Finset.subset_insert _ _)
  | @shown s u cs fs L t c f k _ _ ih =>
    intro x hx y hy
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy; subst hy
    rcases List.mem_cons.1 hx with rfl | hx
    · exact subset_rfl
    · exact ih x hx (s, u, cs, fs) rfl
  | @claim s u cs fs L t c f p _ _ _ ih =>
    intro x hx y hy
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy; subst hy
    rcases List.mem_cons.1 hx with rfl | hx
    · exact subset_rfl
    · exact ih x hx (s, u, cs, fs) rfl

theorem route_root_mem {w : W} {r : Seat.Cert C} {L : List (Seat.Cert C)} (hR : RouteW w r L) : r ∈ L := by
  induction hR with
  | root => simp
  | key _ _ ih => exact List.mem_cons_of_mem _ ih
  | shown _ _ ih => exact List.mem_cons_of_mem _ ih
  | claim _ _ _ ih => exact List.mem_cons_of_mem _ ih

theorem route_root_atom {w : W} {r : Seat.Cert C} {L : List (Seat.Cert C)} (hR : RouteW w r L) : r.2.1 = {r.1.atom} := by
  induction hR with
  | root h => exact h
  | key _ _ ih => exact ih
  | shown _ _ ih => exact ih
  | claim _ _ _ ih => exact ih

/-! The certificates of a route. -/

variable {GF : BundledGFunctors} [RegG GF W C] [RegX GF W C] {interp : C → W → LPropI GF C}

variable [Laws W C]

omit [Laws W C] in
theorem readsI_readsL {w : W} : ∀ θ : List (Slot × Pin W C),
    (embed (readsI interp w θ) : LPropI GF C) ⊢ readsL interp w θ
  | [] => by simp only [readsI, readsL, Graded.embed_emp]; exact .rfl
  | (_, p) :: L => by
    simp only [readsI, readsL]
    exact embed_sep.1.trans (sep_mono_right (readsI_readsL L))

end BorrowCheck.BL.Islands2
