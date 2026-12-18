module

public import BorrowCheck.BL.Sem.NarrowPPureLoc
public import BorrowCheck.BL.Spec.HerInvert

@[expose] public noncomputable section

/-! The owner's narrowing at `LeHf` (`narrowH`, `narrowH_keys`, `narrowH_show`) on the walks and stack conditions of
    `NarrowPPureLoc`: four layer facts per layer, the frozen one `NFz` in place of the reader's. -/

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false

namespace BorrowCheck.BL

open BorrowCheck.BC FromBC
open Worlds (dead dead_mono)

section Order

variable {W A K B : Type} [Worlds W A] [Leaf K B] [LeafLe W K]

def NPayH (w : W) (x U U' : Share A K B) : Prop :=
  ∀ v, w ≤ v → ∀ π k C P, (π, k, (C, P)) ∈ x.duesP (dead v) → ∀ C' P', (π, k, (C', P')) ∈ U.duesP (dead v) →
    v ⊩ C ≤ₕ C' → v ⊩ P' ≤ₕ P →
      v ⊩ C ≤ₕ P ∨ ∃ C'' P'', (π, k, (C'', P'')) ∈ U'.duesP (dead v) ∧ v ⊩ C ≤ₕ C'' ∧ v ⊩ P'' ≤ₕ P

def NHdH (w : W) (x U U' : Share A K B) : Prop :=
  ∀ v, w ≤ v → v ⊩ x ≤ₕ U → (x.hd (dead v)).Match LeHf v (U'.hd (dead v))

def NFz (w : W) (x U U' : Share A K B) : Prop := ∀ v, w ≤ v → LeF LeHf v x U → LeF LeHf v x U'

def NFullH (w : W) (x U U' : Share A K B) : Prop := ∀ v, w ≤ v → v ⊩ x ≤ₕ U → v ⊩ x ≤ₕ U'

variable {w : W}

theorem NPayH.pays {v : W} {x U U' : Share A K B} (hT : NPayH w x U U') (hv : w ≤ v) (h : PayCl LeHf v x U) :
    PayCl LeHf v x U' := fun u hu π k C P hm =>
  (h u hu π k C P hm).elim .inl fun ⟨C', P', hm', h1, h2⟩ => hT u (hv.trans hu) π k C P hm C' P' hm' h1 h2

theorem NFullH.of {x U U' : Share A K B} (hT : NPayH w x U U') (hH : NHdH w x U U') (hZ : NFz w x U U') :
    NFullH w x U U' := fun v hv h =>
  leHf_iff.2 ⟨fun t ht => ⟨hH t (hv.trans ht) (leHf_mono h ht), leF_iff.1 (hZ v hv (leHf_leF h)) t ht⟩,
    hT.pays hv (leHf_iff.1 h).2⟩

theorem leF_transfer {X : Rel W A K B} {σ σ' τ τ' : Share A K B}
    (hr : ∀ v, w ≤ v → σ'.hdR (dead v) = σ.hdR (dead v) ∧ τ'.hdR (dead v) = τ.hdR (dead v))
    (h : LeF X w σ τ) : LeF X w σ' τ' :=
  leF_iff.2 fun v hv => by rw [(hr v hv).1, (hr v hv).2]; exact leF_iff.1 h v hv

section Prefix

variable {σ U U' : Share A K B}

theorem NPayH.pin {y : Nat} (h : NPayH w σ U U') : NPayH w (.pin y σ) U U' :=
  fun v hv π k C P hm => h v hv π k C P (Share.mem_duesP_pin.1 hm)

theorem NPayH.lend {a : A} (h : NPayH w σ U U') : NPayH w (.life .show a σ) U U' :=
  fun v hv π k C P hm => h v hv π k C P ((Share.mem_duesP_life (by simp)).1 hm)

theorem NPayH.cont {C P₁ : Share A K B} {e : A} (hW : ∀ v, w ≤ v → v ⊩ C ≤ₕ P₁ ∧ C.FundedH v)
    (h : NPayH w σ U U') : NPayH w (.life (.edit C P₁) e σ) U U' := by
  intro v hv π k X Y hm X' Y' hm' h1 h2
  cases hm with
  | cont hm => exact h v hv π k X Y hm X' Y' hm' h1 h2
  | here => exact .inl (hW v hv).1
  | hereTop => exact .inl (leHf_none_iff.2 ⟨rfl, (hW v hv).2⟩)
  | content hm => exact .inl ((hW v hv).2 v le_rfl _ _ _ _ hm)

theorem NHdH.pin {y : Nat} (h : NHdH w σ U U') : NHdH w (.pin y σ) U U' := fun v hv hl => by
  rw [Share.hd_pin]; exact h v hv (leHf_trans leHf_pin hl)

theorem NHdH.cont {C P₁ : Share A K B} {e : A} (he : dead w e) (h : NHdH w σ U U') :
    NHdH w (.life (.edit C P₁) e σ) U U' := fun v hv hl => by
  rw [Share.hd_dead (dead_mono hv he)]
  exact h v hv (leHf_trans (leHf_edit_dead (dead_mono hv he) (leHf_refl v σ)) hl)

theorem NFz.pin {y : Nat} (h : NFz w σ U U') : NFz w (.pin y σ) U U' := fun v hv h' =>
  leF_transfer (fun _ _ => ⟨Share.hdR_pin, rfl⟩)
    (h v hv (leF_transfer (fun _ _ => ⟨Share.hdR_pin.symm, rfl⟩) h'))

theorem NFz.lend {a : A} (h : NFz w σ U U') : NFz w (.life .show a σ) U U' := fun v hv h' =>
  leF_show_left.2 (h v hv (leF_show_left.1 h'))

theorem NFz.cont {C P₁ : Share A K B} {e : A} (he : dead w e) (h : NFz w σ U U') :
    NFz w (.life (.edit C P₁) e σ) U U' := fun v hv h' =>
  leF_transfer (fun _ hu => ⟨Share.hdR_dead (dead_mono (hv.trans hu) he), rfl⟩)
    (h v hv (leF_transfer (fun _ hu => ⟨(Share.hdR_dead (dead_mono (hv.trans hu) he)).symm, rfl⟩) h'))

end Prefix

section Core

theorem NPayH.tuple {ys Us : List (Share A K B)} {i : Nat} {u u' : Share A K B} (hi : i < ys.length)
    (hu : Us[i]? = some u) (h : NPayH w ys[i] u u') : NPayH w (.tuple ys) (.tuple Us) (.tuple (Us.set i u')) := by
  intro v hv π k C P hm C' P' hm' h1 h2
  obtain ⟨hlt, -⟩ := List.getElem?_eq_some_iff.1 hu
  cases hm with
  | @tuple _ j σ π₀ _ _ hj hm =>
    cases hm' with
    | tuple hj' hm' =>
      by_cases e : j = i
      · subst e
        rw [List.getElem?_eq_getElem hi, Option.some.injEq] at hj; subst hj
        rw [hu, Option.some.injEq] at hj'; subst hj'
        rcases h v hv π₀ k C P hm C' P' hm' h1 h2 with h | ⟨C'', P'', hm'', h1', h2'⟩
        · exact .inl h
        · exact .inr ⟨C'', P'', .tuple (List.getElem?_set_self hlt) hm'', h1', h2'⟩
      · exact .inr ⟨C', P', .tuple (by rw [List.getElem?_set_ne (Ne.symm e)]; exact hj') hm', h1, h2⟩

theorem NPayH.con {b : B} {n j : Nat} {ys us : List (Share A K B)} {u u' : Share A K B} (hj : j < ys.length)
    (hu : us[j]? = some u) (h : NPayH w ys[j] u u') :
    NPayH w (.variant b [(n, ys)]) (.variant b [(n, us)]) (.variant b [(n, us.set j u')]) := by
  intro v hv π k C P hm C' P' hm' h1 h2
  obtain ⟨hlt, -⟩ := List.getElem?_eq_some_iff.1 hu
  cases hm with
  | @variant _ _ n₀ σs j₀ σ π₀ _ _ ha hj₀ hm =>
    cases hm' with
    | variant ha' hj' hm' =>
      rw [List.mem_singleton, Prod.mk.injEq] at ha ha'
      obtain ⟨rfl, rfl⟩ := ha
      obtain ⟨-, rfl⟩ := ha'
      by_cases e : j₀ = j
      · subst e
        rw [List.getElem?_eq_getElem hj, Option.some.injEq] at hj₀; subst hj₀
        rw [hu, Option.some.injEq] at hj'; subst hj'
        rcases h v hv π₀ k C P hm C' P' hm' h1 h2 with h | ⟨C'', P'', hm'', h1', h2'⟩
        · exact .inl h
        · exact .inr ⟨C'', P'', .variant (List.mem_singleton_self _) (List.getElem?_set_self hlt) hm'', h1', h2'⟩
      · exact .inr ⟨C', P', .variant (List.mem_singleton_self _)
          (by rw [List.getElem?_set_ne (Ne.symm e)]; exact hj') hm', h1, h2⟩

theorem NPayH.ptr {b : B} {y u u' : Share A K B} (h : NPayH w y u u') :
    NPayH w (.ptr b y) (.ptr b u) (.ptr b u') := by
  intro v hv π k C P hm C' P' hm' h1 h2
  cases hm with
  | ptr hm =>
    cases hm' with
    | ptr hm' =>
      rcases h v hv _ k C P hm C' P' hm' h1 h2 with h | ⟨C'', P'', hm'', h1', h2'⟩
      · exact .inl h
      · exact .inr ⟨C'', P'', .ptr hm'', h1', h2'⟩

theorem NPayH.loan {x u u' : Share A K B} {m : A} (h : NPayH w x u u') :
    NPayH w x (.life .none m u) (.life .none m u') := by
  intro v hv π k C P hm C' P' hm' h1 h2
  cases hm' with
  | cont hm' =>
    rcases h v hv π k C P hm C' P' hm' h1 h2 with h | ⟨C'', P'', hm'', h1', h2'⟩
    · exact .inl h
    · exact .inr ⟨C'', P'', .cont hm'', h1', h2'⟩

theorem NHdH.tuple {ys Us : List (Share A K B)} {i : Nat} {u u' : Share A K B} (hi : i < ys.length)
    (hu : Us[i]? = some u) (hF : NFullH w ys[i] u u') :
    NHdH w (.tuple ys) (.tuple Us) (.tuple (Us.set i u')) := fun v hv h => by
  have hf := leHf_tuple_tuple h
  obtain ⟨_, hUi⟩ := List.getElem?_eq_some_iff.1 hu
  have := (List.forall₂_iff_get.1 hf).2 i hi (by rw [← (List.forall₂_iff_get.1 hf).1]; exact hi)
  simp only [List.get_eq_getElem] at this
  rw [hUi] at this
  exact (Head.match_tuple' rfl).2 ⟨_, rfl, forall₂_set_of hf hi (hF v hv this)⟩

theorem NHdH.con {b : B} {n j : Nat} {ys us : List (Share A K B)} {u u' : Share A K B} (hj : j < ys.length)
    (hu : us[j]? = some u) (hF : NFullH w ys[j] u u') :
    NHdH w (.variant b [(n, ys)]) (.variant b [(n, us)]) (.variant b [(n, us.set j u')]) := fun v hv h => by
  obtain ⟨-, τs, hm, hf⟩ := con_leHf_variant_iff.1 h
  rw [List.mem_singleton, Prod.mk.injEq] at hm
  obtain ⟨-, rfl⟩ := hm
  obtain ⟨_, hUj⟩ := List.getElem?_eq_some_iff.1 hu
  have := (List.forall₂_iff_get.1 hf).2 j hj (by rw [← (List.forall₂_iff_get.1 hf).1]; exact hj)
  simp only [List.get_eq_getElem] at this
  rw [hUj] at this
  exact ((leHf_iff.1 (leHf_con (t := b) (n := n) (forall₂_set_of hf hj (hF v hv this)))).1 v le_rfl).1

theorem NHdH.ptr {b : B} {y u u' : Share A K B} (hp : u'.pinOf = u.pinOf) (hs : ∀ d, u'.silent d = u.silent d)
    (hl : u'.layout = u.layout) (hF : NFullH w y u u') : NHdH w (.ptr b y) (.ptr b u) (.ptr b u') :=
  fun v hv h => by
  have m := ((leHf_iff.1 h).1 v le_rfl).1
  simp only [Share.hd_ptr] at m ⊢
  rw [Head.match_ptr] at m ⊢
  rcases m with ⟨σ, e, hpn, m⟩ | ⟨hk, hpn, hc, hsl, hL⟩ | ⟨L, e, -⟩
  · cases e
    refine .inl ⟨y, rfl, by rw [hp]; exact hpn, ?_⟩
    rcases m with m | ⟨hk, hsl, hL⟩
    · exact .inl (hF v hv m)
    · exact .inr ⟨hk, by rw [hs]; exact hsl, by rw [hl]; exact hL⟩
  · exact .inr (.inl ⟨hk, by rw [hp]; exact hpn, hc, by rw [hs]; exact hsl, by rw [hl]; exact hL⟩)
  · cases e

theorem NHdH.loan {x u u' : Share A K B} {m : A} (hl : u'.layout = u.layout) (h : NHdH w x u u') :
    NHdH w x (.life .none m u) (.life .none m u') := fun v hv hp => by
  cases hm : dead v m
  · have mt := ((leHf_iff.1 hp).1 v le_rfl).1
    rw [Share.hd_alive hm] at mt ⊢
    simp only [Access.head, Head.match_none] at mt ⊢
    rw [hl]; exact mt
  · rw [Share.hd_dead hm]; exact h v hv ((leHf_loan_dead hm).1 hp)

theorem NFz.tuple {ys Us : List (Share A K B)} {i : Nat} {u u' : Share A K B} (hi : i < ys.length)
    (hu : Us[i]? = some u) (h : NFz w ys[i] u u') : NFz w (.tuple ys) (.tuple Us) (.tuple (Us.set i u')) :=
  fun v hv h' => leF_iff.2 fun t ht => by
  have m := leF_iff.1 h' t ht
  simp only [Share.hdR] at m ⊢
  rcases m with ⟨hh, -⟩ | hf
  · simp [Head.hollow] at hh
  simp only [Head.MatchSfQ] at hf
  obtain ⟨_, hUi⟩ := List.getElem?_eq_some_iff.1 hu
  have := (List.forall₂_iff_get.1 hf).2 i hi (by rw [← (List.forall₂_iff_get.1 hf).1]; exact hi)
  simp only [List.get_eq_getElem] at this
  rw [hUi] at this
  exact .inr (forall₂_set_of hf hi (h t (hv.trans ht) this))

theorem NFz.con {b : B} {n j : Nat} {ys us : List (Share A K B)} {u u' : Share A K B} (hj : j < ys.length)
    (hu : us[j]? = some u) (h : NFz w ys[j] u u') :
    NFz w (.variant b [(n, ys)]) (.variant b [(n, us)]) (.variant b [(n, us.set j u')]) :=
  fun v hv h' => leF_iff.2 fun t ht => by
  have m := leF_iff.1 h' t ht
  rw [Share.hdR_variant (by simp), Share.hdR_variant (by simp)] at m
  rw [Share.hdR_variant (by simp), Share.hdR_variant (by simp)]
  rcases m with ⟨hh, -⟩ | m
  · simp [Head.hollow] at hh
  obtain ⟨-, hall⟩ := m
  obtain ⟨a', ha', -, hf⟩ := hall _ (List.mem_singleton_self _)
  rw [List.mem_singleton] at ha'
  subst ha'
  simp only at hf
  obtain ⟨_, hUj⟩ := List.getElem?_eq_some_iff.1 hu
  have := (List.forall₂_iff_get.1 hf).2 j hj (by rw [← (List.forall₂_iff_get.1 hf).1]; exact hj)
  simp only [List.get_eq_getElem] at this
  rw [hUj] at this
  refine .inr ⟨rfl, fun a ha => ?_⟩
  rw [List.mem_singleton] at ha; subst ha
  exact ⟨_, List.mem_singleton_self _, rfl, forall₂_set_of hf hj (h t (hv.trans ht) this)⟩

theorem NFz.ptr {b : B} {y u u' : Share A K B} (hp : u'.pinOf = u.pinOf) (hh : ∀ d, u'.hollow d = u.hollow d)
    (hl : u'.layout = u.layout) (h : NFz w y u u') : NFz w (.ptr b y) (.ptr b u) (.ptr b u') :=
  fun v hv h' => leF_iff.2 fun t ht => by
  have m := leF_iff.1 h' t ht
  simp only [Share.hdR] at m ⊢
  rcases m with ⟨hh', hL⟩ | m
  · left
    simp only [Head.hollow, Head.layout] at hh' hL ⊢
    rw [hp, hh, hl]; exact ⟨hh', hL⟩
  · right
    simp only [Head.MatchSfQ] at m ⊢
    obtain ⟨e, hpn, m⟩ := m
    refine ⟨e, by rw [hp]; exact hpn, ?_⟩
    rcases m with m | ⟨hk, hho, hL⟩
    · exact .inl (h t (hv.trans ht) m)
    · exact .inr ⟨hk, by rw [hh]; exact hho, by rw [hl]; exact hL⟩

theorem NFz.loan {x u u' : Share A K B} {m : A} (hl : u'.layout = u.layout) (h : NFz w x u u') :
    NFz w x (.life .none m u) (.life .none m u') := fun v hv h' => leF_iff.2 fun t ht => by
  cases hm : dead t m
  · have e : ∀ z : Share A K B, (Share.life .none m z).hdR (dead t) = .none z.layout := fun z => by
      rw [Share.hdR_life (by simp)]; simp [hm]
    have g := leF_iff.1 h' t ht
    rw [e] at g ⊢
    rw [hl]; exact g
  · have g : LeF LeHf t x u := leF_transfer (fun s hs => ⟨rfl, (Share.hdR_dead (dead_mono hs hm)).symm⟩)
      (leF_mono h' ht)
    have g' := leF_iff.1 (h t (hv.trans ht) g) t le_rfl
    rwa [Share.hdR_dead hm]

theorem Head.matchSf_edit_iff {Q X Y : Rel W A K B} {v : W} {h : Head A K B} {C' P' σ' : Share A K B} {a' : A}
    {L' : Layout B} :
    h.MatchSfQ Q X Y v (.edit C' P' a' σ' L') ↔ (∃ C P a σ, h = .edit C P a σ L' ∧ Y v C C' ∧ P.layout = P'.layout ∧
      Y v σ σ' ∧ (∀ u, v ≤ u → dead u a → dead u a') ∧ X v P' P ∧ (∀ u, v ≤ u → dead u a → X u C C') ∧
      Q v σ σ') ∨
      ∃ L, h = .absurd L ∧ L = L' := by
  cases h <;> simp [Head.MatchSfQ, Head.layout]; aesop

end Core

end Order

section Decl

variable [Adts] {D : DeclCtx} [AdtsDecls D] {T : String} {T_d : TypeDecl} {αs : List (Option Lifetime)} {τs : List Ty}
  {ι : Interp CAtom} {W : Type} [Worlds W CAtom]

variable (hD : D.WellFormed) (hd : D.HasTypeDecl T T_d) (hlen : τs.length = T_d.typeVars.length)
include hD hd hlen

private theorem unfoldEx_alt0_eq_ctor {k : Nat} {alt : NomAlt CAtom BCK Shape} (h0 : alt.exCount = 0)
    (hmem : alt ∈ Leaf.unfoldEx (Shape.adt T (τs.map ι.shapeOf)) (BCLeaf.args (ι.argSks τs))
      (ι.lft none :: αs.map ι.lft ++ ι.argAtoms τs) (τs.map (shareIn ι)))
    (htag : alt.tag = k) :
    shareIn ι (ctorTy T_d T αs τs k) = .con (.adt T (τs.map ι.shapeOf)) k (alt.inst0 h0) := by
  rw [unfoldEx_shareIn_adt hd] at hmem
  obtain ⟨i, hi, heq⟩ := List.mem_iff_getElem.1 hmem
  have hi' : i < T_d.constructors.length := by simpa [declAltsEx] using hi
  have hge := declAltsEx_getElem T_d (τs.map ι.shapeOf) (ι.argSks τs) (ι.lft none)
    (αs.map ι.lft ++ ι.argAtoms τs) (τs.map (shareIn ι)) hi'
  rw [hge] at heq
  have hin : i = k := by rw [← htag, ← heq]
  subst hin
  have hc : T_d.constructors[i] = T_d.ctor i := by simp [TypeDecl.ctor, List.getElem?_eq_getElem hi']
  have h0' : T_d.constructors[i].exists.length = 0 := by rw [← h0, ← heq]
  have hex0 : T_d.ctorExists i = [] := by
    simp only [TypeDecl.ctorExists, ← hc]
    exact List.eq_nil_of_length_eq_zero h0'
  obtain ⟨alt', h0'', halt', htag', hinst'⟩ := unfoldEx_shareIn_adt_inst0 (ι := ι) hD hd hi' hlen hex0
  rw [unfoldEx_shareIn_adt hd] at halt'
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 halt'
  have hj' : j < T_d.constructors.length := by simpa [declAltsEx] using hj
  have hge' := declAltsEx_getElem T_d (τs.map ι.shapeOf) (ι.argSks τs) (ι.lft none)
    (αs.map ι.lft ++ ι.argAtoms τs) (τs.map (shareIn ι)) hj'
  have hji : j = i := by rw [← htag', hge']
  subst hji
  have heq' : alt = (declAltsEx T_d (τs.map ι.shapeOf) (ι.argSks τs) (ι.lft none)
      (αs.map ι.lft ++ ι.argAtoms τs) (τs.map (shareIn ι)))[j]'hj := by
    rw [hge']; exact heq.symm
  subst heq'
  rw [hinst', ctorTy, shareIn_cons, List.map_map]; rfl

theorem npayH_adt {w : W} {b : Shape} {k : Nat} {xs : List (Share CAtom BCK Shape)} :
    NPayH w (.con b k xs) (shareIn ι (.adt T (αs.map LftVar.ofOpt) τs)) (shareIn ι (ctorTy T_d T αs τs k)) := by
  intro v hv π k₀ C P hm C' P' hm' h1 h2
  rw [shareIn_adt'] at hm'
  cases hm with
  | variant ha hj hm₀ =>
    cases hm' with
    | nom0 halt h0 hj' hm' =>
      rw [List.mem_singleton, Prod.mk.injEq] at ha
      obtain ⟨rfl, rfl⟩ := ha
      rw [unfoldEx_alt0_eq_ctor hD hd hlen h0 halt rfl]
      exact .inr ⟨C', P', .variant (List.mem_singleton_self _) hj' hm', h1, h2⟩

theorem con_leHf_adt {v : W} {b : Shape} {k : Nat} {xs : List (Share CAtom BCK Shape)}
    (h : v ⊩ .con b k xs ≤ₕ shareIn ι (.adt T (αs.map LftVar.ofOpt) τs)) :
    v ⊩ .con b k xs ≤ₕ shareIn ι (ctorTy T_d T αs τs k) := by
  rw [shareIn_adt'] at h
  have m := ((leHf_iff.1 h).1 v le_rfl).1
  simp only [Share.hd] at m
  cases eh : Leaf.unfoldEx (Shape.adt T (τs.map ι.shapeOf)) (BCLeaf.args (ι.argSks τs))
      (ι.lft none :: αs.map ι.lft ++ ι.argAtoms τs) (τs.map (shareIn ι)) with
  | nil => rw [eh] at m; simp [Head.ofNomAlts, Head.Match] at m
  | cons x xs' =>
    rw [eh] at m; simp only [Head.ofNomAlts] at m
    split_ifs at m with hz
    · obtain ⟨rfl, hv⟩ := m
      obtain ⟨a', ha', en, hf⟩ := hv (k, xs) (List.mem_singleton_self _)
      obtain ⟨alt, halt', h0, rfl⟩ := NomAlt.mem_toPlain_iff.1 ha'
      rw [unfoldEx_alt0_eq_ctor hD hd hlen h0 (eh ▸ halt') en.symm]
      exact leHf_con hf
    · obtain ⟨rfl, hv⟩ := m
      obtain ⟨alt, halt', en, h0, hf⟩ := hv (k, xs) (List.mem_singleton_self _)
      rw [unfoldEx_alt0_eq_ctor hD hd hlen h0 (eh ▸ halt') en.symm]
      exact leHf_con hf

theorem nhdH_adt {w : W} {b : Shape} {k : Nat} {xs : List (Share CAtom BCK Shape)} :
    NHdH w (.con b k xs) (shareIn ι (.adt T (αs.map LftVar.ofOpt) τs)) (shareIn ι (ctorTy T_d T αs τs k)) :=
  fun v _ h => ((leHf_iff.1 (con_leHf_adt hD hd hlen h)).1 v le_rfl).1

theorem nfz_adt {w : W} {b : Shape} {k : Nat} {xs : List (Share CAtom BCK Shape)} :
    NFz w (.con b k xs) (shareIn ι (.adt T (αs.map LftVar.ofOpt) τs)) (shareIn ι (ctorTy T_d T αs τs k)) :=
  fun v _ h => leF_iff.2 fun t ht => by
  have m := leF_iff.1 h t ht
  rw [shareIn_adt'] at m
  simp only [Share.hdR] at m
  cases eh : Leaf.unfoldEx (Shape.adt T (τs.map ι.shapeOf)) (BCLeaf.args (ι.argSks τs))
      (ι.lft none :: αs.map ι.lft ++ ι.argAtoms τs) (τs.map (shareIn ι)) with
  | nil =>
    rw [eh] at m
    rcases m with ⟨hh, -⟩ | m
    · simp [Head.ofNomAlts, Head.hollow] at hh
    · simp [Head.ofNomAlts, Head.MatchSfQ, Head.isAbsurd] at m
  | cons x xs' =>
    rw [eh] at m; simp only [Head.ofNomAlts] at m
    split_ifs at m with hz
    · rcases m with ⟨hh, -⟩ | m
      · simp [Head.hollow] at hh
      obtain ⟨rfl, hall⟩ := m
      obtain ⟨a', ha', en, hf⟩ := hall _ (List.mem_singleton_self _)
      obtain ⟨alt, halt', h0, rfl⟩ := NomAlt.mem_toPlain_iff.1 ha'
      rw [unfoldEx_alt0_eq_ctor hD hd hlen h0 (eh ▸ halt') en.symm]
      exact .inr ⟨rfl, fun a ha => by
        rw [List.mem_singleton] at ha; subst ha; exact ⟨_, List.mem_singleton_self _, rfl, hf⟩⟩
    · rcases m with ⟨hh, -⟩ | m
      · simp [Head.hollow] at hh
      obtain ⟨rfl, hall⟩ := m
      obtain ⟨alt, halt', en, h0, hf⟩ := hall _ (List.mem_singleton_self _)
      rw [unfoldEx_alt0_eq_ctor hD hd hlen h0 (eh ▸ halt') en.symm]
      exact .inr ⟨rfl, fun a ha => by
        rw [List.mem_singleton] at ha; subst ha; exact ⟨_, List.mem_singleton_self _, rfl, hf⟩⟩

end Decl

section Variants

variable [Adts] {T : String} {τs : List Ty} {V : List (Option (List Ty))}
  {ι : Interp CAtom} {W : Type} [Worlds W CAtom]

/-- Constructor type chosen from a variant set at tag `k` (totalised with `[]` off the domain). -/
abbrev variantsCtorTy (T : String) (τs : List Ty) (V : List (Option (List Ty))) (k : Nat) : Ty :=
  .cons T k τs ((Variants.lookup V k).getD [])

theorem variants_layout {k : Nat} :
    (shareIn ι (variantsCtorTy T τs V k)).layout = (shareIn ι (.variants T τs V)).layout := by
  rw [shareIn_cons, shareIn_variants]; rfl

theorem variants_pinOf {k : Nat} :
    (shareIn ι (variantsCtorTy T τs V k)).pinOf = (shareIn ι (.variants T τs V)).pinOf := by
  rw [shareIn_cons, shareIn_variants]; rfl

theorem variants_silent {k : Nat} (d : CAtom → Bool) :
    (shareIn ι (variantsCtorTy T τs V k)).silent d = (shareIn ι (.variants T τs V)).silent d := by
  rw [shareIn_cons, shareIn_variants]; rfl

theorem variants_hollow {k : Nat} (d : CAtom → Bool) :
    (shareIn ι (variantsCtorTy T τs V k)).hollow d = (shareIn ι (.variants T τs V)).hollow d := by
  rw [shareIn_cons, shareIn_variants]; rfl

theorem variants_hd_closed (d : CAtom → Bool) :
    (∀ L, (shareIn ι (.variants T τs V)).hd d ≠ .none L) ∧
      ∀ T' L, (shareIn ι (.variants T τs V)).hd d ≠ .show T' L := by
  rw [shareIn_variants]
  generalize shareVariants ι.lft ι.args.shp ι.args.codeSk ι.args.codeAtoms ι.args.ty ι.sym 0 V = alts
  cases alts <;> simp [Share.hd]

theorem npayH_variants {w : W} {b : Shape} {k : Nat} {xs : List (Share CAtom BCK Shape)} :
    NPayH w (.con b k xs) (shareIn ι (.variants T τs V)) (shareIn ι (variantsCtorTy T τs V k)) := by
  intro v hv π k₀ C P hm C' P' hm' h1 h2
  rw [shareIn_variants] at hm'
  cases hm with
  | variant ha hj hm₀ =>
    cases hm' with
    | variant ha' hj' hm' =>
      rw [List.mem_singleton, Prod.mk.injEq] at ha
      obtain ⟨rfl, rfl⟩ := ha
      obtain ⟨υs, hlu, rfl⟩ := mem_shareVariants_iff.mp ha'
      rw [variantsCtorTy, hlu, Option.getD_some, shareIn_cons]
      exact .inr ⟨C', P', .variant (List.mem_singleton_self _) hj' hm', h1, h2⟩

theorem con_leHf_variants {v : W} {b : Shape} {k : Nat} {xs : List (Share CAtom BCK Shape)}
    (h : v ⊩ .con b k xs ≤ₕ shareIn ι (.variants T τs V)) :
    v ⊩ .con b k xs ≤ₕ shareIn ι (variantsCtorTy T τs V k) := by
  rw [shareIn_variants] at h
  obtain ⟨rfl, ys, hm, hf⟩ := con_leHf_variant_iff.1 h
  obtain ⟨υs, hlu, rfl⟩ := mem_shareVariants_iff.mp hm
  rw [variantsCtorTy, hlu, Option.getD_some, shareIn_cons]
  exact leHf_con hf

theorem nhdH_variants {w : W} {b : Shape} {k : Nat} {xs : List (Share CAtom BCK Shape)} :
    NHdH w (.con b k xs) (shareIn ι (.variants T τs V)) (shareIn ι (variantsCtorTy T τs V k)) :=
  fun v _ h => ((leHf_iff.1 (con_leHf_variants h)).1 v le_rfl).1

theorem nfz_variants {w : W} {b : Shape} {k : Nat} {xs : List (Share CAtom BCK Shape)} :
    NFz w (.con b k xs) (shareIn ι (.variants T τs V)) (shareIn ι (variantsCtorTy T τs V k)) :=
  fun v _ h => leF_iff.2 fun t ht => by
  have m := leF_iff.1 h t ht
  rw [shareIn_variants] at m
  have hne : shareVariants ι.lft ι.args.shp ι.args.codeSk ι.args.codeAtoms ι.args.ty ι.sym 0 V ≠ [] := by
    intro e; rw [e] at m
    rcases m with ⟨hh, -⟩ | m
    · simp [Share.hdR, Head.hollow] at hh
    · simp [Share.hdR, Head.MatchSfQ, Head.isAbsurd] at m
  rw [Share.hdR_variant hne] at m
  rcases m with ⟨hh, -⟩ | m
  · simp [Head.hollow] at hh
  obtain ⟨rfl, hall⟩ := m
  obtain ⟨⟨n', ys⟩, ha', e, hf⟩ := hall _ (List.mem_singleton_self _)
  simp only at e hf; subst e
  obtain ⟨υs, hlu, rfl⟩ := mem_shareVariants_iff.mp ha'
  rw [variantsCtorTy, hlu, Option.getD_some, shareIn_cons]
  exact .inr ⟨rfl, fun a ha => by
    rw [List.mem_singleton] at ha; subst ha; exact ⟨_, List.mem_singleton_self _, rfl, hf⟩⟩

end Variants

end BorrowCheck.BL
