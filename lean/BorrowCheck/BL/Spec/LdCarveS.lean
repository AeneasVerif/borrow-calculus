module

public import BorrowCheck.BL.Spec.LdCarve

@[expose] public section

/-! CARVE without a condition on the bound's owner continuation: `CarveS` is `Carve` with the `own` layer's premise
    `κτ.SpineFree` dropped. The paying clause is carried relative to the old dues (`CarvePay`), so it is never
    inverted at an owner node; the heads of the bound's continuation are not `edit` heads by the frozen order of
    the continuations. -/

namespace BorrowCheck.BL

variable {W : Type*} {A : Type} {K B : Type*} [Worlds W A] [Leaf K B] [LeafLe W K]

open Worlds (dead dead_mono)

inductive CarveS (b : A) (w : W) : Share A K B → Share A K B → Share A K B → Share A K B → Prop
  | here {k kt : Share A K B} : k.pinOf = Option.none → k.isNone = false →
      CarveS b w k kt (.life .show b k) (.life .show b kt)
  | tuple {σs τs : List (Share A K B)} {i : Nat} {σ τ σ' τ' : Share A K B} :
      σs[i]? = some σ → τs[i]? = some τ → CarveS b w σ τ σ' τ' →
      CarveS b w (.tuple σs) (.tuple τs) (.tuple (σs.set i σ')) (.tuple (τs.set i τ'))
  | con {t : B} {n : Nat} {σs τs : List (Share A K B)} {i : Nat} {σ τ σ' τ' : Share A K B} :
      σs[i]? = some σ → τs[i]? = some τ → CarveS b w σ τ σ' τ' →
      CarveS b w (.con t n σs) (.con t n τs) (.con t n (σs.set i σ')) (.con t n (τs.set i τ'))
  | pin {x : Nat} {σ τ σ' τ' : Share A K B} : CarveS b w σ τ σ' τ' → CarveS b w (.pin x σ) τ (.pin x σ') τ'
  | ptr {t : B} {σ τ σ' τ' : Share A K B} : (Leaf.isRef (K := K) t = true → τ.hollow (dead w) = false) →
      CarveS b w σ τ σ' τ' →
      CarveS b w (.ptr t σ) (.ptr t τ) (.ptr t σ') (.ptr t τ')
  | key {C P Cτ Pτ C' Cτ' : Share A K B} {a a' : A} {L : Layout B} : dead w a' = false →
      CarveS b w C Cτ C' Cτ' →
      CarveS b w (.life (.edit C P) a (.none L)) (.life (.edit Cτ Pτ) a' (.none L))
        (.life (.edit C' P) a (.none L)) (.life (.edit Cτ' Pτ) a' (.none L))
  | own {C P κ Cτ Pτ κτ C' Cτ' : Share A K B} {a a' : A} : dead w a' = false → κ.hollow (dead w) →
      κτ.hollow (dead w) → (κτ.isNone = true → κ.isNone = true) → CarveS b w C Cτ C' Cτ' →
      CarveS b w (.life (.edit C P) a κ) (.life (.edit Cτ Pτ) a' κτ) (.life (.edit C' P) a κ)
        (.life (.edit Cτ' Pτ) a' κτ)
  | lendR {s : A} {σ τ σ' τ' : Share A K B} : CarveS b w σ τ σ' τ' →
      CarveS b w σ (.life .show s τ) σ' (.life .show s τ')
  | lendL {s : A} {σ τ σ' τ' : Share A K B} : CarveS b w σ τ σ' τ' →
      CarveS b w (.life .show s σ) τ (.life .show s σ') τ'
  | wrap {C P κ τ κ' τ' : Share A K B} {e : A} : dead w e → κ.isNone = false → CarveS b w κ τ κ' τ' →
      CarveS b w (.life (.edit C P) e κ) τ (.life (.edit C P) e κ') τ'
  | loanL {t : A} {κ τ κ' τ' : Share A K B} : dead w t → CarveS b w κ τ κ' τ' →
      CarveS b w (.life .none t κ) τ (.life .none t κ') τ'
  | loanR {t : A} {σ τ σ' τ' : Share A K B} : dead w t → CarveS b w σ τ σ' τ' →
      CarveS b w σ (.life .none t τ) σ' (.life .none t τ')

/-- The carve's paying clause, relative: each due of the new witness is an old due, or paid by the new bound. -/
def CarvePay (w : W) (σ σ' τ' : Share A K B) : Prop :=
  ∀ v, w ≤ v → ∀ π k X Y, (π, k, (X, Y)) ∈ σ'.duesP (dead v) →
    (π, k, (X, Y)) ∈ σ.duesP (dead v) ∨
      ∃ X' Y', (π, k, (X', Y')) ∈ τ'.duesP (dead v) ∧ v ⊩ X ≤ₕ X' ∧ v ⊩ Y' ≤ₕ Y

theorem CarvePay.payCl {w : W} {σ τ σ' τ' : Share A K B} (hP : CarvePay w σ σ' τ')
    (hτ : ∀ v : W, PayCl LeHf v τ τ') : ∀ v, w ≤ v → PayCl LeHf v σ τ → PayCl LeHf v σ' τ' := by
  intro v hv g u hu π k X Y hm
  rcases hP u (hv.trans hu) π k X Y hm with h | h
  · rcases g u hu π k X Y h with h | ⟨C₁, P₁, hm₁, g1, g2⟩
    · exact .inl h
    rcases hτ u u le_rfl π k C₁ P₁ hm₁ with h' | ⟨C₂, P₂, hm₂, k1, k2⟩
    · exact .inl (leHf_trans (leHf_trans g1 h') g2)
    · exact .inr ⟨C₂, P₂, hm₂, leHf_trans g1 k1, leHf_trans k2 g2⟩
  · exact .inr h

omit [LeafLe W K] in
theorem Share.hdR_of_hd_edit {d : A → Bool} : ∀ {σ : Share A K B} {C P : Share A K B} {a : A} {κ : Share A K B}
    {L : Layout B}, σ.hd d = .edit C P a κ L → σ.hdR d = .edit C P a κ L
  | .val _, _, _, _, _, _, h | .empty _, _, _, _, _, _, h | .tuple _, _, _, _, _, _, h
  | .ptr _ _, _, _, _, _, _, h | .none _, _, _, _, _, _, h | .fn _ _ _, _, _, _, _, _, h => by simp [Share.hd] at h
  | .variant _ [], _, _, _, _, _, h | .variant _ (_ :: _), _, _, _, _, _, h => by simp [Share.hd] at h
  | .ex _ σ, _, _, _, _, _, h => by
    simp only [Share.hd] at h; cases e : σ.hd d <;> rw [e] at h <;> simp [Head.ofEx] at h
  | .nom b kc as σs, _, _, _, _, _, h => by
    simp only [Share.hd] at h
    cases e : Leaf.unfoldEx b kc as σs with
    | nil => rw [e] at h; simp [Head.ofNomAlts] at h
    | cons x xs => rw [e] at h; simp only [Head.ofNomAlts] at h; split_ifs at h
  | .pin _ σ, _, _, _, _, _, h => by
    rw [Share.hd_pin] at h; rw [Share.hdR_pin]; exact Share.hdR_of_hd_edit h
  | .life π a σ, _, _, _, _, _, h => by
    cases hd : d a
    · rw [Share.hd_alive hd] at h
      cases π with
      | edit C P =>
        rw [Share.hdR_life (by simp)]
        simp only [Access.head] at h
        split at h
        · rename_i hs; simp only [hd, Bool.false_eq_true, ↓reduceIte, Access.headR, Share.hollow_of_silent hs]
          exact h
        · cases h
      | _ => simp at h
    · rw [Share.hd_dead hd] at h
      rw [Share.hdR_dead hd]; exact Share.hdR_of_hd_edit h

/-- Below a hollow continuation of the witness, the frozen order leaves no `edit` head to the bound's. -/
theorem hdR_ne_edit_of_leF {X : Rel W A K B} {u : W} {κ κτ : Share A K B} (g : LeF X u κ κτ)
    (hk : κ.hollow (dead u)) : ∀ C P a σ L, κτ.hdR (dead u) ≠ .edit C P a σ L := by
  intro C P a σ L e
  have m := leF_iff.1 g u le_rfl
  have hh := Share.hollow_hdR (dead u) κ
  rw [hk] at hh
  rw [e] at m
  rcases m with ⟨h1, -⟩ | m
  · simp [Head.hollow] at h1
  · cases e' : κ.hdR (dead u) <;> rw [e'] at m hh <;> simp [Head.MatchSfQ, Head.hollow] at m hh

theorem hd_ne_edit_of_leF {X : Rel W A K B} {u : W} {κ κτ : Share A K B} (g : LeF X u κ κτ)
    (hk : κ.hollow (dead u)) : ∀ C P a σ L, κτ.hd (dead u) ≠ .edit C P a σ L :=
  fun C P a σ L e => hdR_ne_edit_of_leF g hk C P a σ L (Share.hdR_of_hd_edit e)

section CarveS
variable {b : A} {w : W} {σ τ σ' τ' : Share A K B}

omit [LeafLe W K] in
theorem CarveS.isNone (h : CarveS b w σ τ σ' τ') : σ'.isNone = false := by
  induction h with
  | lendR _ ih | loanR _ _ ih => exact ih
  | _ => rfl

omit [LeafLe W K] in
theorem CarveS.ci (h : CarveS b w σ τ σ' τ') :
    σ'.pinOf = σ.pinOf ∧ (τ'.pinOf = Option.none ∨ τ'.pinOf = τ.pinOf) ∧ σ'.layout = σ.layout ∧
      τ'.layout = τ.layout ∧ ∀ d : A → Bool, (τ.hollow d → τ'.hollow d) ∧ (τ.silent d → τ'.silent d) := by
  induction h with
  | here hp _ =>
    refine ⟨by rw [hp]; rfl, .inl rfl, rfl, rfl, fun d => ⟨by simp [Share.hollow], fun hs => ?_⟩⟩
    simp only [Share.silent]; split
    · exact hs
    · exact Share.hollow_of_silent hs
  | tuple hi hj _ ih =>
    exact ⟨rfl, .inl rfl, by simp [List.map_set_eq _ hi ih.2.2.1], by simp [List.map_set_eq _ hj ih.2.2.2.1],
      fun d => ⟨by simp [Share.hollow], by simp [Share.silent]⟩⟩
  | con => exact ⟨rfl, .inl rfl, rfl, rfl, fun d => ⟨by simp [Share.hollow], by simp [Share.silent]⟩⟩
  | pin _ ih => exact ⟨rfl, ih.2.1, ih.2.2.1, ih.2.2.2.1, ih.2.2.2.2⟩
  | ptr _ _ ih =>
    refine ⟨rfl, .inl rfl, by simp [ih.2.2.1], by simp [ih.2.2.2.1], fun d => ⟨fun g => ?_, by simp [Share.silent]⟩⟩
    simp only [Share.hollow, Bool.and_eq_true] at g ⊢
    refine ⟨⟨g.1.1, ?_⟩, (ih.2.2.2.2 d).1 g.2⟩
    rcases ih.2.1 with e | e <;> simp_all
  | key | own => exact ⟨rfl, .inr rfl, rfl, rfl, fun _ => ⟨id, id⟩⟩
  | lendR _ ih =>
    refine ⟨ih.1, .inl rfl, ih.2.2.1, ih.2.2.2.1, fun d => ⟨fun g => ?_, fun g => ?_⟩⟩
    · simp only [Share.hollow] at g ⊢; exact (ih.2.2.2.2 d).1 g
    · simp only [Share.silent] at g ⊢; split at g
      · rename_i hd; simp only [hd, ↓reduceIte]; exact (ih.2.2.2.2 d).2 g
      · rename_i hd; simp only [hd]; exact (ih.2.2.2.2 d).1 g
  | lendL _ ih | wrap _ _ _ ih | loanL _ _ ih => exact ⟨rfl, ih.2.1, ih.2.2.1, ih.2.2.2.1, ih.2.2.2.2⟩
  | loanR _ _ ih =>
    refine ⟨ih.1, .inl rfl, ih.2.2.1, ih.2.2.2.1, fun d => ⟨fun g => ?_, fun g => ?_⟩⟩
    · simp only [Share.hollow, Bool.or_eq_true] at g ⊢; exact g.imp_right (ih.2.2.2.2 d).1
    · simp only [Share.silent, Bool.or_eq_true] at g ⊢; exact g.imp_right (ih.2.2.2.2 d).2

omit [LeafLe W K] in
theorem CarveS.hollow_eq (h : CarveS b w σ τ σ' τ') (d : A → Bool) : σ'.hollow d = σ.hollow d := by
  induction h with
  | ptr _ hc ih => simp [Share.hollow, ih, hc.ci.1]
  | lendR _ ih | loanR _ _ ih => exact ih
  | pin _ ih | lendL _ ih | wrap _ _ _ ih | loanL _ _ ih => simp [Share.hollow, ih]
  | _ => simp [Share.hollow]

omit [LeafLe W K] in
theorem CarveS.vacant (h : CarveS b w σ τ σ' τ') {d : A → Bool} (hd : ∀ a, dead w a → d a = true) :
    (τ.hd d).Vacant → (τ'.hd d).Vacant := by
  induction h with
  | here =>
    intro g
    cases e : d b
    · simp [Share.hd_alive e, Head.Vacant]
    · rwa [Share.hd_dead e]
  | pin _ ih | lendL _ ih | wrap _ _ _ ih | loanL _ _ ih => exact ih
  | @lendR s _ _ _ _ _ ih =>
    cases e : d s
    · simp [Share.hd_alive e, Head.Vacant]
    · rw [Share.hd_dead e, Share.hd_dead e]; exact ih
  | loanR ht _ ih => rw [Share.hd_dead (hd _ ht), Share.hd_dead (hd _ ht)]; exact ih
  | @key _ _ _ _ _ _ _ a' =>
    cases e : d a'
    · simp only [Share.hd_alive e, Access.head]; split <;> simp [Head.Vacant]
    · rw [Share.hd_dead e, Share.hd_dead e]; exact id
  | @own _ _ _ _ _ _ _ _ _ a' =>
    cases e : d a'
    · simp only [Share.hd_alive e, Access.head]; split <;> simp [Head.Vacant]
    · rw [Share.hd_dead e, Share.hd_dead e]; exact id
  | _ => simp [Share.hd, Head.Vacant]

theorem CarveS.leHf_right (h : CarveS b w σ τ σ' τ') (v : W) : v ⊩ τ ≤ₕ τ' := by
  induction h with
  | here => exact leHf_show_of_le (leHf_refl _ _)
  | tuple _ hj _ ih => exact leHf_tuple (forall₂_set_refl (leHf_refl v) hj ih)
  | con _ hj _ ih => exact leHf_con (forall₂_set_refl (leHf_refl v) hj ih)
  | pin _ ih | lendL _ ih | wrap _ _ _ ih | loanL _ _ ih => exact ih
  | key _ _ ih | own _ _ _ _ _ ih => exact leHf_edit_of ih (leHf_refl _ _) (leHf_refl _ _) (fun _ _ h => h) id
  | lendR _ ih => exact leHf_show_same ih
  | ptr _ hc ih => exact leHf_ptr ih (by rcases hc.ci.2.1 with e | e <;> simp [e])
  | loanR _ _ ih => exact leHf_loan_loan ih fun _ _ h => h

theorem CarveS.payCl (h : CarveS b w σ τ σ' τ') (hP : CarvePay w σ σ' τ') :
    ∀ v, w ≤ v → PayCl LeHf v σ τ → PayCl LeHf v σ' τ' :=
  CarvePay.payCl hP fun v => (leHf_iff.1 (h.leHf_right v)).2

/-- (CARVE) with no condition on the bound's owner continuation: the relative paying clause, (C-F) and (C-O). -/
theorem CarveS.sound_rel (h : CarveS b w σ τ σ' τ') (hF : LeF LeHf w σ τ) : CarvePay w σ σ' τ' ∧ ∀ v, w ≤ v →
    (LeF LeHf v σ τ → LeF LeHf v σ' τ') ∧ (v ⊩ σ ≤ₕ τ → v ⊩ σ' ≤ₕ τ') := by
  induction h with
  | here =>
    exact ⟨fun v _ π k X Y hm => .inl ((Share.mem_duesP_life (by simp)).1 hm), fun v _ =>
      ⟨fun g => leF_show_left.2 (leF_show_right.2 g), leHf_show_same⟩⟩
  | @tuple σs τs i σ τ σ' τ' hi hj _ ih =>
    have dec : ∀ {u : W}, LeF LeHf u (.tuple σs) (.tuple τs) → ∀ x, u ≤ x → List.Forall₂ (LeF LeHf x) σs τs :=
      fun g x hx => by
        rcases leF_iff.1 g x hx with ⟨hh, -⟩ | m
        · simp [Share.hdR, Head.hollow] at hh
        · exact m
    have ih := ih (forall₂_get₂ (dec hF w le_rfl) hi hj)
    have hY : CarvePay w (.tuple σs) (.tuple (σs.set i σ')) (.tuple (τs.set i τ')) := by
      intro v hv π k X Y hm
      cases hm with
      | @tuple _ j ρ _ _ _ hk hm =>
        by_cases e : j = i
        · subst e
          rw [List.getElem?_set_self (List.getElem?_eq_some_iff.1 hi).1] at hk; cases hk
          rcases ih.1 v hv _ k X Y hm with h | ⟨X', Y', hm', h1, h2⟩
          · exact .inl (Share.DueP.tuple hi h)
          · exact .inr ⟨X', Y', Share.DueP.tuple (List.getElem?_set_self (List.getElem?_eq_some_iff.1 hj).1) hm',
              h1, h2⟩
        · rw [List.getElem?_set_ne (Ne.symm e)] at hk
          exact .inl (Share.DueP.tuple hk hm)
    refine ⟨hY, fun v hv => ⟨fun g => leF_iff.2 fun x hx => .inr ?_, fun g => ?_⟩⟩
    · exact forall₂_set₂ (dec g x hx) hi hj ((ih.2 x (hv.trans hx)).1)
    · exact leHf_tuple (forall₂_set₂ (leHf_tuple_tuple g) hi hj ((ih.2 v hv).2))
  | @con t n σs τs i σ τ σ' τ' hi hj _ ih =>
    have dec : ∀ {u : W}, LeF LeHf u (.con t n σs) (.con t n τs) → ∀ x, u ≤ x → List.Forall₂ (LeF LeHf x) σs τs :=
      fun g x hx => by
        rcases leF_iff.1 g x hx with ⟨hh, -⟩ | m
        · simp [Share.hdR, Head.hollow] at hh
        · simp only [Share.hdR, Head.MatchSfQ, List.mem_singleton, forall_eq, exists_eq_left] at m
          exact m.2.2
    have ih := ih (forall₂_get₂ (dec hF w le_rfl) hi hj)
    have hY : CarvePay w (.con t n σs) (.con t n (σs.set i σ')) (.con t n (τs.set i τ')) := by
      intro v hv π k X Y hm
      cases hm with
      | @variant _ _ m₀ ρs j ρ _ _ _ ha hk hm =>
        simp only [List.mem_singleton, Prod.mk.injEq] at ha
        obtain ⟨rfl, rfl⟩ := ha
        by_cases e : j = i
        · subst e
          rw [List.getElem?_set_self (List.getElem?_eq_some_iff.1 hi).1] at hk; cases hk
          rcases ih.1 v hv _ k X Y hm with h | ⟨X', Y', hm', h1, h2⟩
          · exact .inl (Share.DueP.variant (List.mem_singleton_self _) hi h)
          · exact .inr ⟨X', Y', Share.DueP.variant (List.mem_singleton_self _)
              (List.getElem?_set_self (List.getElem?_eq_some_iff.1 hj).1) hm', h1, h2⟩
        · rw [List.getElem?_set_ne (Ne.symm e)] at hk
          exact .inl (Share.DueP.variant (List.mem_singleton_self _) hk hm)
    refine ⟨hY, fun v hv => ⟨fun g => leF_iff.2 fun x hx => .inr ?_, fun g => ?_⟩⟩
    · simp only [Share.hdR, Head.MatchSfQ, List.mem_singleton, forall_eq, exists_eq_left]
      exact ⟨by trivial, by trivial, forall₂_set₂ (dec g x hx) hi hj ((ih.2 x (hv.trans hx)).1)⟩
    · obtain ⟨-, ρs, hρ, hf⟩ := con_leHf_variant_iff.1 g
      rw [List.mem_singleton, Prod.mk.injEq] at hρ
      obtain ⟨-, rfl⟩ := hρ
      exact leHf_con (forall₂_set₂ hf hi hj ((ih.2 v hv).2))
  | pin _ ih =>
    have pinF : ∀ {u : W} {x : Nat} {ρ ρ' : Share A K B}, LeF LeHf u (.pin x ρ) ρ' ↔ LeF LeHf u ρ ρ' := by
      intro u x ρ ρ'; rw [leF_iff, leF_iff]; simp only [StepF, StepFQ, Share.hdR_pin]
    have ih := ih (pinF.1 hF)
    exact ⟨fun v hv π k X Y hm => (ih.1 v hv π k X Y (Share.mem_duesP_pin.1 hm)).imp_left Share.mem_duesP_pin.2,
      fun v hv => ⟨fun g => pinF.2 ((ih.2 v hv).1 (pinF.1 g)),
        fun g => leHf_trans pin_leHf ((ih.2 v hv).2 (leHf_trans leHf_pin g))⟩⟩
  | @ptr t σ τ σ' τ' hτ hc ih =>
    have ci := hc.ci
    have pinC : ∀ {σ₀ τ₀ : Share A K B}, σ₀ = σ → τ₀ = τ → (τ.pinOf = Option.none ∨ σ.pinOf = τ.pinOf) →
        (τ'.pinOf = Option.none ∨ σ'.pinOf = τ'.pinOf) := by
      rintro _ _ - - (e | e) <;> rcases ci.2.1 with e' | e'
      · exact .inl e'
      · exact .inl (e'.trans e)
      · exact .inl e'
      · exact .inr (ci.1.trans (e.trans e'.symm))
    have hC : LeF LeHf w σ τ := by
      rcases leF_iff.1 hF w le_rfl with ⟨hh, -⟩ | ⟨-, -, o⟩
      · simp only [Share.hdR, Head.hollow, Bool.and_eq_true] at hh; simp [hτ hh.1.1] at hh
      · exact o.resolve_right fun ⟨hr, hh, _⟩ => by simp [hτ hr] at hh
    have ih := ih hC
    have hY : CarvePay w (.ptr t σ) (.ptr t σ') (.ptr t τ') := by
      intro v hv π k X Y hm
      cases hm with
      | ptr hm =>
        rcases ih.1 v hv _ k X Y hm with h | ⟨X', Y', hm', h1, h2⟩
        · exact .inl (Share.DueP.ptr h)
        · exact .inr ⟨X', Y', Share.DueP.ptr hm', h1, h2⟩
    have cF : ∀ v, w ≤ v → LeF LeHf v (.ptr t σ) (.ptr t τ) → LeF LeHf v (.ptr t σ') (.ptr t τ') := by
      intro v hv g
      refine leF_iff.2 fun u hu => ?_
      rcases leF_iff.1 g u hu with ⟨hh, hl⟩ | ⟨-, p, o⟩
      · refine .inl ⟨?_, ?_⟩
        · simp only [Share.hdR, Head.hollow, Bool.and_eq_true] at hh ⊢
          refine ⟨⟨hh.1.1, ?_⟩, (ci.2.2.2.2 _).1 hh.2⟩
          rcases ci.2.1 with e | e <;> simp_all
        · simp only [Share.hdR, Head.layout] at hl ⊢; rw [ci.2.2.1, ci.2.2.2.1]; exact hl
      · refine .inr ⟨rfl, pinC rfl rfl p, o.imp (ih.2 u (hv.trans hu)).1 fun ⟨r, hh, hl⟩ =>
          ⟨r, (ci.2.2.2.2 _).1 hh, by rw [ci.2.2.1, ci.2.2.2.1]; exact hl⟩⟩
    have cP := (CarveS.ptr (t := t) hτ hc).payCl hY
    refine ⟨hY, fun v hv => ⟨cF v hv, fun g => leHf_iff.2 ⟨fun u hu => ⟨?_, ?_⟩, cP v hv (leHf_iff.1 g).2⟩⟩⟩
    · have m := ((leHf_iff.1 g).1 u hu).1
      simp only [Share.hd_ptr] at m ⊢
      rcases (Head.match_ptr' rfl).1 m with ⟨_, e, p, o⟩ | _
      · cases e
        exact (Head.match_ptr' rfl).2 (.inl ⟨_, rfl, pinC rfl rfl p, o.imp (ih.2 u (hv.trans hu)).2
          fun ⟨r, hs, hl⟩ => ⟨r, (ci.2.2.2.2 _).2 hs, by rw [ci.2.2.1, ci.2.2.2.1]; exact hl⟩⟩)
      · rename_i hh
        obtain ⟨r, p0, -, hs, hl⟩ := hh
        refine (Head.match_ptr' rfl).2 (.inr ⟨r, by rcases ci.2.1 with e | e <;> simp_all, Head.complete_ptr,
          (ci.2.2.2.2 _).2 hs, ?_⟩)
        simp only [Head.layout] at hl ⊢; rw [ci.2.2.1, ci.2.2.2.1]; exact hl
    · exact leF_iff.1 (cF v hv (leHf_leF g)) u hu
  | @lendR s σ τ σ' τ' hc ih =>
    have ih := ih (leF_show_right.1 hF)
    have hY : CarvePay w σ σ' (.life .show s τ') := fun v hv π k X Y hm =>
      (ih.1 v hv π k X Y hm).imp_right fun ⟨X', Y', hm', h1, h2⟩ => ⟨X', Y', Share.DueP.cont hm', h1, h2⟩
    refine ⟨hY, fun v hv => ⟨fun g => leF_show_right.2 ((ih.2 v hv).1 (leF_show_right.1 g)), fun g => ?_⟩⟩
    obtain ⟨g1, g2, g3⟩ := leHf_show_iff.1 g
    exact leHf_show_iff.2 ⟨(ih.2 v hv).1 g1, hc.payCl ih.1 v hv g2,
      fun x hx hd => (ih.2 x (hv.trans hx)).2 (g3 x hx hd)⟩
  | @lendL s σ τ σ' τ' hc ih =>
    have ih := ih (leF_show_left.1 hF)
    have hY : CarvePay w (.life .show s σ) (.life .show s σ') τ' := fun v hv π k X Y hm =>
      (ih.1 v hv π k X Y ((Share.mem_duesP_life (by simp)).1 hm)).imp_left fun h => Share.DueP.cont h
    have cP := (CarveS.lendL (s := s) hc).payCl hY
    refine ⟨hY, fun v hv => ⟨fun g => leF_show_left.2 ((ih.2 v hv).1 (leF_show_left.1 g)), fun g => ?_⟩⟩
    have hF' := (ih.2 v hv).1 (leF_show_left.1 (leHf_leF g))
    refine leHf_iff.2 ⟨fun u hu => ⟨?_, by rw [Share.hdR_show]; exact leF_iff.1 hF' u hu⟩, cP v hv (leHf_iff.1 g).2⟩
    have m := ((leHf_iff.1 g).1 u hu).1
    cases hs : dead u s
    · rw [Share.hd_alive hs] at m ⊢
      simp only [Access.head] at m ⊢
      obtain ⟨hv1, hl, hh⟩ := Head.show_match_iff.1 m
      have ci := hc.ci
      refine Head.show_match_iff.2 ⟨hc.vacant (fun a ha => dead_mono (hv.trans hu) ha) hv1, ?_, fun g' => ?_⟩
      · rw [Share.layout_hd, ci.2.2.1, ci.2.2.2.1]; rwa [Share.layout_hd] at hl
      · rw [hc.hollow_eq] at g'
        have := hh g'
        rw [Share.hd_silent] at this ⊢
        exact (ci.2.2.2.2 _).2 this
    · have g' : u ⊩ σ ≤ₕ τ := (show_leHf_dead hs).1 (leHf_mono g hu)
      rw [Share.hd_dead hs]
      exact ((leHf_iff.1 ((ih.2 u (hv.trans hu)).2 g')).1 u le_rfl).1
  | @loanL t κ τ κ' τ' ht _ ih =>
    have ih := ih ((leF_life_dead_left ht).1 hF)
    have hY : CarvePay w (.life .none t κ) (.life .none t κ') τ' := fun v hv π k X Y hm =>
      (ih.1 v hv π k X Y ((Share.mem_duesP_life (by simp)).1 hm)).imp_left fun h => Share.DueP.cont h
    exact ⟨hY, fun v hv => ⟨fun g => (leF_life_dead_left (dead_mono hv ht)).2 ((ih.2 v hv).1
        ((leF_life_dead_left (dead_mono hv ht)).1 g)),
      fun g => (loan_leHf_dead (dead_mono hv ht)).2 ((ih.2 v hv).2 ((loan_leHf_dead (dead_mono hv ht)).1 g))⟩⟩
  | @loanR t σ τ σ' τ' ht _ ih =>
    have ih := ih ((leF_life_dead_right ht).1 hF)
    have hY : CarvePay w σ σ' (.life .none t τ') := fun v hv π k X Y hm =>
      (ih.1 v hv π k X Y hm).imp_right fun ⟨X', Y', hm', h1, h2⟩ => ⟨X', Y', Share.DueP.cont hm', h1, h2⟩
    exact ⟨hY, fun v hv => ⟨fun g => (leF_life_dead_right (dead_mono hv ht)).2 ((ih.2 v hv).1
        ((leF_life_dead_right (dead_mono hv ht)).1 g)),
      fun g => (leHf_loan_dead (dead_mono hv ht)).2 ((ih.2 v hv).2 ((leHf_loan_dead (dead_mono hv ht)).1 g))⟩⟩
  | @wrap C P κ τ κ' τ' e he hκ hc ih =>
    have ih := ih ((leF_life_dead_left he).1 hF)
    have hn : _ = _ := hκ.trans hc.isNone.symm
    have hτ := fun v => (leHf_iff.1 (hc.leHf_right v)).2
    have hY : CarvePay w (.life (.edit C P) e κ) (.life (.edit C P) e κ') τ' := by
      intro v hv π k X Y hm
      rcases Share.mem_duesP_edit.1 hm with hm | hm
      · exact (ih.1 v hv π k X Y hm).imp_left fun h => Share.DueP.cont h
      cases hm with
      | here hd => exact .inl (Share.DueP.here hd)
      | top hd _ => exact .inl (Share.DueP.hereTop hd hκ)
      | content hm => exact .inl (Share.DueP.content hm)
    refine ⟨hY, fun v hv => ⟨fun g => (leF_life_dead_left (dead_mono hv he)).2 ((ih.2 v hv).1
        ((leF_life_dead_left (dead_mono hv he)).1 g)), fun g => ?_⟩⟩
    obtain ⟨g1, g2⟩ := (edit_leHf_dead_iff (dead_mono hv he)).1 g
    exact (edit_leHf_dead_iff (dead_mono hv he)).2 ⟨(ih.2 v hv).2 g1, g2.trans_right hn (hτ v)⟩
  | @own C P κ Cτ Pτ κτ C' Cτ' a a' ha' hk hkτ hn hc ih =>
    have hdw : dead w a = false := by
      cases e : dead w a
      · rfl
      · exfalso
        have m := leF_iff.1 hF w le_rfl
        rw [Share.hdR_life (by simp), Share.hdR_life (by simp)] at m
        simp only [e, ha', hkτ, ↓reduceIte, Bool.false_eq_true, Access.headR] at m
        have hh := Share.hollow_hdR (dead w) κ
        rw [hk] at hh
        rcases m with ⟨h1, -⟩ | m
        · simp [Head.hollow] at h1
        · cases e' : κ.hdR (dead w) <;> rw [e'] at m hh <;> simp [Head.MatchSfQ, Head.hollow] at m hh
    obtain ⟨hC, hκF, hP, hCd, hD⟩ : LeF LeHf w C Cτ ∧ LeF LeHf w κ κτ ∧ w ⊩ Pτ ≤ₕ P ∧
        (∀ u, w ≤ u → dead u a → u ⊩ C ≤ₕ Cτ) ∧ ∀ u, w ≤ u → dead u a → dead u a' := by
      have m := leF_iff.1 hF w le_rfl
      rw [Share.hdR_life (by simp), Share.hdR_life (by simp)] at m
      simp only [hdw, ha', hk, hkτ, ↓reduceIte, Bool.false_eq_true, Access.headR] at m
      rcases m with ⟨hh, -⟩ | ⟨-, c1, -, c3, c4, c5, c6, -⟩
      · simp [Head.hollow] at hh
      · exact ⟨c1, c3, c5, c6, c4⟩
    have ih := ih hC
    have hl : κ.layout = κτ.layout := layout_eq_of_leR (leF_leR hκF)
    have hY : CarvePay w (.life (.edit C P) a κ) (.life (.edit C' P) a κ) (.life (.edit Cτ' Pτ) a' κτ) := by
      intro v hv π k X Y hm
      rcases Share.mem_duesP_edit.1 hm with hm | hm
      · exact .inl (Share.DueP.cont hm)
      cases hm with
      | here hd =>
        exact .inr ⟨Cτ', Pτ, Share.DueP.here (hD v hv hd), (ih.2 v hv).2 (hCd v hv hd), leHf_mono hP hv⟩
      | top hd hκn =>
        have hκτ : κτ.isNone = false := by
          cases e : κτ.isNone
          · rfl
          · simp [hn e] at hκn
        have hCC := (ih.2 v hv).2 (hCd v hv hd)
        refine .inr ⟨Cτ', _, Share.DueP.hereTop (hD v hv hd) hκτ, hCC, ?_⟩
        rw [layout_eq_of_leHf hCC]; exact leHf_refl _ _
      | content hm =>
        rcases ih.1 v hv _ k X Y hm with h | ⟨X', Y', hm', h1, h2⟩
        · exact .inl (Share.DueP.content h)
        · exact .inr ⟨X', Y', Share.DueP.content hm', h1, h2⟩
    have cP := (CarveS.own (P := P) (Pτ := Pτ) (a := a) ha' hk hkτ hn hc).payCl hY
    have cF : ∀ v, w ≤ v → LeF LeHf v (.life (.edit C P) a κ) (.life (.edit Cτ Pτ) a' κτ) →
        LeF LeHf v (.life (.edit C' P) a κ) (.life (.edit Cτ' Pτ) a' κτ) := by
      intro v hv g
      refine leF_iff.2 fun u hu => ?_
      have m := leF_iff.1 g u hu
      rw [Share.hdR_life (by simp), Share.hdR_life (by simp)] at m ⊢
      cases hda : dead u a
      · cases hda' : dead u a'
        · simp only [hda, hda', Bool.false_eq_true, ↓reduceIte, Access.headR] at m ⊢
          by_cases hk1 : κ.hollow (dead u) = true <;> by_cases hk2 : κτ.hollow (dead u) = true <;>
            simp only [hk1, hk2, ↓reduceIte, Bool.false_eq_true] at m ⊢
          · rcases m with ⟨hh, -⟩ | ⟨e, c1, c2, c3, c4, c5, c6, c7⟩
            · simp [Head.hollow] at hh
            · exact .inr ⟨e, (ih.2 u (hv.trans hu)).1 c1, c2, c3, c4, c5,
                fun x hx hd => (ih.2 x ((hv.trans hu).trans hx)).2 (c6 x hx hd), c7⟩
          · rcases m with ⟨hh, -⟩ | m
            · simp [Head.hollow] at hh
            · simp [Head.MatchSfQ, Head.isAbsurd] at m
          · simpa [Head.MatchRfQ, Head.MatchSfQ, Head.hollow, Head.layout] using m
          · simpa [Head.MatchRfQ, Head.MatchSfQ, Head.hollow, Head.layout] using m
        · simp only [hda, hda', Bool.false_eq_true, ↓reduceIte, Access.headR] at m ⊢
          by_cases hk1 : κ.hollow (dead u) = true
          · simp only [hk1, ↓reduceIte] at m ⊢
            exact Head.matchRf_edit_congr (hdR_ne_edit_of_leF (leF_mono hκF (hv.trans hu)) hk1) m
          · simp only [hk1, Bool.false_eq_true, ↓reduceIte] at m ⊢; exact m
      · simp only [hda, hD u (hv.trans hu) hda, ↓reduceIte] at m ⊢
        exact m
    refine ⟨hY, fun v hv => ⟨cF v hv, fun g => leHf_iff.2 ⟨fun u hu => ⟨?_,
      leF_iff.1 (cF v hv (leHf_leF g)) u hu⟩, cP v hv (leHf_iff.1 g).2⟩⟩⟩
    have m := ((leHf_iff.1 g).1 u hu).1
    cases hda : dead u a
    · rw [Share.hd_alive hda] at m ⊢
      cases hda' : dead u a'
      · rw [Share.hd_alive hda'] at m ⊢
        by_cases hk1 : κ.silent (dead u) = true
        · by_cases hk2 : κτ.silent (dead u) = true
          · obtain ⟨g1, g2, g3, g4⟩ := leHf_edit_inv hda hk1 hda' (leHf_mono g hu)
            have := ((leHf_iff.1 (leHf_edit_of ((ih.2 u (hv.trans hu)).2 g1) g2 g3 g4 hn)).1 u le_rfl).1
            rwa [Share.hd_alive hda, Share.hd_alive hda'] at this
          · simp [Access.head, hk1, hk2] at m
        · simp only [Access.head, hk1, Bool.false_eq_true, ↓reduceIte]
          refine Head.absurd_match.2 ?_
          split <;> simp [Head.layout, hl]
      · rw [Share.hd_dead hda'] at m ⊢
        by_cases hk1 : κ.silent (dead u) = true
        · simp only [Access.head, hk1, ↓reduceIte] at m ⊢
          exact Head.match_edit_congr
            (hd_ne_edit_of_leF (leF_mono hκF (hv.trans hu)) (Share.hollow_of_silent hk1)) m
        · simp only [Access.head, hk1, Bool.false_eq_true, ↓reduceIte] at m ⊢; exact m
    · rw [Share.hd_dead hda, Share.hd_dead (hD u (hv.trans hu) hda)] at m ⊢; exact m
  | @key C P Cτ Pτ C' Cτ' a a' L ha' hc ih =>
    obtain ⟨-, hC, hP, hCd, hD⟩ := leF_edit_link ha' hF
    have ih := ih hC
    have hY : CarvePay w (.life (.edit C P) a (.none L)) (.life (.edit C' P) a (.none L))
        (.life (.edit Cτ' Pτ) a' (.none L)) := by
      intro v hv π k X Y hm
      rcases Share.mem_duesP_edit.1 hm with hm | hm
      · exact .inl (Share.DueP.cont hm)
      cases hm with
      | here hd =>
        exact .inr ⟨Cτ', Pτ, Share.DueP.here (hD v hv hd), (ih.2 v hv).2 (hCd v hv hd), leHf_mono hP hv⟩
      | top _ hn => simp [Share.isNone] at hn
      | content hm =>
        rcases ih.1 v hv _ k X Y hm with h | ⟨X', Y', hm', h1, h2⟩
        · exact .inl (Share.DueP.content h)
        · exact .inr ⟨X', Y', Share.DueP.content hm', h1, h2⟩
    have cP := (CarveS.key (P := P) (Pτ := Pτ) (a := a) (L := L) ha' hc).payCl hY
    have cF : ∀ v, w ≤ v → LeF LeHf v (.life (.edit C P) a (.none L)) (.life (.edit Cτ Pτ) a' (.none L)) →
        LeF LeHf v (.life (.edit C' P) a (.none L)) (.life (.edit Cτ' Pτ) a' (.none L)) := by
      intro v hv g
      refine leF_iff.2 fun u hu => ?_
      have m := leF_iff.1 g u hu
      rw [Share.hdR_life (by simp), Share.hdR_life (by simp)] at m ⊢
      cases hda : dead u a
      · cases hda' : dead u a'
        · simp only [hda, hda', Bool.false_eq_true, ↓reduceIte, Access.headR, Share.hollow] at m ⊢
          rcases m with ⟨hh, -⟩ | ⟨-, c1, c2, c3, c4, c5, c6, c7⟩
          · simp [Head.hollow] at hh
          · exact .inr ⟨rfl, (ih.2 u (hv.trans hu)).1 c1, c2, c3, c4, c5,
              fun x hx hd => (ih.2 x ((hv.trans hu).trans hx)).2 (c6 x hx hd), c7⟩
        · simp only [Bool.false_eq_true, ↓reduceIte, Access.headR, Share.hollow]
          exact .inl ⟨by simp [Share.hdR, Head.hollow], by simp [Share.hdR, Head.layout]⟩
      · simp only [hda, hD u (hv.trans hu) hda, ↓reduceIte] at m ⊢
        exact m
    refine ⟨hY, fun v hv => ⟨cF v hv, fun g => leHf_iff.2 ⟨fun u hu => ⟨?_, ?_⟩, cP v hv (leHf_iff.1 g).2⟩⟩⟩
    · cases hda : dead u a
      · cases hda' : dead u a'
        · obtain ⟨g1, g2, g3, g4⟩ := leHf_key_inv hda hda' (leHf_mono g hu)
          exact ((leHf_iff.1 (leHf_edit_of ((ih.2 u (hv.trans hu)).2 g1) g2 g3 g4 id)).1 u le_rfl).1
        · rw [Share.hd_dead hda']
          exact Head.match_none.2 (by rw [Share.layout_hd]; rfl)
      · have m := ((leHf_iff.1 g).1 u hu).1
        rw [Share.hd_dead hda, Share.hd_dead (hD u (hv.trans hu) hda)] at m ⊢
        exact m
    · exact leF_iff.1 (cF v hv (leHf_leF g)) u hu

/-- (CARVE): (C-F), (C-P) and (C-O) at every later world, with no condition on the bound's owner continuation. -/
theorem CarveS.sound (h : CarveS b w σ τ σ' τ') (hF : LeF LeHf w σ τ) : ∀ v, w ≤ v →
    (LeF LeHf v σ τ → LeF LeHf v σ' τ') ∧ (PayCl LeHf v σ τ → PayCl LeHf v σ' τ') ∧
      (v ⊩ σ ≤ₕ τ → v ⊩ σ' ≤ₕ τ') :=
  fun v hv => ⟨((h.sound_rel hF).2 v hv).1, h.payCl (h.sound_rel hF).1 v hv, ((h.sound_rel hF).2 v hv).2⟩

end CarveS

end BorrowCheck.BL
