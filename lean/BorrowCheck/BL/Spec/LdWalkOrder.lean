module

public import BorrowCheck.BL.Spec.LdCarveS

@[expose] public section

/-! The order side of the custody walk (`lodger-r12.md` §7.2, column "carve layer"): the witness's rows of the walk
    against BC's Enter steps on the type. The witness is read after its pulled claims are replaced (SUB-LE-X, on the
    unfolding); a dead lender is absorbed. The walk is a CARVE up to the absorbed lenders, so the witness after the
    walk is below the type BC writes. -/

namespace BorrowCheck.BL

variable {W : Type*} {A : Type} {K B : Type*} [Worlds W A] [Leaf K B] [LeafLe W K]

open Worlds (dead dead_mono)

/-- The walk's order side: `σ` the witness, `τ` BC's type, `σ'` the witness after the walk, `τ'` the type BC
    writes (a lender `shw b ·` at BC's place). -/
inductive WalkO (b : A) (w : W) : Share A K B → Share A K B → Share A K B → Share A K B → Prop
  | here {k kt : Share A K B} : k.pinOf = Option.none → k.isNone = false →
      WalkO b w k kt (.life .show b k) (.life .show b kt)
  | lendLive {s : A} {σ τ σ' τ' : Share A K B} : WalkO b w σ τ σ' τ' →
      WalkO b w (.life .show s σ) τ (.life .show s σ') τ'
  | lendDead {s : A} {σ τ σ' τ' : Share A K B} : dead w s → WalkO b w σ τ σ' τ' →
      WalkO b w (.life .show s σ) τ σ' τ'
  | tuple {σs τs : List (Share A K B)} {i : Nat} {σ τ σ' τ' : Share A K B} :
      σs[i]? = some σ → τs[i]? = some τ → WalkO b w σ τ σ' τ' →
      WalkO b w (.tuple σs) (.tuple τs) (.tuple (σs.set i σ')) (.tuple (τs.set i τ'))
  | con {t : B} {n : Nat} {σs τs : List (Share A K B)} {i : Nat} {σ τ σ' τ' : Share A K B} :
      σs[i]? = some σ → τs[i]? = some τ → WalkO b w σ τ σ' τ' →
      WalkO b w (.con t n σs) (.con t n τs) (.con t n (σs.set i σ')) (.con t n (τs.set i τ'))
  | pin {x : Nat} {σ τ σ' τ' : Share A K B} : WalkO b w σ τ σ' τ' → WalkO b w (.pin x σ) τ (.pin x σ') τ'
  | ptr {t : B} {σ τ σ' τ' : Share A K B} : (Leaf.isRef (K := K) t = true → τ.hollow (dead w) = false) →
      WalkO b w σ τ σ' τ' →
      WalkO b w (.ptr t σ) (.ptr t τ) (.ptr t σ') (.ptr t τ')
  | key {C P Cτ Pτ C' Cτ' : Share A K B} {a a' : A} {L : Layout B} : dead w a' = false →
      WalkO b w C Cτ C' Cτ' →
      WalkO b w (.life (.edit C P) a (.none L)) (.life (.edit Cτ Pτ) a' (.none L))
        (.life (.edit C' P) a (.none L)) (.life (.edit Cτ' Pτ) a' (.none L))
  | own {C P κ Cτ Pτ κτ C' Cτ' : Share A K B} {a a' : A} : dead w a' = false → κ.hollow (dead w) →
      κτ.hollow (dead w) → (κτ.isNone = true → κ.isNone = true) → WalkO b w C Cτ C' Cτ' →
      WalkO b w (.life (.edit C P) a κ) (.life (.edit Cτ Pτ) a' κτ) (.life (.edit C' P) a κ)
        (.life (.edit Cτ' Pτ) a' κτ)
  | wrap {C P κ τ κ' τ' : Share A K B} {e : A} : dead w e → WalkO b w κ τ κ' τ' →
      WalkO b w (.life (.edit C P) e κ) τ (.life (.edit C P) e κ') τ'
  | lendR {s : A} {σ τ σ' τ' : Share A K B} : WalkO b w σ τ σ' τ' →
      WalkO b w σ (.life .show s τ) σ' (.life .show s τ')
  | loanR {t : A} {σ τ σ' τ' : Share A K B} : dead w t → WalkO b w σ τ σ' τ' →
      WalkO b w σ (.life .none t τ) σ' (.life .none t τ')

section
variable {b : A} {w : W}

/-- A lender congruence. -/
theorem leHf_show_show {s : A} {X Y : Share A K B} (h : ∀ v, w ≤ v → v ⊩ X ≤ₕ Y) :
    w ⊩ .life .show s X ≤ₕ .life .show s Y := by
  refine leHf_show_iff.2 ⟨leF_show_left.2 (leHf_leF (h w le_rfl)), ?_, fun v hv hd => ?_⟩
  · intro u hu π k C P hm
    rw [Share.duesP_show] at hm
    exact (leHf_iff.1 (h w le_rfl)).2 u hu π k C P hm
  · exact (life_leHf_dead (fun _ _ => by simp) hd).2 (h v hv)

theorem getElem?_set_self' {α : Type*} {l : List α} {i : Nat} {x y : α} (h : l[i]? = some x) :
    (l.set i y)[i]? = some y := by
  have hi : i < l.length := by
    rcases Nat.lt_or_ge i l.length with hi | hi
    · exact hi
    · rw [List.getElem?_eq_none hi] at h; cases h
  simp [hi]

omit [LeafLe W K] in
theorem WalkO.isNoneIn {σ τ σ' τ' : Share A K B} (h : WalkO b w σ τ σ' τ') : σ.isNone = false := by
  induction h with
  | here _ hn => exact hn
  | lendR _ ih | loanR _ _ ih => exact ih
  | _ => rfl

/-- The walk is a CARVE up to the dead lenders it absorbed. -/
theorem WalkO.carve {σ τ σ' τ' : Share A K B} (h : WalkO b w σ τ σ' τ') :
    ∃ σ'', CarveS b w σ τ σ'' τ' ∧ σ''.isNone = false ∧
      (σ''.pinOf = Option.none ∨ σ'.pinOf = σ''.pinOf) ∧ ∀ v, w ≤ v → v ⊩ σ' ≤ₕ σ'' := by
  induction h with
  | here hp hn => exact ⟨_, .here hp hn, rfl, .inr rfl, fun v _ => leHf_refl v _⟩
  | lendLive _ ih =>
    obtain ⟨σ'', hc, hn, -, hl⟩ := ih
    exact ⟨_, .lendL hc, rfl, .inl rfl, fun v hv => leHf_show_show fun u hu => hl u (hv.trans hu)⟩
  | lendDead _ _ ih =>
    obtain ⟨σ'', hc, hn, -, hl⟩ := ih
    exact ⟨_, .lendL hc, rfl, .inl rfl, fun v hv => leHf_show_of_le (hl v hv)⟩
  | @tuple σs τs i σ τ σ₁ τ₁ hσ hτ _ ih =>
    obtain ⟨σ'', hc, hn, -, hl⟩ := ih
    refine ⟨_, .tuple hσ hτ hc, rfl, .inl rfl, fun v hv => ?_⟩
    have := forall₂_set_refl (R := LeHf v) (fun x => leHf_refl v x) (getElem?_set_self' (y := σ₁) hσ) (hl v hv)
    rw [List.set_set] at this
    exact leHf_tuple this
  | @con t n σs τs i σ τ σ₁ τ₁ hσ hτ _ ih =>
    obtain ⟨σ'', hc, hn, -, hl⟩ := ih
    refine ⟨_, .con hσ hτ hc, rfl, .inl rfl, fun v hv => ?_⟩
    have := forall₂_set_refl (R := LeHf v) (fun x => leHf_refl v x) (getElem?_set_self' (y := σ₁) hσ) (hl v hv)
    rw [List.set_set] at this
    exact leHf_con this
  | pin _ ih =>
    obtain ⟨σ'', hc, hn, -, hl⟩ := ih
    exact ⟨_, .pin hc, rfl, .inr rfl, fun v hv => leHf_trans pin_leHf (leHf_trans (hl v hv) leHf_pin)⟩
  | ptr hτ _ ih =>
    obtain ⟨σ'', hc, hn, hp, hl⟩ := ih
    exact ⟨_, .ptr hτ hc, rfl, .inl rfl, fun v hv => leHf_ptr (hl v hv) hp⟩
  | key ha _ ih =>
    obtain ⟨σ'', hc, hn, -, hl⟩ := ih
    exact ⟨_, .key ha hc, rfl, .inl rfl, fun v hv =>
      leHf_edit_of (hl v hv) (leHf_refl _ _) (leHf_refl _ _) (fun _ _ h => h) id⟩
  | own ha hk hkt hkn _ ih =>
    obtain ⟨σ'', hc, hn, -, hl⟩ := ih
    exact ⟨_, .own ha hk hkt hkn hc, rfl, .inl rfl, fun v hv =>
      leHf_edit_of (hl v hv) (leHf_refl _ _) (leHf_refl _ _) (fun _ _ h => h) id⟩
  | wrap he hw ih =>
    obtain ⟨σ'', hc, hn, -, hl⟩ := ih
    exact ⟨_, .wrap he hw.isNoneIn hc, rfl, .inl rfl, fun v hv =>
      leHf_edit_of (leHf_refl _ _) (leHf_refl _ _) (hl v hv) (fun _ _ h => h) (fun h => by rw [hn] at h; cases h)⟩
  | lendR _ ih =>
    obtain ⟨σ'', hc, hn, hp, hl⟩ := ih
    exact ⟨_, .lendR hc, hn, hp, hl⟩
  | loanR ht _ ih =>
    obtain ⟨σ'', hc, hn, hp, hl⟩ := ih
    exact ⟨_, .loanR ht hc, hn, hp, hl⟩

/-- The order side of the walk: the witness after the walk is below the type BC writes, at every later world,
    given the order of the (normalised) witness against BC's type. -/
theorem WalkO.sound {σ τ σ' τ' : Share A K B} (h : WalkO b w σ τ σ' τ') (hF : LeF LeHf w σ τ) :
    ∀ v, w ≤ v → v ⊩ σ ≤ₕ τ → v ⊩ σ' ≤ₕ τ' := fun v hv hO =>
  let ⟨_, hc, _, _, hl⟩ := h.carve
  leHf_trans (hl v hv) ((hc.sound hF v hv).2.2 hO)

end

end BorrowCheck.BL
