module

public import BorrowCheck.BL.Spec.DueK

@[expose] public section

/-! The atoms of a share, and finiteness of its support: an unfolding only uses the atoms of its node, by
    naturality of `Leaf.unfold` (`Leaf.unfold_map`). -/

namespace BorrowCheck.BL

variable {A : Type} {K : Type*} {B : Type*}

mutual
/-- The atoms of a share, structurally. -/
def Share.atomsL : Share A K B → List A
  | .val _ | .empty _ | .none _ => []
  | .tuple σs => Share.atomsLs σs
  | .variant _ alts => Share.atomsLAlts alts
  | .ptr _ σ | .pin _ σ => σ.atomsL
  | .life π a σ => a :: (π.atomsL ++ σ.atomsL)
  | .nom _ _ as σs => as ++ Share.atomsLs σs
  | .fn _ as _ => as
  | .ex as σ => as ++ σ.atomsL

def Access.atomsL : Access A K B → List A
  | .none | .show => []
  | .edit C P => C.atomsL ++ P.atomsL
  | .read T => T.atomsL

def Share.atomsLs : List (Share A K B) → List A
  | [] => []
  | σ :: σs => σ.atomsL ++ Share.atomsLs σs

def Share.atomsLAlts : List (Nat × List (Share A K B)) → List A
  | [] => []
  | (_, σs) :: alts => Share.atomsLs σs ++ Share.atomsLAlts alts
end

@[simp] theorem Share.atomsLs_eq : ∀ σs : List (Share A K B), Share.atomsLs σs = σs.flatMap Share.atomsL
  | [] => rfl
  | σ :: σs => by simp [Share.atomsLs, Share.atomsLs_eq σs]

@[simp] theorem Share.atomsLAlts_eq : ∀ alts : List (Nat × List (Share A K B)),
    Share.atomsLAlts alts = alts.flatMap fun a => a.2.flatMap Share.atomsL
  | [] => rfl
  | (_, σs) :: alts => by simp [Share.atomsLAlts, Share.atomsLAlts_eq alts]

section Map
variable {A' : Type} (ρ ρ' : A → A')

mutual
theorem Share.atomsL_map : ∀ σ : Share A K B, (σ.map ρ).atomsL = σ.atomsL.map ρ
  | .tuple σs => by simp only [Share.map, Share.atomsL]; exact Share.atomsLs_map σs
  | .variant _ alts => by simp only [Share.map, Share.atomsL]; exact Share.atomsLAlts_map alts
  | .ptr _ σ | .pin _ σ => by simp only [Share.map, Share.atomsL]; exact Share.atomsL_map σ
  | .life π a σ => by simp [Share.map, Share.atomsL, Access.atomsL_map π, Share.atomsL_map σ]
  | .val _ | .empty _ | .none _ => by simp [Share.map, Share.atomsL]
  | .nom _ _ as σs => by
    simp only [Share.map, Share.atomsL, List.map_append]; rw [Share.atomsLs_map σs]
  | .fn _ _ _ => by simp [Share.map, Share.atomsL]
  | .ex _ σ => by simp [Share.map, Share.atomsL, Share.atomsL_map σ]

theorem Access.atomsL_map : ∀ π : Access A K B, (π.map ρ).atomsL = π.atomsL.map ρ
  | .none | .show => by simp [Access.map, Access.atomsL]
  | .edit C P => by simp [Access.map, Access.atomsL, Share.atomsL_map C, Share.atomsL_map P]
  | .read T => by simp only [Access.map, Access.atomsL]; exact Share.atomsL_map T

theorem Share.atomsLs_map : ∀ σs : List (Share A K B),
    Share.atomsLs (Share.maps ρ σs) = (Share.atomsLs σs).map ρ
  | [] => rfl
  | σ :: σs => by simp only [Share.maps, Share.atomsLs, List.map_append, Share.atomsL_map σ, Share.atomsLs_map σs]

theorem Share.atomsLAlts_map : ∀ alts : List (Nat × List (Share A K B)),
    Share.atomsLAlts (Share.mapAlts ρ alts) = (Share.atomsLAlts alts).map ρ
  | [] => rfl
  | (_, σs) :: alts => by
    simp only [Share.mapAlts, Share.atomsLAlts, List.map_append, Share.atomsLs_map σs, Share.atomsLAlts_map alts]
end

mutual
theorem Share.map_congr : ∀ σ : Share A K B, (∀ a ∈ σ.atomsL, ρ a = ρ' a) → σ.map ρ = σ.map ρ'
  | .tuple σs, h => by
    simp only [Share.map, Share.tuple.injEq]; exact Share.maps_congr σs (by simpa [Share.atomsL] using h)
  | .variant _ alts, h => by
    simp only [Share.map, Share.variant.injEq, true_and]
    exact Share.mapAlts_congr alts (by simpa only [Share.atomsL] using h)
  | .ptr _ σ, h => by simp only [Share.map, Share.atomsL] at h ⊢; rw [Share.map_congr σ h]
  | .pin _ σ, h => by simp only [Share.map, Share.atomsL] at h ⊢; rw [Share.map_congr σ h]
  | .life π a σ, h => by
    simp only [Share.atomsL, List.mem_cons, List.mem_append] at h
    simp only [Share.map]
    rw [h a (.inl rfl), Access.map_congr π fun x hx => h x (.inr (.inl hx)),
      Share.map_congr σ fun x hx => h x (.inr (.inr hx))]
  | .val _, _ | .empty _, _ | .none _, _ => by simp [Share.map]
  | .fn _ as _, h => by
    simp only [Share.atomsL] at h
    simp only [Share.map, Share.fn.injEq, and_true, true_and]
    exact List.map_congr_left h
  | .nom _ _ as σs, h => by
    simp only [Share.atomsL, List.mem_append] at h
    simp only [Share.map]
    rw [List.map_congr_left fun x hx => h x (.inl hx), Share.maps_congr σs fun x hx => h x (.inr hx)]
  | .ex as σ, h => by
    simp only [Share.atomsL, List.mem_append] at h
    simp only [Share.map]
    rw [List.map_congr_left fun x hx => h x (.inl hx), Share.map_congr σ fun x hx => h x (.inr hx)]

theorem Access.map_congr : ∀ π : Access A K B, (∀ a ∈ π.atomsL, ρ a = ρ' a) → π.map ρ = π.map ρ'
  | .none, _ | .show, _ => by simp [Access.map]
  | .edit C P, h => by
    simp only [Access.atomsL, List.mem_append] at h
    simp only [Access.map]
    rw [Share.map_congr C fun x hx => h x (.inl hx), Share.map_congr P fun x hx => h x (.inr hx)]
  | .read T, h => by simp only [Access.atomsL] at h; simp only [Access.map]; rw [Share.map_congr T h]

theorem Share.maps_congr : ∀ σs : List (Share A K B), (∀ a ∈ Share.atomsLs σs, ρ a = ρ' a) →
    Share.maps ρ σs = Share.maps ρ' σs
  | [], _ => rfl
  | σ :: σs, h => by
    simp only [Share.atomsLs, List.mem_append] at h
    simp only [Share.maps]
    rw [Share.map_congr σ fun x hx => h x (.inl hx), Share.maps_congr σs fun x hx => h x (.inr hx)]

theorem Share.mapAlts_congr : ∀ alts : List (Nat × List (Share A K B)),
    (∀ a ∈ Share.atomsLAlts alts, ρ a = ρ' a) → Share.mapAlts ρ alts = Share.mapAlts ρ' alts
  | [], _ => rfl
  | (_, σs) :: alts, h => by
    simp only [Share.atomsLAlts, List.mem_append] at h
    simp only [Share.mapAlts]
    rw [Share.maps_congr σs fun x hx => h x (.inl hx), Share.mapAlts_congr alts fun x hx => h x (.inr hx)]
end

end Map

/-- An existential unfolding only uses the atoms and type arguments of its node, plus its bound
    existential indices. -/
theorem Leaf.unfoldEx_atoms {K : Type*} {B : Type*} [Leaf K B] (b : B) (kc : K) (as : List A)
    (σs : List (Share A K B)) {alt : NomAlt A K B} (halt : alt ∈ Leaf.unfoldEx b kc as σs)
    {σ} (hσ : σ ∈ alt.fields) {a : A} (ha : Sum.inr a ∈ σ.atomsL) :
    a ∈ as ∨ ∃ τ ∈ σs, a ∈ τ.atomsL := by
  classical
  let P : A → Prop := fun a => a ∈ as ∨ ∃ τ ∈ σs, a ∈ τ.atomsL
  let ρ₂ : A → Option A := fun a => if P a then some a else none
  have has : as.map some = as.map ρ₂ := List.map_congr_left fun y hy => (ite_eq_left (show P y from .inl hy)).symm
  have hσs : σs.map (Share.map some) = σs.map (Share.map ρ₂) :=
    List.map_congr_left fun τ hτ => Share.map_congr _ _ τ fun y hy =>
      (ite_eq_left (show P y from .inr ⟨τ, hτ, hy⟩)).symm
  have hu := (Leaf.unfoldEx_map some b kc as σs).symm.trans
    ((congrArg₂ (Leaf.unfoldEx b kc) has hσs).trans (Leaf.unfoldEx_map ρ₂ b kc as σs))
  have halt' := List.map_inj_left.1 hu alt halt
  rcases alt with ⟨t, m, fs⟩
  have hfs : fs.map (Share.map (Sum.map id some)) = fs.map (Share.map (Sum.map id ρ₂)) :=
    eq_of_heq ((NomAlt.mk.injEq t m _ t m _).mp halt').2.2
  have hσ' := congrArg Share.atomsL (List.map_inj_left.1 hfs σ hσ)
  rw [Share.atomsL_map, Share.atomsL_map] at hσ'
  have h := List.map_inj_left.1 hσ' (.inr a) ha
  simp only [Sum.map_inr, Sum.inr.injEq] at h
  by_contra hP
  rw [show ρ₂ a = none from ite_eq_right_of_eq_false _ _ (eq_false hP)] at h
  cases h

/-- Any atom occurring in an instantiated constructor field of `Leaf.unfoldEx` comes from `as`, `σs`,
    or the existential witnesses `γs`. -/
theorem Leaf.unfoldEx_inst_atoms {K : Type*} {B : Type*} [Leaf K B] (b : B) (kc : K) (as : List A)
    (σs : List (Share A K B)) {alt : NomAlt A K B} (halt : alt ∈ Leaf.unfoldEx b kc as σs)
    (γs : Fin alt.exCount → A) {σ} (hσ : σ ∈ alt.inst γs) {a : A} (ha : a ∈ σ.atomsL) :
    a ∈ as ∨ (∃ τ ∈ σs, a ∈ τ.atomsL) ∨ ∃ i : Fin alt.exCount, a = γs i := by
  obtain ⟨φ, hφ, rfl⟩ := List.mem_map.1 hσ
  rw [Share.atomsL_map] at ha
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ha
  cases x with
  | inl i => exact .inr (.inr ⟨i, rfl⟩)
  | inr y =>
    rcases Leaf.unfoldEx_atoms b kc as σs halt hφ hx with h | h
    · exact .inl h
    · exact .inr (.inl h)

/-- An unfolding (plain `exCount = 0` alternatives) only uses the atoms and the type arguments of its node. -/
theorem Leaf.unfold_atoms {K : Type*} {B : Type*} [Leaf K B] (b : B) (kc : K) (as : List A) (σs : List (Share A K B))
    {x} (hx : x ∈ Leaf.unfold b kc as σs) {σ} (hσ : σ ∈ x.2) {a} (ha : a ∈ σ.atomsL) :
    a ∈ as ∨ ∃ τ ∈ σs, a ∈ τ.atomsL := by
  obtain ⟨alt, halt, h0, rfl⟩ := NomAlt.mem_toPlain_iff.1 hx
  rcases Leaf.unfoldEx_inst_atoms b kc as σs halt (fun i => (h0 ▸ i).elim0) hσ ha with h | h | ⟨i, _⟩
  · exact .inl h
  · exact .inr h
  · exact ((h0 ▸ i) : Fin 0).elim0

variable [Leaf K B]

/-- A real due (`DueK`) sits on an atom of the share. -/
theorem Share.DueK.atom {d : A → Bool} {σ : Share A K B} {o} (ho : σ.DueK d o) : ∃ a ∈ σ.atomsL, d a := by
  induction ho with
  | tuple hm _ ih =>
    obtain ⟨a, ha, hd⟩ := ih; exact ⟨a, by simpa [Share.atomsL] using ⟨_, hm, ha⟩, hd⟩
  | variant hx hm _ ih =>
    obtain ⟨a, ha, hd⟩ := ih; exact ⟨a, by simpa [Share.atomsL] using ⟨_, _, hx, _, hm, ha⟩, hd⟩
  | ptr _ ih | pin _ ih => obtain ⟨a, ha, hd⟩ := ih; exact ⟨a, by simpa [Share.atomsL] using ha, hd⟩
  | cont _ _ ih => obtain ⟨a, ha, hd⟩ := ih; exact ⟨a, by simp [Share.atomsL, ha], hd⟩
  | here h | hereTop h _ => exact ⟨_, by simp [Share.atomsL], h⟩
  | content _ ih => obtain ⟨a, ha, hd⟩ := ih; exact ⟨a, by simp [Share.atomsL, Access.atomsL, ha], hd⟩
  | ex _ ih => obtain ⟨a, ha, hd⟩ := ih; exact ⟨a, by simp [Share.atomsL, ha], hd⟩

/-- The atoms whose death alone gives a real due (`DueK`) are finitely many (bounded by `σ.atomsL`). -/
theorem Share.suppK_finite [DecidableEq A] (σ : Share A K B) :
    ∃ S : Finset A, ∀ a, σ.duesK (fun x => decide (x = a)) ≠ ∅ → a ∈ S := by
  refine ⟨σ.atomsL.toFinset, fun a h => ?_⟩
  obtain ⟨o, ho⟩ := Set.nonempty_iff_ne_empty.2 h
  obtain ⟨a', ha', hd⟩ := Share.DueK.atom ho
  simp only [decide_eq_true_eq] at hd
  exact List.mem_toFinset.2 (hd ▸ ha')

theorem Share.DueK.mem_atomsL [DecidableEq A] {σ : Share A K B} {a : A} {o}
    (ho : σ.DueK (fun x => decide (x = a)) o) : a ∈ σ.atomsL := by
  obtain ⟨a', ha', hd⟩ := Share.DueK.atom ho
  simp only [decide_eq_true_eq] at hd
  exact hd ▸ ha'

end BorrowCheck.BL
