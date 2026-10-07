module

public import BorrowCheck.PL.Proofs.Simulation.Proofs.SubtypeReorg

@[expose] public section

namespace BorrowCheck.PL.Sim

/-! # Inserting a frame below the top bindings (Call-Init)

The pending roots `tmp ↦ A` of a call (on top of the caller environment `R`) become the
callee's inputs `xs ↦ A`, and the callee's output `o ↦ ⊥ τ_o` and a frame are inserted
below them. On the PL side the pending blocks `bs` become the input blocks, and a fresh
block `ψ` holds the output. Old positions `q < |A|` are kept, the others move by two
(`sp`); the new output position `|A|` is a leaf and the frame position has no reads. -/

variable {D : BC.DeclCtx}

/-- The renamed top bindings. -/
def topR (xs : List String) (A : List LLBC.Value) : List LLBC.EnvElem :=
  (xs.zip A).map (fun p => .binding (.named p.1) p.2)

/-- The renamed top PL bindings. -/
def topRl (xs : List String) (bs : List BlockId) : Env :=
  (xs.zip bs).map (fun p => .binding p.1 p.2)

/-- The environment before the insertion. -/
def oldE (tmp : String) (A : List LLBC.Value) (R : List LLBC.EnvElem) : LLBC.Env :=
  ⟨A.map (.binding (.named tmp)) ++ R⟩

/-- The environment after the insertion. -/
def newE (xs : List String) (A : List LLBC.Value) (o : String) (τ_o : BC.Value)
    (R : List LLBC.EnvElem) : LLBC.Env :=
  ⟨topR xs A ++ .binding (.named o) (.bot τ_o) :: .frame :: R⟩

/-- Old position ↦ new position. -/
def sp (n q : Nat) : Nat := if q < n then q else q + 2

/-- Old path ↦ new path. -/
def sh (n : Nat) (ρ : LLBC.Path) : LLBC.Path := ⟨sp n ρ.pos, ρ.projs⟩

theorem sp_inj {n q q' : Nat} (h : sp n q = sp n q') : q = q' := by
  unfold sp at h
  by_cases h₁ : q < n
  · by_cases h₂ : q' < n
    · rw [if_pos h₁, if_pos h₂] at h
      exact h
    · rw [if_pos h₁, if_neg h₂] at h
      omega
  · by_cases h₂ : q' < n
    · rw [if_neg h₁, if_pos h₂] at h
      omega
    · rw [if_neg h₁, if_neg h₂] at h
      omega

theorem sh_inj {n : Nat} {ρ ρ' : LLBC.Path} (h : sh n ρ = sh n ρ') : ρ = ρ' := by
  obtain ⟨i, P⟩ := ρ
  obtain ⟨j, Q⟩ := ρ'
  simp only [sh, LLBC.Path.mk.injEq] at h
  obtain ⟨h₁, h₂⟩ := h
  rw [sp_inj h₁, h₂]

theorem sh_append {n : Nat} (ρ : LLBC.Path) (P : LLBC.PathElems) : sh n (ρ ++ P) = sh n ρ ++ P :=
  rfl

theorem topR_length {xs : List String} {A : List LLBC.Value} (hx : xs.length = A.length) :
    (topR xs A).length = A.length := by
  simp [topR, hx]

theorem topR_get {xs : List String} {A : List LLBC.Value} (hx : xs.length = A.length) {q : Nat}
    (hq : q < A.length) :
    (topR xs A)[q]? = some (.binding (.named (xs[q]'(hx ▸ hq))) A[q]) := by
  simp [topR, hq, hx ▸ hq]

section Elems

variable {tmp o : String} {xs : List String} {A : List LLBC.Value} {R : List LLBC.EnvElem}
  {τ_o : BC.Value}

theorem oldE_get_lt {q : Nat} (hq : q < A.length) :
    (oldE tmp A R).elems[q]? = some (.binding (.named tmp) A[q]) := by
  simp only [oldE]
  rw [List.getElem?_append_left (by simpa using hq)]
  simp [hq]

theorem oldE_get_ge {q : Nat} (hq : A.length ≤ q) :
    (oldE tmp A R).elems[q]? = R[q - A.length]? := by
  simp only [oldE]
  rw [List.getElem?_append_right (by simpa using hq), List.length_map]

theorem newE_get_lt (hx : xs.length = A.length) {q : Nat} (hq : q < A.length) :
    (newE xs A o τ_o R).elems[q]? = some (.binding (.named (xs[q]'(hx ▸ hq))) A[q]) := by
  simp only [newE]
  rw [List.getElem?_append_left (by rw [topR_length hx]; exact hq), topR_get hx hq]

theorem newE_get_out (hx : xs.length = A.length) :
    (newE xs A o τ_o R).elems[A.length]? = some (.binding (.named o) (.bot τ_o)) := by
  simp only [newE]
  rw [List.getElem?_append_right (by rw [topR_length hx]), topR_length hx]
  simp

theorem newE_get_frame (hx : xs.length = A.length) :
    (newE xs A o τ_o R).elems[A.length + 1]? = some .frame := by
  simp only [newE]
  rw [List.getElem?_append_right (by rw [topR_length hx]; omega), topR_length hx]
  simp

theorem newE_get_ge (hx : xs.length = A.length) {q : Nat} (hq : A.length ≤ q) :
    (newE xs A o τ_o R).elems[q + 2]? = (oldE tmp A R).elems[q]? := by
  rw [oldE_get_ge hq]
  simp only [newE]
  rw [List.getElem?_append_right (by rw [topR_length hx]; omega), topR_length hx]
  rw [show q + 2 - A.length = (q - A.length) + 1 + 1 by omega]
  simp

/-- An element of the new environment at an old position, up to the binder name. -/
theorem newE_get_sp (hx : xs.length = A.length) (q : Nat) :
    (∃ x₀ x v, (oldE tmp A R).elems[q]? = some (.binding (.named x₀) v) ∧
        (newE xs A o τ_o R).elems[sp A.length q]? = some (.binding (.named x) v)) ∨
      (newE xs A o τ_o R).elems[sp A.length q]? = (oldE tmp A R).elems[q]? := by
  unfold sp
  by_cases hq : q < A.length
  · rw [if_pos hq]
    exact .inl ⟨tmp, _, A[q], oldE_get_lt hq, newE_get_lt hx hq⟩
  · rw [if_neg hq]
    exact .inr (newE_get_ge hx (by omega))

theorem newE_lookup_sp (hx : xs.length = A.length) (q : Nat) :
    (newE xs A o τ_o R).lookup (sp A.length q) = (oldE tmp A R).lookup q := by
  simp only [LLBC.Env.lookup]
  rcases newE_get_sp (tmp := tmp) (o := o) (τ_o := τ_o) (R := R) hx q with
    ⟨x₀, x, v, h₁, h₂⟩ | h
  · rw [h₁, h₂]
    rfl
  · rw [h]

theorem newE_lookup_cases (hx : xs.length = A.length) {p : Nat} {v : LLBC.Value}
    (h : (newE xs A o τ_o R).lookup p = some v) :
    (p = A.length ∧ v = .bot τ_o) ∨ ∃ q, p = sp A.length q ∧ (oldE tmp A R).lookup q = some v := by
  by_cases hp : p < A.length
  · refine .inr ⟨p, by simp [sp, hp], ?_⟩
    rw [← newE_lookup_sp hx p]
    simpa [sp, hp] using h
  · by_cases hpn : p = A.length
    · subst hpn
      simp only [LLBC.Env.lookup, newE_get_out hx, Option.bind_some, Option.some.injEq] at h
      exact .inl ⟨rfl, h.symm⟩
    · by_cases hpf : p = A.length + 1
      · subst hpf
        simp [LLBC.Env.lookup, newE_get_frame hx] at h
      · refine .inr ⟨p - 2, by simp only [sp]; rw [if_neg (by omega)]; omega, ?_⟩
        rw [← newE_lookup_sp hx (p - 2)]
        simpa [sp, show ¬ p - 2 < A.length by omega, show p - 2 + 2 = p by omega] using h

theorem newE_read_fwd (hx : xs.length = A.length) {ρ : LLBC.Path} {v : LLBC.Value}
    (h : LLBC.EnvRead (oldE tmp A R) ρ v) :
    LLBC.EnvRead (newE xs A o τ_o R) (sh A.length ρ) v := by
  cases h with
  | base hl hr =>
      refine .base ?_ hr
      change (newE xs A o τ_o R).lookup (sp A.length ρ.pos) = _
      rw [newE_lookup_sp hx]
      exact hl

theorem newE_read_bwd (hx : xs.length = A.length) {ρ : LLBC.Path} {v : LLBC.Value}
    (h : LLBC.EnvRead (newE xs A o τ_o R) ρ v) :
    (ρ = ⟨A.length, []⟩ ∧ v = .bot τ_o) ∨
      ∃ ρ₀, ρ = sh A.length ρ₀ ∧ LLBC.EnvRead (oldE tmp A R) ρ₀ v := by
  cases h with
  | base hl hr =>
      rcases newE_lookup_cases (tmp := tmp) hx hl with ⟨hp, hv⟩ | ⟨q, hq, hl'⟩
      · subst hv
        obtain ⟨hP, rfl⟩ := read_leaf hr rfl
        obtain ⟨i, P⟩ := ρ
        simp only at hp hP
        subst hp hP
        exact .inl ⟨rfl, rfl⟩
      · obtain ⟨i, P⟩ := ρ
        simp only at hq hl' hr
        subst hq
        exact .inr ⟨⟨q, P⟩, rfl, .base hl' hr⟩

end Elems

/-! ## Binders -/

theorem MatchedBinder.unbelowR {x : String} {i : BlockId} {T_l : Env} {T : List LLBC.EnvElem} :
    ∀ {A : List LLBC.Value} {xs : List String} {bs : List BlockId}, xs.length = A.length →
      bs.length = A.length → ∀ {j : Nat},
      MatchedBinder x i (topRl xs bs ++ T_l) (topR xs A ++ T) j →
      (∃ k, ∃ hk : k < bs.length, i = bs[k] ∧ j = k) ∨
        ∃ j', j = j' + A.length ∧ MatchedBinder x i T_l T j' := by
  intro A
  induction A with
  | nil =>
      intro xs bs hx hb j hm
      obtain rfl : xs = [] := List.eq_nil_of_length_eq_zero hx
      obtain rfl : bs = [] := List.eq_nil_of_length_eq_zero hb
      exact .inr ⟨j, by simp, hm⟩
  | cons v A ih =>
      intro xs bs hx hb j hm
      cases xs with
      | nil => simp at hx
      | cons y xs =>
          cases bs with
          | nil => simp at hb
          | cons φ bs =>
              cases hm with
              | here h1 h2 hj =>
                  cases h1
                  subst hj
                  exact .inl ⟨0, by simp, rfl, rfl⟩
              | frame h1 => cases h1
              | binder h1 h2 hm' hj =>
                  cases h1
                  cases h2
                  subst hj
                  rcases ih (Nat.succ.inj hx) (Nat.succ.inj hb) hm' with ⟨k, hk, hi, hj⟩ |
                    ⟨j', hj, hm''⟩
                  · exact .inl ⟨k + 1, by simpa using hk, by simpa using hi, by omega⟩
                  · subst hj
                    exact .inr ⟨j', by simp [Nat.add_assoc], hm''⟩
              | anon h2 => cases h2

theorem Aligned.topR {T_l : Env} {T : List LLBC.EnvElem} (h : Aligned T_l T) :
    ∀ {A : List LLBC.Value} {xs : List String} {bs : List BlockId}, xs.length = A.length →
      bs.length = A.length → Aligned (topRl xs bs ++ T_l) (topR xs A ++ T) := by
  intro A
  induction A with
  | nil =>
      intro xs bs hx hb
      obtain rfl : xs = [] := List.eq_nil_of_length_eq_zero hx
      obtain rfl : bs = [] := List.eq_nil_of_length_eq_zero hb
      exact h
  | cons v A ih =>
      intro xs bs hx hb
      cases xs with
      | nil => simp at hx
      | cons y xs =>
          cases bs with
          | nil => simp at hb
          | cons φ bs => exact .binder (ih (Nat.succ.inj hx) (Nat.succ.inj hb)) rfl rfl

section Transport

variable {tmp o : String} {xs : List String} {A : List LLBC.Value} {R : List LLBC.EnvElem}
  {τ_o : BC.Value} {bs : List BlockId} {E : Env} {ψ : BlockId} {σ : IdSubst}

theorem newE_read_sh (hx : xs.length = A.length) {ρ : LLBC.Path} {v : LLBC.Value}
    (h : LLBC.EnvRead (newE xs A o τ_o R) (sh A.length ρ) v) : LLBC.EnvRead (oldE tmp A R) ρ v := by
  rcases newE_read_bwd (tmp := tmp) hx h with ⟨he, _⟩ | ⟨ρ₀, he, h₀⟩
  · exfalso
    have := congrArg LLBC.Path.pos he
    simp only [sh, sp] at this
    split_ifs at this with h₁
    · omega
    · omega
  · rw [sh_inj he]
    exact h₀

theorem sh_ne_out {ρ : LLBC.Path} {n : Nat} {X : LLBC.PathElems} : sh n ρ ≠ ⟨n, X⟩ := by
  intro he
  have := congrArg LLBC.Path.pos he
  simp only [sh, sp] at this
  split_ifs at this with h₁
  · omega
  · omega

theorem newE_root_bwd (hx : xs.length = A.length) {p : Nat} {x : String} {v : LLBC.Value}
    (h : (newE xs A o τ_o R).elems[p]? = some (.binding (.named x) v)) :
    p = A.length ∨ ∃ q x₀, p = sp A.length q ∧
      (oldE tmp A R).elems[q]? = some (.binding (.named x₀) v) := by
  by_cases hp : p < A.length
  · refine .inr ⟨p, tmp, by simp [sp, hp], ?_⟩
    rw [newE_get_lt hx hp] at h
    cases h
    exact oldE_get_lt hp
  · by_cases hpn : p = A.length
    · exact .inl hpn
    · by_cases hpf : p = A.length + 1
      · subst hpf
        rw [newE_get_frame hx] at h
        cases h
      · refine .inr ⟨p - 2, x, by simp only [sp]; rw [if_neg (by omega)]; omega, ?_⟩
        rw [← newE_get_ge (xs := xs) (o := o) (τ_o := τ_o) hx (by omega),
          show p - 2 + 2 = p by omega]
        exact h

theorem reach_bwd (hx : xs.length = A.length) {ρ : LLBC.Path}
    (h : Reach (newE xs A o τ_o R) ρ) :
    (∃ X, ρ = ⟨A.length, X⟩) ∨ ∃ ρ₀, ρ = sh A.length ρ₀ ∧ Reach (oldE tmp A R) ρ₀ := by
  induction h with
  | root hget hρ =>
      subst hρ
      rcases newE_root_bwd (tmp := tmp) hx hget with hp | ⟨q, x₀, hp, hq⟩
      · exact .inl ⟨[], by rw [hp]⟩
      · exact .inr ⟨⟨q, []⟩, by rw [hp]; rfl, .root hq rfl⟩
  | child _ hread hstep he hρ ih =>
      subst hρ
      rcases ih with ⟨X, rfl⟩ | ⟨ρ₀, rfl, h₀⟩
      · exact .inl ⟨_, rfl⟩
      · exact .inr ⟨ρ₀ ++ [_], rfl, .child h₀ (newE_read_sh hx hread) hstep he rfl⟩
  | mutLoan _ hl hb hρ ih =>
      subst hρ
      rcases newE_read_bwd (tmp := tmp) hx hb with ⟨_, hv⟩ | ⟨ρ_b, rfl, hb₀⟩
      · cases hv
      · rcases ih with ⟨X, rfl⟩ | ⟨ρ₀, rfl, h₀⟩
        · rcases newE_read_bwd (tmp := tmp) hx hl with ⟨_, hv⟩ | ⟨ρ₁, he, _⟩
          · cases hv
          · exact absurd he.symm sh_ne_out
        · exact .inr ⟨_, rfl, .mutLoan h₀ (newE_read_sh hx hl) hb₀ rfl⟩
  | cyclicMutLoan _ hl hb hρ ih =>
      subst hρ
      rcases newE_read_bwd (tmp := tmp) hx hb with ⟨_, hv⟩ | ⟨ρ_b, rfl, hb₀⟩
      · cases hv
      · rcases ih with ⟨X, rfl⟩ | ⟨ρ₀, rfl, h₀⟩
        · rcases newE_read_bwd (tmp := tmp) hx hl with ⟨_, hv⟩ | ⟨ρ₁, he, _⟩
          · cases hv
          · exact absurd he.symm sh_ne_out
        · exact .inr ⟨_, rfl, .cyclicMutLoan h₀ (newE_read_sh hx hl) hb₀ rfl⟩
  | shrBorrow _ hb hl hρ ih =>
      subst hρ
      rcases newE_read_bwd (tmp := tmp) hx hl with ⟨_, hv⟩ | ⟨ρ_l, rfl, hl₀⟩
      · cases hv
      · rcases ih with ⟨X, rfl⟩ | ⟨ρ₀, rfl, h₀⟩
        · rcases newE_read_bwd (tmp := tmp) hx hb with ⟨_, hv⟩ | ⟨ρ₁, he, _⟩
          · cases hv
          · exact absurd he.symm sh_ne_out
        · exact .inr ⟨_, rfl, .shrBorrow h₀ (newE_read_sh hx hb) hl₀ rfl⟩
  | resBorrow _ hb hl hρ ih =>
      subst hρ
      rcases newE_read_bwd (tmp := tmp) hx hl with ⟨_, hv⟩ | ⟨ρ_l, rfl, hl₀⟩
      · cases hv
      · rcases ih with ⟨X, rfl⟩ | ⟨ρ₀, rfl, h₀⟩
        · rcases newE_read_bwd (tmp := tmp) hx hb with ⟨_, hv⟩ | ⟨ρ₁, he, _⟩
          · cases hv
          · exact absurd he.symm sh_ne_out
        · exact .inr ⟨_, rfl, .resBorrow h₀ (newE_read_sh hx hb) hl₀ rfl⟩
  | cyclicResBorrow _ hb hl hρ ih =>
      subst hρ
      rcases newE_read_bwd (tmp := tmp) hx hl with ⟨_, hv⟩ | ⟨ρ_l, rfl, hl₀⟩
      · cases hv
      · rcases ih with ⟨X, rfl⟩ | ⟨ρ₀, rfl, h₀⟩
        · rcases newE_read_bwd (tmp := tmp) hx hb with ⟨_, hv⟩ | ⟨ρ₁, he, _⟩
          · cases hv
          · exact absurd he.symm sh_ne_out
        · exact .inr ⟨_, rfl, .cyclicResBorrow h₀ (newE_read_sh hx hb) hl₀ rfl⟩

theorem mb_bwd (hx : xs.length = A.length) (hb : bs.length = A.length) {x : String} {i : BlockId}
    {p : Nat} (hm : MatchedBinder x i (topRl xs bs ++ .binding o ψ :: .frame :: E)
      (newE xs A o τ_o R).elems p) :
    (p = A.length ∧ i = ψ) ∨ ∃ q x₀, p = sp A.length q ∧
      MatchedBinder x₀ i (bs.map (EnvElem.binding tmp) ++ E) (oldE tmp A R).elems q := by
  rcases MatchedBinder.unbelowR hx hb hm with ⟨k, hk, hi, hj⟩ | ⟨j', hj, hm₁⟩
  · subst hi hj
    refine .inr ⟨p, tmp, by simp only [sp]; rw [if_pos (by omega)], ?_⟩
    exact MatchedBinder.pending (Ω := ⟨R⟩) (P := bs) (L := A) hb hk
  · subst hj
    cases hm₁ with
    | here h1 h2 hj =>
        cases h1
        subst hj
        exact .inl ⟨by simp, rfl⟩
    | frame h1 => cases h1
    | binder h1 h2 hm₂ hj =>
        cases h1
        cases h2
        subst hj
        cases hm₂ with
        | here h1 => cases h1
        | frame h1 h2 hm₃ hj₂ =>
            cases h1
            cases h2
            subst hj₂
            rename_i j₃
            refine .inr ⟨j₃ + A.length, x, by simp only [sp]; rw [if_neg (by omega)]; omega, ?_⟩
            exact MatchedBinder.underPend (Ω := ⟨R⟩) hm₃ hb
        | binder h1 => cases h1
        | anon h2 => cases h2
    | anon h2 => cases h2

theorem loc_bwd (hx : xs.length = A.length) (hb : bs.length = A.length) {ρ : LLBC.Path} {q : Path}
    (hl : Loc (topRl xs bs ++ .binding o ψ :: .frame :: E) (newE xs A o τ_o R) σ ρ q) :
    (ρ = ⟨A.length, []⟩ ∧ q = ⟨ψ, []⟩) ∨
      ∃ ρ₀, ρ = sh A.length ρ₀ ∧ Loc (bs.map (EnvElem.binding tmp) ++ E) (oldE tmp A R) σ ρ₀ q := by
  induction hl with
  | binder hm hρ hπ =>
      subst hρ hπ
      rcases mb_bwd (tmp := tmp) hx hb hm with ⟨hp, hi⟩ | ⟨q₀, x₀, hp, hm₀⟩
      · subst hp hi
        exact .inl ⟨rfl, rfl⟩
      · subst hp
        exact .inr ⟨⟨q₀, []⟩, rfl, .binder hm₀ rfl rfl⟩
  | loan hread hloan hσ =>
      rcases newE_read_bwd (tmp := tmp) hx hread with ⟨_, rfl⟩ | ⟨ρ₀, rfl, h₀⟩
      · cases hloan
      · exact .inr ⟨ρ₀, rfl, .loan h₀ hloan hσ⟩
  | mutBorrow hread hσ hρ =>
      subst hρ
      rcases newE_read_bwd (tmp := tmp) hx hread with ⟨_, hv⟩ | ⟨ρ₀, rfl, h₀⟩
      · cases hv
      · exact .inr ⟨ρ₀ ++ [_], rfl, .mutBorrow h₀ hσ rfl⟩
  | cyclicMutBorrow hread hσ hρ =>
      subst hρ
      rcases newE_read_bwd (tmp := tmp) hx hread with ⟨_, hv⟩ | ⟨ρ₀, rfl, h₀⟩
      · cases hv
      · exact .inr ⟨ρ₀ ++ [_], rfl, .cyclicMutBorrow h₀ hσ rfl⟩
  | box hread hσ hρ hπ =>
      subst hρ
      rcases newE_read_bwd (tmp := tmp) hx hread with ⟨_, hv⟩ | ⟨ρ₀, rfl, h₀⟩
      · cases hv
      · exact .inr ⟨ρ₀ ++ [_], rfl, .box h₀ hσ rfl hπ⟩
  | field _ hread hf hρ hπ ih =>
      subst hρ hπ
      rcases ih with ⟨rfl, rfl⟩ | ⟨ρ₀, rfl, h₀⟩
      · rcases newE_read_bwd (tmp := tmp) hx hread with ⟨_, rfl⟩ | ⟨ρ₁, he, _⟩
        · exact absurd hf (not_hasField_of (fun _ h => by cases h) (fun _ _ _ _ h => by cases h))
        · exact absurd he.symm sh_ne_out
      · exact .inr ⟨ρ₀ ++ [_], rfl, .field h₀ (newE_read_sh hx hread) hf rfl rfl⟩
  | transparentLoan _ hread ht hρ ih =>
      subst hρ
      rcases ih with ⟨rfl, rfl⟩ | ⟨ρ₀, rfl, h₀⟩
      · rcases newE_read_bwd (tmp := tmp) hx hread with ⟨_, rfl⟩ | ⟨ρ₁, he, _⟩
        · exact absurd ht (not_transparentLoan_of (fun _ _ h => by cases h)
            (fun _ _ _ h => by cases h) (fun _ _ _ h => by cases h))
        · exact absurd he.symm sh_ne_out
      · exact .inr ⟨ρ₀ ++ [_], rfl, .transparentLoan h₀ (newE_read_sh hx hread) ht rfl⟩

theorem inPlace_fwd (hx : xs.length = A.length) {a c : LLBC.Path} {Pi : PathElems}
    (h : InPlace (oldE tmp A R) a Pi c) :
    InPlace (newE xs A o τ_o R) (sh A.length a) Pi (sh A.length c) := by
  induction h with
  | base hPi hρ =>
      subst hρ
      exact .base hPi rfl
  | field hread hf _ hPi ih => exact .field (newE_read_fwd hx hread) hf ih hPi
  | transparentLoan hread ht _ ih => exact .transparentLoan (newE_read_fwd hx hread) ht ih
  | mutLoan hl hb _ ih => exact .mutLoan (newE_read_fwd hx hl) (newE_read_fwd hx hb) ih
  | cyclicMutLoan hl hb _ ih =>
      exact .cyclicMutLoan (newE_read_fwd hx hl) (newE_read_fwd hx hb) ih

theorem dep_bwd (hx : xs.length = A.length) {ℓ ℓ' : LLBC.LoanId} {k : Nat}
    (h : BorrowDep (newE xs A o τ_o R) ℓ ℓ' k) : BorrowDep (oldE tmp A R) ℓ ℓ' k := by
  induction h with
  | borrow hread hcur hpath hex hk =>
      rcases newE_read_bwd (tmp := tmp) hx hread with ⟨_, rfl⟩ | ⟨ρ₀, rfl, h₀⟩
      · cases hcur
      · exact .borrow h₀ hcur hpath hex hk
  | loan hread hcur hpath hex hk =>
      rcases newE_read_bwd (tmp := tmp) hx hread with ⟨_, rfl⟩ | ⟨ρ₀, rfl, h₀⟩
      · cases hcur
      · exact .loan h₀ hcur hpath hex hk
  | trans _ _ hn ih₁ ih₂ => exact .trans ih₁ ih₂ hn

theorem mem_bindings_iff {Ω : LLBC.Env} {b : LLBC.Binder} {v : LLBC.Value} :
    (b, v) ∈ Ω.bindings ↔ LLBC.EnvElem.binding b v ∈ Ω.elems := by
  simp only [LLBC.Env.bindings, List.mem_filterMap]
  constructor
  · rintro ⟨e, he, hfe⟩
    cases e with
    | binding b' v' =>
        simp only [Option.some.injEq, Prod.mk.injEq] at hfe
        obtain ⟨rfl, rfl⟩ := hfe
        exact he
    | frame => cases hfe
  · intro h
    exact ⟨_, h, rfl⟩

theorem topRl_blocks (f : EnvElem → Option BlockId) (hf : ∀ x i, f (.binding x i) = some i) :
    ∀ {xs : List String} {bs : List BlockId}, xs.length = bs.length →
      (topRl xs bs).filterMap f = bs
  | [], [], _ => rfl
  | _ :: xs, _ :: bs, h => by
      simp only [topRl, List.zip_cons_cons, List.map_cons, List.filterMap_cons, hf]
      exact congrArg _ (topRl_blocks f hf (xs := xs) (bs := bs) (Nat.succ.inj h))
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h

theorem map_binding_blocks (f : EnvElem → Option BlockId) (hf : ∀ x i, f (.binding x i) = some i)
    (tmp : String) : ∀ (bs : List BlockId), (bs.map (EnvElem.binding tmp)).filterMap f = bs
  | [] => rfl
  | _ :: bs => by
      simp only [List.map_cons, List.filterMap_cons, hf]
      exact congrArg _ (map_binding_blocks f hf tmp bs)

theorem insert_inv (hx : xs.length = A.length) (hb : bs.length = A.length) {H : Heap}
    (hn : NInv D H (bs.map (EnvElem.binding tmp) ++ E) (oldE tmp A R) σ) (hψ : ψ ∉ H.dom) :
    EnvInv D (newE xs A o τ_o R) ∧
      Separated (topRl xs bs ++ .binding o ψ :: .frame :: E) (newE xs A o τ_o R) σ ∧
      ∀ n, EnvRel D (H.update ψ (.value (.bot τ_o))) (newE xs A o τ_o R) σ n
        (topRl xs bs ++ .binding o ψ :: .frame :: E) (newE xs A o τ_o R) := by
  have henv : EnvInv D (newE xs A o τ_o R) := by
    refine ⟨fun b v hm => ?_, fun ρ ρ' v v' ℓ hr hr' hl hl' => ?_,
      fun ρ ρ' v v' ℓ hr hr' hl hl' => ?_, fun ρ v_l ℓ hr hl => ?_, fun ρ v_b ℓ hr hl => ?_,
      fun ρ_b ρ_l ℓ τ v_l hb' hl hloan => ?_, fun ρ ρ' bx v w hr hr' => ?_,
      fun ℓ k hd => hn.env.acyclic ℓ k (dep_bwd hx hd)⟩
    · rw [mem_bindings_iff] at hm
      simp only [newE, List.mem_append, List.mem_cons] at hm
      rcases hm with hm | hm | hm | hm
      · simp only [topR, List.mem_map] at hm
        obtain ⟨⟨y, u⟩, hyu, he⟩ := hm
        simp only [LLBC.EnvElem.binding.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        refine hn.env.layoutWf (.named tmp) u (mem_bindings_iff.mpr ?_)
        simp only [oldE, List.mem_append, List.mem_map]
        exact .inl ⟨u, List.of_mem_zip hyu |>.2, rfl⟩
      · simp only [LLBC.EnvElem.binding.injEq] at hm
        obtain ⟨rfl, rfl⟩ := hm
        exact .intro ⟨τ_o, by simp [LLBC.Value.layout]⟩ (fun _ hu => by cases hu) trivial
      · cases hm
      · exact hn.env.layoutWf b v (mem_bindings_iff.mpr (by simp [oldE, hm]))
    · rcases newE_read_bwd (tmp := tmp) hx hr with ⟨_, rfl⟩ | ⟨ρ₀, rfl, h₀⟩
      · cases hl
      · rcases newE_read_bwd (tmp := tmp) hx hr' with ⟨_, rfl⟩ | ⟨ρ₀', rfl, h₀'⟩
        · cases hl'
        · rw [hn.env.loanUnique _ _ _ _ ℓ h₀ h₀' hl hl']
    · rcases newE_read_bwd (tmp := tmp) hx hr with ⟨_, rfl⟩ | ⟨ρ₀, rfl, h₀⟩
      · cases hl
      · rcases newE_read_bwd (tmp := tmp) hx hr' with ⟨_, rfl⟩ | ⟨ρ₀', rfl, h₀'⟩
        · cases hl'
        · rw [hn.env.exclusiveUnique _ _ _ _ ℓ h₀ h₀' hl hl']
    · rcases newE_read_bwd (tmp := tmp) hx hr with ⟨_, rfl⟩ | ⟨ρ₀, rfl, h₀⟩
      · cases hl
      · obtain ⟨ρ', v_b, hb₀, hlink⟩ := hn.env.exclusiveLoanLinked _ _ ℓ h₀ hl
        exact ⟨_, v_b, newE_read_fwd hx hb₀, hlink⟩
    · rcases newE_read_bwd (tmp := tmp) hx hr with ⟨_, rfl⟩ | ⟨ρ₀, rfl, h₀⟩
      · cases hl
      · obtain ⟨ρ', v_l, hl₀, hlink⟩ := hn.env.exclusiveLinked _ _ ℓ h₀ hl
        exact ⟨_, v_l, newE_read_fwd hx hl₀, hlink⟩
    · rcases newE_read_bwd (tmp := tmp) hx hb' with ⟨_, hv⟩ | ⟨ρ₀, rfl, h₀⟩
      · cases hv
      · rcases newE_read_bwd (tmp := tmp) hx hl with ⟨_, rfl⟩ | ⟨ρ₀', rfl, h₀'⟩
        · cases hloan
        · exact hn.env.shrBorrowLoan _ _ ℓ τ v_l h₀ h₀' hloan
    · rcases newE_read_bwd (tmp := tmp) hx hr with ⟨_, hv⟩ | ⟨ρ₀, rfl, h₀⟩
      · cases hv
      · rcases newE_read_bwd (tmp := tmp) hx hr' with ⟨_, hv⟩ | ⟨ρ₀', rfl, h₀'⟩
        · cases hv
        · rw [hn.env.boxUnique _ _ bx v w h₀ h₀']
  have hsep : Separated (topRl xs bs ++ .binding o ψ :: .frame :: E) (newE xs A o τ_o R) σ := by
    refine ⟨fun ρ q q' hl hl' => ?_, fun ρ ρ' q Pi v v' hl hl' hr hr' hc hc' => ?_,
      fun b i x hσ hm => ?_, ?_⟩
    · rcases loc_bwd (tmp := tmp) hx hb hl with ⟨rfl, rfl⟩ | ⟨ρ₀, rfl, h₀⟩
      · rcases loc_bwd (tmp := tmp) hx hb hl' with ⟨_, rfl⟩ | ⟨ρ₀', he, _⟩
        · rfl
        · exact absurd he.symm sh_ne_out
      · rcases loc_bwd (tmp := tmp) hx hb hl' with ⟨he, _⟩ | ⟨ρ₀', he, h₀'⟩
        · exact absurd he sh_ne_out
        · cases sh_inj he
          exact hn.sep.locUnique _ _ _ h₀ h₀'
    · rcases loc_bwd (tmp := tmp) hx hb hl with ⟨rfl, rfl⟩ | ⟨ρ₀, rfl, h₀⟩
      · rcases loc_bwd (tmp := tmp) hx hb hl' with ⟨rfl, hq⟩ | ⟨ρ₀', rfl, h₀'⟩
        · have hPi : Pi = [] := congrArg Path.projs hq
          subst hPi
          exact .base rfl rfl
        · exact absurd (hn.dom _ _ h₀') hψ
      · rcases loc_bwd (tmp := tmp) hx hb hl' with ⟨_, hq⟩ | ⟨ρ₀', rfl, h₀'⟩
        · have : q.id_block = ψ := congrArg Path.id_block hq
          exact absurd (this ▸ hn.dom _ _ h₀) hψ
        · exact inPlace_fwd hx (hn.sep.inPlace _ _ q Pi v v' h₀ h₀' (newE_read_sh hx hr)
            (newE_read_sh hx hr') hc hc')
    · simp only [List.mem_append, List.mem_cons] at hm
      rcases hm with hm | hm | hm | hm
      · simp only [topRl, List.mem_map] at hm
        obtain ⟨⟨y, j⟩, hyj, he⟩ := hm
        simp only [EnvElem.binding.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        exact hn.sep.boxFresh b _ tmp hσ (List.mem_append_left _
          (List.mem_map.mpr ⟨_, (List.of_mem_zip hyj).2, rfl⟩))
      · simp only [EnvElem.binding.injEq] at hm
        obtain ⟨rfl, rfl⟩ := hm
        exact hψ (hn.boxDom _ _ hσ)
      · cases hm
      · exact hn.sep.boxFresh b i x hσ (List.mem_append_right _ hm)
    · have hold := hn.sep.blocksDistinct
      rw [List.filterMap_append, map_binding_blocks _ (fun _ _ => rfl)] at hold
      rw [List.filterMap_append, topRl_blocks _ (fun _ _ => rfl) (hx.trans hb.symm)]
      simp only [List.filterMap_cons]
      refine List.nodup_middle.mpr (List.nodup_cons.mpr ⟨fun hm => ?_, hold⟩)
      rcases List.mem_append.mp hm with h | h
      · exact hψ (hn.bind tmp ψ (List.mem_append_left _ (List.mem_map.mpr ⟨ψ, h, rfl⟩)))
      · obtain ⟨e, he, hfe⟩ := List.mem_filterMap.mp h
        cases e with
        | binding y j =>
            cases hfe
            exact hψ (hn.bind y _ (List.mem_append_right _ he))
        | frame => cases hfe
  refine ⟨henv, hsep, ?_⟩
  have hal₀ := Aligned.unpend (Ω_l := E) (es := R) hb ((hn.rel 1).aligned)
  have hal : Aligned (topRl xs bs ++ .binding o ψ :: .frame :: E) (newE xs A o τ_o R).elems :=
    Aligned.topR (.binder (.frame hal₀ rfl rfl) rfl rfl) hx hb
  refine EnvRel.ofLocal henv hal fun ρ q hr hl => ?_
  rcases loc_bwd (tmp := tmp) hx hb hl with ⟨rfl, rfl⟩ | ⟨ρ₀, rfl, h₀⟩
  · refine ⟨.bot τ_o, .bot τ_o, .base ?_ (.base rfl rfl),
      .base rfl (Heap.lookup_update_self _ _ _) (.empty rfl rfl), ?_, ?_⟩
    · simp [LLBC.Env.lookup, newE_get_out hx]
    · exact ⟨τ_o, τ_o, by simp [Value.layout], by simp [LLBC.Value.layout], .refl rfl⟩
    · exact ⟨τ_o, by simp [Value.HasLayout, Value.layout], .refl rfl⟩
  · rcases reach_bwd (tmp := tmp) hx hr with ⟨X, he⟩ | ⟨ρ₁, he, hr₁⟩
    · exact absurd he sh_ne_out
    · cases sh_inj he
      obtain ⟨u, x, hu, hx', hok, _⟩ := Reach.localOK hn.env hn.sep hn.rel hr₁ h₀
      refine ⟨u, x, newE_read_fwd hx hu, HeapRead.update_fresh hψ hx', ?_⟩
      refine hok.transportH (R := fun a c => a = c) (.refl rfl) (LayRel.refl u)
        (fun _ _ hp => hp) (fun _ _ hb' => hb') (fun _ _ _ _ _ hb' => ⟨_, _, newE_read_fwd hx hb'⟩)
        (fun _ _ _ _ _ _ hb' => ⟨_, _, _, newE_read_fwd hx hb'⟩)
        (fun _ _ _ _ _ _ hl' => ⟨_, _, _, newE_read_fwd hx hl'⟩)
        (fun _ _ _ _ _ _ hl' => ⟨_, _, _, newE_read_fwd hx hl'⟩)
        (fun _ _ _ _ _ hsl => ?_) (fun _ _ _ _ _ _ hh => HeapRead.update_fresh hψ hh)
        (fun _ _ _ _ _ _ _ _ _ hh => HeapRead.update_fresh hψ hh)
        (fun _ _ _ _ _ _ hh => HeapRead.update_fresh hψ hh)
        (fun _ _ _ _ _ _ hh => HeapRead.update_fresh hψ hh)
        (fun _ _ _ _ _ _ hh => HeapRead.update_fresh hψ hh)
      rcases newE_read_bwd (tmp := tmp) hx hsl with ⟨_, hv⟩ | ⟨ρ₂, _, h₂⟩
      · cases hv
      · exact ⟨_, _, h₂⟩

end Transport

/-! ## Allocation of the callee frame -/

/-- The heap built by `AllocFrame` with the chosen blocks `ids`. -/
def allocH (H : Heap) : List (String × Value) → List BlockId → Heap
  | (_, v) :: vars, i :: ids => (allocH H vars ids).update i (.value v)
  | _, _ => H

/-- The environment built by `AllocFrame` with the chosen blocks `ids`. -/
def allocE (Ω : Env) : List (String × Value) → List BlockId → Env
  | (x, _) :: vars, i :: ids => .binding x i :: allocE Ω vars ids
  | _, _ => .frame :: Ω

theorem allocH_dom {H : Heap} : ∀ {vars : List (String × Value)} {ids : List BlockId} {i : BlockId},
    i ∈ (allocH H vars ids).dom → i ∈ H.dom ∨ i ∈ ids
  | (_, _) :: vars, j :: ids, i, h => by
      simp only [allocH] at h
      rcases Heap.mem_dom_update.mp h with rfl | h
      · exact .inr (List.mem_cons_self ..)
      · exact (allocH_dom h).imp_right (List.mem_cons_of_mem _)
  | [], _, _, h => .inl h
  | _ :: _, [], _, h => .inl h

theorem allocFrame_build (H : Heap) (Ω : Env) :
    ∀ (vars : List (String × Value)) (ids : List BlockId), ids.length = vars.length →
      ids.Nodup → (∀ i ∈ ids, i ∉ H.dom) →
      AllocFrame ⟨H, Ω⟩ vars ⟨allocH H vars ids, allocE Ω vars ids⟩
  | [], [], _, _, _ => .empty rfl rfl rfl
  | (x, v) :: vars, i :: ids, hlen, hnd, hfr => by
      have hnd' := List.nodup_cons.mp hnd
      refine .cons rfl rfl (allocFrame_build H Ω vars ids (Nat.succ.inj hlen) hnd'.2
        (fun j hj => hfr j (List.mem_cons_of_mem _ hj))) ?_ rfl rfl rfl
      intro hm
      rcases allocH_dom hm with h | h
      · exact hfr i (List.mem_cons_self ..) h
      · exact hnd'.1 h
  | [], _ :: _, hlen, _, _ => by cases hlen
  | _ :: _, [], hlen, _, _ => by cases hlen

theorem allocH_append (H : Heap) : ∀ {A : List (String × Value)} {a : List BlockId}
    (B : List (String × Value)) (b : List BlockId), A.length = a.length →
    allocH H (A ++ B) (a ++ b) = allocH (allocH H B b) A a
  | [], [], _, _, _ => rfl
  | (_, _) :: A, _ :: a, B, b, h => by
      simp only [List.cons_append, allocH]
      rw [allocH_append H B b (Nat.succ.inj h)]
  | [], _ :: _, _, _, h => by cases h
  | _ :: _, [], _, _, h => by cases h

theorem allocE_append (Ω : Env) : ∀ {A : List (String × Value)} {a : List BlockId}
    (B : List (String × Value)) (b : List BlockId), A.length = a.length →
    allocE Ω (A ++ B) (a ++ b) = (A.zip a).map (fun p => .binding p.1.1 p.2) ++ allocE Ω B b
  | [], [], _, _, _ => rfl
  | (_, _) :: A, _ :: a, B, b, h => by
      simp only [List.cons_append, allocE, List.zip_cons_cons, List.map_cons]
      rw [allocE_append Ω B b (Nat.succ.inj h)]
  | [], _ :: _, _, _, h => by cases h
  | _ :: _, [], _, _, h => by cases h

theorem allocH_rev : ∀ (H : Heap) {P : List (String × Value)} {φs : List BlockId},
    P.length = φs.length → allocH H P.reverse φs.reverse = updAll H φs (P.map Prod.snd)
  | _, [], [], _ => rfl
  | H, p :: P, φ :: φs, h => by
      rw [List.reverse_cons, List.reverse_cons,
        allocH_append H [p] [φ] (by simpa using Nat.succ.inj h)]
      obtain ⟨x, v⟩ := p
      simp only [allocH, List.map_cons, updAll]
      exact allocH_rev (H.update φ (.value v)) (Nat.succ.inj h)
  | _, [], _ :: _, h => by cases h
  | _, _ :: _, [], h => by cases h

theorem updAll_update_comm (ψ : BlockId) (blk : Block) :
    ∀ (H : Heap) {φs : List BlockId} (vs : List Value), ψ ∉ φs →
      updAll (H.update ψ blk) φs vs = (updAll H φs vs).update ψ blk
  | H, φ :: φs, v :: vs, h => by
      simp only [updAll]
      have hne : φ ≠ ψ := fun he => h (he ▸ List.mem_cons_self ..)
      rw [← updAll_update_comm ψ blk (H.update φ (.value v)) vs
        (fun hm => h (List.mem_cons_of_mem _ hm))]
      congr 1
      exact Finmap.insert_insert_of_ne _ (Ne.symm hne)
  | _, [], _, _ => rfl
  | _, _ :: _, [], _ => rfl

theorem fresh_blocks (s : Finset BlockId) : ∀ n : Nat,
    ∃ l : List BlockId, l.length = n ∧ l.Nodup ∧ ∀ i ∈ l, i ∉ s
  | 0 => ⟨[], rfl, .nil, fun _ h => by cases h⟩
  | n + 1 => by
      obtain ⟨l, hl, hnd, hfr⟩ := fresh_blocks s n
      obtain ⟨φ, hφ⟩ := fresh_block (s ∪ l.toFinset)
      refine ⟨φ :: l, by simp [hl], List.nodup_cons.mpr ⟨fun hm => hφ (Finset.mem_union_right _
        (List.mem_toFinset.mpr hm)), hnd⟩, fun i hi => ?_⟩
      rcases List.mem_cons.mp hi with rfl | hi
      · exact fun hm => hφ (Finset.mem_union_left _ hm)
      · exact hfr i hi

/-- Pushing the callee's locals, each a fresh `⊥` binding, in declaration order. -/
theorem pushLocals : ∀ (ls : List (String × BC.Value)) (χs : List BlockId) {H : Heap}
    {Ω_l : Env} {Ω : LLBC.Env} {σ : IdSubst}, χs.length = ls.length → χs.Nodup →
    (∀ i ∈ χs, i ∉ H.dom) → NInv D H Ω_l Ω σ →
    ∃ σ', NInv D (updAll H χs (ls.map (fun p => Value.bot p.2)))
      (((ls.zip χs).map (fun p => EnvElem.binding p.1.1 p.2)).reverse ++ Ω_l)
      ⟨(ls.map (fun p => LLBC.EnvElem.binding (.named p.1) (.bot p.2))).reverse ++ Ω.elems⟩ σ'
  | [], [], _, _, _, σ, _, _, _, hn => ⟨σ, hn⟩
  | (x, τ) :: ls, χ :: χs, H, Ω_l, Ω, σ, hlen, hnd, hfr, hn => by
      have hnd' := List.nodup_cons.mp hnd
      have hχ : χ ∉ H.dom := hfr χ (List.mem_cons_self ..)
      have hlc : LayoutCompat D (.bot τ) (.bot τ) :=
        ⟨τ, τ, by simp [Value.layout], by simp [LLBC.Value.layout], .refl rfl⟩
      obtain ⟨henv, hsep, hrel⟩ := NInv.push (tmp := x) hn hχ (w := .bot τ) (v_l := .bot τ)
        (.bot rfl) (.intro ⟨τ, by simp [LLBC.Value.layout]⟩ (fun _ hu => by cases hu) trivial)
        (.bottom (n := 0) rfl rfl ⟨τ, by simp [Value.HasLayout, Value.layout], .refl rfl⟩ hlc)
        (fun _ _ _ hX => by cases (read_bot_inv hX).2) (fun _ _ _ hX => by cases (read_bot_inv hX).2)
      have hn₁ := NInv.of henv hsep hrel (fun y i hm => by
        rcases List.mem_cons.mp hm with he | hm
        · cases he
          exact Heap.mem_dom_update.mpr (.inl rfl)
        · exact Heap.mem_dom_update.mpr (.inr (hn.bind y i hm)))
      obtain ⟨σ', hn'⟩ := pushLocals ls χs (Nat.succ.inj hlen) hnd'.2 (fun i hi hm => by
        rcases Heap.mem_dom_update.mp hm with rfl | hm
        · exact hnd'.1 hi
        · exact hfr i (List.mem_cons_of_mem _ hi) hm) hn₁
      refine ⟨σ', ?_⟩
      have e₁ : ((((x, τ) :: ls).zip (χ :: χs)).map (fun p => EnvElem.binding p.1.1 p.2)).reverse
          ++ Ω_l = ((ls.zip χs).map (fun p => EnvElem.binding p.1.1 p.2)).reverse ++
            (EnvElem.binding x χ :: Ω_l) := by
        simp
      have e₂ : (LLBC.Env.mk ((((x, τ) :: ls).map (fun p =>
          LLBC.EnvElem.binding (.named p.1) (.bot p.2))).reverse ++ Ω.elems)) =
          ⟨(ls.map (fun p => LLBC.EnvElem.binding (.named p.1) (.bot p.2))).reverse ++
            (Ω.cons (.named x) (.bot τ)).elems⟩ := by
        simp [LLBC.Env.cons]
      change NInv D (updAll (H.update χ (.value (.bot τ))) χs (ls.map (fun p => Value.bot p.2)))
        (((((x, τ) :: ls).zip (χ :: χs)).map (fun p => EnvElem.binding p.1.1 p.2)).reverse
          ++ Ω_l) _ σ'
      rw [e₁, e₂]
      exact hn'
  | [], _ :: _, _, _, _, _, hlen, _, _, _ => by cases hlen
  | _ :: _, [], _, _, _, _, hlen, _, _, _ => by cases hlen

end BorrowCheck.PL.Sim

end
